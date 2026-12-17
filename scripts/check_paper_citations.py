#!/usr/bin/env python3
"""Verify every \\leancite{...} reference in paper/everything-is-a-lie.tex against catalog.json.

Usage:
    python3 scripts/check_paper_citations.py
    python3 scripts/check_paper_citations.py --tex paper/everything-is-a-lie.tex --catalog catalog.json
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_TEX = ROOT / "paper" / "everything-is-a-lie.tex"
DEFAULT_CATALOG = ROOT / "catalog.json"

# Match \leancite{<identifier>} while ignoring macro definitions like \newcommand{\leancite}[1]{...}
LEANCITE_RE = re.compile(r"\\leancite\{([^}]+)\}")


def strip_latex_comments(line: str) -> str:
    """Strip unescaped LaTeX comments starting with %."""
    escaped = False
    for idx, ch in enumerate(line):
        if ch == "\\" and not escaped:
            escaped = True
            continue
        if ch == "%" and not escaped:
            return line[:idx]
        escaped = False
    return line


def load_catalog_index(catalog_path: Path) -> dict[str, dict[str, str]]:
    """Load catalog.json and index every declaration by verbatim full_name."""
    if not catalog_path.exists():
        raise FileNotFoundError(f"Catalog file not found: {catalog_path}")
    data = json.loads(catalog_path.read_text(encoding="utf-8"))
    index: dict[str, dict[str, str]] = {}
    for mod in data.get("modules", []):
        mod_path = mod.get("path", "")
        wing = mod.get("wing", "Unknown")
        for decl in mod.get("declarations", []):
            full_name = decl.get("full_name", "")
            if full_name:
                index[full_name] = {
                    "kind": decl.get("kind", ""),
                    "name": decl.get("name", ""),
                    "path": mod_path,
                    "wing": wing,
                    "line": str(decl.get("line", "")),
                }
    return index


def extract_leancites(tex_path: Path) -> list[tuple[int, str]]:
    """Return list of (line_number, identifier) for every \\leancite{...} usage."""
    if not tex_path.exists():
        raise FileNotFoundError(f"LaTeX file not found: {tex_path}")
    citations: list[tuple[int, str]] = []
    for lineno, raw_line in enumerate(tex_path.read_text(encoding="utf-8").splitlines(), start=1):
        line = strip_latex_comments(raw_line)
        if "\\newcommand{\\leancite}" in line or "\\renewcommand{\\leancite}" in line:
            continue
        for match in LEANCITE_RE.finditer(line):
            ident = match.group(1).strip()
            if ident == "#1":
                continue
            citations.append((lineno, ident))
    return citations


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Verify \\leancite{...} identifiers in the LaTeX monograph against catalog.json."
    )
    parser.add_argument("--tex", type=Path, default=DEFAULT_TEX, help="Path to LaTeX manuscript")
    parser.add_argument("--catalog", type=Path, default=DEFAULT_CATALOG, help="Path to catalog.json")
    args = parser.parse_args()

    index = load_catalog_index(args.catalog)
    citations = extract_leancites(args.tex)

    if not citations:
        print(f"FAIL: No \\leancite{{...}} citations found in {args.tex}", file=sys.stderr)
        return 1

    missing: list[tuple[int, str]] = []
    verified_unique: set[str] = set()
    wing_counts: Counter[str] = Counter()

    for lineno, ident in citations:
        entry = index.get(ident)
        if entry is None:
            missing.append((lineno, ident))
        else:
            if ident not in verified_unique:
                verified_unique.add(ident)
                wing_counts[entry["wing"]] += 1

    if missing:
        print(
            f"FAIL: {len(missing)} \\leancite{{...}} occurrence(s) not found verbatim in {args.catalog}:",
            file=sys.stderr,
        )
        for lineno, ident in missing:
            print(f"  line {lineno}: {ident}", file=sys.stderr)
        return 1

    print(
        f"OK: Verified {len(citations)} total \\leancite{{...}} occurrences "
        f"({len(verified_unique)} unique declarations) against {args.catalog.name} "
        f"({len(index)} indexed declarations)."
    )
    for wing, count in sorted(wing_counts.items()):
        print(f"  - {wing}: {count} unique citations")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

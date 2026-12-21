#!/usr/bin/env python3
"""Static anti-cheat and anti-vacuity linter for Lean 4 files in everything-is-a-lie.

Enforces:
- Hard-blocks sorry, admit, axiom, native_decide, reduceBool, unsafe, partial,
  implemented_by, extern, opaque, metaprogramming/compile-time execution (macro,
  syntax, elab, run_cmd, initialize, IO, MetaM, Elab.*).
- Hard-blocks vacuity traps: `Nonempty (Decidable ...)`, `def ... : Prop := True/False`,
  and uninterpreted bare `: Prop` fields inside `structure`/`class` declarations.
"""

from __future__ import annotations

import os
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SCRIPT_DIR = ROOT / "scripts"

# Opt-out denylist: every `.lean` file in the repository is linted unless
# it lives under `SKIP_DIRS` or is explicitly listed in `SKIP_LEAN_FILES`.
SKIP_DIRS: frozenset[str] = frozenset({".git", ".lake", "archive", "__pycache__"})
SKIP_LEAN_FILES: frozenset[str] = frozenset()
SKIP_HISTORY_SCRIPTS: frozenset[str] = frozenset({"lint_lean.py", "lint_writing.py"})

HISTORY_PATTERNS: list[tuple[re.Pattern[str], str]] = [
    (re.compile(r"EIAL-"), "ledger ID `EIAL-`"),
    (re.compile(r"eial_?0[0-9]{2}", re.IGNORECASE), "embedded ledger ID `eial0xx`"),
    (re.compile(r"DE-[0-9]"), "dead-end ID `DE-*`"),
    (re.compile(r"\bR[0-9]{1,2}\b"), "review-item number `R*`"),
    (re.compile(r"\bUnit [0-9]+"), "work-unit tag `Unit *`"),
    (re.compile(r"CRITIQUE", re.IGNORECASE), "historical `CRITIQUE` reference"),
    (re.compile(r"REVIEW\.md"), "review file reference `REVIEW.md`"),
    (re.compile(r"refut", re.IGNORECASE), "historical `refut*` narration"),
    (re.compile(r"\bretract(?:ed|ing|s)\b", re.IGNORECASE), "historical `retract*` narration"),
    (re.compile(r"HonestParamBudget"), "obsolete `HonestParamBudget` reference"),
    (re.compile(r"Honest [Ss]cope"), "historical `Honest scope` heading"),
]

BANNED_WORD_PATTERNS: list[tuple[str, str]] = [
    (r"\bsorry\b", "banned `sorry`"),
    (r"\badmit\b", "banned `admit`"),
    (r"\baxiom\b", "banned `axiom` declaration"),
    (r"\bnative_decide\b", "banned `native_decide` (use kernel `decide` or proof)"),
    (r"\breduceBool\b", "banned `reduceBool`"),
    (r"\bunsafe\b", "banned `unsafe`"),
    (r"\bpartial\b", "banned `partial`"),
    (r"\bimplemented_by\b", "banned `implemented_by`"),
    (r"\bextern\b", "banned `extern`"),
    (r"\bopaque\b", "banned `opaque`"),
    (r"\brun_cmd\b", "banned compile-time `run_cmd`"),
    (r"\binitialize\b", "banned compile-time `initialize`"),
    (r"\bmacro\b", "banned `macro` metaprogramming"),
    (r"\bsyntax\b", "banned `syntax` metaprogramming"),
    (r"\belab\b", "banned `elab` metaprogramming"),
    (r"\bMetaM\b", "banned `MetaM`"),
    (r"\bElab\.", "banned `Elab.*`"),
    (r"\bIO\b", "banned `IO`"),
]

VACUITY_PATTERNS: list[tuple[str, str]] = [
    (r"Nonempty\s*\(\s*Decidable\b", "classically vacuous `Nonempty (Decidable ...)`"),
    (r"\bdef\s+\w+[^:=\n]*:\s*Prop\s*:=\s*(?:True|False)\b", "placeholder `Prop := True/False`"),
]


def strip_lean_comments_and_strings(text: str) -> str:
    """Replace Lean comments (`-- ...`, `/- ... -/` nested) and string literals with spaces,
    preserving line numbers."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.append("  ")
            i += 2
        elif ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
        elif ch == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


def check_uninterpreted_prop_fields(cleaned: str) -> list[tuple[int, str]]:
    """Detect bare uninterpreted `field : Prop` or `field : X → Prop` inside structures/classes."""
    errors: list[tuple[int, str]] = []
    lines = cleaned.splitlines()
    in_struct = False
    for idx, line in enumerate(lines, start=1):
        stripped = line.strip()
        if re.match(r"^(?:private\s+|protected\s+)?(?:structure|class)\s+\w+", stripped):
            in_struct = True
            continue
        if in_struct:
            if stripped == "" or line.startswith((" ", "\t")):
                if re.match(r"^\w+\s*:\s*(?:[^\n:=]*→\s*)?Prop\s*$", stripped):
                    errors.append(
                        (
                            idx,
                            f"uninterpreted Prop/predicate field in structure/class: `{stripped}`",
                        )
                    )
            else:
                in_struct = False
    return errors


COPYRIGHT_HEADER = (
    "/-\n"
    "Copyright (c) 2026 William DeGraaf. All rights reserved.\n"
    "Released under Apache 2.0 license as described in the file LICENSE.\n"
    "-/\n"
)


def check_copyright_header(path: Path, raw: str) -> list[str]:
    """Enforce the Apache 2.0 William DeGraaf copyright header on tracked Lean files."""
    rel = path.relative_to(ROOT).as_posix()
    if not rel.startswith(("lean/", "statements/")):
        return []
    if not raw.startswith(COPYRIGHT_HEADER):
        return [f"{rel}:1: missing or non-standard Apache 2.0 William DeGraaf copyright header"]
    return []


def check_one_way_boundary(path: Path, cleaned: str) -> list[str]:
    """Forbid the static `SymmetryPhysics` reference library from importing `EverythingIsALie`."""
    rel = path.relative_to(ROOT).as_posix()
    if not (rel.startswith("lean/SymmetryPhysics/") or rel == "lean/SymmetryPhysics.lean"):
        return []
    issues: list[str] = []
    for lineno, line in enumerate(cleaned.splitlines(), start=1):
        if re.match(r"^\s*import\s+EverythingIsALie\b", line):
            issues.append(
                f"{rel}:{lineno}: one-way library boundary violation (`SymmetryPhysics` must not import `EverythingIsALie`)"
            )
    return issues


def check_history_patterns(path: Path, raw: str) -> list[str]:
    """Flag ledger/review/unit IDs and historical narration in non-archived code and scripts."""
    issues: list[str] = []
    rel = path.relative_to(ROOT)
    for lineno, line in enumerate(raw.splitlines(), start=1):
        for pat, msg in HISTORY_PATTERNS:
            if pat.search(line):
                issues.append(f"{rel}:{lineno}: {msg}")
    return issues


def lint_file(path: Path) -> list[str]:
    raw = path.read_text(encoding="utf-8")
    cleaned = strip_lean_comments_and_strings(raw)
    issues: list[str] = []
    rel = path.relative_to(ROOT)

    for lineno, line in enumerate(cleaned.splitlines(), start=1):
        for pattern, msg in BANNED_WORD_PATTERNS:
            if re.search(pattern, line):
                issues.append(f"{rel}:{lineno}: {msg}")
        for pattern, msg in VACUITY_PATTERNS:
            if re.search(pattern, line):
                issues.append(f"{rel}:{lineno}: {msg}")

    for lineno, msg in check_uninterpreted_prop_fields(cleaned):
        issues.append(f"{rel}:{lineno}: {msg}")

    issues.extend(check_copyright_header(path, raw))
    issues.extend(check_one_way_boundary(path, cleaned))
    issues.extend(check_history_patterns(path, raw))
    return issues


def discover_lean_files() -> list[Path]:
    lean_files: list[Path] = []
    for dirpath, dirnames, filenames in os.walk(ROOT):
        dirnames[:] = sorted(d for d in dirnames if d not in SKIP_DIRS)
        for fname in sorted(filenames):
            if not fname.endswith(".lean"):
                continue
            full = Path(dirpath) / fname
            rel = full.relative_to(ROOT).as_posix()
            if rel in SKIP_LEAN_FILES:
                continue
            lean_files.append(full)
    return lean_files


def main() -> int:
    lean_files = discover_lean_files()

    if not lean_files:
        print("lint_lean.py: no .lean files found", file=sys.stderr)
        return 1

    py_files = [
        p
        for p in sorted(SCRIPT_DIR.rglob("*.py"))
        if p.name not in SKIP_HISTORY_SCRIPTS
    ]

    all_issues: list[str] = []
    for path in lean_files:
        all_issues.extend(lint_file(path))
    for path in py_files:
        all_issues.extend(check_history_patterns(path, path.read_text(encoding="utf-8")))

    if all_issues:
        for issue in all_issues:
            print(f"FAIL: {issue}", file=sys.stderr)
        print(
            f"\nlint_lean.py: {len(all_issues)} issue(s) across "
            f"{len(lean_files)} Lean file(s) and {len(py_files)} Python script(s).",
            file=sys.stderr,
        )
        return 1

    print(
        f"lint_lean.py: OK ({len(lean_files)} Lean files and {len(py_files)} Python scripts "
        "passed anti-cheat, anti-vacuity, and code-history checks)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

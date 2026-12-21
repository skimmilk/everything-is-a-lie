#!/usr/bin/env python3
"""Library Catalog generator for everything-is-a-lie.

Indexes every Lean 4 theorem, lemma, definition, structure, and inductive type across
`lean/` and `statements/`, alongside every Markdown chapter in `docs/`.

Outputs:
- `CATALOG.md`: Human- and agent-navigable index organized by topic.
- `catalog.json`: Machine-readable JSON catalog for programmatic lookup.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CATALOG_MD = ROOT / "CATALOG.md"
CATALOG_JSON = ROOT / "catalog.json"

DECL_RE = re.compile(
    r"^(?:protected\s+)?(?:noncomputable\s+)?(theorem|lemma|def|structure|inductive|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)\b"
)
NS_RE = re.compile(r"^namespace\s+([A-Za-z0-9_.]+)")
END_NS_RE = re.compile(r"^end\s+([A-Za-z0-9_.]+)")


PARAMETER_AND_PREDICTIVITY_GAUGE_FILES = frozenset(
    {
        "lean/EverythingIsALie/Gauge/RG/UVFixedPoints.lean",
        "lean/EverythingIsALie/Gauge/EmpiricalParamFloors.lean",
        "lean/EverythingIsALie/Gauge/Predictivity/LagrangianParameterCount.lean",
        "lean/EverythingIsALie/Gauge/Predictivity/ConstrainedSeesawPredictivity.lean",
        "lean/EverythingIsALie/Gauge/Predictivity/TwoZeroTextureClassification.lean",
        "lean/EverythingIsALie/Gauge/Predictivity/DataCompatibleA1Witness.lean",
        "lean/EverythingIsALie/Gauge/Predictivity/TwoZeroDESIClassification.lean",
        "lean/EverythingIsALie/Gauge/Predictivity/ThreeZeroTextureNoGo.lean",
        "lean/EverythingIsALie/Gauge/Predictivity/UVFlavonPredictivity.lean",
        "lean/EverythingIsALie/Gauge/Predictivity/GrimusLavouraSeesawUV.lean",
        "lean/EverythingIsALie/Gauge/Predictivity/SMAndGUTJacobianRank.lean",
        "lean/EverythingIsALie/Gauge/Predictivity/CKMAndQuarkJacobianRank.lean",
        "lean/EverythingIsALie/Gauge/Predictivity/JacobianPredictivityRank.lean",
        "lean/EverythingIsALie/Gauge/Predictivity/CosmoAndAxionJacobianRank.lean",
        "lean/EverythingIsALie/Gauge/Predictivity/FutureTestabilityOfPredictiveModels.lean",
        "lean/EverythingIsALie/Gauge/Predictivity/CosmologicalObstructions.lean",
        "lean/EverythingIsALie/Gauge/Perturbative4DEFT.lean",
        "lean/EverythingIsALie/Gauge/RedTeamLoopholes.lean",
        "lean/EverythingIsALie/Gauge/ParetoViableWitnesses.lean",
        "lean/EverythingIsALie/Gauge/SharedSectorRedTeam.lean",
        "lean/EverythingIsALie/Gauge/RG/PDGCouplingBox.lean",
    }
)

STANDARD_MODEL_GAUGE_FILES = frozenset(
    {
        "lean/EverythingIsALie/Gauge/StandardModel/StandardModelRigidity.lean",
        "lean/EverythingIsALie/Gauge/StandardModel/CertifiedAnomalyEnumerator.lean",
        "lean/EverythingIsALie/Gauge/StandardModel/CertifiedReductiveEnumerator.lean",
        "lean/EverythingIsALie/Gauge/StandardModel/BoundedWeightEnumerator.lean",
    }
)

SECTION_ORDER = [
    "Foundations and parameter counting",
    "Experimental datasets and benchmarks",
    "Lie algebras and representations",
    "Compact Lie groups and Haar-Weyl integration",
    "Topology, bordism, and global anomalies",
    "Spacetime symmetry",
    "The Standard Model and anomaly enumeration",
    "Gauge extensions, unification, and running couplings",
    "Generalized symmetries, SymTFT, and spin chains",
    "TQFT and modular tensor categories",
    "Lattice gauge theory and experimental bridge",
    "2D continuum Yang-Mills theory",
    "Constructive 2D QFT",
    "Open problem statements",
    "Root module",
]


def section_for_lean_path(rel: str) -> str:
    if rel.startswith("lean/EverythingIsALie/Foundations/") or rel in PARAMETER_AND_PREDICTIVITY_GAUGE_FILES:
        return "Foundations and parameter counting"
    if rel.startswith("lean/EverythingIsALie/Data/"):
        return "Experimental datasets and benchmarks"
    if rel.startswith("lean/EverythingIsALie/CompactLie/"):
        return "Compact Lie groups and Haar-Weyl integration"
    if rel.startswith("lean/EverythingIsALie/Lie/"):
        return "Lie algebras and representations"
    if rel.startswith("lean/EverythingIsALie/Spacetime/"):
        return "Spacetime symmetry"
    if rel in STANDARD_MODEL_GAUGE_FILES:
        return "The Standard Model and anomaly enumeration"
    if rel.startswith("lean/EverythingIsALie/GeneralizedSymmetries/"):
        return "Generalized symmetries, SymTFT, and spin chains"
    if rel.startswith("lean/EverythingIsALie/TQFT/"):
        return "TQFT and modular tensor categories"
    if rel.startswith("lean/EverythingIsALie/Gauge/"):
        return "Gauge extensions, unification, and running couplings"
    if rel.startswith("lean/EverythingIsALie/YangMills2D/"):
        return "2D continuum Yang-Mills theory"
    if rel.startswith("lean/EverythingIsALie/QFT2D/"):
        return "Constructive 2D QFT"
    if rel.startswith("lean/EverythingIsALie/Topology/"):
        return "Topology, bordism, and global anomalies"
    if rel.startswith("lean/EverythingIsALie/LatticeGauge/"):
        return "Lattice gauge theory and experimental bridge"
    if rel.startswith("statements/"):
        return "Open problem statements"
    return "Root module"


def index_lean_file(path: Path) -> dict:
    rel = str(path.relative_to(ROOT))
    lines = path.read_text(encoding="utf-8").splitlines()
    ns_stack: list[str] = []
    decls: list[dict] = []

    for lineno, line in enumerate(lines, start=1):
        stripped = line.strip()
        m_ns = NS_RE.match(stripped)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = END_NS_RE.match(stripped)
        if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
            ns_stack.pop()
            continue
        if stripped.startswith("private "):
            continue
        m_decl = DECL_RE.match(stripped)
        if m_decl:
            kind, name = m_decl.group(1), m_decl.group(2)
            full_name = ".".join(ns_stack + [name]) if ns_stack else name
            decls.append(
                {
                    "kind": kind,
                    "name": name,
                    "full_name": full_name,
                    "line": lineno,
                }
            )

    section = section_for_lean_path(rel)
    return {
        "path": rel,
        "section": section,
        "wing": section,
        "lines": len(lines),
        "declarations": decls,
    }


def index_docs() -> list[dict]:
    docs: list[dict] = []
    for p in sorted((ROOT / "docs").glob("*.md")):
        rel = str(p.relative_to(ROOT))
        title = p.stem
        headings: list[str] = []
        for line in p.read_text(encoding="utf-8").splitlines():
            if line.startswith("# ") and title == p.stem:
                title = line[2:].strip()
            elif line.startswith("## "):
                headings.append(line[3:].strip())
        docs.append({"path": rel, "title": title, "sections": headings})
    return docs


def build_catalog_data() -> dict:
    lean_files: list[Path] = []
    for folder in ("lean", "statements"):
        d = ROOT / folder
        if d.exists():
            lean_files.extend(sorted(d.rglob("*.lean")))

    modules = [index_lean_file(p) for p in lean_files]
    docs = index_docs()

    total_decls = sum(len(m["declarations"]) for m in modules)
    total_theorems = sum(
        sum(1 for d in m["declarations"] if d["kind"] in ("theorem", "lemma"))
        for m in modules
    )
    total_lines = sum(m["lines"] for m in modules)

    return {
        "schema_version": "1.0",
        "project": "everything-is-a-lie",
        "stats": {
            "lean_files": len(modules),
            "lean_lines": total_lines,
            "total_declarations": total_decls,
            "theorems_and_lemmas": total_theorems,
            "doc_chapters": len(docs),
        },
        "docs": docs,
        "modules": modules,
    }


def render_catalog_md(cat: dict) -> str:
    st = cat["stats"]
    lines: list[str] = [
        "# Library Catalog (`CATALOG.md`)",
        "",
        "> **Auto-generated by [`scripts/build_catalog.py`](scripts/build_catalog.py).** Do not hand-edit; run `python3 scripts/build_catalog.py --write` after adding or modifying Lean declarations or docs.",
        "",
        "## Overview",
        "",
        f"- **Verified Lean 4 files:** {st['lean_files']} ({st['lean_lines']:,} lines)",
        f"- **Public Lean declarations:** {st['total_declarations']} (**{st['theorems_and_lemmas']}** theorems/lemmas)",
        f"- **Background chapters:** {st['doc_chapters']}",
        "- **Machine-readable index:** [`catalog.json`](catalog.json)",
        "",
        "---",
        "",
        "## Background Chapters (`docs/`)",
        "",
        "| Chapter | Title | Sections |",
        "| --- | --- | --- |",
    ]

    for doc in cat["docs"]:
        sec_str = "; ".join(doc["sections"]) if doc["sections"] else "—"
        lines.append(f"| [`{Path(doc['path']).name}`]({doc['path']}) | {doc['title']} | {sec_str} |")

    lines.extend(["", "---", "", "## Lean 4 Modules by Topic", ""])

    for section in SECTION_ORDER:
        smods = [m for m in cat["modules"] if m["section"] == section]
        if not smods:
            continue
        lines.append(f"### {section}")
        lines.append("")
        for m in smods:
            thms = [d for d in m["declarations"] if d["kind"] in ("theorem", "lemma")]
            defs = [d for d in m["declarations"] if d["kind"] not in ("theorem", "lemma")]
            lines.append(
                f"#### [`{m['path']}`]({m['path']}) — {m['lines']} lines ({len(thms)} theorems/lemmas, {len(defs)} defs/types)"
            )
            if thms:
                thm_names = ", ".join(f"`{d['name']}`" for d in thms)
                lines.append(f"- **Theorems:** {thm_names}")
            if defs:
                def_names = ", ".join(f"`{d['name']}`" for d in defs)
                lines.append(f"- **Defs / Types:** {def_names}")
            lines.append("")

    return "\n".join(lines).rstrip() + "\n"


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true", help="Write CATALOG.md and catalog.json")
    parser.add_argument("--check", action="store_true", help="Verify CATALOG.md and catalog.json are up to date")
    args = parser.parse_args()

    cat = build_catalog_data()
    md_text = render_catalog_md(cat)
    json_text = json.dumps(cat, indent=2) + "\n"

    if args.write:
        CATALOG_MD.write_text(md_text, encoding="utf-8")
        CATALOG_JSON.write_text(json_text, encoding="utf-8")
        st = cat["stats"]
        print(
            f"build_catalog.py: wrote CATALOG.md & catalog.json "
            f"({st['lean_files']} Lean files, {st['theorems_and_lemmas']} theorems, {st['total_declarations']} decls)."
        )
        return 0

    if not CATALOG_MD.exists() or not CATALOG_JSON.exists():
        print("FAIL: CATALOG.md or catalog.json missing (run with --write).", file=sys.stderr)
        return 1

    if CATALOG_MD.read_text(encoding="utf-8") != md_text or CATALOG_JSON.read_text(encoding="utf-8") != json_text:
        print("FAIL: CATALOG.md / catalog.json out of sync (run `python3 scripts/build_catalog.py --write`).", file=sys.stderr)
        return 1

    st = cat["stats"]
    print(f"build_catalog.py: OK ({st['lean_files']} Lean files, {st['theorems_and_lemmas']} theorems indexed).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

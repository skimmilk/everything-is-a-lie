#!/usr/bin/env python3
"""Master verification suite for everything-is-a-lie.

Uses an opt-out denylist model: every Lean file, Markdown file, and compiled
declaration in the repository is checked unless explicitly listed in the skip
sets below.

Checks:
1. Anti-cheat, anti-vacuity, and code-history Lean linting (`scripts/lint_lean.py`).
2. Library Catalog generation (`scripts/build_catalog.py --write`; untracked generated files).
3. Paper LaTeX Lean-citation verification (`scripts/check_paper_citations.py`).
4. Internal Markdown relative link integrity across all non-skipped `.md` files.
5. Human-facing writing style & terminology enforcement (`scripts/lint_writing.py`).
6. Lean 4 build (`nice -n 19 lake --no-ansi build SymmetryPhysics GeometricBordism EverythingIsALie`),
   standalone checks on all non-skipped `statements/*.lean`, no-orphan verification under `lean/`,
   and a full kernel axiom audit (`Lean.collectAxioms`) across every declaration in every
   non-skipped module (unless `--skip-lean`).
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# Opt-out denylists: declare ONLY paths/modules excluded from checks.
SKIP_DIRS: frozenset[str] = frozenset({".git", ".lake", "archive", "scratch", "__pycache__"})
SKIP_LEAN_FILES: frozenset[str] = frozenset()
SKIP_AXIOM_AUDIT_MODULES: frozenset[str] = frozenset()
SKIP_MARKDOWN_FILES: frozenset[str] = frozenset()

ALLOWED_AXIOMS: tuple[str, ...] = ("Classical.choice", "Quot.sound", "propext")


def discover_files(suffix: str, skip_files: frozenset[str], base: Path = ROOT) -> list[Path]:
    found: list[Path] = []
    if not base.exists():
        return found
    for dirpath, dirnames, filenames in os.walk(base):
        dirnames[:] = sorted(d for d in dirnames if d not in SKIP_DIRS)
        for fname in sorted(filenames):
            if not fname.endswith(suffix):
                continue
            full = Path(dirpath) / fname
            rel = full.relative_to(ROOT).as_posix()
            if rel in skip_files:
                continue
            found.append(full)
    return found


def run_step(label: str, cmd: list[str], cwd: Path = ROOT) -> bool:
    print(f"==> {label}")
    res = subprocess.run(cmd, check=False, cwd=cwd, text=True)
    if res.returncode != 0:
        print(f"FAIL: {label} exited with code {res.returncode}", file=sys.stderr)
        return False
    return True


def check_markdown_links() -> bool:
    print("==> Checking internal Markdown links")
    md_files = discover_files(".md", SKIP_MARKDOWN_FILES)
    link_re = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
    broken: list[str] = []

    for md in md_files:
        text = md.read_text(encoding="utf-8")
        cleaned = re.sub(r"```.*?```", "", text, flags=re.DOTALL)
        for target in link_re.findall(cleaned):
            if target.startswith(("http://", "https://", "mailto:", "#")):
                continue
            path_part = target.split("#", 1)[0]
            if not path_part:
                continue
            resolved = (md.parent / path_part).resolve()
            if not resolved.exists():
                broken.append(f"{md.relative_to(ROOT)} -> {target}")

    if broken:
        for b in broken:
            print(f"FAIL: broken link: {b}", file=sys.stderr)
        return False
    print(f"Markdown links: OK ({len(md_files)} files checked).")
    return True


def expected_library_modules(project_only: bool = False) -> set[str]:
    lean_root = ROOT / "lean"
    mods: set[str] = set()
    for path in discover_files(".lean", SKIP_LEAN_FILES, base=lean_root):
        rel = path.relative_to(lean_root).with_suffix("")
        mod_name = ".".join(rel.parts)
        if project_only and not (mod_name == "EverythingIsALie" or mod_name.startswith("EverythingIsALie.")):
            continue
        if mod_name not in SKIP_AXIOM_AUDIT_MODULES:
            mods.add(mod_name)
    return mods


def run_axiom_audit(project_only: bool = False) -> bool:
    scope_label = (
        "EverythingIsALie"
        if project_only
        else "SymmetryPhysics + GeometricBordism + EverythingIsALie"
    )
    print(f"==> Running Lean 4 kernel axiom audit (all {scope_label} declarations)")
    expected_mods = expected_library_modules(project_only=project_only)
    skip_expr = "NameSet.empty"
    for mod in sorted(SKIP_AXIOM_AUDIT_MODULES):
        skip_expr = f"({skip_expr}).insert `{mod}"

    imports_block = (
        "import EverythingIsALie"
        if project_only
        else "import SymmetryPhysics\nimport SymmetryPhysics.Topology.GeometricBordism\nimport EverythingIsALie"
    )
    root_cond = (
        "modName.getRoot == `EverythingIsALie"
        if project_only
        else "(modName.getRoot == `SymmetryPhysics || modName.getRoot == `EverythingIsALie)"
    )

    audit_code = f"""import Lean.Util.CollectAxioms
{imports_block}

open Lean

def auditLibraries : CoreM Unit := do
  let env ← getEnv
  let allowed : NameSet :=
    NameSet.empty.insert ``propext |>.insert ``Classical.choice |>.insert ``Quot.sound
  let skipped : NameSet := {skip_expr}
  let mut checked : Nat := 0
  let mut auditedMods : Array Name := #[]
  let mut bad : Array (Name × List Name) := #[]
  for idx in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[idx]!
    if {root_cond} && !skipped.contains modName then
      auditedMods := auditedMods.push modName
      let mdata := env.header.moduleData[idx]!
      for cName in mdata.constNames do
        let axs ← Lean.collectAxioms cName
        checked := checked + 1
        let extra := axs.toList.filter fun ax => !allowed.contains ax
        if !extra.isEmpty then
          bad := bad.push (cName, extra)
  for modName in auditedMods do
    IO.println s!"AUDITED_MOD {{modName}}"
  if !bad.isEmpty then
    for (cName, extra) in bad do
      IO.println s!"BAD_AXIOM {{cName}} {{extra}}"
    throwError s!"disallowed axioms found in {{bad.size}} declaration(s)"
  IO.println s!"AXIOM_AUDIT_OK mods={{auditedMods.size}} consts={{checked}}"

#eval auditLibraries
"""

    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as tmp:
        tmp.write(audit_code)
        tmp_path = Path(tmp.name)

    try:
        res = subprocess.run(
            ["nice", "-n", "19", "lake", "--no-ansi", "env", "lean", "-M", "6144", str(tmp_path)],
            check=False,
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        if res.returncode != 0:
            if res.stdout:
                print(res.stdout, file=sys.stderr)
            if res.stderr:
                print(res.stderr, file=sys.stderr)
            print("FAIL: axiom audit lean invocation failed", file=sys.stderr)
            return False

        audited_mods = set(re.findall(r"^AUDITED_MOD\s+(\S+)$", res.stdout, flags=re.MULTILINE))
        orphans = sorted(expected_mods - audited_mods)
        if orphans:
            print(
                f"FAIL: orphan Lean modules under `lean/` not imported by `{scope_label}`: {orphans}",
                file=sys.stderr,
            )
            return False

        m = re.search(r"^AXIOM_AUDIT_OK\s+mods=(\d+)\s+consts=(\d+)$", res.stdout, flags=re.MULTILINE)
        if not m:
            print(f"FAIL: unexpected axiom audit output:\n{res.stdout}", file=sys.stderr)
            return False

        mod_count, const_count = int(m.group(1)), int(m.group(2))
        print(
            f"Axiom audit: OK ({const_count:,} declarations across {mod_count} modules "
            f"strictly within {list(ALLOWED_AXIOMS)}; 0 orphan modules)."
        )
        return True
    finally:
        tmp_path.unlink(missing_ok=True)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--skip-lean", action="store_true", help="Skip lake build and Lean axiom audit")
    parser.add_argument(
        "--project-only",
        action="store_true",
        help="Build and axiom-audit only `EverythingIsALie` (plus its transitive `SymmetryPhysics` imports)",
    )
    args = parser.parse_args()

    ok = True
    ok &= run_step("Lean static anti-cheat & anti-vacuity lint", [sys.executable, "scripts/lint_lean.py"])
    ok &= run_step("Library Catalog generation", [sys.executable, "scripts/build_catalog.py", "--write"])
    ok &= run_step("Paper LaTeX Lean-citation verification", [sys.executable, "scripts/check_paper_citations.py"])
    ok &= check_markdown_links()
    ok &= run_step("Human-facing writing style lint (WRITING.md)", [sys.executable, "scripts/lint_writing.py"])

    if not args.skip_lean:
        if args.project_only:
            ok &= run_step(
                "Lean 4 build (`EverythingIsALie`)",
                ["nice", "-n", "19", "lake", "--no-ansi", "build", "EverythingIsALie"],
            )
        else:
            ok &= run_step(
                "Lean 4 build (`SymmetryPhysics` + `GeometricBordism` + `EverythingIsALie`)",
                [
                    "nice",
                    "-n",
                    "19",
                    "lake",
                    "--no-ansi",
                    "build",
                    "SymmetryPhysics",
                    "GeometricBordism",
                    "EverythingIsALie",
                ],
            )
        for stmt in discover_files(".lean", SKIP_LEAN_FILES, base=ROOT / "statements"):
            rel = stmt.relative_to(ROOT).as_posix()
            if args.project_only and "import EverythingIsALie." not in stmt.read_text(encoding="utf-8"):
                continue
            ok &= run_step(
                f"Lean 4 statement check (`{rel}`)",
                ["nice", "-n", "19", "lake", "--no-ansi", "env", "lean", "-M", "6144", rel],
            )
        ok &= run_axiom_audit(project_only=args.project_only)

    if not ok:
        print("\nverify_all.py: FAILED", file=sys.stderr)
        return 1

    print("\nverify_all.py: ALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

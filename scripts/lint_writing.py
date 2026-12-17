#!/usr/bin/env python3
"""Enforce WRITING.md human-facing terminology, anti-jargon, and readability rules.

Checks:
- README.md
- ROADMAP.md
- AGENTS.md
- docs/*.md (recursively under docs/)
- Body of paper/everything-is-a-lie.tex before \\appendix
- Visible text of atlas/index.html (stripping <script>, <style>, HTML comments, and tags)

Also enforces a 120-word maximum on Markdown prose paragraphs and list items in
README.md, ROADMAP.md, and docs/*.md.

Exits 0 on pass, 1 with `file:line: ...` diagnostics on failure.
"""

from __future__ import annotations

import argparse
import re
import sys
from html.parser import HTMLParser
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# Exact patterns from WRITING.md enforcement rules.
BANNED_PATTERNS: list[tuple[str, re.Pattern[str]]] = [
    ("EIAL-", re.compile(r"EIAL-")),
    ("DE-[0-9]", re.compile(r"DE-[0-9]")),
    (r"\bR[0-9]{1,2}\b", re.compile(r"\bR[0-9]{1,2}\b")),
    (r"\bZerg\b", re.compile(r"\bZerg\b", re.IGNORECASE)),
    (r"\bswarm\b", re.compile(r"\bswarm\b", re.IGNORECASE)),
    (r"\bWing\b", re.compile(r"\bWing\b")),
    (r"\bPillar\b", re.compile(r"\bPillar\b")),
    (r"\bJudge\b", re.compile(r"\bJudge\b")),
    (r"\bsurplus\b", re.compile(r"\bsurplus\b", re.IGNORECASE)),
    ("CRITIQUE", re.compile(r"CRITIQUE", re.IGNORECASE)),
    (r"\bpool-free\b", re.compile(r"\bpool-free\b", re.IGNORECASE)),
    (
        "hand-entered representation table",
        re.compile(r"hand-entered representation tables?", re.IGNORECASE),
    ),
]

MAX_PARAGRAPH_WORDS = 120

# Matches an unescaped TeX comment start `%`.
UNESCAPED_PERCENT_RE = re.compile(r"(?<!\\)(?:\\\\)*%")
TEX_APPENDIX_RE = re.compile(r"\\appendix\b")
LIST_ITEM_RE = re.compile(r"^\s*(?:[-*+]|\d+\.)\s+(.*)$")
HEADING_RE = re.compile(r"^#{1,6}(?:\s|$)")
HRULE_RE = re.compile(r"^(?:[-*_]\s*){3,}$")
FENCE_RE = re.compile(r"^\s*(`{3,}|~{3,})")


class VisibleTextExtractor(HTMLParser):
    """Extract visible text from HTML with exact 1-based source line numbers.

    Skips <script>...</script>, <style>...</style>, HTML comments, and all tags/attributes.
    """

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self._skip_depth = 0
        self._lines: dict[int, list[str]] = {}

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        lower = tag.lower()
        if lower in ("script", "style"):
            self._skip_depth += 1
        elif self._skip_depth == 0:
            lineno, _ = self.getpos()
            self._lines.setdefault(lineno, []).append(" ")

    def handle_endtag(self, tag: str) -> None:
        lower = tag.lower()
        if lower in ("script", "style"):
            if self._skip_depth > 0:
                self._skip_depth -= 1
        elif self._skip_depth == 0:
            lineno, _ = self.getpos()
            self._lines.setdefault(lineno, []).append(" ")

    def handle_startendtag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        if self._skip_depth == 0:
            lineno, _ = self.getpos()
            self._lines.setdefault(lineno, []).append(" ")

    def handle_data(self, data: str) -> None:
        if self._skip_depth > 0 or not data:
            return
        start_line, _ = self.getpos()
        # Split preserving line offsets so each chunk keeps its exact 1-based line number.
        parts = data.split("\n")
        for offset, part in enumerate(parts):
            if part:
                self._lines.setdefault(start_line + offset, []).append(part)

    def visible_lines(self) -> list[tuple[int, str]]:
        return [
            (lineno, "".join(chunks))
            for lineno, chunks in sorted(self._lines.items())
        ]


def strip_tex_comment(line: str) -> str:
    """Return the portion of a TeX line before an unescaped `%`."""
    m = UNESCAPED_PERCENT_RE.search(line)
    return line[: m.start()] if m else line


def extract_lines(path: Path) -> list[tuple[int, str]]:
    """Return `(1-based lineno, text)` pairs to check for a given file."""
    text = path.read_text(encoding="utf-8")
    suffix = path.suffix.lower()

    if suffix == ".tex":
        out: list[tuple[int, str]] = []
        for lineno, line in enumerate(text.splitlines(), start=1):
            code_part = strip_tex_comment(line)
            m = TEX_APPENDIX_RE.search(code_part)
            if m:
                prefix = code_part[: m.start()]
                if prefix:
                    out.append((lineno, prefix))
                break
            out.append((lineno, line))
        return out

    if suffix in (".html", ".htm"):
        parser = VisibleTextExtractor()
        parser.feed(text)
        parser.close()
        return parser.visible_lines()

    return list(enumerate(text.splitlines(), start=1))


def is_paragraph_length_target(path: Path) -> bool:
    """Return True for Markdown files subject to the 120-word paragraph limit."""
    try:
        rel = path.resolve().relative_to(ROOT)
    except ValueError:
        return False
    if rel in (Path("README.md"), Path("ROADMAP.md")):
        return True
    return len(rel.parts) >= 2 and rel.parts[0] == "docs" and rel.suffix.lower() == ".md"


def extract_markdown_paragraphs(text: str) -> list[tuple[int, str]]:
    """Extract `(1-based start_line, prose_text)` blocks from Markdown.

    Skips fenced code blocks, display-math blocks, headings, horizontal rules,
    and table rows. Splits list items into separate prose blocks so each item
    is measured independently.
    """
    paragraphs: list[tuple[int, str]] = []
    current: list[str] = []
    start_line = 1
    fence_char: str | None = None
    in_display_math = False

    def flush() -> None:
        nonlocal current
        if current:
            joined = " ".join(current).strip()
            if joined:
                paragraphs.append((start_line, joined))
            current = []

    for lineno, raw_line in enumerate(text.splitlines(), start=1):
        stripped = raw_line.strip()

        fence_match = FENCE_RE.match(raw_line)
        if fence_match:
            ch = fence_match.group(1)[0]
            if fence_char is None:
                flush()
                fence_char = ch
            elif fence_char == ch:
                fence_char = None
            continue
        if fence_char is not None:
            continue

        if stripped.startswith("$$"):
            flush()
            if not (len(stripped) > 2 and stripped.endswith("$$")):
                in_display_math = not in_display_math
            continue
        if in_display_math:
            continue

        if not stripped or HEADING_RE.match(stripped) or HRULE_RE.match(stripped) or stripped.startswith("|"):
            flush()
            continue

        content = raw_line
        if stripped.startswith(">"):
            content = re.sub(r"^\s*(?:>\s*)+", "", raw_line)
            if not content.strip():
                flush()
                continue

        list_match = LIST_ITEM_RE.match(content)
        if list_match:
            flush()
            start_line = lineno
            current = [list_match.group(1).strip()]
            continue

        if not current:
            start_line = lineno
        current.append(content.strip())

    flush()
    return paragraphs


def lint_paragraph_lengths(path: Path, rel: Path) -> list[str]:
    """Flag any prose paragraph or list item exceeding MAX_PARAGRAPH_WORDS."""
    issues: list[str] = []
    text = path.read_text(encoding="utf-8")
    for start_line, para in extract_markdown_paragraphs(text):
        word_count = len(para.split())
        if word_count > MAX_PARAGRAPH_WORDS:
            snippet = para if len(para) <= 90 else f"{para[:87]}..."
            issues.append(
                f"{rel}:{start_line}: paragraph has {word_count} words "
                f"(max {MAX_PARAGRAPH_WORDS}): {snippet}"
            )
    return issues


def lint_file(path: Path) -> list[str]:
    issues: list[str] = []
    try:
        rel = path.resolve().relative_to(ROOT)
    except ValueError:
        rel = path

    for lineno, line in extract_lines(path):
        for label, pattern in BANNED_PATTERNS:
            for match in pattern.finditer(line):
                snippet = line.strip()
                if len(snippet) > 120:
                    start = max(0, match.start() - 40)
                    end = min(len(line), match.end() + 40)
                    snippet = line[start:end].strip()
                issues.append(
                    f"{rel}:{lineno}: matched `{match.group(0)}` (rule `{label}`): {snippet}"
                )

    if is_paragraph_length_target(path):
        issues.extend(lint_paragraph_lengths(path, rel))

    return issues


def default_targets(docs_only: bool) -> list[Path]:
    targets: list[Path] = []
    for rel in ("README.md", "ROADMAP.md", "AGENTS.md"):
        p = ROOT / rel
        if p.exists():
            targets.append(p)

    docs_dir = ROOT / "docs"
    if docs_dir.exists():
        targets.extend(sorted(docs_dir.rglob("*.md")))

    if not docs_only:
        for rel in ("paper/everything-is-a-lie.tex", "atlas/index.html"):
            p = ROOT / rel
            if p.exists():
                targets.append(p)

    return targets


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Enforce WRITING.md rules on human-facing documentation, paper body, and atlas."
    )
    parser.add_argument(
        "--check-docs-only",
        action="store_true",
        help="Check only README.md, ROADMAP.md, and docs/*.md (skip paper and atlas).",
    )
    parser.add_argument(
        "files",
        nargs="*",
        help="Optional explicit files to check instead of the default target set.",
    )
    args = parser.parse_args()

    if args.files:
        targets = [Path(f) if Path(f).is_absolute() else (ROOT / f) for f in args.files]
        missing = [p for p in targets if not p.exists()]
        if missing:
            for m in missing:
                print(f"FAIL: file not found: {m}", file=sys.stderr)
            return 1
    else:
        targets = default_targets(docs_only=args.check_docs_only)

    if not targets:
        print("lint_writing.py: no target files found", file=sys.stderr)
        return 1

    all_issues: list[str] = []
    files_with_issues: set[Path] = set()
    for path in targets:
        file_issues = lint_file(path)
        if file_issues:
            files_with_issues.add(path)
            all_issues.extend(file_issues)

    if all_issues:
        for issue in all_issues:
            print(issue, file=sys.stderr)
        print(
            f"\nlint_writing.py: {len(all_issues)} violation(s) across "
            f"{len(files_with_issues)}/{len(targets)} file(s).",
            file=sys.stderr,
        )
        return 1

    print(f"lint_writing.py: OK ({len(targets)} file(s) passed WRITING.md checks).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

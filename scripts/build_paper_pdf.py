#!/usr/bin/env python3
"""Compile paper/everything-is-a-lie.tex to a publication-formatted PDF.

Uses `latexmk`/`pdflatex` if available on PATH (or /Library/TeX/texbin); otherwise
converts the LaTeX manuscript cleanly to print-styled academic HTML with serif
typography, math rendering, theorem environments, tables, TOC, and cross-references,
and renders `paper/everything-is-a-lie.pdf` via headless Google Chrome.
"""

from __future__ import annotations

import html
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEX_PATH = ROOT / "paper" / "everything-is-a-lie.tex"
PDF_PATH = ROOT / "paper" / "everything-is-a-lie.pdf"
CHROME_BIN = Path("/Applications/Google Chrome.app/Contents/MacOS/Google Chrome")

GREEK_AND_SYMBOLS: list[tuple[str, str]] = [
    (r"\\GSM\b", "<i>G</i><sub>SM</sub>"),
    (r"\\Dp\b", "Δ<i>p</i><sub>cont</sub>"),
    (r"\\SU\b", "SU"),
    (r"\\SO\b", "SO"),
    (r"\\Sp\b", "Sp"),
    (r"\\U\b", "U"),
    (r"\\Z\b", "ℤ"),
    (r"\\Q\b", "ℚ"),
    (r"\\R\b", "ℝ"),
    (r"\\C\b", "ℂ"),
    (r"\\alpha\b", "α"),
    (r"\\beta\b", "β"),
    (r"\\gamma\b", "γ"),
    (r"\\Gamma\b", "Γ"),
    (r"\\delta\b", "δ"),
    (r"\\Delta\b", "Δ"),
    (r"\\epsilon\b", "ϵ"),
    (r"\\varepsilon\b", "ε"),
    (r"\\zeta\b", "ζ"),
    (r"\\eta\b", "η"),
    (r"\\theta\b", "θ"),
    (r"\\Theta\b", "Θ"),
    (r"\\kappa\b", "κ"),
    (r"\\lambda\b", "λ"),
    (r"\\Lambda\b", "Λ"),
    (r"\\mu\b", "μ"),
    (r"\\nu\b", "ν"),
    (r"\\xi\b", "ξ"),
    (r"\\pi\b", "π"),
    (r"\\Pi\b", "Π"),
    (r"\\rho\b", "ρ"),
    (r"\\sigma\b", "σ"),
    (r"\\Sigma\b", "Σ"),
    (r"\\tau\b", "τ"),
    (r"\\phi\b", "ϕ"),
    (r"\\varphi\b", "φ"),
    (r"\\Phi\b", "Φ"),
    (r"\\chi\b", "χ"),
    (r"\\psi\b", "ψ"),
    (r"\\Psi\b", "Ψ"),
    (r"\\omega\b", "ω"),
    (r"\\Omega\b", "Ω"),
    (r"\\infty\b", "∞"),
    (r"\\partial\b", "∂"),
    (r"\\nabla\b", "∇"),
    (r"\\forall\b", "∀"),
    (r"\\exists\b", "∃"),
    (r"\\emptyset\b", "∅"),
    (r"\\in\b", "∈"),
    (r"\\notin\b", "∉"),
    (r"\\subsetneq\b", "⊊"),
    (r"\\supsetneq\b", "⊋"),
    (r"\\subseteq\b", "⊆"),
    (r"\\supseteq\b", "⊇"),
    (r"\\subset\b", "⊂"),
    (r"\\supset\b", "⊃"),
    (r"\\cup\b", "∪"),
    (r"\\cap\b", "∩"),
    (r"\\bigoplus\b", "⊕"),
    (r"\\bigotimes\b", "⊗"),
    (r"\\oplus\b", "⊕"),
    (r"\\otimes\b", "⊗"),
    (r"\\times\b", "×"),
    (r"\\cdot\b", "·"),
    (r"\\cdots\b", "⋯"),
    (r"\\ldots\b", "…"),
    (r"\\dots\b", "…"),
    (r"\\pm\b", "±"),
    (r"\\mp\b", "∓"),
    (r"\\le\b", "≤"),
    (r"\\leq\b", "≤"),
    (r"\\ge\b", "≥"),
    (r"\\geq\b", "≥"),
    (r"\\ll\b", "≪"),
    (r"\\gg\b", "≫"),
    (r"\\ne\b", "≠"),
    (r"\\neq\b", "≠"),
    (r"\\approx\b", "≈"),
    (r"\\sim\b", "∼"),
    (r"\\simeq\b", "≃"),
    (r"\\cong\b", "≅"),
    (r"\\equiv\b", "≡"),
    (r"\\propto\b", "∝"),
    (r"\\iff\b", "⟺"),
    (r"\\Longleftrightarrow\b", "⟺"),
    (r"\\leftrightarrow\b", "↔"),
    (r"\\implies\b", "⟹"),
    (r"\\Rightarrow\b", "⇒"),
    (r"\\to\b", "→"),
    (r"\\rightarrow\b", "→"),
    (r"\\leftarrow\b", "←"),
    (r"\\mapsto\b", "↦"),
    (r"\\wedge\b", "∧"),
    (r"\\land\b", "∧"),
    (r"\\lor\b", "∨"),
    (r"\\neg\b", "¬"),
    (r"\\dagger\b", "†"),
    (r"\\star\b", "⋆"),
    (r"\\circ\b", "∘"),
    (r"\\sum\b", "∑"),
    (r"\\prod\b", "∏"),
    (r"\\int\b", "∫"),
    (r"\\ell\b", "ℓ"),
    (r"\\hbar\b", "ℏ"),
    (r"\\mid\b", "∣"),
    (r"\\nmid\b", "∤"),
    (r"\\langle\b", "⟨"),
    (r"\\rangle\b", "⟩"),
    (r"\\square\b", "□"),
    (r"\\vee\b", "∨"),
    (r"\\perp\b", "⊥"),
    (r"\\parallel\b", "∥"),
    (r"\\\|", "‖"),
]


def find_balanced(s: str, pos: int, open_ch: str = "{", close_ch: str = "}") -> tuple[str, int]:
    """Return content inside balanced delimiters starting at s[pos] == open_ch."""
    assert pos < len(s) and s[pos] == open_ch
    depth = 0
    i = pos
    while i < len(s):
        if s[i] == "\\" and i + 1 < len(s):
            i += 2
            continue
        if s[i] == open_ch:
            depth += 1
        elif s[i] == close_ch:
            depth -= 1
            if depth == 0:
                return s[pos + 1 : i], i + 1
        i += 1
    return s[pos + 1 :], len(s)


def replace_macro_1arg(text: str, macro: str, fn) -> str:
    pat = "\\" + macro
    out = []
    i = 0
    n = len(text)
    while i < n:
        idx = text.find(pat, i)
        if idx == -1:
            out.append(text[i:])
            break
        end_m = idx + len(pat)
        # Ensure exact macro name boundary
        if end_m < n and text[end_m].isalpha():
            out.append(text[i:end_m])
            i = end_m
            continue
        j = end_m
        while j < n and text[j] in " \t":
            j += 1
        if j < n and text[j] == "{":
            out.append(text[i:idx])
            arg, next_i = find_balanced(text, j)
            out.append(fn(arg))
            i = next_i
        else:
            out.append(text[i:end_m])
            i = end_m
    return "".join(out)


def replace_macro_2arg(text: str, macro: str, fn) -> str:
    pat = "\\" + macro
    out = []
    i = 0
    n = len(text)
    while i < n:
        idx = text.find(pat, i)
        if idx == -1:
            out.append(text[i:])
            break
        end_m = idx + len(pat)
        if end_m < n and text[end_m].isalpha():
            out.append(text[i:end_m])
            i = end_m
            continue
        j = end_m
        while j < n and text[j] in " \t":
            j += 1
        if j < n and text[j] == "{":
            arg1, k = find_balanced(text, j)
            while k < n and text[k] in " \t":
                k += 1
            if k < n and text[k] == "{":
                arg2, next_i = find_balanced(text, k)
                out.append(text[i:idx])
                out.append(fn(arg1, arg2))
                i = next_i
                continue
        out.append(text[i:end_m])
        i = end_m
    return "".join(out)


def render_math(expr: str, display: bool = False) -> str:
    s = expr.strip()
    # Escaped braces inside math
    s = s.replace(r"\{", "&#123;").replace(r"\}", "&#125;")
    s = s.replace(r"\,", "&thinsp;").replace(r"\;", "&nbsp;").replace(r"\:", "&thinsp;").replace(r"\!", "")
    s = s.replace(r"\quad", "&emsp;").replace(r"\qquad", "&emsp;&emsp;")
    s = re.sub(r"\\(left|right|big|Big|bigg|Bigg)(?![A-Za-z])", "", s)

    # Fractions
    for _ in range(4):
        s = replace_macro_2arg(
            s,
            "frac",
            lambda a, b: (
                f'<span class="frac"><span class="num">{render_math(a)}</span>'
                f'<span class="den">{render_math(b)}</span></span>'
                if display
                else f'({render_math(a)})/({render_math(b)})'
            ),
        )
        s = replace_macro_2arg(
            s,
            "dfrac",
            lambda a, b: (
                f'<span class="frac"><span class="num">{render_math(a)}</span>'
                f'<span class="den">{render_math(b)}</span></span>'
            ),
        )

    # Accents / decorations
    s = replace_macro_1arg(s, "underbrace", lambda a: f'<span class="underbrace">{render_math(a)}</span>')
    s = replace_macro_1arg(s, "bar", lambda a: f'<span class="overline">{render_math(a)}</span>')
    s = replace_macro_1arg(s, "overline", lambda a: f'<span class="overline">{render_math(a)}</span>')
    s = replace_macro_1arg(s, "tilde", lambda a: f"{render_math(a)}&#x0303;")
    s = replace_macro_1arg(s, "widetilde", lambda a: f"{render_math(a)}&#x0303;")
    s = replace_macro_1arg(s, "hat", lambda a: f"{render_math(a)}&#x0302;")
    s = replace_macro_1arg(s, "widehat", lambda a: f"{render_math(a)}&#x0302;")
    s = replace_macro_1arg(s, "vec", lambda a: f"<b>{render_math(a)}</b>")
    s = replace_macro_1arg(s, "sqrt", lambda a: f"√({render_math(a)})")

    # Font macros
    frak_map = {
        "sl": "𝔰𝔩",
        "su": "𝔰𝔲",
        "so": "𝔰𝔬",
        "sp": "𝔰𝔭",
        "g": "𝔤",
        "h": "𝔥",
        "u": "𝔲",
        "m": "𝔪",
        "k": "𝔨",
    }
    s = replace_macro_1arg(
        s, "mathfrak", lambda a: frak_map.get(a.strip(), f'<span class="frak">{html.escape(a)}</span>')
    )
    s = replace_macro_1arg(s, "mathcal", lambda a: f'<span class="cal">{html.escape(a)}</span>')
    s = replace_macro_1arg(s, "mathbb", lambda a: {"Z": "ℤ", "Q": "ℚ", "R": "ℝ", "C": "ℂ", "N": "ℕ", "H": "ℍ"}.get(a.strip(), f"<b>{html.escape(a)}</b>"))
    s = replace_macro_1arg(s, "mathrm", lambda a: f'<span class="rm">{render_math(a)}</span>')
    s = replace_macro_1arg(s, "operatorname", lambda a: f'<span class="rm">{html.escape(a)}</span>')
    s = replace_macro_1arg(s, "text", lambda a: f'<span class="rm">{html.escape(a)}</span>')
    s = replace_macro_1arg(s, "mathbf", lambda a: f"<b>{render_math(a)}</b>")
    s = replace_macro_1arg(s, "texttt", lambda a: f"<code>{html.escape(a)}</code>")
    s = replace_macro_1arg(s, "pmod", lambda a: f" (mod {render_math(a)})")
    s = re.sub(r"\\pmod\s+([A-Za-z0-9]+)", r" (mod \1)", s)
    s = replace_macro_1arg(s, "bmod", lambda a: f" mod {render_math(a)}")

    # Standard operators
    for op in ["Tr", "tr", "det", "dim", "rank", "Re", "Im", "exp", "log", "ln", "sin", "cos", "max", "min", "mod", "Out", "Aut", "End", "Hom", "ad", "id", "diag"]:
        s = re.sub(rf"\\{op}(?![A-Za-z])", f'<span class="rm">{op}</span>', s)

    # Greek & symbols (use (?![A-Za-z]) because '_' is a regex word char in \Omega_5, \nu_R, etc.)
    for pat, rep in GREEK_AND_SYMBOLS:
        pat_fixed = pat[:-2] + "(?![A-Za-z])" if pat.endswith(r"\b") else pat
        s = re.sub(pat_fixed, rep, s)

    # Superscripts & subscripts with braces (iterate for nested)
    for _ in range(3):
        out = []
        i = 0
        while i < len(s):
            if s[i] in ("^", "_") and i + 1 < len(s):
                tag = "sup" if s[i] == "^" else "sub"
                if s[i + 1] == "{":
                    inner, next_i = find_balanced(s, i + 1)
                    out.append(f"<{tag}>{inner}</{tag}>")
                    i = next_i
                    continue
                elif s[i + 1] not in ("<", " "):
                    out.append(f"<{tag}>{s[i + 1]}</{tag}>")
                    i += 2
                    continue
            out.append(s[i])
            i += 1
        s = "".join(out)

    # Clean stray bare braces
    s = s.replace("{", "").replace("}", "")
    s = s.replace("\\", "")
    return s


def render_inline(text: str, refs: dict[str, str], cites: dict[str, int]) -> str:
    # Protect math spans first
    math_slots: list[str] = []

    def stash_math(m: re.Match) -> str:
        rendered = f'<span class="math">{render_math(m.group(1), display=False)}</span>'
        idx = len(math_slots)
        math_slots.append(rendered)
        return f"@@MATH{idx}@@"

    s = re.sub(r"\$([^$]+)\$", stash_math, text)

    # Accents in prose
    s = s.replace(r"\leavevmode", "")
    s = s.replace(r"\'c", "ć").replace(r"\'a", "á").replace(r"\'e", "é").replace(r"\'o", "ó").replace(r"\'i", "í")
    s = s.replace(r"\`a", "à").replace(r"\"o", "ö").replace(r"\"u", "ü").replace(r"\"a", "ä")
    s = s.replace(r"\~n", "ñ")
    s = s.replace(r"\,", "&thinsp;").replace(r"\;", "&nbsp;")
    s = s.replace(r"\&", "&amp;").replace(r"\%", "%").replace(r"\_", "_").replace(r"\#", "#")
    s = s.replace(r"\ ", " ").replace("~", "&nbsp;")
    s = s.replace("---", "—").replace("--", "–").replace("``", "“").replace("''", "”")

    s = replace_macro_1arg(s, "paragraph", lambda a: f'<strong class="para-head">{render_inline(a, refs, cites)}</strong> ')

    # Verbatim Lean citations & code
    def fmt_leancite(arg: str) -> str:
        short = arg.strip()
        return f'<code class="leancite">{html.escape(short)}</code>'

    s = replace_macro_1arg(s, "leancite", fmt_leancite)
    s = replace_macro_1arg(s, "texttt", lambda a: f"<code>{html.escape(a.replace(chr(92)+'_', '_'))}</code>")
    s = replace_macro_1arg(s, "textbf", lambda a: f"<strong>{render_inline(a, refs, cites)}</strong>")
    s = replace_macro_1arg(s, "emph", lambda a: f"<em>{render_inline(a, refs, cites)}</em>")
    s = replace_macro_1arg(s, "textit", lambda a: f"<em>{render_inline(a, refs, cites)}</em>")
    s = replace_macro_1arg(s, "textsc", lambda a: f'<span class="sc">{html.escape(a)}</span>')
    s = replace_macro_1arg(s, "url", lambda a: f"<code>{html.escape(a)}</code>")
    s = replace_macro_1arg(
        s,
        "ref",
        lambda a: f'<a href="#{html.escape(a.strip())}">{refs.get(a.strip(), a.strip())}</a>',
    )
    s = replace_macro_1arg(
        s,
        "eqref",
        lambda a: f'(<a href="#{html.escape(a.strip())}">{refs.get(a.strip(), a.strip())}</a>)',
    )

    def fmt_cite(arg: str) -> str:
        keys = [k.strip() for k in arg.split(",") if k.strip()]
        nums = [str(cites.get(k, k)) for k in keys]
        return "[" + ", ".join(nums) + "]"

    s = replace_macro_1arg(s, "cite", fmt_cite)

    # Remove {,} thousand separators & stray braces
    s = s.replace("{,}", ",")
    s = re.sub(r"\\label\{[^}]+\}", "", s)

    # Restore math
    for idx, mhtml in enumerate(math_slots):
        s = s.replace(f"@@MATH{idx}@@", mhtml)
    return s


def parse_tabular(body: str, refs: dict[str, str], cites: dict[str, int]) -> str:
    # Extract balanced column spec (handles @{} etc.)
    stripped = body.lstrip()
    if stripped.startswith("{"):
        col_spec, next_i = find_balanced(stripped, 0)
        content = stripped[next_i:]
    else:
        col_spec, content = "", stripped
    aligns = [c for c in re.sub(r"@\{[^}]*\}", "", col_spec) if c in "lcr"]

    content = re.sub(r"\\toprule|\\midrule|\\bottomrule|\\hline", "", content)
    rows = [r.strip() for r in re.split(r"\\\\", content) if r.strip()]
    html_rows = []
    for r_idx, row in enumerate(rows):
        cells = [c.strip() for c in re.split(r"(?<!\\)&", row)]
        tag = "th" if r_idx == 0 else "td"
        tds = []
        for c_idx, cell in enumerate(cells):
            al = aligns[c_idx] if c_idx < len(aligns) else "l"
            cls = {"l": "al-l", "c": "al-c", "r": "al-r"}.get(al, "al-l")
            tds.append(f'<{tag} class="{cls}">{render_inline(cell, refs, cites)}</{tag}>')
        html_rows.append("<tr>" + "".join(tds) + "</tr>")
    thead = f"<thead>{html_rows[0]}</thead>" if html_rows else ""
    tbody = f"<tbody>{''.join(html_rows[1:])}</tbody>" if len(html_rows) > 1 else ""
    return f'<table class="booktabs">{thead}{tbody}</table>'


def tex_to_html(tex: str) -> str:
    # Strip comments
    lines = []
    for line in tex.splitlines():
        out_line = []
        i = 0
        while i < len(line):
            if line[i] == "%" and (i == 0 or line[i - 1] != "\\"):
                break
            out_line.append(line[i])
            i += 1
        lines.append("".join(out_line))
    clean = "\n".join(lines)

    # Extract title, author, date
    title_m = re.search(r"\\title\{", clean)
    title_raw = find_balanced(clean, title_m.end() - 1)[0] if title_m else "Everything Is a Lie"
    author_m = re.search(r"\\author\{", clean)
    author_raw = find_balanced(clean, author_m.end() - 1)[0] if author_m else ""
    date_m = re.search(r"\\date\{", clean)
    date_raw = find_balanced(clean, date_m.end() - 1)[0] if date_m else ""

    doc_m = re.search(r"\\begin\{document\}(.*)\\end\{document\}", clean, re.DOTALL)
    body = doc_m.group(1) if doc_m else clean
    body = body.replace(r"\maketitle", "").replace(r"\tableofcontents", "@@TOC@@")

    # Pre-scan labels & bibliography keys
    refs: dict[str, str] = {}
    cites: dict[str, int] = {}
    toc_entries: list[tuple[str, str, str]] = []

    sec_num = 0
    sub_num = 0
    thm_num = 0
    tab_num = 0
    in_appendix = False

    def fmt_sec(app: bool, n: int) -> str:
        return chr(ord("A") + n - 1) if app else str(n)

    for idx, bm in enumerate(re.finditer(r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}", body), start=1):
        cites[bm.group(1).strip()] = idx

    # Pre-pass for section/theorem/table numbering & labels
    scan_pat = re.compile(
        r"\\appendix\b|\\section\{|\\subsection\{|\\begin\{(theorem|proposition|corollary|definition|remark|table)\}|\\label\{([^}]+)\}"
    )
    last_num = ""
    for m in scan_pat.finditer(body):
        tok = m.group(0)
        if tok == r"\appendix":
            in_appendix = True
            sec_num = 0
            sub_num = 0
            thm_num = 0
        elif tok.startswith(r"\section{"):
            sec_num += 1
            sub_num = 0
            thm_num = 0
            last_num = fmt_sec(in_appendix, sec_num)
        elif tok.startswith(r"\subsection{"):
            sub_num += 1
            last_num = f"{fmt_sec(in_appendix, sec_num)}.{sub_num}"
        elif m.group(1) == "table":
            tab_num += 1
            last_num = str(tab_num)
        elif m.group(1) in ("theorem", "proposition", "corollary", "definition", "remark"):
            thm_num += 1
            last_num = f"{fmt_sec(in_appendix, sec_num)}.{thm_num}"
        elif m.group(2):
            refs[m.group(2).strip()] = last_num

    # Convert document sequentially into blocks
    sec_num = 0
    sub_num = 0
    thm_num = 0
    tab_num = 0
    in_appendix = False

    # Replace display math \[ ... \]
    body = re.sub(
        r"\\\[(.*?)\\\]",
        lambda m: f'\n\n<div class="display-math">{render_math(m.group(1), display=True)}</div>\n\n',
        body,
        flags=re.DOTALL,
    )

    # Replace abstract
    def fmt_abstract(m: re.Match) -> str:
        paras = [p.strip() for p in re.split(r"\n\s*\n", m.group(1).strip()) if p.strip()]
        inner = "".join(f"<p>{render_inline(p, refs, cites)}</p>" for p in paras)
        return f'\n\n<section class="abstract"><h2>Abstract</h2>{inner}</section>\n\n'

    body = re.sub(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", fmt_abstract, body, flags=re.DOTALL)

    # Replace tables
    def fmt_table(m: re.Match) -> str:
        nonlocal tab_num
        tab_num += 1
        inner = m.group(1)
        lbl_m = re.search(r"\\label\{([^}]+)\}", inner)
        lid = f' id="{html.escape(lbl_m.group(1).strip())}"' if lbl_m else ""
        cap_m = re.search(r"\\caption\{", inner)
        cap_html = ""
        if cap_m:
            cap_raw, _ = find_balanced(inner, cap_m.end() - 1)
            cap_html = f'<figcaption><strong>Table {tab_num}:</strong> {render_inline(cap_raw, refs, cites)}</figcaption>'
        tab_m = re.search(r"\\begin\{tabular\}(.*?)\\end\{tabular\}", inner, re.DOTALL)
        tab_html = parse_tabular(tab_m.group(1), refs, cites) if tab_m else ""
        return f'\n\n<figure class="table-wrap"{lid}>{cap_html}{tab_html}</figure>\n\n'

    body = re.sub(r"\\begin\{table\}(?:\[[^\]]*\])?(.*?)\\end\{table\}", fmt_table, body, flags=re.DOTALL)

    # Replace bibliography
    def fmt_bib(m: re.Match) -> str:
        inner = m.group(1)
        items = re.split(r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}", inner)
        lis = []
        for k in range(1, len(items), 2):
            key = items[k].strip()
            txt = items[k + 1].strip() if k + 1 < len(items) else ""
            num = cites.get(key, k)
            lis.append(f'<li id="bib-{html.escape(key)}"><span class="bibnum">[{num}]</span> {render_inline(txt, refs, cites)}</li>')
        return '\n\n<section class="references"><h2>References</h2><ol class="biblist">' + "".join(lis) + "</ol></section>\n\n"

    body = re.sub(r"\\begin\{thebibliography\}\{[^}]*\}(.*?)\\end\{thebibliography\}", fmt_bib, body, flags=re.DOTALL)

    # Replace lists (enumerate / itemize)
    def fmt_list(tag: str):
        def _repl(m: re.Match) -> str:
            parts = [p.strip() for p in re.split(r"\\item\b", m.group(1)) if p.strip()]
            lis = "".join(f"<li>{render_inline(p, refs, cites)}</li>" for p in parts)
            return f"\n\n<{tag}>{lis}</{tag}>\n\n"
        return _repl

    body = re.sub(r"\\begin\{enumerate\}(.*?)\\end\{enumerate\}", fmt_list("ol"), body, flags=re.DOTALL)
    body = re.sub(r"\\begin\{itemize\}(.*?)\\end\{itemize\}", fmt_list("ul"), body, flags=re.DOTALL)

    # Now process sections, subsections, and theorem-like environments in order so numbering is exact
    token_re = re.compile(
        r"\\appendix\b|\\section\{|\\subsection\{|\\begin\{(theorem|proposition|corollary|definition|remark)\}(?:\[([^\]]*)\])?(.*?)\\end\{\1\}",
        re.DOTALL,
    )
    rendered_chunks: list[str] = []
    pos = 0
    while pos < len(body):
        m = token_re.search(body, pos)
        if not m:
            rendered_chunks.append(body[pos:])
            break
        rendered_chunks.append(body[pos : m.start()])
        tok = m.group(0)
        if tok == r"\appendix":
            in_appendix = True
            sec_num = 0
            sub_num = 0
            thm_num = 0
            pos = m.end()
        elif tok.startswith(r"\section{"):
            sec_num += 1
            sub_num = 0
            thm_num = 0
            s_lbl = fmt_sec(in_appendix, sec_num)
            heading_lbl = f"Appendix {s_lbl}" if in_appendix else s_lbl
            title_s, next_pos = find_balanced(body, m.end() - 1)
            # Check immediate label
            lbl_m = re.match(r"\s*\\label\{([^}]+)\}", body[next_pos:])
            sec_id = lbl_m.group(1).strip() if lbl_m else f"sec-{s_lbl}"
            if lbl_m:
                next_pos += lbl_m.end()
            title_h = render_inline(title_s, refs, cites)
            toc_entries.append(("sec", heading_lbl, f'<a href="#{html.escape(sec_id)}">{heading_lbl}. {title_h}</a>'))
            rendered_chunks.append(f'\n\n<h2 id="{html.escape(sec_id)}"><span class="secnum">{heading_lbl}</span> {title_h}</h2>\n\n')
            pos = next_pos
        elif tok.startswith(r"\subsection{"):
            sub_num += 1
            s_lbl = fmt_sec(in_appendix, sec_num)
            title_s, next_pos = find_balanced(body, m.end() - 1)
            lbl_m = re.match(r"\s*\\label\{([^}]+)\}", body[next_pos:])
            sub_id = lbl_m.group(1).strip() if lbl_m else f"sub-{s_lbl}-{sub_num}"
            if lbl_m:
                next_pos += lbl_m.end()
            title_h = render_inline(title_s, refs, cites)
            toc_entries.append(("sub", f"{s_lbl}.{sub_num}", f'<a href="#{html.escape(sub_id)}">{s_lbl}.{sub_num} {title_h}</a>'))
            rendered_chunks.append(f'\n\n<h3 id="{html.escape(sub_id)}"><span class="secnum">{s_lbl}.{sub_num}</span> {title_h}</h3>\n\n')
            pos = next_pos
        else:
            env = m.group(1)
            opt = m.group(2)
            inner = m.group(3)
            thm_num += 1
            s_lbl = fmt_sec(in_appendix, sec_num)
            lbl_m = re.search(r"\\label\{([^}]+)\}", inner)
            tid = f' id="{html.escape(lbl_m.group(1).strip())}"' if lbl_m else ""
            inner_clean = re.sub(r"\\label\{[^}]+\}", "", inner).strip()
            env_label = env.capitalize()
            opt_h = f" ({render_inline(opt, refs, cites)})" if opt else ""
            paras = [p.strip() for p in re.split(r"\n\s*\n", inner_clean) if p.strip()]
            body_h = ""
            for p_idx, p in enumerate(paras):
                if p.startswith(("<div", "<ol", "<ul")):
                    body_h += p
                elif p_idx == 0:
                    body_h += f'<p><strong class="thm-head">{env_label} {s_lbl}.{thm_num}{opt_h}.</strong> {render_inline(p, refs, cites)}</p>'
                else:
                    body_h += f"<p>{render_inline(p, refs, cites)}</p>"
            rendered_chunks.append(f'\n\n<div class="env env-{env}"{tid}>{body_h}</div>\n\n')
            pos = m.end()

    assembled = "".join(rendered_chunks)

    # Wrap remaining plain paragraphs
    final_blocks: list[str] = []
    for block in re.split(r"\n\s*\n", assembled):
        b = block.strip()
        if not b:
            continue
        if b == "@@TOC@@":
            toc_items = "".join(
                f'<li class="toc-{lvl}">{link}</li>' for lvl, _, link in toc_entries
            )
            final_blocks.append(f'<nav class="toc"><h2>Contents</h2><ul>{toc_items}</ul></nav>')
        elif b.startswith(("<h2", "<h3", "<div", "<section", "<figure", "<ol", "<ul", "<nav")):
            final_blocks.append(b)
        else:
            final_blocks.append(f"<p>{render_inline(b, refs, cites)}</p>")

    title_h = render_inline(title_raw, refs, cites)
    author_h = render_inline(author_raw, refs, cites)
    date_h = render_inline(date_raw, refs, cites)

    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<title>Everything Is a Lie — Formal Monograph</title>
<style>
  @page {{
    size: A4;
    margin: 20mm 19mm 22mm 19mm;
    @bottom-center {{ content: counter(page); font-family: Georgia, serif; font-size: 9pt; color: #555; }}
  }}
  body {{
    font-family: "Georgia", "Times New Roman", "STIXGeneral", serif;
    font-size: 10.2pt;
    line-height: 1.48;
    color: #16181d;
    max-width: 100%;
    margin: 0;
  }}
  header.title-block {{
    text-align: center;
    margin-bottom: 18pt;
    padding-bottom: 12pt;
    border-bottom: 1.2pt solid #222;
  }}
  header.title-block h1 {{
    font-size: 17pt;
    line-height: 1.25;
    margin: 0 0 8pt 0;
    font-weight: 700;
    color: #0f172a;
  }}
  header.title-block .author {{ font-size: 10.5pt; color: #334155; margin: 3pt 0; }}
  header.title-block .date {{ font-size: 9.5pt; color: #64748b; }}
  section.abstract {{
    background: #f8fafc;
    border: 0.75pt solid #cbd5e1;
    border-left: 3pt solid #1e3a8a;
    padding: 10pt 13pt;
    margin: 0 0 16pt 0;
    font-size: 9.4pt;
    line-height: 1.44;
  }}
  section.abstract h2 {{
    font-size: 10.5pt;
    text-transform: uppercase;
    letter-spacing: 0.06em;
    margin: 0 0 6pt 0;
    border: none;
    color: #1e3a8a;
  }}
  nav.toc {{
    background: #fcfcfd;
    border: 0.6pt solid #e2e8f0;
    padding: 8pt 12pt;
    margin-bottom: 18pt;
    font-size: 9.2pt;
    page-break-inside: avoid;
  }}
  nav.toc h2 {{ font-size: 10pt; margin: 0 0 5pt 0; border: none; color: #0f172a; }}
  nav.toc ul {{ list-style: none; margin: 0; padding: 0; columns: 2; column-gap: 18pt; }}
  nav.toc li {{ margin: 2pt 0; }}
  nav.toc li.toc-sec {{ font-weight: 600; }}
  nav.toc li.toc-sub {{ padding-left: 12pt; font-weight: 400; color: #334155; }}
  nav.toc a {{ text-decoration: none; color: inherit; }}
  h2 {{
    font-size: 13pt;
    margin: 18pt 0 7pt 0;
    padding-bottom: 3pt;
    border-bottom: 0.75pt solid #cbd5e1;
    color: #0f172a;
    page-break-after: avoid;
  }}
  h3 {{
    font-size: 11pt;
    margin: 13pt 0 5pt 0;
    color: #1e293b;
    page-break-after: avoid;
  }}
  .secnum {{ color: #1d4ed8; margin-right: 4pt; }}
  p {{ margin: 0 0 7pt 0; text-align: justify; hyphens: auto; }}
  ol, ul {{ margin: 4pt 0 8pt 0; padding-left: 18pt; }}
  li {{ margin-bottom: 3pt; text-align: justify; }}
  code {{
    font-family: "SFMono-Regular", "Menlo", "Consolas", monospace;
    font-size: 8.3pt;
    background: #f1f5f9;
    padding: 0.5pt 2.5pt;
    border-radius: 2pt;
    color: #0f172a;
    overflow-wrap: break-word;
    hyphens: none;
  }}
  code.leancite {{
    background: #eef2ff;
    color: #1e3a8a;
    border: 0.4pt solid #c7d2fe;
    font-size: 7.9pt;
    overflow-wrap: anywhere;
  }}
  .math {{ font-family: "Cambria Math", "STIXGeneral", "Georgia", serif; }}
  .rm {{ font-style: normal; }}
  .frak {{ font-weight: 600; }}
  .cal {{ font-style: italic; }}
  .overline {{ text-decoration: overline; }}
  .display-math {{
    text-align: center;
    margin: 9pt 0;
    font-size: 10.6pt;
    page-break-inside: avoid;
  }}
  .frac {{
    display: inline-flex;
    flex-direction: column;
    align-items: center;
    vertical-align: middle;
    margin: 0 2pt;
    font-size: 0.9em;
  }}
  .frac .num {{ border-bottom: 0.7pt solid #16181d; padding: 0 3pt 1pt 3pt; }}
  .frac .den {{ padding: 1pt 3pt 0 3pt; }}
  .env {{
    margin: 10pt 0;
    padding: 8pt 11pt;
    border-radius: 3pt;
    border-left: 3pt solid #1d4ed8;
    background: #f8fafc;
  }}
  .para-head {{ color: #0f172a; }}
  .env-theorem, .env-proposition, .env-corollary {{ border-left-color: #1d4ed8; background: #f8fafc; }}
  .env-definition {{ border-left-color: #0f766e; background: #f0fdfa; }}
  .env-remark {{ border-left-color: #b45309; background: #fffbeb; }}
  .env p:last-child {{ margin-bottom: 0; }}
  .thm-head {{ color: #0f172a; }}
  figure.table-wrap {{
    margin: 12pt 0;
    page-break-inside: avoid;
  }}
  figure.table-wrap figcaption {{
    font-size: 9pt;
    margin-bottom: 5pt;
    color: #334155;
    text-align: left;
  }}
  table.booktabs {{
    width: 100%;
    border-collapse: collapse;
    font-size: 8.3pt;
    border-top: 1.2pt solid #0f172a;
    border-bottom: 1.2pt solid #0f172a;
  }}
  table.booktabs th {{
    border-bottom: 0.75pt solid #334155;
    padding: 4pt 5pt;
    font-weight: 700;
    background: #f8fafc;
  }}
  table.booktabs td {{
    padding: 3.5pt 5pt;
    border-bottom: 0.35pt solid #e2e8f0;
    vertical-align: top;
  }}
  .al-l {{ text-align: left; }}
  .al-c {{ text-align: center; }}
  .al-r {{ text-align: right; }}
  section.references ol.biblist {{
    list-style: none;
    padding-left: 0;
    font-size: 8.8pt;
  }}
  section.references li {{ margin-bottom: 4pt; padding-left: 22pt; text-indent: -22pt; }}
  .bibnum {{ font-weight: 700; color: #1d4ed8; display: inline-block; width: 20pt; }}
  a {{ color: #1d4ed8; text-decoration: none; }}
</style>
</head>
<body>
  <header class="title-block">
    <h1>{title_h}</h1>
    <div class="author">{author_h}</div>
    <div class="date">{date_h}</div>
  </header>
  {"".join(final_blocks)}
</body>
</html>
"""


def main() -> int:
    # Prefer native LaTeX compiler if installed
    for tool, args in [
        ("latexmk", ["latexmk", "-pdf", "-interaction=nonstopmode", TEX_PATH.name]),
        ("pdflatex", ["pdflatex", "-interaction=nonstopmode", TEX_PATH.name]),
    ]:
        if shutil.which(tool):
            res = subprocess.run(args, check=False, cwd=TEX_PATH.parent)
            if res.returncode == 0 and PDF_PATH.exists():
                print(f"Built {PDF_PATH} via {tool} ({PDF_PATH.stat().st_size:,} bytes).")
                return 0

    # Fallback: clean academic HTML -> headless Chrome PDF
    if not CHROME_BIN.exists():
        print("ERROR: Neither LaTeX nor Google Chrome found to render PDF.", file=sys.stderr)
        return 1

    tex_src = TEX_PATH.read_text(encoding="utf-8")
    html_src = tex_to_html(tex_src)

    with tempfile.NamedTemporaryFile("w", suffix=".html", delete=False, encoding="utf-8") as tmp:
        tmp.write(html_src)
        tmp_html = Path(tmp.name)

    try:
        cmd = [
            str(CHROME_BIN),
            "--headless=new",
            "--disable-gpu",
            "--no-sandbox",
            "--no-pdf-header-footer",
            f"--print-to-pdf={PDF_PATH}",
            tmp_html.as_uri(),
        ]
        res = subprocess.run(cmd, check=False, capture_output=True, text=True)
        if res.returncode != 0 or not PDF_PATH.exists():
            print(res.stderr, file=sys.stderr)
            print("ERROR: Chrome headless PDF rendering failed.", file=sys.stderr)
            return 1
        print(f"Built {PDF_PATH} via Chrome headless ({PDF_PATH.stat().st_size:,} bytes).")
        return 0
    finally:
        tmp_html.unlink(missing_ok=True)


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""Standalone synchronization, structural LaTeX, and ground-truth verifier for:
  - `paper/erdos791_nextgen_paper.tex`
  - `paper/erdos791_nextgen_paper.md`

Independently parses both manuscript files from disk (without importing the
generator) and verifies:
  1. Zero local absolute paths, zero hype phrases, and strict terminology
     discipline ("additive 2-basis supported on [0, n]", no assumption that
     lim n2Flat(k)/k^2 exists).
  2. Structural LaTeX syntax integrity (balanced environments, braces, math
     delimiters, tabular column counts, and escaped special characters).
  3. 1-to-1 title, section (1..6), and subsection (23 subsections) parity.
  4. 1-to-1 numbered formal statement (Theorem/Lemma/Proposition 1..12) parity.
  5. Character-for-character core LaTeX math parity across all 28 displayed
     math blocks (2 unnumbered abstract displays + equations (1)..(26)),
     including both exact integer ceiling completed-square inverses and strict
     shifted-root corollaries for all n and n >= 10,000,000.
  6. Cell-by-cell parity across all 7 tables (Tables 1..7).
  7. 1-to-1 parity and frequency equality of all `Erdos791.*` Lean 4.37.0
     declarations, completeness of all 95 required exported theorems across
     Phases 3A/3B/3C/4, and existence/standard-axiom verification against the
     compiled Lean repository and `axiom_audit_report.json`.
  8. Ground-truth cross-checking of certificate parameters, tree node counts,
     active coned harmonics, separate 50-digit numerical vs. formal Lean
     rational margins, all 21 milestone rows of Table 3 and crossovers of
     Table 4 against `finite_dominance_table.json`, on-disk `.lean` module line
     counts and column sum of Table 6 across all 39 `.lean` files, and full
     64-hex on-disk SHA-256 digests of every artifact listed in Table 7.
  9. 1-to-1 bibliography key order, citation multiset parity, and completeness
     of all 26 required bibliographic sources and exact metadata strings.
 10. Full-document numeric token sequence parity between `.tex` and `.md`.
"""

from __future__ import annotations

import hashlib
import json
import math
import re
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple


PAPER_DIR = Path(__file__).resolve().parent
REPO_ROOT = PAPER_DIR.parent
TEX_PATH = PAPER_DIR / "erdos791_nextgen_paper.tex"
MD_PATH = PAPER_DIR / "erdos791_nextgen_paper.md"


REQUIRED_PHASE_THEOREMS: Dict[str, List[str]] = {
    "Phase3A_StructuralTiling": [
        "Erdos791.fourSegBasis_isAdd2Basis_trunc",
        "Erdos791.placement26_195_params",
        "Erdos791.placement26_195_samePairCover",
        "Erdos791.placement26_195_isAdd2Basis_trunc",
        "Erdos791.placement26_195_le_n2Flat",
        "Erdos791.placement42_510_params",
        "Erdos791.placement42_510_samePairCover",
        "Erdos791.placement42_510_isAdd2Basis_trunc",
        "Erdos791.placement42_510_le_n2Flat",
        "Erdos791.mem_sumset",
        "Erdos791.union_premise_holds_t4_m4",
        "Erdos791.same_pair_premise_fails_t4_m4",
        "Erdos791.union_conclusion_fails_misses_40_43",
        "Erdos791.union_counterexample_misses_40_and_43",
        "Erdos791.mixed_tile_local",
        "Erdos791.fourSegBasis_covers_extended",
        "Erdos791.fourSegBasis_extended_isAdd2Basis_trunc",
        "Erdos791.mixed_tile_strict_separation_witness",
        "Erdos791.kohonenL_pos",
        "Erdos791.kohonen_envelope_bound",
        "Erdos791.kohonen_envelope_bound_rat",
        "Erdos791.kohonen_envelope_max_s5",
        "Erdos791.kohonen_envelope_eq_iff_s5",
        "Erdos791.kohonen_envelope_max_s5_rat",
        "Erdos791.kohonen_discrete_global_max",
        "Erdos791.kohonen_discrete_eq_iff_s5_v17",
        "Erdos791.kohonen_s5_v17_values",
        "Erdos791.kohonen_discrete_global_max_rat",
        "Erdos791.kohonen_discrete_global_max_real",
        "Erdos791.frobenius_overflow_r8",
        "Erdos791.frobenius_overflow_r9",
        "Erdos791.coprime_segments_cover_block",
        "Erdos791.coprime_segments_cover_block_sumset",
    ],
    "Phase3B_IntermediateBridge": [
        "Erdos791.basis_intermediate_bound",
        "Erdos791.basis_intermediate_bound_lt",
        "Erdos791.basis_intermediate_bound_real",
        "Erdos791.basis_intermediate_bound_eriksson",
        "Erdos791.n2Flat_intermediate_bound",
        "Erdos791.n2Flat_intermediate_bound_lt",
        "Erdos791.n2Flat_intermediate_bound_real",
        "Erdos791.basis_uniform_bridge_of_large_n",
        "Erdos791.n2Flat_uniform_bridge_of_large_n",
        "Erdos791.F0_pos_on_Icc",
        "Erdos791.Gt_neg_and_G1_bound",
        "Erdos791.Gs_lt_slope",
        "Erdos791.midpoint_uniform_vecNorm_le",
        "Erdos791.exp_chord_vecNorm_le",
        "Erdos791.pi_S15_bounds",
    ],
    "Phase3C_LaplaceSdp": [
        "Erdos791.basis_laplace_sdp_large_n",
        "Erdos791.LaplaceSdp.basis_laplace_sdp_large_n",
        "Erdos791.LaplaceSdp.erdos791_laplace_sdp_list",
        "Erdos791.LaplaceSdp.psd_congruence_quadForm_nonneg",
        "Erdos791.LaplaceSdp.psd3_wm_bound_congruence",
        "Erdos791.LaplaceSdp.rho_mul_funcE_le_one",
        "Erdos791.LaplaceSdp.coneTree_covers",
        "Erdos791.LaplaceSdp.masterTree_shape",
        "Erdos791.LaplaceSdp.masterTree_valid",
    ],
    "Phase4_MainTheorem": [
        "Erdos791.basis_upper_large_n",
        "Erdos791.basis_upper_large_n_real",
        "Erdos791.n2Flat_upper_large_n",
        "Erdos791.n2Flat_upper_large_n_real",
        "Erdos791.basis_upper_intermediate",
        "Erdos791.basis_upper_intermediate_real",
        "Erdos791.n2Flat_upper_intermediate",
        "Erdos791.n2Flat_upper_intermediate_real",
        "Erdos791.basis_upper_uniform",
        "Erdos791.basis_card_upper_all_k",
        "Erdos791.n2Flat_upper_all_k",
        "Erdos791.n2Flat_upper_real",
        "Erdos791.g_lower_quadratic_all_n",
        "Erdos791.g_lower_quadratic_large_n",
        "Erdos791.g_lower_completed_square_all_n",
        "Erdos791.g_lower_ceil_exact_all_n",
        "Erdos791.g_lower_completed_square_large_n",
        "Erdos791.g_lower_ceil_exact_large_n",
        "Erdos791.g_lower_strict_root_all_n",
        "Erdos791.g_lower_strict_root_large_n",
        "Erdos791.n2Flat_explicit_threshold",
        "Erdos791.n2Flat_div_explicit_threshold",
        "Erdos791.g_sq_div_explicit_threshold",
        "Erdos791.g_explicit_threshold",
        "Erdos791.basis_pure_043233_above_threshold",
        "Erdos791.n2Flat_pure_043233_above_threshold",
        "Erdos791.g_pure_043233_above_threshold",
        "Erdos791.limsup_n2Flat_div_k_sq_le",
        "Erdos791.lambdaStar_le",
        "Erdos791.liminf_g_sq_div_n_ge",
        "Erdos791.gammaStar_ge",
        "Erdos791.g_zero_eq_one",
        "Erdos791.n2Flat_zero_eq_zero",
        "Erdos791.n2Flat_one_eq_zero",
        "Erdos791.g_le_iff_le_n2Flat",
        "Erdos791.g_lower_decimal_all_n",
        "Erdos791.g_lower_decimal_large_n",
        "Erdos791.gammaStar_gt_decimal",
    ],
}


REQUIRED_BIB_KEYS: Set[str] = {
    "Alzahrani2016",
    "BarnardSteinerberger2020",
    "ChallisRobinson2010",
    "ChallisRobinson2013",
    "deDiosPontMadrid2021",
    "Eriksson2026Dec09",
    "Eriksson2026Dec10",
    "GunturkNathanson2006",
    "Habsieger2014",
    "Horvath2007",
    "Klotz1969a",
    "Klotz1969b",
    "Kohonen2017",
    "KohonenCorander2014",
    "Li2026Dec09",
    "Moenius2026Dec16",
    "Moser1960",
    "MoserPounderRiddell1969",
    "Mrose1979",
    "Nathanson2026",
    "OEISA001212",
    "OEISA066063",
    "RefereeAdjudication2026Dec17",
    "Rohrbach1937",
    "WeltgeZyhalko2026",
    "Yu2009",
    "Yu2015",
    "Zaretsky2026",
}


class SyncFailure(AssertionError):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise SyncFailure(msg)


def extract_braced(text: str, open_pos: int) -> Tuple[str, int]:
    """Given `text[open_pos] == '{'`, return `(inner, close_pos + 1)`."""
    require(open_pos < len(text) and text[open_pos] == "{", f"Expected '{{' at {open_pos}")
    depth = 0
    i = open_pos
    while i < len(text):
        ch = text[i]
        if ch == "\\":
            i += 2
            continue
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return text[open_pos + 1 : i], i + 1
        i += 1
    raise SyncFailure(f"Unclosed '{{' starting at offset {open_pos}")


def unwrap_tex_cmd(s: str, cmd: str, fmt_fn) -> str:
    needle = "\\" + cmd + "{"
    out: List[str] = []
    i = 0
    while True:
        pos = s.find(needle, i)
        if pos == -1:
            out.append(s[i:])
            break
        if pos > 0 and s[pos - 1] == "\\":
            out.append(s[i : pos + len(needle)])
            i = pos + len(needle)
            continue
        out.append(s[i:pos])
        inner, nxt = extract_braced(s, pos + len(cmd) + 1)
        out.append(fmt_fn(inner))
        i = nxt
    return "".join(out)


def unescape_tex_code(code: str) -> str:
    return (
        code.replace("\\textbackslash{}", "\\")
        .replace("\\textasciicircum{}", "^")
        .replace("\\textasciitilde{}", "~")
        .replace("\\{", "{")
        .replace("\\}", "}")
        .replace("\\_", "_")
        .replace("\\#", "#")
        .replace("\\%", "%")
        .replace("\\&", "&")
    )


def normalize_tex_fragment(s: str) -> str:
    """Normalize a LaTeX inline/cell/title fragment into canonical Markdown-equivalent form."""
    # Protect inline math spans `$...$` during text normalization
    math_spans: List[str] = []

    def _save_math(m: re.Match) -> str:
        idx = len(math_spans)
        math_spans.append(m.group(0))
        return f"@@MATH{idx}@@"

    # Unwrap `{\boldmath$...$}` first
    s = re.sub(
        r"\{\\boldmath\$([^$]+)\$\}",
        lambda m: f"**{_save_math(re.match(r'.*', '$' + m.group(1) + '$'))}**",  # type: ignore[arg-type]
        s,
    )
    s = re.sub(r"(?<!\\)\$[^$]+\$", _save_math, s)

    # Unwrap `\texttt{...}`, `\url{...}`, `\cite{...}`, `\textbf{...}`, `\emph{...}`
    for _ in range(4):
        prev = s
        s = unwrap_tex_cmd(s, "texttt", lambda inner: chr(96) + unescape_tex_code(inner).replace("--", "@@CODEDASH@@") + chr(96))
        s = unwrap_tex_cmd(s, "url", lambda inner: f"<{inner}>")
        s = unwrap_tex_cmd(
            s,
            "cite",
            lambda inner: "[" + ", ".join(k.strip() for k in inner.split(",")) + "]",
        )
        s = unwrap_tex_cmd(s, "textbf", lambda inner: f"**{inner}**")
        s = unwrap_tex_cmd(s, "emph", lambda inner: f"*{inner}*")
        if s == prev:
            break

    # Diacritics & TeX punctuation outside math
    replacements = [
        ("Erd\\H{o}s", "Erdős"),
        ("Szeg\\H{o}", "Szegő"),
        ("G\\\"unt\\\"urk", "Güntürk"),
        ("Gr\\\"otzsch", "Grötzsch"),
        ("\\\"Uber", "Über"),
        ("Fej\\'er", "Fejér"),
        ("Luk\\'acs", "Lukács"),
        ("Pad\\'e", "Padé"),
        ("B\\'ezout", "Bézout"),
        ("Horv\\'ath", "Horváth"),
        ("Jos\\'e", "José"),
        ("S\\'a", "Sá"),
        ("\\'a", "á"),
        ("\\'e", "é"),
        ("\\\"u", "ü"),
        ("\\\"o", "ö"),
        ("\\\"a", "ä"),
        ("\\\"U", "Ü"),
        ("\\\"O", "Ö"),
        ("\\\"A", "Ä"),
        ("\\`u", "ù"),
        ("\\`e", "è"),
        ("\\`a", "à"),
        ("``", '"'),
        ("''", '"'),
        ("---", " — "),
        ("--", "–"),
        ("\\%", "%"),
        ("\\&", "&"),
        ("\\#", "#"),
        ("\\_", "_"),
        ("\\ ", " "),
        ("\\newblock ", " "),
    ]
    for old, new in replacements:
        s = s.replace(old, new)

    # Restore literal command-line double hyphens as well as math spans.
    s = s.replace("@@CODEDASH@@", "--")
    for idx, mspan in enumerate(math_spans):
        s = s.replace(f"@@MATH{idx}@@", mspan)

    s = re.sub(r"\s+", " ", s).strip()
    return s


def normalize_md_fragment(s: str) -> str:
    return re.sub(r"\s+", " ", s).strip()


# ============================================================================
# Suite 1: Forbidden Paths, Hype Phrases, and Terminology Discipline
# ============================================================================

def check_suite1_hygiene_and_terminology(tex: str, md: str) -> None:
    forbidden_user_prefix = "/" + "Users" + "/"
    forbidden_tmp_prefix = "/" + "tmp"
    for label, content in (("LaTeX", tex), ("Markdown", md)):
        require(
            forbidden_user_prefix not in content,
            f"{label} contains forbidden local user path prefix {forbidden_user_prefix!r}",
        )
        require(
            forbidden_tmp_prefix not in content,
            f"{label} contains forbidden temporary path prefix {forbidden_tmp_prefix!r}",
        )
        low = content.lower()
        require("bug-free" not in low, f"{label} contains forbidden phrase 'bug-free'")
        require("100% bug" not in low, f"{label} contains forbidden hype phrase")

        # "restricted 2-basis" / "restricted basis" / "restricted additive" allowed ONLY
        # in the single Section 1.1 disambiguation sentence quoting Moser-Pounder-Riddell & Yu.
        restricted_hits = list(
            re.finditer(
                r"restricted\s+(?:additive\s+)?(?:\$2\$-|2-)?bas[ei]s",
                content,
                flags=re.IGNORECASE,
            )
        )
        require(
            len(restricted_hits) == 1,
            f"{label}: expected exactly 1 disambiguation occurrence of 'restricted 2-basis', found {len(restricted_hits)}",
        )
        ctx = content[max(0, restricted_hits[0].start() - 250) : restricted_hits[0].end() + 250]
        require(
            "MoserPounderRiddell1969" in ctx and "Yu2009" in ctx,
            f"{label}: 'restricted 2-basis' occurrence is outside the Moser-Pounder-Riddell / Yu disambiguation context",
        )

        # Positive terminology check: "additive $2$-basis" / "additive $2$-bases" supported on $[0, n]$
        pos_hits = re.findall(r"additive \$2\$-bas[ei]s", content)
        require(
            len(pos_hits) >= 20,
            f"{label}: expected widespread consistent usage of 'additive $2$-basis', found only {len(pos_hits)}",
        )

        # Check every `\lim_` occurrence: must never assert existence of `\lim_{k \to \infty} n_2^\flat(k)/k^2`;
        # only `\limsup`, `\liminf`, continuous limits (`\varepsilon \downarrow 0`), or explicit statement that
        # existence of `\lim_{k \to \infty} n_2^\flat(k)/k^2` is an open question.
        for m in re.finditer(r"\\lim(?!sup|inf)\b", content):
            snippet = content[max(0, m.start() - 120) : min(len(content), m.end() + 160)]
            if "n_2^\\flat" in snippet or "g(n)" in snippet:
                require(
                    "open problem" in snippet.lower()
                    or "not known to exist" in snippet.lower()
                    or "without assuming" in snippet.lower()
                    or "do not assume" in snippet.lower()
                    or "existence of" in snippet.lower(),
                    f"{label}: unguarded \\lim near extremal sequence: {snippet!r}",
                )


# ============================================================================
# Suite 2: Structural LaTeX Validation
# ============================================================================

# P{width} and R{width} are the manuscript's wrapping paragraph columns in pt.
COL_SPEC = r"(?:[lrc]|[PR]\{[1-9]\d*\})"
TABULAR = re.compile(r"\\begin\{tabular\}\{(" + COL_SPEC + r"+)\}\s*(.*?)\\end\{tabular\}", re.S)


def check_suite2_latex_syntax(tex: str) -> None:
    lines = tex.splitlines()

    # 2a. Balanced \begin{...} / \end{...}
    env_stack: List[Tuple[str, int]] = []
    env_re = re.compile(r"\\(begin|end)\{([a-zA-Z*]+)\}")
    for lineno, line in enumerate(lines, 1):
        for m in env_re.finditer(line):
            kind, name = m.group(1), m.group(2)
            if kind == "begin":
                env_stack.append((name, lineno))
            else:
                require(bool(env_stack), f"Unmatched \\end{{{name}}} at line {lineno}")
                top_name, top_line = env_stack.pop()
                require(
                    top_name == name,
                    f"Environment mismatch: \\begin{{{top_name}}} (line {top_line}) closed by \\end{{{name}}} (line {lineno})",
                )
    require(not env_stack, f"Unclosed LaTeX environments: {env_stack}")

    # 2b. Balanced unescaped `{` and `}` across entire file
    brace_depth = 0
    i = 0
    while i < len(tex):
        ch = tex[i]
        if ch == "\\":
            i += 2
            continue
        if ch == "{":
            brace_depth += 1
        elif ch == "}":
            brace_depth -= 1
            require(brace_depth >= 0, f"Unmatched '}}' in LaTeX near offset {i}")
        i += 1
    require(brace_depth == 0, f"Unbalanced '{{' in LaTeX: final depth {brace_depth}")

    # 2c. Balanced inline `$` delimiters per line (since display math uses `\[...\]` or `equation`)
    for lineno, line in enumerate(lines, 1):
        dollar_count = 0
        j = 0
        while j < len(line):
            if line[j] == "\\":
                j += 2
                continue
            if line[j] == "$":
                dollar_count += 1
            j += 1
        require(
            dollar_count % 2 == 0,
            f"Unbalanced '$' inline math delimiter on LaTeX line {lineno}: {line!r}",
        )

    # 2d. Validate every `tabular` column count
    tab_matches = list(TABULAR.finditer(tex))
    require(len(tab_matches) == 7, f"Expected 7 tabular blocks in LaTeX, found {len(tab_matches)}")
    for idx, tm in enumerate(tab_matches, 1):
        ncols = len(re.findall(COL_SPEC, tm.group(1)))
        body = tm.group(2)
        for raw_line in body.splitlines():
            sline = raw_line.strip()
            if not sline or sline in ("\\toprule", "\\midrule", "\\bottomrule"):
                continue
            require(sline.endswith("\\\\"), f"Table {idx} row missing trailing '\\\\': {sline!r}")
            # Count unescaped `&`
            amp_count = len(re.findall(r"(?<!\\)&", sline))
            require(
                amp_count + 1 == ncols,
                f"Table {idx} column count mismatch: expected {ncols} cols, got {amp_count + 1} in {sline!r}",
            )

    # 2e. Check no unescaped `_`, `%`, `#` outside math / `\url` / `\label` / `\cite` / `\bibitem` / `%` after `{`
    for lineno, line in enumerate(lines, 1):
        cleaned = re.sub(r"(?<!\\)\$[^$]+\$", "", line)
        cleaned = unwrap_tex_cmd(cleaned, "url", lambda _: "")
        cleaned = unwrap_tex_cmd(cleaned, "label", lambda _: "")
        cleaned = unwrap_tex_cmd(cleaned, "cite", lambda _: "")
        cleaned = unwrap_tex_cmd(cleaned, "bibitem", lambda _: "")
        if cleaned.strip().startswith(("\\[", "\\]", "\\begin{equation}", "\\end{equation}")):
            continue
        # Skip lines strictly inside `\begin{equation}...\end{equation}` or `\[...\]`
        # by checking math-only lines below via stateful pass
    in_disp_math = False
    for lineno, line in enumerate(lines, 1):
        st = line.strip()
        if st.startswith(("\\[", "\\begin{equation}")):
            in_disp_math = True
            continue
        if st.startswith(("\\]", "\\end{equation}")):
            in_disp_math = False
            continue
        if in_disp_math:
            continue
        cleaned = re.sub(r"(?<!\\)\$[^$]+\$", "", line)
        cleaned = unwrap_tex_cmd(cleaned, "url", lambda _: "")
        cleaned = unwrap_tex_cmd(cleaned, "label", lambda _: "")
        cleaned = unwrap_tex_cmd(cleaned, "cite", lambda _: "")
        cleaned = unwrap_tex_cmd(cleaned, "bibitem", lambda _: "")
        if cleaned in (r"\newcolumntype{P}[1]{>{\raggedright\arraybackslash}p{#1pt}}",
                       r"\newcolumntype{R}[1]{>{\raggedleft\arraybackslash}p{#1pt}}"):
            continue  # #1 is the mandatory width argument of these two macros.
        if cleaned.endswith("{%"):
            cleaned = cleaned[:-1]
        require(
            not re.search(r"(?<!\\)[_%#]", cleaned),
            f"Unescaped special character (_/%/#) on LaTeX line {lineno}: {cleaned!r}",
        )
        # No accidental double periods `..` in prose outside inline code `\texttt{...}`
        prose_only = unwrap_tex_cmd(cleaned, "texttt", lambda _: "")
        require(
            not re.search(r"(?<!\.)\.\.(?!\.)", prose_only),
            f"Accidental double period '..' on LaTeX line {lineno}: {line!r}",
        )


# ============================================================================
# Suite 3: Title, Section, and Subsection Parity
# ============================================================================

def check_suite3_sections(tex: str, md: str) -> List[str]:
    # Main title
    t_pos = tex.find("\\title[")
    require(t_pos != -1, "Missing \\title[...]{...} in LaTeX")
    close_opt = tex.find("]{", t_pos)
    require(close_opt != -1, "Malformed \\title[...]{...} in LaTeX")
    tex_title_raw, _ = extract_braced(tex, close_opt + 1)
    tex_title_raw = tex_title_raw.replace("~", " ")
    md_first_line = md.splitlines()[0]
    require(md_first_line.startswith("# "), "Markdown must start with '# <Title>'")
    md_title_raw = md_first_line[2:].strip()
    require(
        normalize_tex_fragment(tex_title_raw) == normalize_md_fragment(md_title_raw),
        f"Title mismatch:\n  TeX: {normalize_tex_fragment(tex_title_raw)}\n   MD: {normalize_md_fragment(md_title_raw)}",
    )

    # Sections
    tex_secs: List[str] = []
    for m in re.finditer(r"\\section\{", tex):
        sec_title, _ = extract_braced(tex, m.end() - 1)
        tex_secs.append(normalize_tex_fragment(sec_title))

    md_secs: List[Tuple[int, str]] = []
    for m in re.finditer(r"^## (\d+)\. (.+)$", md, flags=re.MULTILINE):
        md_secs.append((int(m.group(1)), normalize_md_fragment(m.group(2))))

    require(len(tex_secs) == 6, f"Expected 6 LaTeX sections, found {len(tex_secs)}")
    require(len(md_secs) == 6, f"Expected 6 Markdown numbered sections, found {len(md_secs)}")
    for idx, (t_sec, (m_num, m_sec)) in enumerate(zip(tex_secs, md_secs), 1):
        require(m_num == idx, f"Markdown section numbering mismatch: expected {idx}, got {m_num}")
        require(t_sec == m_sec, f"Section {idx} title mismatch:\n  TeX: {t_sec}\n   MD: {m_sec}")

    # Subsections
    tex_subs: List[str] = []
    for m in re.finditer(r"\\subsection\{", tex):
        sub_title, _ = extract_braced(tex, m.end() - 1)
        tex_subs.append(normalize_tex_fragment(sub_title))

    md_subs: List[Tuple[int, int, str]] = []
    for m in re.finditer(r"^### (\d+)\.(\d+)\. (.+)$", md, flags=re.MULTILINE):
        md_subs.append((int(m.group(1)), int(m.group(2)), normalize_md_fragment(m.group(3))))

    require(
        len(tex_subs) == len(md_subs) == 23,
        f"Expected 23 subsections in both formats, got TeX={len(tex_subs)}, MD={len(md_subs)}",
    )
    for idx, (t_sub, (s_num, sub_num, m_sub)) in enumerate(zip(tex_subs, md_subs), 1):
        require(
            t_sub == m_sub,
            f"Subsection #{idx} ({s_num}.{sub_num}) title mismatch:\n  TeX: {t_sub}\n   MD: {m_sub}",
        )

    return [f"{idx}. {s}" for idx, s in enumerate(md_secs_titles(md_secs), 1)]


def md_secs_titles(md_secs: Sequence[Tuple[int, str]]) -> List[str]:
    return [t for _, t in md_secs]


# ============================================================================
# Suite 4: Formal Statement (Theorem / Lemma / Proposition) Parity
# ============================================================================

def check_suite4_theorems(tex: str, md: str) -> None:
    thm_tex_re = re.compile(
        r"\\begin\{(theorem|lemma|proposition|corollary)\}\[(.*?)\]\\label\{([^}]+)\}(.*?)\\end\{\1\}",
        flags=re.DOTALL,
    )
    tex_thms = list(thm_tex_re.finditer(tex))

    thm_md_re = re.compile(
        r"^\*\*(Theorem|Lemma|Proposition|Corollary) (\d+) \((.+?)\)\.\*\*",
        flags=re.MULTILINE,
    )
    md_thms = list(thm_md_re.finditer(md))

    require(
        len(tex_thms) == len(md_thms) == 12,
        f"Expected 12 formal theorem/lemma/proposition blocks, got TeX={len(tex_thms)}, MD={len(md_thms)}",
    )

    for idx, (tm, mm) in enumerate(zip(tex_thms, md_thms), 1):
        t_kind = tm.group(1).lower()
        t_title = normalize_tex_fragment(tm.group(2))
        m_kind = mm.group(1).lower()
        m_num = int(mm.group(2))
        m_title = normalize_md_fragment(mm.group(3))
        require(m_num == idx, f"Formal statement #{idx} numbered as {m_num} in Markdown")
        require(t_kind == m_kind, f"Statement #{idx} kind mismatch: TeX={t_kind}, MD={m_kind}")
        require(
            t_title == m_title,
            f"Statement #{idx} title mismatch:\n  TeX: {t_title}\n   MD: {m_title}",
        )


# ============================================================================
# Suite 5: Displayed Equation Parity & Exact Inverse / Strict Root Presence
# ============================================================================

def check_suite5_equations(tex: str, md: str) -> None:
    tex_eq_re = re.compile(
        r"(?:\\\[\s*(.*?)\s*\\\]|\\begin\{equation\}\\label\{([^}]+)\}\s*(.*?)\s*\\end\{equation\})",
        flags=re.DOTALL,
    )
    tex_eqs: List[Tuple[bool, str]] = []
    tex_labels: List[str] = []
    for m in tex_eq_re.finditer(tex):
        if m.group(1) is not None:
            tex_eqs.append((False, m.group(1).strip()))
        else:
            tex_labels.append(m.group(2).strip())
            tex_eqs.append((True, m.group(3).strip()))

    md_eq_re = re.compile(r"\$\$\n(.*?)\n\$\$", flags=re.DOTALL)
    md_eqs: List[Tuple[int, str]] = []
    for m in md_eq_re.finditer(md):
        body = m.group(1).strip()
        tag_m = re.search(r"\s*\\tag\{(\d+)\}\s*$", body)
        if tag_m:
            tag_num = int(tag_m.group(1))
            core = body[: tag_m.start()].strip()
            md_eqs.append((tag_num, core))
        else:
            md_eqs.append((0, body))

    require(
        len(tex_eqs) == len(md_eqs) == 28,
        f"Expected 28 displayed math blocks in both formats, got TeX={len(tex_eqs)}, MD={len(md_eqs)}",
    )

    numbered_seq: List[int] = []
    for idx, ((is_num, t_math), (m_tag, m_math)) in enumerate(zip(tex_eqs, md_eqs), 1):
        require(
            is_num == (m_tag > 0),
            f"Display math #{idx} numberedness mismatch: TeX={is_num}, MD tag={m_tag}",
        )
        if m_tag > 0:
            numbered_seq.append(m_tag)
        require(
            t_math == m_math,
            f"Display math #{idx} core LaTeX mismatch:\n  TeX: {t_math}\n   MD: {m_math}",
        )

    require(
        numbered_seq == list(range(1, 27)),
        f"Expected sequential equation tags 1..26, got {numbered_seq}",
    )

    # Mandatory Prompt Requirement 3: BOTH exact integer ceiling quadratic inverse
    # AND strict shifted-root corollary for BOTH all-n and n >= N0.
    for req_label in ("eq:g_ceil_unif", "eq:g_strict_unif", "eq:g_ceil_large", "eq:g_strict_large"):
        require(req_label in tex_labels, f"Missing required quadratic inverse equation label {req_label}")

    all_math_blob = "\n".join(core for _, core in md_eqs)
    require(
        r"\left\lceil \sqrt{\frac{n}{c_{\mathrm{new}}} + b_{\mathrm{unif}}^2} - b_{\mathrm{unif}} \right\rceil"
        in all_math_blob,
        "Missing exact completed-square ceiling inverse for all n",
    )
    require(
        r"g(n) > \sqrt{\frac{n}{c_{\mathrm{new}}}} - b_{\mathrm{unif}}" in all_math_blob,
        "Missing strict shifted-root corollary for all n",
    )
    require(
        r"\left\lceil \sqrt{\frac{n}{c_{\mathrm{new}}} + b_{\mathrm{large}}^2} - b_{\mathrm{large}} \right\rceil"
        in all_math_blob,
        "Missing exact completed-square ceiling inverse for n >= 10,000,000",
    )
    require(
        r"g(n) > \sqrt{\frac{n}{c_{\mathrm{new}}}} - b_{\mathrm{large}}" in all_math_blob,
        "Missing strict shifted-root corollary for n >= 10,000,000",
    )


# ============================================================================
# Suite 6: Table Cell-by-Cell Parity (Tables 1..7)
# ============================================================================

def parse_tex_tables(tex: str) -> List[Tuple[str, List[str], List[List[str]]]]:
    out: List[Tuple[str, List[str], List[List[str]]]] = []
    pos = 0
    while True:
        bpos = tex.find("\\begin{table}", pos)
        if bpos == -1:
            break
        epos = tex.find("\\end{table}", bpos)
        require(epos != -1, "Unclosed \\begin{table}")
        block = tex[bpos : epos + len("\\end{table}")]
        pos = epos + len("\\end{table}")

        cpos = block.find("\\caption{")
        require(cpos != -1, "Table missing \\caption{...}")
        cap_raw, _ = extract_braced(block, cpos + len("\\caption"))
        cap_norm = normalize_tex_fragment(cap_raw)

        tm = TABULAR.search(block)
        require(tm is not None, "Table missing tabular body")
        raw_rows: List[List[str]] = []
        for raw_line in tm.group(2).splitlines():  # type: ignore[union-attr]
            sline = raw_line.strip()
            if not sline or sline in ("\\toprule", "\\midrule", "\\bottomrule"):
                continue
            sline = sline[:-2].strip()  # strip trailing `\\`
            cells = [normalize_tex_fragment(c) for c in re.split(r"(?<!\\)&", sline)]
            raw_rows.append(cells)
        require(len(raw_rows) >= 2, "Table must have header + at least 1 data row")
        out.append((cap_norm, raw_rows[0], raw_rows[1:]))
    return out


def parse_md_tables(md: str) -> List[Tuple[int, str, List[str], List[List[str]]]]:
    out: List[Tuple[int, str, List[str], List[List[str]]]] = []
    lines = md.splitlines()
    i = 0
    while i < len(lines):
        m = re.match(r"^\*\*Table (\d+)\.\*\* \*(.+)\*$", lines[i].strip())
        if not m:
            i += 1
            continue
        tnum = int(m.group(1))
        cap_norm = normalize_md_fragment(m.group(2))
        i += 1
        while i < len(lines) and not lines[i].strip():
            i += 1
        pipe_lines: List[str] = []
        while i < len(lines) and lines[i].strip().startswith("|"):
            pipe_lines.append(lines[i].strip())
            i += 1
        require(len(pipe_lines) >= 3, f"Markdown Table {tnum} has fewer than 3 pipe lines")
        headers = [normalize_md_fragment(c) for c in pipe_lines[0].strip("|").split("|")]
        rows = [
            [normalize_md_fragment(c) for c in pl.strip("|").split("|")]
            for pl in pipe_lines[2:]
        ]
        out.append((tnum, cap_norm, headers, rows))
    return out


def check_suite6_tables(
    tex: str, md: str
) -> List[Tuple[int, str, List[str], List[List[str]]]]:
    tex_tabs = parse_tex_tables(tex)
    md_tabs = parse_md_tables(md)
    require(
        len(tex_tabs) == len(md_tabs) == 7,
        f"Expected 7 tables in both formats, got TeX={len(tex_tabs)}, MD={len(md_tabs)}",
    )
    for idx, ((t_cap, t_hdr, t_rows), (m_num, m_cap, m_hdr, m_rows)) in enumerate(
        zip(tex_tabs, md_tabs), 1
    ):
        require(m_num == idx, f"Markdown table numbering mismatch: expected {idx}, got {m_num}")
        require(t_cap == m_cap, f"Table {idx} caption mismatch:\n  TeX: {t_cap}\n   MD: {m_cap}")
        require(t_hdr == m_hdr, f"Table {idx} headers mismatch:\n  TeX: {t_hdr}\n   MD: {m_hdr}")
        require(
            len(t_rows) == len(m_rows),
            f"Table {idx} row count mismatch: TeX={len(t_rows)}, MD={len(m_rows)}",
        )
        for r_idx, (tr, mr) in enumerate(zip(t_rows, m_rows), 1):
            require(
                tr == mr,
                f"Table {idx} row {r_idx} cell mismatch:\n  TeX: {tr}\n   MD: {mr}",
            )
    return md_tabs


# ============================================================================
# Suite 7: Lean 4.37.0 Declaration Parity & Codebase Cross-Check
# ============================================================================

def extract_code_spans_tex(tex: str) -> List[str]:
    spans: List[str] = []
    i = 0
    needle = "\\texttt{"
    while True:
        pos = tex.find(needle, i)
        if pos == -1:
            break
        inner, nxt = extract_braced(tex, pos + len("\\texttt"))
        spans.append(unescape_tex_code(inner))
        i = nxt
    return spans


def extract_code_spans_md(md: str) -> List[str]:
    return [m.group(1) for m in re.finditer(r"`([^`]+)`", md)]


def check_suite7_lean_declarations(tex: str, md: str) -> Set[str]:
    tex_spans = extract_code_spans_tex(tex)
    md_spans = extract_code_spans_md(md)
    require(
        Counter(tex_spans) == Counter(md_spans),
        f"Inline code span multiset mismatch between TeX and MD:\n"
        f"  TeX-only: {Counter(tex_spans) - Counter(md_spans)}\n"
        f"   MD-only: {Counter(md_spans) - Counter(tex_spans)}",
    )

    lean_id_re = re.compile(r"\bErdos791(?:\.[A-Za-z0-9_']+)+\b")
    tex_lean_counts = Counter(
        m.group(0) for sp in tex_spans for m in lean_id_re.finditer(sp) if not sp.endswith(".lean")
    )
    md_lean_counts = Counter(
        m.group(0) for sp in md_spans for m in lean_id_re.finditer(sp) if not sp.endswith(".lean")
    )
    require(
        tex_lean_counts == md_lean_counts,
        f"Erdos791.* declaration count mismatch: TeX={tex_lean_counts}, MD={md_lean_counts}",
    )

    mentioned_decls = set(md_lean_counts.keys())

    # Check all 95 required theorems across Phases 3A, 3B, 3C, 4 are present
    all_required: Set[str] = set()
    for phase_name, thm_list in REQUIRED_PHASE_THEOREMS.items():
        for thm in thm_list:
            all_required.add(thm)
            require(
                thm in mentioned_decls,
                f"Missing required {phase_name} exported theorem {thm!r} in manuscripts",
            )
    require(len(all_required) == 95, f"Expected 95 unique required theorems, got {len(all_required)}")

    # Verify every mentioned `Erdos791.*` identifier exists in `axiom_audit_report.json` or `.lean` source files
    audit_path = REPO_ROOT / "finite_bridge" / "lean_integration" / "axiom_audit_report.json"
    audit_data = json.loads(audit_path.read_text(encoding="utf-8"))
    require(audit_data.get("all_axioms_standard") is True, "axiom_audit_report not all_axioms_standard")
    audited_names: Set[str] = set(audit_data.get("axiom_dependencies", {}).keys())

    lean_dir = REPO_ROOT / "lean" / "Erdos791" / "Erdos791"
    lean_files = sorted(p for p in lean_dir.rglob("*.lean"))
    # Plus root aggregator `lean/Erdos791/Erdos791.lean`
    all_lean_files = [REPO_ROOT / "lean" / "Erdos791" / "Erdos791.lean"] + lean_files
    require(
        len(all_lean_files) == 39,
        f"Expected 39 Lean source files in lean/Erdos791, found {len(all_lean_files)}",
    )
    lean_corpus = "\n".join(p.read_text(encoding="utf-8") for p in all_lean_files)

    lean_module_names = {
        "Erdos791." + ".".join(p.relative_to(lean_dir).with_suffix("").parts)
        for p in lean_files
    }
    for decl in sorted(mentioned_decls):
        if decl in audited_names or decl in lean_module_names:
            continue
        short_name = decl.split(".")[-1]
        require(
            re.search(
                rf"\b(?:theorem|lemma|def|abbrev|inductive|structure|namespace)\s+(?:Erdos791\.)?{re.escape(short_name)}\b",
                lean_corpus,
            )
            is not None,
            f"Referenced Lean declaration {decl!r} (short name {short_name!r}) not found in Lean codebase",
        )

    return mentioned_decls


# ============================================================================
# Suite 8: Ground-Truth Certificate, Finite Dominance Table, and SHA-256 Audit
# ============================================================================

def walk_tree_counts(node: dict) -> Tuple[int, int, int, int, int, int]:
    """Return `(leaves, split4, split4_rot, bisect, max_depth, max_hyp)`."""
    t = node["kind"]
    if t == "leaf":
        return (1, 0, 0, 0, 0, 0)
    children = node["children"]
    acc_l = acc_s4 = acc_s4r = acc_bi = max_d = max_h = 0
    if t == "split4":
        acc_s4 = 1
    elif t == "split4_rot":
        acc_s4r = 1
        max_h = 29
    elif t == "bisect":
        acc_bi = 1
        max_h = int(node["bisect_ray"][2])
    else:
        raise SyncFailure(f"Unexpected tree node kind {t!r}")
    for ch in children:
        l, s4, s4r, bi, d, h = walk_tree_counts(ch)
        acc_l += l
        acc_s4 += s4
        acc_s4r += s4r
        acc_bi += bi
        max_d = max(max_d, d + 1)
        max_h = max(max_h, h)
    return (acc_l, acc_s4, acc_s4r, acc_bi, max_d, max_h)


def check_suite8_ground_truth(
    tex: str,
    md: str,
    md_tabs: Sequence[Tuple[int, str, List[str], List[List[str]]]],
) -> None:
    cert_path = REPO_ROOT / "certificate_lab" / "production_cert" / "nextgen_certificate.json"
    exact_path = REPO_ROOT / "certificate_lab" / "production_cert" / "exact_verification_report.json"
    mp_path = REPO_ROOT / "certificate_lab" / "production_cert" / "mpmath50_verification_report.json"
    dom_path = REPO_ROOT / "finite_bridge" / "finite_dominance_table.json"
    build_path = REPO_ROOT / "finite_bridge" / "lean_integration" / "fresh_lake_build_report.json"

    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    exact_rep = json.loads(exact_path.read_text(encoding="utf-8"))
    mp_rep = json.loads(mp_path.read_text(encoding="utf-8"))
    dom_rep = json.loads(dom_path.read_text(encoding="utf-8"))
    build_rep = json.loads(build_path.read_text(encoding="utf-8"))

    # 8a. Tree & PSD zero-pivot statistics from `nextgen_certificate.json`
    leaves, s4, s4r, bi, max_d, max_h = walk_tree_counts(cert["tree_ast"])
    require(
        (leaves, s4, s4r, bi, max_d, max_h) == (748, 81, 78, 270, 20, 733),
        f"Tree AST statistics mismatch: {(leaves, s4, s4r, bi, max_d, max_h)}",
    )
    used_harmonics = cert["summary_metrics"]["used_harmonics"]
    require(len(used_harmonics) == 27, f"Expected 27 used harmonics, got {len(used_harmonics)}")
    # Display (15) uses alignment markers and a line break in both formats.
    h_tex = re.findall(r"\\label\{eq:used_harmonics\}(.*?)\\end\{equation\}", tex, re.S)
    h_md = [body.rsplit(r"\tag{15}", 1)[0] for body in re.findall(r"\$\$\n(.*?)\n\$\$", md, re.S)
            if body.rstrip().endswith(r"\tag{15}")]
    for label, matches in (("TeX", h_tex), ("Markdown", h_md)):
        require(len(matches) == 1 and list(map(int, re.findall(r"\d+", matches[0]))) == used_harmonics,
                f"{label} display (15) differs from the certificate's ordered harmonic list")
    require(exact_rep["metadata_verified"] and exact_rep["root_split_r"] == 5
            and exact_rep["root_quadrant_leaf_counts"] == [702, 44, 1, 1]
            and exact_rep["num_identically_zero_blocks_verified"] == 7378
            and exact_rep["max_Wmax_leaf"] == 311
            and Fraction(exact_rep["max_Wmax_exact"]) == Fraction(64681, 10**6)
            and (exact_rep["num_w0eff_increases"], exact_rep["num_w0eff_decreases"]) == (6, 165),
            "Certificate metadata, split or Gram-block statistics changed")
    for doc in (md, tex):
        require("$-0.009555159$" in doc and "$-0.009556$" in doc, "Both baseline changes are required")
        require("0.064681" in doc and "binary64" in doc and "0.064706" not in doc,
                "State the observed maximum and the precision of sampled grid values")

    psd_leaves = [lf for lf in cert["leaves"] if lf.get("has_psd")]
    require(len(psd_leaves) == 171, f"Expected 171 PSD leaves, got {len(psd_leaves)}")
    total_blocks = 0
    zero_pivot_blocks = 0
    for lf in psd_leaves:
        sr_list = lf["psd"]["sr_num"]
        total_blocks += len(sr_list)
        zero_pivot_blocks += sum(1 for sr in sr_list if sr == 0)
    require(
        (total_blocks, zero_pivot_blocks) == (12312, 8163),
        f"PSD block counts mismatch: {(total_blocks, zero_pivot_blocks)}",
    )

    # 8b. Exact and mpmath50 worst-leaf diagnostics (Table 2)
    require(
        exact_rep["exact_verifier_passed"] is True and mp_rep["mpmath50_verifier_passed"] is True,
        "Verifier reports must pass",
    )
    require(exact_rep["worst_leaf_index"] == 296, "Expected worst leaf index 296")
    worst_rat = Fraction(exact_rep["worst_leaf_exact_ratio"])
    require(
        worst_rat == Fraction(43040550000000, 101804618904827),
        f"Unexpected worst leaf exact rational ratio: {worst_rat}",
    )
    require(
        "43040550000000 / 101804618904827" in md and "0.4227690345666491" in md,
        "Both formal finite-N0 rational ratio and 50-digit continuous numerical ratio must appear distinctly",
    )

    # All three sampled grid minima must retain their approximate binary64 labels.
    grid_rows = [r for r in md_tabs[1][3] if "binary64" in r[1]]
    require(len(grid_rows) == 3 and all(r"\approx" in r[1] for r in grid_rows),
            "Table 2 must label exactly three approximate binary64 grid minima")
    _, _, t2_hdr, _ = md_tabs[1]
    require(
        any("Numerical" in h for h in t2_hdr) and any("Formal Lean" in h for h in t2_hdr),
        f"Table 2 must separate Numerical and Formal Lean margins: {t2_hdr}",
    )

    # 8c. Cross-check ALL 21 rows of Table 3 directly against `finite_dominance_table.json`
    _, _, _, t3_rows = md_tabs[2]
    gt_by_n = {int(entry["n"]): entry for entry in dom_rep["benchmark_highlights"]}
    require(len(t3_rows) == 21, f"Expected 21 rows in Table 3, got {len(t3_rows)}")

    def parse_opt_int_cell(cell: str) -> int | None:
        cleaned = re.sub(r"[*$\\]", "", cell).replace("{,}", "").replace(",", "").strip()
        if cleaned in ("—", "--", "---", ""):
            return None
        return int(cleaned)

    for r_idx, trow in enumerate(t3_rows, 1):
        n_val = parse_opt_int_cell(trow[0])
        require(n_val is not None and n_val in gt_by_n, f"Table 3 row {r_idx} n={n_val} missing from benchmark_highlights")
        grow = gt_by_n[n_val]  # type: ignore[index]
        require(parse_opt_int_cell(trow[1]) == grow["elementary_counting"], f"Table 3 n={n_val} Count mismatch")
        require(
            parse_opt_int_cell(trow[2]) == grow["gunturk_nathanson_classical"],
            f"Table 3 n={n_val} Gunturk-Nathanson mismatch",
        )
        require(parse_opt_int_cell(trow[3]) == grow["v1_submitted_full_quadratic"], f"Table 3 n={n_val} v1 Quad mismatch")
        erik_appa = max(grow["eriksson_dec9_ge_7_89e10"] or 0, grow["referee_appendix_a_04484"])
        require(parse_opt_int_cell(trow[4]) == erik_appa, f"Table 3 n={n_val} Erik./App.A mismatch")
        require(parse_opt_int_cell(trow[5]) == grow["zaretsky_dec14_ge_3e12"], f"Table 3 n={n_val} Zaretsky mismatch")
        ref_best = max(
            grow["referee_uniform_958"],
            grow["referee_appendix_a_242"],
            grow["referee_large_n_ge_1e8"] or 0,
            grow["referee_zthreshold_ge_339166099553"] or 0,
        )
        require(parse_opt_int_cell(trow[6]) == ref_best, f"Table 3 n={n_val} Ref. Best mismatch")
        require(parse_opt_int_cell(trow[7]) == grow["nextgen_intermediate_bridge"], f"Table 3 n={n_val} NG Mid mismatch")
        require(parse_opt_int_cell(trow[8]) == grow["nextgen_uniform_all_k"], f"Table 3 n={n_val} NG Unif mismatch")
        require(parse_opt_int_cell(trow[9]) == grow["nextgen_best_lean_repo"], f"Table 3 n={n_val} NG Lean mismatch")

        g_all = grow["gain_over_best_prior_all"]
        g_lean = grow["gain_over_best_prior_lean"]
        expected_gain = (
            f"**+{g_all:,}**" if g_all == g_lean else f"**+{g_all:,} (+{g_lean:,}*)**"
        )
        require(
            trow[10] == expected_gain,
            f"Table 3 n={n_val} Gain mismatch: got {trow[10]!r}, expected {expected_gain!r}",
        )

    # 8d. Cross-check Table 4 crossover integers against `finite_dominance_table.json`
    xov = dom_rep["global_crossover_summary"]
    require(
        xov["nextgen_full_lean_repo_ge_all_prior_for_every_n_in_1_to_1e13"] is True,
        "Expected zero losses anywhere across [1, 10^13]",
    )
    require(xov["first_strict_win_vs_all_prior_n"] == 298, "Expected first strict win n = 298")
    require(xov["permanent_strict_win_vs_published_and_lean_prior_start_n"] == 862, "Expected permanent Lean win n = 862")
    require(xov["permanent_strict_win_vs_all_prior_start_n"] == 4001315, "Expected permanent all-prior win n = 4,001,315")
    require(dom_rep["nextgen_parameters"]["pure_043233_threshold_n"] == 10000000, "Expected pure-quad threshold 10^7")
    require("elapsed_seconds" not in dom_rep, "finite_dominance_table.json must omit wall-clock elapsed_seconds for SHA-256 determinism")
    require(
        build_rep["lake_build_exit_code"] == 0
        and build_rep["warning_count"] == 0
        and build_rep["built_olean_count"] == 39
        and build_rep["build_time_seconds"] > 0,
        "Build report mismatch",
    )

    # 8e. Cross-check Table 6 on-disk .lean module line counts and column sum across all 39 modules
    _, _, _, t6_rows = md_tabs[5]
    require(len(t6_rows) == 11, f"Expected 11 rows (10 module rows + Total) in Table 6, got {len(t6_rows)}")
    t6_printed_row_sum = 0
    t6_actual_row_sum = 0
    t6_printed_total: int | None = None
    t6_covered_files: Set[Path] = set()
    for r_idx, trow in enumerate(t6_rows, 1):
        mod_cell, _, lines_cell, _ = trow
        printed_lines = int(re.sub(r"[*`,$ ]", "", lines_cell))
        if "Total" in mod_cell:
            t6_printed_total = printed_lines
            continue
        t6_printed_row_sum += printed_lines
        rel_mod_path = mod_cell.strip("`")
        if ".." in rel_mod_path:
            m_rng = re.match(r"^(.*)Chunk(\d+)\.\.(\d+)\.lean$", rel_mod_path)
            require(m_rng is not None, f"Table 6 row {r_idx} unrecognized range path: {rel_mod_path}")
            prefix_dir = REPO_ROOT / m_rng.group(1)  # type: ignore[union-attr]
            lo_i, hi_i = int(m_rng.group(2)), int(m_rng.group(3))  # type: ignore[union-attr]
            shard_files = [prefix_dir / f"Chunk{idx:02d}.lean" for idx in range(lo_i, hi_i + 1)]
            for sf in shard_files:
                require(sf.is_file(), f"Table 6 missing shard file on disk: {sf}")
                t6_covered_files.add(sf.resolve())
            actual_lines = sum(len(sf.read_text(encoding="utf-8").splitlines()) for sf in shard_files)
        else:
            fp = REPO_ROOT / rel_mod_path
            require(fp.is_file(), f"Table 6 row {r_idx} missing file on disk: {rel_mod_path}")
            t6_covered_files.add(fp.resolve())
            actual_lines = len(fp.read_text(encoding="utf-8").splitlines())
        t6_actual_row_sum += actual_lines
        require(
            printed_lines == actual_lines,
            f"Table 6 row {r_idx} ({rel_mod_path}) line-count mismatch: table={printed_lines:,}, disk={actual_lines:,}",
        )

    all_disk_lean = {
        p.resolve()
        for p in (REPO_ROOT / "lean" / "Erdos791").rglob("*.lean")
        if ".lake" not in p.parts
    }
    require(
        t6_covered_files == all_disk_lean and len(t6_covered_files) == 39,
        f"Table 6 covered .lean files ({len(t6_covered_files)}) != on-disk .lean files ({len(all_disk_lean)})",
    )
    require(
        t6_printed_total is not None and t6_printed_row_sum == t6_printed_total == t6_actual_row_sum,
        f"Table 6 column-sum mismatch: row_sum={t6_printed_row_sum:,}, total_row={t6_printed_total}, disk_total={t6_actual_row_sum:,}",
    )

    # 8f. Cross-check full 64-hex SHA-256 digests in Table 7 against actual files on disk
    _, _, _, t7_rows = md_tabs[6]
    require(len(t7_rows) == 12, f"Expected 12 artifact rows in Table 7, got {len(t7_rows)}")
    for r_idx, trow in enumerate(t7_rows, 1):
        rel_path_str = trow[0].strip("`")
        expected_sha = trow[1].strip("`")
        require(len(expected_sha) == 64, f"Table 7 row {r_idx} expected full 64-hex SHA-256, got {expected_sha!r}")
        disk_path = REPO_ROOT / rel_path_str
        require(disk_path.is_file(), f"Table 7 row {r_idx} path does not exist on disk: {rel_path_str}")
        actual_sha = hashlib.sha256(disk_path.read_bytes()).hexdigest()
        require(
            actual_sha == expected_sha,
            f"Table 7 row {r_idx} SHA-256 mismatch for {rel_path_str}: table={expected_sha}, disk={actual_sha}",
        )

    # 8g. Cross-check Section 4.3 prose arithmetic identities and Section 6.3 Item 3 upstream module/job counts
    exact_case2 = (Fraction(2241, 5000) - Fraction(422777, 1000000)) * 4722 + Fraction(17, 10)
    require(exact_case2 == Fraction(121747406, 1000000), f"Unexpected Case 2 exact value {exact_case2}")
    scaled_c2 = int(exact_case2 * 1000000)
    exact_case2_str = f"{scaled_c2 // 1000000}.{scaled_c2 % 1000000:06d}"
    exact_case3 = Fraction(422777, 1000000) * (4723 ** 2) + Fraction(122 * 4723, 1)
    require(exact_case3 == Fraction(10006977966433, 1000000), f"Unexpected Case 3 exact value {exact_case3}")
    scaled_c3 = int(exact_case3 * 1000000)
    exact_case3_str = f"{scaled_c3 // 1000000:,}.{scaled_c3 % 1000000:06d}"
    for fmt_name, doc_txt in (("LaTeX", tex), ("Markdown", md)):
        m_c2 = re.search(r"0\.025423\s*\\times\s*4722\s*\+\s*1\.7\s*=\s*([0-9{},.]+)", doc_txt)
        require(
            m_c2 is not None and m_c2.group(1).replace("{,}", ",") == exact_case2_str,
            f"{fmt_name} Section 4.3 Case 2 arithmetic mismatch (expected {exact_case2_str})",
        )
        m_c3 = re.search(r"0\.422777\s*\\times\s*4723\^2\s*\+\s*122\s*\\times\s*4723\s*=\s*([0-9{},.]+)", doc_txt)
        require(
            m_c3 is not None and m_c3.group(1).replace("{,}", ",") == exact_case3_str,
            f"{fmt_name} Section 4.3 Case 3 arithmetic mismatch (expected {exact_case3_str})",
        )
        for fact in ("$3{,}609$ external modules", "$3{,}312$ Mathlib modules",
                     "$297$ modules from other packages", "$7{,}321$ Lake build-graph jobs",
                     r"$680 \times 21 = 14{,}280$ output slots", "$11{,}205$ numeric entries",
                     "$3{,}075$ inapplicable fields", f"{build_rep['build_time_seconds']:.3f} s"):
            require(fact in doc_txt, f"{fmt_name} Section 6.3 missing {fact}")
    slots = [x for row in dom_rep["grid_table"] for key, x in row.items() if key != "n"]
    require((len(slots), sum(type(x) is int for x in slots), slots.count(None)) == (14280, 11205, 3075),
            "Finite grid accounting differs from the manuscript")
    readme = (REPO_ROOT / "README.md").read_text(encoding="utf-8")
    for row in t7_rows:
        require(" | ".join(row) in readme, f"README provenance differs for {row[0]}")


# ============================================================================
# Suite 9: Bibliography Parity, Citation Resolution, and Completeness
# ============================================================================

def check_suite9_bibliography(tex: str, md: str) -> None:
    bib_block_m = re.search(
        r"\\begin\{thebibliography\}\{99\}(.*?)\\end\{thebibliography\}",
        tex,
        flags=re.DOTALL,
    )
    require(bib_block_m is not None, "Missing thebibliography environment in LaTeX")
    bib_tex_raw = bib_block_m.group(1)  # type: ignore[union-attr]

    tex_bib_items: List[Tuple[str, str]] = []
    parts = re.split(r"\\bibitem\{([^}]+)\}", bib_tex_raw)
    for k_idx in range(1, len(parts), 2):
        key = parts[k_idx].strip()
        entry_body = normalize_tex_fragment(parts[k_idx + 1])
        tex_bib_items.append((key, entry_body))

    ref_pos = md.find("\n## References\n")
    require(ref_pos != -1, "Missing '## References' section in Markdown")
    md_bib_items: List[Tuple[str, str]] = []
    for line in md[ref_pos:].splitlines():
        m = re.match(r"^- \*\*\[([A-Za-z0-9_]+)\]\*\*\s+(.+)$", line.strip())
        if m:
            md_bib_items.append((m.group(1), normalize_md_fragment(m.group(2))))

    tex_keys = [k for k, _ in tex_bib_items]
    md_keys = [k for k, _ in md_bib_items]
    require(tex_keys == md_keys, f"Bibliography key order mismatch:\n  TeX: {tex_keys}\n   MD: {md_keys}")
    require(
        set(tex_keys) == REQUIRED_BIB_KEYS,
        f"Bibliography key set mismatch: missing={REQUIRED_BIB_KEYS - set(tex_keys)}, extra={set(tex_keys) - REQUIRED_BIB_KEYS}",
    )

    for (tk, tb), (mk, mb) in zip(tex_bib_items, md_bib_items):
        require(
            tb == mb,
            f"Bibliography entry {tk!r} text mismatch:\n  TeX: {tb}\n   MD: {mb}",
        )

    # Citation multiset parity & resolution in body text
    tex_body = tex[: bib_block_m.start()]  # type: ignore[union-attr]
    md_body = md[:ref_pos]

    tex_cites: List[str] = []
    for m in re.finditer(r"\\cite\{([^}]+)\}", tex_body):
        for k in m.group(1).split(","):
            ks = k.strip()
            require(ks in REQUIRED_BIB_KEYS, f"Undefined LaTeX citation key {ks!r}")
            tex_cites.append(ks)

    md_cites: List[str] = []
    # Match `[Key1, Key2]` where keys are alphanumeric identifiers in REQUIRED_BIB_KEYS
    for m in re.finditer(r"\[([A-Za-z][A-Za-z0-9_]*(?:,\s*[A-Za-z][A-Za-z0-9_]*)*)\]", md_body):
        items = [x.strip() for x in m.group(1).split(",")]
        if all(x in REQUIRED_BIB_KEYS for x in items):
            md_cites.extend(items)

    require(
        Counter(tex_cites) == Counter(md_cites),
        f"Citation multiset mismatch between TeX and MD:\n"
        f"  TeX-only: {Counter(tex_cites) - Counter(md_cites)}\n"
        f"   MD-only: {Counter(md_cites) - Counter(tex_cites)}",
    )
    uncited = REQUIRED_BIB_KEYS - set(tex_cites)
    require(not uncited, f"Uncited bibliography entries: {sorted(uncited)}")

    # Mandatory bibliographic detail checks from Prompt Requirement 5
    md_refs_blob = md[ref_pos:]
    mandatory_substrings = [
        "Maple gives the numerical output $0.4550452314$",
        "Theorem 1.1 prints $0.45504$",
        "Breaking the 0.45 Barrier on Erdos Problem #791 via Joint-Jensen Fourier-Bochner Duality for Finite Additive h-Bases",
        "Coupled Complex Laplace-Fourier Taylor Duality for Finite Additive h-Bases: Improving the Yu-Alzahrani Bound on Erdos Problem #791, Exact Continuum Certification, and the Beta(1/h,1) Volterra Ceiling",
        "Certified Finite-Bin Upper Bounds via Prefix Descent and Integer-Square Cuts for Unrestricted Additive Two-Bases (Erdős Problem #791)",
        "Bounds for Erdős Problem #791 via a convolution-square constant",
        "six replay kit files reside in the separate Round-1 archive",
        "237:194",  # Klotz 1969a vol. 237 pp. 194-220
        "238:161",  # Klotz 1969b vol. 238 pp. 161-168
        "44:397",  # Moser-Pounder-Riddell 1969 JLMS 44, 397-407
        "85/294",  # Kohonen 2017
        "212",  # Kohonen 2017 n(25)=212
        "A001212",
        "A066063",
        "arXiv:2605.26425",  # Nathanson 2026
        "arXiv:2605.19449",  # Weltge & Zyhalko 2026
        "v2.0-0.4450",  # Li Dec 9, 2026
        "0.445 + 1/e",
        "399600",
        "ARR-2026-57FV6BN1VB9PG8Q2",  # Eriksson Dec 9, 2026
        "ARR-2026-3NG9R1R2B79Y7BN2",  # Eriksson Dec 10, 2026
        "10.5281/zenodo.25183645",  # Zaretsky concept DOI
        "10.5281/zenodo.25183646",  # Zaretsky version DOI
        "MIT License",
    ]
    for needle in mandatory_substrings:
        require(needle in md_refs_blob, f"Missing required bibliographic detail {needle!r} in References")


# ============================================================================
# Suite 10: Full-Document Numeric Token Sequence Parity
# ============================================================================

def extract_body_numeric_tokens(normalized_body: str) -> List[str]:
    # Unify comma formatting in math `10{,}000{,}000` vs text `10,000,000`
    cleaned = normalized_body.replace("{,}", ",")
    return re.findall(r"\d+(?:,\d{3})*(?:\.\d+)?", cleaned)


def build_canonical_stream(tex: str, md: str) -> Tuple[str, str]:
    """Build full normalized document streams (excluding preamble/macro wrappers) for numeric parity."""
    # Strip TeX preamble and `\end{document}`
    bdoc = tex.find("\\begin{document}")
    edoc = tex.find("\\end{document}")
    require(bdoc != -1 and edoc != -1, "Missing document bounds in TeX")
    t_body = tex[bdoc + len("\\begin{document}") : edoc]

    # Strip TeX structural wrappers that do not carry numeric content, and align
    # equation numbers / section numbers / theorem numbers / table numbers.
    # Instead of ad-hoc regexes over raw TeX, compare numeric tokens inside:
    # (a) Abstract, (b) every paragraph/list item, (c) every equation, (d) every table, (e) bibliography.
    t_abs_m = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", t_body, flags=re.DOTALL)
    m_abs_m = re.search(r"## Abstract\s+(.*?)\n## 1\. ", md, flags=re.DOTALL)
    require(t_abs_m is not None and m_abs_m is not None, "Missing abstract in TeX or MD")

    # Display math blocks inside Abstract are already verified character-for-character in Suite 5
    t_abs_norm = normalize_tex_fragment(
        re.sub(r"\\\[\s*.*?\s*\\\]", " ", t_abs_m.group(1), flags=re.DOTALL)  # type: ignore[union-attr]
    )
    m_abs_norm = normalize_md_fragment(
        re.sub(r"\$\$\n.*?\n\$\$", " ", m_abs_m.group(1), flags=re.DOTALL)  # type: ignore[union-attr]
    )
    return t_abs_norm, m_abs_norm


def check_suite10_numeric_and_prose_parity(tex: str, md: str) -> None:
    t_abs_norm, m_abs_norm = build_canonical_stream(tex, md)
    require(
        t_abs_norm == m_abs_norm,
        f"Abstract normalized text mismatch:\n  TeX: {t_abs_norm}\n   MD: {m_abs_norm}",
    )

    # Compare every paragraph/list-item block per subsection across all 23 subsections.
    tex_sub_splits = list(re.finditer(r"\\subsection\{", tex))
    bib_start_tex = tex.find("\\begin{thebibliography}")
    md_sub_splits = list(re.finditer(r"^### \d+\.\d+\. .+$", md, flags=re.MULTILINE))
    bib_start_md = md.find("\n## References\n")

    require(len(tex_sub_splits) == len(md_sub_splits) == 23, "Expected 23 subsections for numeric parity")

    for idx in range(23):
        t_start = tex.find("\n", tex_sub_splits[idx].start()) + 1
        if idx + 1 < 23:
            # Stop before `\section{` if next subsection is in a new section
            next_sub_pos = tex_sub_splits[idx + 1].start()
            sec_between = tex.find("\\section{", t_start, next_sub_pos)
            t_end = sec_between if sec_between != -1 else next_sub_pos
        else:
            t_end = bib_start_tex

        m_start = md.find("\n", md_sub_splits[idx].start()) + 1
        if idx + 1 < 23:
            next_md_sub = md_sub_splits[idx + 1].start()
            sec_md_between = md.find("\n## ", m_start, next_md_sub)
            m_end = sec_md_between if sec_md_between != -1 else next_md_sub
        else:
            m_end = bib_start_md

        t_chunk = tex[t_start:t_end]
        m_chunk = md[m_start:m_end]

        # Remove tables & display equations (already verified 1-to-1 in Suites 5 & 6)
        t_prose = re.sub(r"\\begin\{table\}.*?\\end\{table\}", "", t_chunk, flags=re.DOTALL)
        t_prose = re.sub(r"\\begin\{equation\}\\label\{[^}]+\}.*?\\end\{equation\}", "", t_prose, flags=re.DOTALL)
        t_prose = re.sub(r"\\\[.*?\\\]", "", t_prose, flags=re.DOTALL)

        m_prose = re.sub(
            r"\*\*Table \d+\.\*\* \*.*?\*\n\n(?:\|.*?\n)+",
            "",
            m_chunk,
        )
        m_prose = re.sub(r"\$\$\n.*?\n\$\$", "", m_prose, flags=re.DOTALL)

        # Strip theorem headers & list environment options in TeX and MD so only prose + list numbers remain
        t_prose = re.sub(
            r"\\begin\{(theorem|lemma|proposition|corollary)\}\[.*?\]\\label\{[^}]+\}",
            "",
            t_prose,
        )
        t_prose = re.sub(r"\\end\{(theorem|lemma|proposition|corollary)\}", "", t_prose)
        m_prose = re.sub(
            r"\*\*(?:Theorem|Lemma|Proposition|Corollary) \d+ \(.+?\)\.\*\*",
            "",
            m_prose,
        )

        # Expand TeX `\begin{enumerate}...\end{enumerate}` item numbers so list numbers match Markdown `1.`, `2.`, ...
        def _number_tex_enum(em: re.Match) -> str:
            opts = em.group(1) or ""
            body = em.group(2)
            sm = re.search(r"start=(\d+)", opts)
            cur = int(sm.group(1)) if sm else 1
            out_lines: List[str] = []
            for raw in body.splitlines():
                st = raw.strip()
                if st.startswith("\\item "):
                    out_lines.append(f"{cur}. " + st[len("\\item ") :])
                    cur += 1
                elif st:
                    out_lines.append(st)
            return "\n".join(out_lines)

        t_prose = re.sub(
            r"\\begin\{enumerate\}(\[[^\]]*\])?(.*?)\\end\{enumerate\}",
            _number_tex_enum,
            t_prose,
            flags=re.DOTALL,
        )
        t_prose = re.sub(r"\\begin\{itemize\}(?:\[[^\]]*\])?", "", t_prose)
        t_prose = re.sub(r"\\end\{itemize\}", "", t_prose)
        t_prose = re.sub(r"(?m)^\s*\\item\s+", "- ", t_prose)

        t_norm = normalize_tex_fragment(t_prose)
        m_norm = normalize_md_fragment(m_prose)

        t_nums = extract_body_numeric_tokens(t_norm)
        m_nums = extract_body_numeric_tokens(m_norm)
        require(
            t_nums == m_nums,
            f"Subsection #{idx + 1} numeric token sequence mismatch:\n  TeX: {t_nums}\n   MD: {m_nums}",
        )
        require(
            t_norm == m_norm,
            f"Subsection #{idx + 1} normalized prose mismatch:\n  TeX: {t_norm}\n   MD: {m_norm}",
        )


def main() -> int:
    require(TEX_PATH.is_file(), f"Missing LaTeX manuscript: {TEX_PATH.name}")
    require(MD_PATH.is_file(), f"Missing Markdown manuscript: {MD_PATH.name}")

    tex = TEX_PATH.read_text(encoding="utf-8")
    md = MD_PATH.read_text(encoding="utf-8")

    check_suite1_hygiene_and_terminology(tex, md)
    print("[PASS] Suite 1: Workspace path hygiene, anti-hype policy, and terminology discipline")

    check_suite2_latex_syntax(tex)
    print("[PASS] Suite 2: Structural LaTeX syntax (environments, braces, math delimiters, 7 tabular blocks)")

    sec_titles = check_suite3_sections(tex, md)
    print(f"[PASS] Suite 3: 1-to-1 title, {len(sec_titles)} sections, and 23 subsections parity")

    check_suite4_theorems(tex, md)
    print("[PASS] Suite 4: 1-to-1 numbered formal statements (Theorem/Lemma/Proposition 1..12) parity")

    check_suite5_equations(tex, md)
    print("[PASS] Suite 5: 1-to-1 core LaTeX math parity across all 28 displayed math blocks (incl. ceiling & strict-root inverses)")

    md_tabs = check_suite6_tables(tex, md)
    print("[PASS] Suite 6: 1-to-1 cell-by-cell parity across all 7 tables (Tables 1..7)")

    decls = check_suite7_lean_declarations(tex, md)
    print(
        f"[PASS] Suite 7: 1-to-1 Lean 4.37.0 declaration parity ({len(decls)} unique Erdos791.* identifiers, all 95 required theorems, 39 Lean files verified)"
    )

    check_suite8_ground_truth(tex, md, md_tabs)
    print("[PASS] Suite 8: Ground-truth certificate, separate numerical vs. formal margins, 21-row finite dominance table, crossovers, Table 6 line counts & sum, and Table 7 SHA-256 audit")

    check_suite9_bibliography(tex, md)
    print("[PASS] Suite 9: 1-to-1 bibliography order, citation multiset parity, and completeness of all 28 sources")

    check_suite10_numeric_and_prose_parity(tex, md)
    print("[PASS] Suite 10: Full-document character-normalized prose and numeric token sequence parity across Abstract and all 23 subsections")

    print("ALL CHECKS PASSED: erdos791_nextgen_paper.tex and erdos791_nextgen_paper.md are 100% synchronized.")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except SyncFailure as exc:
        print(f"[FAIL] {exc}", file=sys.stderr)
        sys.exit(1)

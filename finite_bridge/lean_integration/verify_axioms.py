#!/usr/bin/env python3
"""Automated Lean 4.37.0 Zero-Orphan, Token-Safety, and Standard-Axiom Verifier.

Placed outside `lean/Erdos791` (`finite_bridge/lean_integration/verify_axioms.py`) so that
zero orphan `.lean` files exist inside the Lean package directory.

Checks performed:
1. Exact import-graph reachability from `Erdos791.lean`, asserting 0 orphan `.lean` files.
2. Comment-stripped source scan across all `.lean` files asserting absence of `sorry`, `admit`,
   custom `axiom`, `sorryAx`, `native_decide`, `ofReduceBool`, `ofReduceNat`, `unsafe`,
   `implemented_by`, `extern`, and `csimp`.
3. Automated `#print axioms` verification via `lake env lean` on a transient driver written in
   `finite_bridge/lean_integration/_axiom_driver_scratch/AxiomAuditDriver.lean`, confirming that EVERY public
   `theorem` and `lemma` in `MainTheorem`, `StructuralTiling`, `IntermediateBridge`, and
   `LaplaceSdpTree` (as well as key foundational theorems in `Basic`, `IntervalMath`,
   `PrimalBounds`, and `LaplaceSdpCore`) depends exclusively on a subset of the three standard
   Lean foundational axioms `{propext, Classical.choice, Quot.sound}`.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import time
from pathlib import Path
from typing import Dict, List, Set, Tuple


STANDARD_AXIOMS: Set[str] = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN_TOKENS_RE = re.compile(
    r"\b(sorry|admit|axiom|sorryAx|native_decide|ofReduceBool|ofReduceNat|"
    r"unsafe|implemented_by|extern|csimp)\b"
)


def strip_lean_comments_and_strings(src: str) -> str:
    """Strip nested `/- ... -/` block comments, `-- ...` line comments, and string literals."""
    out: List[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        else:
            if ch == "/" and nxt == "-":
                block_depth = 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    out.append(" ")
                    i += 1
            elif ch == '"':
                in_string = True
                out.append(" ")
                i += 1
            else:
                out.append(ch)
                i += 1

    return "".join(out)


def audit_import_graph_and_tokens(lean_proj: Path) -> Tuple[int, int, Dict[str, List[str]]]:
    """Verify zero orphan `.lean` files and zero forbidden tokens across `lean/Erdos791`."""
    lean_files = sorted(
        p for p in lean_proj.rglob("*.lean") if ".lake" not in p.parts
    )
    mod_to_path: Dict[str, Path] = {}
    mod_to_clean: Dict[str, str] = {}

    for p in lean_files:
        rel = p.relative_to(lean_proj)
        mod = ".".join(rel.with_suffix("").parts)
        mod_to_path[mod] = p
        clean = strip_lean_comments_and_strings(p.read_text(encoding="utf-8"))
        mod_to_clean[mod] = clean
        m = FORBIDDEN_TOKENS_RE.search(clean)
        if m:
            line_no = clean[: m.start()].count("\n") + 1
            raise AssertionError(
                f"Forbidden token '{m.group(1)}' found in {p} at line {line_no}"
            )

    assert "Erdos791" in mod_to_clean, "Root module Erdos791.lean missing"

    imports_graph: Dict[str, List[str]] = {}
    for mod, clean in mod_to_clean.items():
        imps = re.findall(r"^\s*import\s+(Erdos791(?:\.[A-Za-z0-9_']+)*)", clean, re.M)
        imports_graph[mod] = imps

    reachable: Set[str] = set()
    stack = ["Erdos791"]
    while stack:
        cur = stack.pop()
        if cur in reachable:
            continue
        assert cur in mod_to_path, f"Imported module {cur} does not exist on disk"
        reachable.add(cur)
        for nxt in imports_graph.get(cur, []):
            if nxt not in reachable:
                stack.append(nxt)

    orphans = sorted(set(mod_to_path.keys()) - reachable)
    if orphans:
        raise AssertionError(f"Orphan .lean modules detected: {orphans}")

    return len(lean_files), len(orphans), imports_graph


def extract_public_theorems(lean_file: Path, include_lemmas: bool = True) -> List[str]:
    """Extract fully-qualified names of all non-private theorems (and optionally lemmas)."""
    clean = strip_lean_comments_and_strings(lean_file.read_text(encoding="utf-8"))
    scope_stack: List[Tuple[str, str]] = []  # ("namespace" | "section", name)
    found: List[str] = []

    kinds = r"(?:theorem|lemma)" if include_lemmas else r"theorem"
    decl_re = re.compile(
        rf"^\s*(?:@\[[^\]]*\]\s*)*(?P<vis>private\s+|protected\s+)?(?:noncomputable\s+)?"
        rf"(?P<kind>{kinds})\s+(?P<name>[A-Za-z0-9_']+)"
    )
    ns_re = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.']+)\s*$")
    sec_re = re.compile(r"^\s*section(?:\s+([A-Za-z0-9_.']+))?\s*$")
    end_re = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_.']+))?\s*$")

    def current_ns() -> str:
        parts = [name for kind, name in scope_stack if kind == "namespace" and name]
        return ".".join(parts)

    for line in clean.splitlines():
        m_ns = ns_re.match(line)
        if m_ns:
            scope_stack.append(("namespace", m_ns.group(1)))
            continue
        m_sec = sec_re.match(line)
        if m_sec:
            scope_stack.append(("section", m_sec.group(1) or ""))
            continue
        m_end = end_re.match(line)
        if m_end:
            target = m_end.group(1) or ""
            if scope_stack:
                top_kind, top_name = scope_stack[-1]
                if not target or top_name == target:
                    scope_stack.pop()
                else:
                    # Handle `namespace A` then `namespace B` closed by `end A.B` if ever used
                    acc = []
                    while scope_stack:
                        k, nm = scope_stack.pop()
                        if k == "namespace":
                            acc.insert(0, nm)
                        if ".".join(acc) == target or nm == target:
                            break
            continue

        m_decl = decl_re.match(line)
        if m_decl:
            vis = (m_decl.group("vis") or "").strip()
            if vis == "private":
                continue
            name = m_decl.group("name")
            ns = current_ns()
            fq = f"{ns}.{name}" if ns else name
            if fq not in found:
                found.append(fq)

    return found


def main() -> None:
    t0 = time.perf_counter()
    out_dir = Path(__file__).resolve().parent
    workspace = out_dir.parent.parent
    lean_proj = workspace / "lean" / "Erdos791"
    tmp_dir = out_dir / "_axiom_driver_scratch"
    tmp_dir.mkdir(parents=True, exist_ok=True)

    total_files, orphan_count, imports_graph = audit_import_graph_and_tokens(lean_proj)

    target_modules = {
        "MainTheorem": (lean_proj / "Erdos791" / "MainTheorem.lean", True),
        "StructuralTiling": (lean_proj / "Erdos791" / "StructuralTiling.lean", True),
        "IntermediateBridge": (lean_proj / "Erdos791" / "IntermediateBridge.lean", True),
        "LaplaceSdpTree": (lean_proj / "Erdos791" / "LaplaceSdpTree.lean", True),
    }

    per_module_theorems: Dict[str, List[str]] = {}
    all_theorems: List[str] = []

    for mod_label, (path, inc_lemmas) in target_modules.items():
        thms = extract_public_theorems(path, include_lemmas=inc_lemmas)
        per_module_theorems[mod_label] = thms
        for t in thms:
            if t not in all_theorems:
                all_theorems.append(t)

    # Ensure exported aliases and key foundational theorems from Basic, IntervalMath,
    # PrimalBounds, and LaplaceSdpCore are also verified.
    extra_required = [
        "Erdos791.basis_laplace_sdp_large_n",
        "Erdos791.LaplaceSdp.erdos791_laplace_sdp_list",
        "Erdos791.LaplaceSdp.psd_congruence_quadForm_nonneg",
        "Erdos791.LaplaceSdp.psd3_wm_bound_congruence",
        "Erdos791.LaplaceSdp.rho_mul_funcE_le_one",
        "Erdos791.LaplaceSdp.coneTree_covers",
        "Erdos791.F0_pos_on_Icc",
        "Erdos791.Gt_neg_and_G1_bound",
        "Erdos791.Gs_lt_slope",
        "Erdos791.midpoint_uniform_vecNorm_le",
        "Erdos791.exp_chord_vecNorm_le",
        "Erdos791.pi_S15_bounds",
        "Erdos791.gammaStar_mul_lambdaStar_eq_one",
        "Erdos791.gammaStar_eq_inv_lambdaStar",
        "Erdos791.fourSegBasis_covers",
        "Erdos791.abs_deltaSum_le",
        "Erdos791.verifyTree1D_sound",
    ]
    for t in extra_required:
        if t not in all_theorems:
            all_theorems.append(t)

    driver_path = tmp_dir / "AxiomAuditDriver.lean"
    driver_lines = ["import Erdos791", ""] + [f"#print axioms {t}" for t in all_theorems]
    driver_path.write_text("\n".join(driver_lines) + "\n", encoding="utf-8")

    env = os.environ.copy()
    env["TMPDIR"] = str(tmp_dir)

    lake_bin = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")
    proc = subprocess.run(
        [lake_bin, "env", "lean", str(driver_path)],
        cwd=str(lean_proj),
        env=env,
        capture_output=True,
        text=True,
        timeout=180,
        check=False,
    )

    # Remove transient driver directory immediately after execution and re-verify zero orphans in lean_proj
    shutil.rmtree(tmp_dir, ignore_errors=True)

    if proc.returncode != 0:
        raise RuntimeError(
            f"`lake env lean` failed with exit code {proc.returncode}:\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )

    combined_output = (proc.stdout or "") + "\n" + (proc.stderr or "")
    for line in combined_output.splitlines():
        if line.strip().startswith("warning:") or line.strip().startswith("error:"):
            raise AssertionError(f"Unexpected Lean diagnostic during axiom check: {line}")

    dep_re = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]\s*$")
    nodep_re = re.compile(r"^'([^']+)' does not depend on any axioms\s*$")

    parsed_entries: List[Tuple[str, List[str]]] = []
    for line in (proc.stdout or "").splitlines():
        line_s = line.strip()
        if not line_s:
            continue
        m1 = dep_re.match(line_s)
        if m1:
            axs = [a.strip() for a in m1.group(2).split(",") if a.strip()]
            parsed_entries.append((m1.group(1), axs))
            continue
        m2 = nodep_re.match(line_s)
        if m2:
            parsed_entries.append((m2.group(1), []))
            continue
        raise AssertionError(f"Unrecognized output line from `#print axioms`: {line_s}")

    if len(parsed_entries) != len(all_theorems):
        raise AssertionError(
            f"Expected {len(all_theorems)} `#print axioms` responses, got {len(parsed_entries)}"
        )

    axiom_results: Dict[str, List[str]] = {}
    for queried, (resolved, axs) in zip(all_theorems, parsed_entries):
        if resolved != queried and resolved.split(".")[-1] != queried.split(".")[-1]:
            raise AssertionError(
                f"Mismatched `#print axioms` response: queried {queried}, got {resolved}"
            )
        axiom_results[queried] = axs

    non_standard: Dict[str, List[str]] = {}
    for thm, axs in axiom_results.items():
        extra = set(axs) - STANDARD_AXIOMS
        if extra:
            non_standard[thm] = sorted(extra)

    if non_standard:
        raise AssertionError(f"Non-standard axioms detected: {non_standard}")

    # Re-verify zero orphans in lean/Erdos791 after driver cleanup
    total_files_after, orphan_count_after, _ = audit_import_graph_and_tokens(lean_proj)
    assert total_files == total_files_after and orphan_count_after == 0

    elapsed = round(time.perf_counter() - t0, 3)
    report = {
        "all_axioms_standard": True,
        "allowed_standard_axioms": sorted(STANDARD_AXIOMS),
        "total_lean_files": total_files,
        "orphan_lean_files": orphan_count,
        "theorems_checked_count": len(all_theorems),
        "per_module_counts": {k: len(v) for k, v in per_module_theorems.items()},
        "import_graph_root_direct_imports": imports_graph["Erdos791"],
        "axiom_dependencies": axiom_results,
    }

    report_path = out_dir / "axiom_audit_report.json"
    report_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    print(f"Axiom & orphan audit PASSED in {elapsed:.3f}s:")
    print(f"  Total .lean files in lean/Erdos791: {total_files}")
    print(f"  Orphan .lean files:                 {orphan_count}")
    print(f"  Theorems verified via #print axioms: {len(all_theorems)}")
    print(f"  All axioms subset of {sorted(STANDARD_AXIOMS)}: True")
    print(f"  Report saved to: {report_path}")


if __name__ == "__main__":
    main()

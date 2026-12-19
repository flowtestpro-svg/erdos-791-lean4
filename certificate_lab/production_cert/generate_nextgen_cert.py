#!/usr/bin/env python3
"""Production Exact-Integer Certificate Generator for Erdos Problem 791 (Phase 2 Synthesis).

Synthesizes Phase 1 discoveries into a standalone, exact-rational / exact-integer Lean-4-ready
certificate (`nextgen_certificate.json`):
  - Period P = 6 (alpha_rat = 10471974 / 10000000 < pi / 3), Frequency Horizon R = 72
  - Rational Laplace tilt lambda = 5/4 = 1.25 via Pade decay rho_n = (8*n - 5)/(8*n + 5)
  - Smooth derivative-constrained degree-12 trigonometric Laplace lower envelope (`funcE`)
    certified via Fejer-Riesz-Lukacs discrete-derivative SOS and 32 interval-box anchors
  - 748-leaf all-harmonic adaptive Pythagorean phase-cone covering tree (`split4`, `split4_rot`, `bisect`)
  - Systematic 3x3 PSD Gram-matrix dual lifting on bottleneck leaves certified exclusively via
    zero-pivot-safe exact integer LDL^T congruence factorizations:
        D_Q * Q_int = sum_{j=1}^m d_j * (v_j @ v_j^T),   D_Q > 0,  d_j >= 0,  v_j in Z^3
  - Joint analytic cutoff N_0 = 10,000,000 (K_min = 4472) with leaf-paired linear error retention
    (d_large < 10) bridged against the 20-frequency finite Fourier certificate to yield uniform
    all-k >= 1 bound d_unif <= 125 (<< 242).
"""

from __future__ import annotations

import os

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

from fractions import Fraction
import json
import math
import multiprocessing as mp
from pathlib import Path
import sys
import time
from typing import Any, Dict, List, Optional, Tuple

PROD_DIR = Path(__file__).resolve().parent
REPO_ROOT = PROD_DIR.parent.parent
EXP3_DIR = REPO_ROOT / "certificate_lab" / "exp3_adaptive_tree"
BRIDGE_CERT_PATH = REPO_ROOT / "finite_bridge" / "exp1_bridge_and_tiling" / "optimized_fourier_bridge_cert.json"
OUT_CERT_PATH = PROD_DIR / "nextgen_certificate.json"


def record_metadata(c_new: Fraction) -> Dict[str, Any]:
    """Round the reciprocal outwards before serializing the decimal as a JSON number."""
    scaled = c_new * 1_000_000
    if scaled.denominator != 1 or scaled <= 0:
        raise ValueError("c_new must be a positive multiple of one millionth")
    c_new_num = scaled.numerator
    gamma_units = (10**8 * 1000000) // c_new_num
    whole, fractional = divmod(gamma_units, 10**8)
    gamma_text = f"{whole}.{fractional:08d}"
    certified = Fraction(432333, 1_000_000)
    predecessor_approx = Fraction("0.432332159219")
    return {
        "problem": "Erdos Problem 791 (Finite Additive 2-Bases Upper Bound on n(k)/k^2)",
        "previous_record_c": "432333/1000000 (0.432333, Zaretsky 64-leaf Period-6 R=36 lam=1/2)",
        "previous_unrounded_c_approx": float(predecessor_approx),
        "new_record_c": f"{c_new.numerator}/{c_new.denominator} ({float(c_new):.8f})",
        "improvement_delta_c_vs_unrounded_approx": float(round(c_new - predecessor_approx, 9)),
        "improvement_delta_c_vs_certified": float(c_new - certified),
        "new_gamma_star_lower_bound": float(gamma_text),
    }


def check_metadata() -> None:
    """Exercise the production formatter and the archived output without loading a solver."""
    published = Fraction(422777, 1_000_000)
    generated = json.loads(json.dumps(record_metadata(published)), parse_float=Fraction)
    gamma = generated["new_gamma_star_lower_bound"]
    if gamma != Fraction("2.36531315") or not gamma < 1 / published < gamma + Fraction(1, 10**8):
        raise AssertionError("Incorrect outward rounding of the reciprocal")
    if (generated["improvement_delta_c_vs_unrounded_approx"] != Fraction("-0.009555159")
            or generated["improvement_delta_c_vs_certified"] != Fraction("-0.009556")):
        raise AssertionError("Incorrect 64-leaf baseline deltas")
    archived = json.loads(OUT_CERT_PATH.read_text(), parse_float=Fraction)
    if archived["metadata"] != generated:
        raise AssertionError("Archived metadata differs from the production formatter")
    print("PASS  gamma floor 2.36531315, unrounded delta -0.009555159, certified delta -0.009556")


# Keep this path above all optional discovery imports. It reads the JSON without writing it.
if __name__ == "__main__" and sys.argv[1:] == ["--check-metadata"]:
    check_metadata()
    raise SystemExit(0)


import numpy as np  # noqa: E402

sys.path.insert(0, str(PROD_DIR))
sys.path.insert(0, str(EXP3_DIR))

from exact_cert_primitives import (  # noqa: E402
    D_COEFF_DEFAULT,
    D_E_DEFAULT,
    D_G_DEFAULT,
    D_I_DEFAULT,
    D_MBASE_DEFAULT,
    D_PQ_DEFAULT,
    D_WM_DEFAULT,
    ChordAlignedClarabelLeafSolver,
    build_certified_envelope_data,
    build_exact_laplace_table,
    ensure_highs_single_thread,
    quantize_leaf_exact,
)
from adaptive_tree_builder import TreeNode, build_adaptive_tree  # noqa: E402
from pythagorean_rays import PythagoreanRayDictionary  # noqa: E402


# Global worker state for forked parallel Clarabel + SOS quantization
_W_ENV: Optional[Dict[str, Any]] = None
_W_ITAB: Optional[Dict[str, Any]] = None
_W_SOLVER_SOCP: Optional[ChordAlignedClarabelLeafSolver] = None
_W_SOLVER_PSD: Optional[ChordAlignedClarabelLeafSolver] = None


def _init_quant_worker(P: int, R: int, env_data: Dict[str, Any], i_table: Dict[str, Any], build_psd: bool) -> None:
    os.environ["OMP_NUM_THREADS"] = "1"
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
    ensure_highs_single_thread()
    global _W_ENV, _W_ITAB, _W_SOLVER_SOCP, _W_SOLVER_PSD
    _W_ENV = env_data
    _W_ITAB = i_table
    if not build_psd:
        _W_SOLVER_SOCP = ChordAlignedClarabelLeafSolver(
            P=P,
            R=R,
            e0_E_int=env_data["e0_E_int"],
            aE_int=env_data["aE_list"],
            bE_int=env_data["bE_list"],
            D_E=env_data["D_E"],
            i_table=i_table,
            use_psd3w=False,
            su_reg_weight=1.5e-7,
        )
    else:
        _W_SOLVER_PSD = ChordAlignedClarabelLeafSolver(
            P=P,
            R=R,
            e0_E_int=env_data["e0_E_int"],
            aE_int=env_data["aE_list"],
            bE_int=env_data["bE_list"],
            D_E=env_data["D_E"],
            i_table=i_table,
            use_psd3w=True,
            su_reg_weight=1.5e-7,
        )


def _solve_and_quantize_socp(task: Tuple[int, List[Optional[Tuple[int, int, int, int, int, int]]]]) -> Tuple[int, float, Dict[str, Any]]:
    assert _W_ENV is not None and _W_ITAB is not None and _W_SOLVER_SOCP is not None
    leaf_idx, cones = task
    sol = _W_SOLVER_SOCP.solve_leaf(cones, max_time_sec=15.0)
    q_cert = quantize_leaf_exact(
        P=_W_SOLVER_SOCP.P,
        R=_W_SOLVER_SOCP.R,
        cones=cones,
        sol=sol,
        e0_E_int=_W_ENV["e0_E_int"],
        aE_int=_W_ENV["aE_list"],
        bE_int=_W_ENV["bE_list"],
        i_table=_W_ITAB,
    )
    q_cert["leaf_index"] = leaf_idx
    q_cert["continuous_clarabel_grid_float"] = float(sol["lambda_fin_grid"])
    return leaf_idx, float(sol["lambda_fin_grid"]), q_cert


def _solve_and_quantize_psd(task: Tuple[int, List[Optional[Tuple[int, int, int, int, int, int]]]]) -> Tuple[int, float, Dict[str, Any]]:
    assert _W_ENV is not None and _W_ITAB is not None and _W_SOLVER_PSD is not None
    leaf_idx, cones = task
    sol = _W_SOLVER_PSD.solve_leaf(cones, max_time_sec=20.0)
    q_cert = quantize_leaf_exact(
        P=_W_SOLVER_PSD.P,
        R=_W_SOLVER_PSD.R,
        cones=cones,
        sol=sol,
        e0_E_int=_W_ENV["e0_E_int"],
        aE_int=_W_ENV["aE_list"],
        bE_int=_W_ENV["bE_list"],
        i_table=_W_ITAB,
    )
    q_cert["leaf_index"] = leaf_idx
    q_cert["continuous_clarabel_grid_float"] = float(sol["lambda_fin_grid"])
    return leaf_idx, float(sol["lambda_fin_grid"]), q_cert


def serialize_tree_ast(root: TreeNode) -> Tuple[Dict[str, Any], List[TreeNode]]:
    """Serialize TreeNode hierarchy into JSON AST and assign canonical DFS leaf indices 0..L-1."""
    dfs_leaves: List[TreeNode] = []

    def walk(node: TreeNode) -> Dict[str, Any]:
        if node.kind == "leaf":
            idx = len(dfs_leaves)
            dfs_leaves.append(node)
            return {
                "kind": "leaf",
                "leaf_index": idx,
            }
        out: Dict[str, Any] = {
            "kind": node.kind,
            "split_r": int(node.split_r),  # 1-based harmonic index in 1..R
        }
        if node.kind == "bisect":
            assert node.bisect_ray is not None
            out["bisect_ray"] = [int(node.bisect_ray[0]), int(node.bisect_ray[1]), int(node.bisect_ray[2])]
        out["children"] = [walk(ch) for ch in node.children]
        return out

    ast_dict = walk(root)
    return ast_dict, dfs_leaves


def compute_exact_k_min(N0: int) -> int:
    """Smallest positive integer K_min such that K_min * (K_min + 1) >= 2 * (N0 + 1)."""
    target = 2 * (N0 + 1)
    k = int(math.isqrt(target))
    while k * (k + 1) < target:
        k += 1
    while k > 1 and (k - 1) * k >= target:
        k -= 1
    assert k * (k + 1) >= target and (k - 1) * k < target
    return k


def compute_exact_d_unif(
    N0: int,
    c_new: Fraction,
    d_large: Fraction,
    c_mid: Fraction,
    d_mid: Fraction,
) -> Tuple[int, int]:
    """Compute minimal integer d_unif >= d_large bridging n < N0 via n + 1 < c_mid * k^2 + d_mid * k."""
    d_start = max(1, int((d_large.numerator + d_large.denominator - 1) // d_large.denominator))
    for d_u in range(d_start, 2000):
        d_u_rat = Fraction(d_u, 1)
        assert d_large <= d_u_rat
        k_est = max(1, int(math.isqrt(int(N0 // float(c_new)))) - 600)
        K_join = k_est
        while c_new * (K_join * K_join) + d_u_rat * K_join < Fraction(N0, 1):
            K_join += 1
        while K_join > 1 and c_new * ((K_join - 1) * (K_join - 1)) + d_u_rat * (K_join - 1) >= Fraction(N0, 1):
            K_join -= 1
        assert c_new * (K_join * K_join) + d_u_rat * K_join >= Fraction(N0, 1)
        if K_join == 1 or (c_mid - c_new) * (K_join - 1) + d_mid <= d_u_rat:
            return d_u, K_join
    raise RuntimeError("Failed to locate uniform linear bridge constant d_unif < 2000.")


def main() -> None:
    t_global = time.perf_counter()
    ensure_highs_single_thread()

    # Canonical production parameters
    P = 6
    R = 72
    deg_E = 12
    M_tilt = 8
    p_tilt = 5
    lam_rat = Fraction(2 * p_tilt, M_tilt)  # 5 / 4 = 1.25
    lam_float = float(lam_rat)
    alpha_num = 10_471_974
    alpha_den = 10_000_000
    c6_int = 236_052_993
    s6_int = 408_855_776
    d6_int = 472_105_985
    e_base_num = 286_504_797
    e_base_den = 1_000_000_000
    N0 = 10_000_000
    max_leaves = 748
    n_workers = 12
    top_k_psd_candidates = 120

    polish_existing = ("--polish-existing" in sys.argv) and OUT_CERT_PATH.exists()

    def exact_leaf_ratio(cert: Dict[str, Any]) -> Fraction:
        A_r = Fraction(cert["A_num"], cert["A_den"])
        B_r = Fraction(cert["B_fin_num"], cert["B_fin_den"])
        assert B_r > 0
        return A_r / B_r

    if polish_existing:
        print(f"[Polish Mode] Loading existing 748-leaf tree & certificate from {OUT_CERT_PATH}...")
        existing = json.loads(OUT_CERT_PATH.read_text())
        env_data = existing["envelope_cert"]
        i_table = existing["laplace_table"]
        tree_ast = existing["tree_ast"]
        t_stats = existing["summary_metrics"]["tree_stats"]
        used_harmonics_list = existing["summary_metrics"]["used_harmonics"]
        final_leaves = existing["leaves"]
        num_leaves = len(final_leaves)
        leaf_cones_list: List[List[Optional[Tuple[int, int, int, int, int, int]]]] = [
            [tuple(c) if c is not None else None for c in lf["cones"]]
            for lf in final_leaves
        ]

        # Re-quantize every leaf among top 40 with gap > 110 ppm via upgraded H1-QP SOCP
        re_socp_indices = [
            i for i, lf in enumerate(final_leaves)
            if float(exact_leaf_ratio(lf)) > 0.42252
            and (float(exact_leaf_ratio(lf)) - lf["continuous_clarabel_grid_float"] > 0.00011)
        ]
        print(f"[Stage 3/5 Polish] Re-quantizing {len(re_socp_indices)} / {num_leaves} leaves (> 0.42250) via H1-QP SOCP ({n_workers} workers)...")
        t2 = time.perf_counter()
        ctx = mp.get_context("fork")
        if re_socp_indices:
            socp_tasks = [(idx, leaf_cones_list[idx]) for idx in re_socp_indices]
            with ctx.Pool(
                processes=n_workers,
                initializer=_init_quant_worker,
                initargs=(P, R, env_data, i_table, False),
            ) as pool:
                for idx, _, q_cert in pool.imap_unordered(_solve_and_quantize_socp, socp_tasks, chunksize=2):
                    if exact_leaf_ratio(q_cert) < exact_leaf_ratio(final_leaves[idx]):
                        final_leaves[idx] = q_cert
        socp_ratios = [exact_leaf_ratio(c) for c in final_leaves]
        print(
            f"  -> Completed {len(re_socp_indices)} SOCP updates in {time.perf_counter() - t2:.2f}s | "
            f"max exact finite-N0 ratio now = {float(max(socp_ratios)):.9f}"
        )

        # Select top 80 bottleneck leaves by exact ratio + top 40 by continuous Clarabel value
        by_ratio = sorted(range(num_leaves), key=lambda i: socp_ratios[i], reverse=True)[:80]
        by_clar = sorted(range(num_leaves), key=lambda i: final_leaves[i]["continuous_clarabel_grid_float"], reverse=True)[:40]
        psd_cand_indices = sorted(set(by_ratio) | set(by_clar))
        # Filter to those where PSD hasn't already achieved < 110 ppm quantization gap
        psd_todo = [
            idx for idx in psd_cand_indices
            if (not final_leaves[idx]["has_psd"])
            or (float(socp_ratios[idx]) - final_leaves[idx]["continuous_clarabel_grid_float"] > 0.00011)
        ]
        print(f"[Stage 4/5 Polish] Solving & quantizing {len(psd_todo)} frontier leaves with 3x3 PSD + H1-QP SOS ({n_workers} workers)...")
        t3 = time.perf_counter()
        psd_results = {}
        if psd_todo:
            psd_tasks = [(idx, leaf_cones_list[idx]) for idx in psd_todo]
            with ctx.Pool(
                processes=n_workers,
                initializer=_init_quant_worker,
                initargs=(P, R, env_data, i_table, True),
            ) as pool:
                for idx, _, q_psd in pool.imap_unordered(_solve_and_quantize_psd, psd_tasks, chunksize=2):
                    psd_results[idx] = q_psd

        hybrid_best_ratios = list(socp_ratios)
        for idx, q_psd in psd_results.items():
            r_psd = exact_leaf_ratio(q_psd)
            if r_psd < hybrid_best_ratios[idx]:
                hybrid_best_ratios[idx] = r_psd
        global_best_worst_ratio = max(hybrid_best_ratios)

        num_psd_strict_gain = 0
        for idx, q_psd in psd_results.items():
            r_psd = exact_leaf_ratio(q_psd)
            r_cur = socp_ratios[idx]
            psd_active = (q_psd["psd"] is not None) and (sum(q_psd["psd"]["sr_num"]) > 0)
            if r_psd < r_cur:
                final_leaves[idx] = q_psd
                num_psd_strict_gain += 1
            elif psd_active and r_psd <= global_best_worst_ratio - Fraction(25, 1_000_000):
                final_leaves[idx] = q_psd

        print(
            f"  -> Completed {len(psd_todo)} PSD frontier updates in {time.perf_counter() - t3:.2f}s | "
            f"{num_psd_strict_gain} strict finite-N0 improvements | "
            f"global exact finite-N0 max ratio = {float(global_best_worst_ratio):.9f}"
        )
    else:
        print(f"[Stage 1/5] Constructing exact degree-{deg_E} trigonometric Laplace envelope & R={R} integral table at N0={N0:,}...")
        t0 = time.perf_counter()
        env_data = build_certified_envelope_data(
            alpha_num=alpha_num,
            alpha_den=alpha_den,
            M_tilt=M_tilt,
            p_tilt=p_tilt,
            deg_E=deg_E,
            N0=N0,
            c6_int=c6_int,
            s6_int=s6_int,
            d6_int=d6_int,
            e_base_num=e_base_num,
            e_base_den=e_base_den,
        )
        td = env_data["taylor_data"]
        i_table = build_exact_laplace_table(
            R=R,
            alpha_num=alpha_num,
            alpha_den=alpha_den,
            M_tilt=M_tilt,
            p_tilt=p_tilt,
            c6_int=c6_int,
            s6_int=s6_int,
            d6_int=d6_int,
            e_base_num=e_base_num,
            e_base_den=e_base_den,
            N0=N0,
            eps_tay_step=Fraction(td["eps_tay_step_num"], td["eps_tay_step_den"]),
            eps_tay_w6=Fraction(td["eps_tay_w6_num"], td["eps_tay_w6_den"]),
            eps_exp_step=Fraction(td["eps_exp_step_num"], td["eps_exp_step_den"]),
            eps_ebase=Fraction(td["eps_ebase_num"], td["eps_ebase_den"]),
        )
        print(
            f"  -> Built in {time.perf_counter() - t0:.2f}s | B_up_int={env_data['B_up_int']} | "
            f"formal_env_slack={env_data['exact_norms']['formal_env_slack_ppm']:.2f} ppm | "
            f"eps_S0={i_table['eps_S0_cert_float']:.2e} | eps_Sn_Ia={i_table['eps_Sn_Ia_cert_float']:.2e}"
        )

        print(f"[Stage 2/5] Building {max_leaves}-leaf all-harmonic adaptive Pythagorean phase-cone tree (P={P}, R={R}, lam={lam_float})...")
        t1 = time.perf_counter()
        pdict = PythagoreanRayDictionary.build(d_max=5000)
        e_trig_for_tree = {
            "deg": deg_E,
            "c0": float(env_data["e0_E_int"]) / float(env_data["D_E"]),
            "a": np.array(env_data["aE_list"], dtype=np.float64) / float(env_data["D_E"]),
            "b": np.array(env_data["bE_list"], dtype=np.float64) / float(env_data["D_E"]),
        }
        tree_out = build_adaptive_tree(
            P=P,
            R=R,
            lam=lam_float,
            max_leaves=max_leaves,
            pdict=pdict,
            multiples_only=False,
            max_cand_unconed=6,
            max_cand_bisect=10,
            e_trig=e_trig_for_tree,
            n_workers=n_workers,
            checkpoints=(1, 16, 64, 128, 256, 400, 600, 700, 748),
        )
        root_node: TreeNode = tree_out["tree_root"]
        tree_ast, dfs_leaves = serialize_tree_ast(root_node)
        num_leaves = len(dfs_leaves)
        t_stats = root_node.tree_stats()
        used_harmonics_list = tree_out["used_harmonics"]
        leaf_cones_list = [nd.cones for nd in dfs_leaves]
        print(
            f"  -> Built {num_leaves} leaves in {time.perf_counter() - t1:.2f}s | "
            f"LP curve={tree_out['lp_curve']} | max_d={t_stats['max_pythagorean_hypotenuse_d']} | "
            f"used_harmonics={used_harmonics_list}"
        )

        print(f"[Stage 3/5] Solving & quantizing all {num_leaves} leaves via chord-aligned Clarabel SOCP ({n_workers} workers)...")
        t2 = time.perf_counter()
        ctx = mp.get_context("fork")
        socp_tasks = [(idx, leaf_cones_list[idx]) for idx, _ in enumerate(dfs_leaves)]
        socp_certs: List[Optional[Dict[str, Any]]] = [None] * num_leaves
        with ctx.Pool(
            processes=n_workers,
            initializer=_init_quant_worker,
            initargs=(P, R, env_data, i_table, False),
        ) as pool:
            for idx, _, q_cert in pool.imap_unordered(_solve_and_quantize_socp, socp_tasks, chunksize=4):
                socp_certs[idx] = q_cert

        assert all(c is not None for c in socp_certs)
        final_leaves = [c for c in socp_certs if c is not None]

        socp_ratios = [exact_leaf_ratio(c) for c in final_leaves]
        max_socp_ratio = max(socp_ratios)
        print(
            f"  -> Completed {num_leaves} SOCP exact integer leaves in {time.perf_counter() - t2:.2f}s | "
            f"max exact finite-N0 SOCP ratio = {float(max_socp_ratio):.9f}"
        )

        order_by_socp = sorted(range(num_leaves), key=lambda i: socp_ratios[i], reverse=True)
        psd_cand_indices = order_by_socp[: min(num_leaves, top_k_psd_candidates)]

        print(
            f"[Stage 4/5] Solving & quantizing top {len(psd_cand_indices)} bottleneck leaves with 3x3 PSD Gram lifting "
            f"+ zero-pivot-safe exact integer LDL^T congruence factorization..."
        )
        t3 = time.perf_counter()
        psd_tasks = [(idx, leaf_cones_list[idx]) for idx in psd_cand_indices]
        psd_results = {}
        with ctx.Pool(
            processes=n_workers,
            initializer=_init_quant_worker,
            initargs=(P, R, env_data, i_table, True),
        ) as pool:
            for idx, _, q_psd in pool.imap_unordered(_solve_and_quantize_psd, psd_tasks, chunksize=2):
                psd_results[idx] = q_psd

        hybrid_best_ratios = list(socp_ratios)
        for idx, q_psd in psd_results.items():
            r_psd = exact_leaf_ratio(q_psd)
            if r_psd < hybrid_best_ratios[idx]:
                hybrid_best_ratios[idx] = r_psd
        global_best_worst_ratio = max(hybrid_best_ratios)

        num_psd_strict_gain = 0
        num_psd_selected = 0
        for idx, q_psd in psd_results.items():
            r_psd = exact_leaf_ratio(q_psd)
            r_socp = socp_ratios[idx]
            psd_active = (q_psd["psd"] is not None) and (sum(q_psd["psd"]["sr_num"]) > 0)
            if r_psd < r_socp:
                final_leaves[idx] = q_psd
                num_psd_strict_gain += 1
                num_psd_selected += 1
            elif psd_active and r_psd <= global_best_worst_ratio - Fraction(25, 1_000_000):
                final_leaves[idx] = q_psd
                num_psd_selected += 1

        print(
            f"  -> Completed {len(psd_cand_indices)} PSD leaf factorizations in {time.perf_counter() - t3:.2f}s | "
            f"selected {num_psd_selected} PSD leaves ({num_psd_strict_gain} strict finite-N0 improvements) | "
            f"global exact finite-N0 max ratio = {float(global_best_worst_ratio):.9f}"
        )

    print("[Stage 5/5] Computing exact rational record c_new, leaf-paired d_large, and N0 bridge d_unif...")
    final_ratios = [exact_leaf_ratio(c) for c in final_leaves]
    worst_leaf_index = max(range(num_leaves), key=lambda i: final_ratios[i])
    worst_ratio_exact = final_ratios[worst_leaf_index]
    worst_leaf_exact_float = float(worst_ratio_exact)

    # Clean rational c_new strictly bounding worst_ratio_exact at 10^-6 resolution (reduced to lowest terms)
    scaled_1e6 = worst_ratio_exact * 1_000_000
    c_ceil_1e6 = int(scaled_1e6.numerator // scaled_1e6.denominator) + 1
    c_new = Fraction(c_ceil_1e6, 1_000_000)
    assert worst_ratio_exact < c_new

    K_min = compute_exact_k_min(N0)

    # Check leaf-paired d_req_i = ((A_i - c_new * B_i) * K_min + C_i) / B_i across all leaves
    def leaf_d_req(cert: Dict[str, Any]) -> Fraction:
        A_r = Fraction(cert["A_num"], cert["A_den"])
        B_r = Fraction(cert["B_fin_num"], cert["B_fin_den"])
        C_r = Fraction(cert["C_fin_num"], cert["C_fin_den"])
        assert A_r <= c_new * B_r
        return ((A_r - c_new * B_r) * K_min + C_r) / B_r

    d_reqs = [leaf_d_req(c) for c in final_leaves]
    max_d_req = max(d_reqs)

    # Polish any leaf with d_req > 8.0 using exact K_min Lagrangian L1 regularization on (u_eff, v_eff)
    high_d_indices = [i for i, dr in enumerate(d_reqs) if dr > Fraction(8, 1)]
    if high_d_indices:
        print(f"  -> Polishing {len(high_d_indices)} high-C/B near-frontier leaves with L1 regularization...")
        reg_solvers = [
            ChordAlignedClarabelLeafSolver(
                P=P, R=R, e0_E_int=env_data["e0_E_int"], aE_int=env_data["aE_list"], bE_int=env_data["bE_list"],
                D_E=env_data["D_E"], i_table=i_table, use_psd3w=False, su_reg_weight=1.0 / float(K_min),
            ),
            ChordAlignedClarabelLeafSolver(
                P=P, R=R, e0_E_int=env_data["e0_E_int"], aE_int=env_data["aE_list"], bE_int=env_data["bE_list"],
                D_E=env_data["D_E"], i_table=i_table, use_psd3w=True, su_reg_weight=1.6e-5,
            ),
        ]
        for idx in high_d_indices:
            for sv in reg_solvers:
                sol_reg = sv.solve_leaf(leaf_cones_list[idx], max_time_sec=20.0)
                q_reg = quantize_leaf_exact(
                    P=P, R=R, cones=leaf_cones_list[idx], sol=sol_reg,
                    e0_E_int=env_data["e0_E_int"], aE_int=env_data["aE_list"], bE_int=env_data["bE_list"],
                    i_table=i_table,
                )
                q_reg["leaf_index"] = idx
                q_reg["continuous_clarabel_grid_float"] = float(sol_reg["lambda_fin_grid"])
                r_reg = exact_leaf_ratio(q_reg)
                if r_reg <= worst_ratio_exact:
                    dr_reg = leaf_d_req(q_reg)
                    if dr_reg < d_reqs[idx]:
                        final_leaves[idx] = q_reg
                        d_reqs[idx] = dr_reg

        final_ratios = [exact_leaf_ratio(c) for c in final_leaves]
        worst_leaf_index = max(range(num_leaves), key=lambda i: final_ratios[i])
        worst_ratio_exact = final_ratios[worst_leaf_index]
        worst_leaf_exact_float = float(worst_ratio_exact)
        scaled_1e6 = worst_ratio_exact * 1_000_000
        c_ceil_1e6 = int(scaled_1e6.numerator // scaled_1e6.denominator) + 1
        c_new = Fraction(c_ceil_1e6, 1_000_000)
        assert worst_ratio_exact < c_new
        d_reqs = [leaf_d_req(c) for c in final_leaves]
        max_d_req = max(d_reqs)

    # Clean 2-decimal rational d_large >= max_d_req
    d_large_100 = int((max_d_req * 100).numerator // (max_d_req * 100).denominator)
    if Fraction(d_large_100, 100) < max_d_req:
        d_large_100 += 1
    d_large = Fraction(d_large_100, 100)
    assert max_d_req <= d_large

    # Load Phase 1D intermediate Fourier bridge certificate and compute d_unif_int
    bridge_cert = json.loads(BRIDGE_CERT_PATH.read_text())
    c_mid = Fraction(int(bridge_cert["c_mid_num"]), int(bridge_cert["c_mid_den"]))
    d_mid = Fraction(int(bridge_cert["d_mid_num"]), int(bridge_cert["d_mid_den"]))
    d_unif_int, K_join = compute_exact_d_unif(N0=N0, c_new=c_new, d_large=d_large, c_mid=c_mid, d_mid=d_mid)
    assert d_unif_int <= 242, f"d_unif_int={d_unif_int} exceeded 242!"

    num_psd_leaves = sum(1 for c in final_leaves if c["has_psd"])
    total_psd_blocks = sum(len(c["psd"]["psd_blocks"]) for c in final_leaves if c["has_psd"] and c["psd"] is not None)
    zero_pivot_blocks = sum(
        1
        for c in final_leaves
        if c["has_psd"] and c["psd"] is not None
        for blk in c["psd"]["psd_blocks"]
        if blk["Q_int"][0][0] == 0
    )

    tilt_description = (
        "Single rational Laplace tilt lambda = 5/4 = 1.25 via Pade decay rho_n = (8*n - 5)/(8*n + 5) "
        "(M_tilt = 8, p_tilt = 5), paired with degree-12 derivative-SOS trigonometric lower envelope"
    )

    certificate_payload: Dict[str, Any] = {
        "schema_version": "erdos791_nextgen_production_v1",
        "metadata": record_metadata(c_new),
        "params": {
            "period_P": P,
            "horizon_R": R,
            "envelope_degree": deg_E,
            "tilt_description": tilt_description,
            "M_tilt": M_tilt,
            "p_tilt": p_tilt,
            "lambda_num": lam_rat.numerator,
            "lambda_den": lam_rat.denominator,
            "alpha_num": alpha_num,
            "alpha_den": alpha_den,
            "c6_int": c6_int,
            "s6_int": s6_int,
            "d6_int": d6_int,
            "e_base_num": e_base_num,
            "e_base_den": e_base_den,
            "D_coeff": D_COEFF_DEFAULT,
            "D_wm": D_WM_DEFAULT,
            "D_E": D_E_DEFAULT,
            "D_Mbase": D_MBASE_DEFAULT,
            "D_G": D_G_DEFAULT,
            "D_I": D_I_DEFAULT,
            "D_pq_default": D_PQ_DEFAULT,
            "N0_cutoff": N0,
            "K_min": K_min,
        },
        "summary_metrics": {
            "c_new_num": c_new.numerator,
            "c_new_den": c_new.denominator,
            "c_new_float": float(c_new),
            "worst_leaf_index": worst_leaf_index,
            "worst_leaf_exact_num": worst_ratio_exact.numerator,
            "worst_leaf_exact_den": worst_ratio_exact.denominator,
            "worst_leaf_exact_float": worst_leaf_exact_float,
            "worst_leaf_asymptotic_float": final_leaves[worst_leaf_index]["ratio_asymptotic_float"],
            "N0_cutoff": N0,
            "K_min": K_min,
            "d_large_num": d_large.numerator,
            "d_large_den": d_large.denominator,
            "d_large_float": float(d_large),
            "max_leaf_paired_d_req_float": float(max_d_req),
            "d_unif_int": d_unif_int,
            "K_join": K_join,
            "num_leaves": num_leaves,
            "num_psd_leaves": num_psd_leaves,
            "total_psd_3x3_blocks": total_psd_blocks,
            "zero_leading_pivot_psd_blocks_certified": zero_pivot_blocks,
            "tree_stats": t_stats,
            "used_harmonics": used_harmonics_list,
        },
        "intermediate_bridge": {
            "bridge_cert_path": BRIDGE_CERT_PATH.relative_to(REPO_ROOT).as_posix(),
            "c_mid_num": c_mid.numerator,
            "c_mid_den": c_mid.denominator,
            "c_mid_float": float(c_mid),
            "d_mid_num": d_mid.numerator,
            "d_mid_den": d_mid.denominator,
            "d_mid_float": float(d_mid),
            "K_join": K_join,
            "d_unif_int": d_unif_int,
        },
        "envelope_cert": env_data,
        "laplace_table": i_table,
        "tree_ast": tree_ast,
        "leaves": final_leaves,
    }

    OUT_CERT_PATH.write_text(json.dumps(certificate_payload, indent=2) + "\n")
    size_mb = OUT_CERT_PATH.stat().st_size / (1024.0 * 1024.0)

    print("=" * 96)
    print("NEXT-GENERATION PRODUCTION CERTIFICATE GENERATED SUCCESSFULLY")
    print("=" * 96)
    print(f"  Certificate path       : {OUT_CERT_PATH} ({size_mb:.2f} MB)")
    print(f"  Period P / Horizon R   : P = {P}, R = {R}, deg_E = {deg_E}")
    print(f"  Tilt                   : lambda = {lam_rat} ({lam_float}), rho_n = ({M_tilt}n - {p_tilt})/({M_tilt}n + {p_tilt})")
    print(f"  Leaves / PSD Leaves    : {num_leaves} leaves ({num_psd_leaves} PSD leaves, {total_psd_blocks} exact LDL^T blocks, {zero_pivot_blocks} zero-pivot)")
    print(f"  Worst Leaf (finite N0) : leaf_{worst_leaf_index} -> {worst_leaf_exact_float:.9f} (asymptotic: {final_leaves[worst_leaf_index]['ratio_asymptotic_float']:.9f})")
    meta = certificate_payload["metadata"]
    print(f"  Certified record c_new : {meta['new_record_c']}")
    print(f"  vs certified 0.432333  : {meta['improvement_delta_c_vs_certified']:+.6f}")
    print(f"  vs unrounded estimate  : {meta['improvement_delta_c_vs_unrounded_approx']:+.9f} (baseline ≈ {meta['previous_unrounded_c_approx']})")
    print(f"  Reciprocal floor       : {meta['new_gamma_star_lower_bound']:.8f}")
    print(f"  Cutoff N0 & K_min      : N0 = {N0:,}, K_min = {K_min}")
    print(f"  Large-n linear d_large : {d_large.numerator} / {d_large.denominator} = {float(d_large):.4f} (max leaf d_req = {float(max_d_req):.4f})")
    print(f"  Uniform all-k d_unif   : {d_unif_int} (K_join = {K_join}, bridged with c_mid = {c_mid}, d_mid = {d_mid})")
    print(f"  Total elapsed time     : {time.perf_counter() - t_global:.2f}s")
    print("=" * 96)


if __name__ == "__main__":
    main()

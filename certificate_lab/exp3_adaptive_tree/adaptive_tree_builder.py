"""Production adaptive Pythagorean phase-cone tree builder with explicit Lean AST and unified parallel batch solver."""

from __future__ import annotations

import heapq
import math
import multiprocessing as mp
import os
import time
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple

import numpy as np

from leaf_engine import (
    ClarabelExactLeafSolver,
    ConeType,
    PersistentWarmHighsLeafSolver,
)
from pythagorean_rays import (
    PythagoreanRayDictionary,
    Ray,
    cone_angle_width,
    make_split4_cones,
)


@dataclass
class TreeNode:
    """Explicit Lean-compatible phase-cone decision tree node."""

    kind: str  # 'leaf' | 'split4' | 'split4_rot' | 'bisect'
    cones: List[ConeType]
    lambda_lp: float = 0.0
    lambda_socp: Optional[float] = None
    lambda_psd3w: Optional[float] = None
    split_r: Optional[int] = None  # 1-based harmonic index r in {1..R}
    bisect_ray: Optional[Ray] = None  # (mx, my, md) for kind == 'bisect'
    children: List["TreeNode"] = field(default_factory=list)

    def collect_leaves(self) -> List["TreeNode"]:
        if self.kind == "leaf":
            return [self]
        out: List[TreeNode] = []
        for ch in self.children:
            out.extend(ch.collect_leaves())
        return out

    def tree_stats(self) -> Dict[str, int]:
        n_s4 = 0
        n_s4_rot = 0
        n_bis = 0
        max_depth = 0
        max_d = 1

        def walk(node: TreeNode, depth: int) -> None:
            nonlocal n_s4, n_s4_rot, n_bis, max_depth, max_d
            if node.kind == "leaf":
                if depth > max_depth:
                    max_depth = depth
                for c in node.cones:
                    if c is not None:
                        max_d = max(max_d, c[2], c[5])
                return
            if node.kind == "split4":
                n_s4 += 1
            elif node.kind == "split4_rot":
                n_s4_rot += 1
            elif node.kind == "bisect":
                n_bis += 1
                if node.bisect_ray is not None:
                    max_d = max(max_d, node.bisect_ray[2])
            for ch in node.children:
                walk(ch, depth + 1)

        walk(self, 0)
        return {
            "num_leaves": len(self.collect_leaves()),
            "num_split4": n_s4,
            "num_split4_rot": n_s4_rot,
            "num_bisect": n_bis,
            "max_tree_depth": max_depth,
            "max_pythagorean_hypotenuse_d": max_d,
        }


_SOLVER: Optional[PersistentWarmHighsLeafSolver] = None
_CLAR_SOCP: Optional[ClarabelExactLeafSolver] = None
_CLAR_PSD: Optional[ClarabelExactLeafSolver] = None


def _init_tree_worker(P: int, R: int, lam: float, e_trig: Optional[Dict]) -> None:
    os.environ["OMP_NUM_THREADS"] = "1"
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
    global _SOLVER
    _SOLVER = PersistentWarmHighsLeafSolver(
        P=P,
        R=R,
        lam=lam,
        n_grid_K=max(120, 3 * R),
        n_grid_G=max(240, 6 * R),
        n_poly=28,
        inscribed_polygon=True,
        e_trig=e_trig,
    )


def _solve_task_worker(task: Tuple[List[ConeType], bool]) -> Tuple[float, Optional[Dict]]:
    """Solve leaf; compute full dual diagnostics only when `need_diag` is True (saves time on lookahead-only tasks)."""
    assert _SOLVER is not None
    cones, need_diag = task
    solver = _SOLVER
    res = solver.solve_leaf(cones, verify_continuous=False, return_duals=need_diag)
    lam_val = float(res["lambda"])
    if not need_diag:
        return lam_val, None

    pi_K = res["pi_K"]
    pi_G = res["pi_G"]
    R = solver.R

    hat_pi_K = pi_K @ solver.cos_K
    sigma_mass_rho = float(np.sum(pi_G))
    xi = solver.I_re + (pi_G @ solver.cos_G)
    eta = solver.I_im + (pi_G @ solver.sin_G)
    mod_Z_half = np.hypot(xi, eta)

    wp = res["wp"]
    unconed_wp_loss = np.zeros(R, dtype=np.float64)
    unconed_adv_gap = np.zeros(R, dtype=np.float64)
    unconed_prox_score = np.zeros(R, dtype=np.float64)
    bisect_gain_est = np.zeros(R, dtype=np.float64)

    for r_idx in range(R):
        c = cones[r_idx]
        if c is None:
            if wp[r_idx] > 1e-9:
                unconed_wp_loss[r_idx] = 2.0 * wp[r_idx] * (
                    2.0 * solver.I_abs[r_idx] + sigma_mass_rho + max(0.0, solver.I_abs[r_idx] - mod_Z_half[r_idx])
                )
            gap = max(0.0, hat_pi_K[r_idx] - mod_Z_half[r_idx])
            unconed_adv_gap[r_idx] = gap
            ceil_slack = max(0.015, (solver.I_abs[r_idx] + sigma_mass_rho) - hat_pi_K[r_idx])
            unconed_prox_score[r_idx] = (
                hat_pi_K[r_idx] * (gap + 0.20 * min(hat_pi_K[r_idx], solver.I_abs[r_idx])) / ceil_slack
            )
        else:
            dtheta = cone_angle_width(c)
            one_minus_cos = 1.0 - math.cos(0.5 * dtheta)
            sec_excess = max(0.0, math.hypot(res["a"][r_idx], res["b"][r_idx]) - 2.0 * wp[r_idx])
            bisect_gain_est[r_idx] = (
                2.0 * max(wp[r_idx], 1e-5) * one_minus_cos * max(hat_pi_K[r_idx], 1e-4)
                + 0.5 * sec_excess * max(mod_Z_half[r_idx], 1e-4)
            )

    diag = {
        "sigma_mass_rho": sigma_mass_rho,
        "unconed_wp_loss": unconed_wp_loss,
        "unconed_adv_gap": unconed_adv_gap,
        "unconed_prox_score": unconed_prox_score,
        "bisect_gain_est": bisect_gain_est,
    }
    return lam_val, diag


def _init_clarabel_worker(P: int, R: int, lam: float, e_trig: Optional[Dict]) -> None:
    os.environ["OMP_NUM_THREADS"] = "1"
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
    global _CLAR_SOCP, _CLAR_PSD
    _CLAR_SOCP = ClarabelExactLeafSolver(P=P, R=R, lam=lam, use_psd3w=False, e_trig=e_trig)
    _CLAR_PSD = ClarabelExactLeafSolver(P=P, R=R, lam=lam, use_psd3w=True, e_trig=e_trig)


def _eval_clarabel_socp_worker(cones: List[ConeType]) -> float:
    assert _CLAR_SOCP is not None
    return float(_CLAR_SOCP.solve_leaf(cones, verify_continuous=True)["lambda"])


def _eval_clarabel_psd_worker(cones: List[ConeType]) -> float:
    assert _CLAR_PSD is not None
    return float(_CLAR_PSD.solve_leaf(cones, verify_continuous=True)["lambda"])


def build_adaptive_tree(
    P: int,
    R: int,
    lam: float,
    max_leaves: int,
    pdict: PythagoreanRayDictionary,
    multiples_only: bool = False,
    max_cand_unconed: int = 6,
    max_cand_bisect: int = 10,
    e_trig: Optional[Dict] = None,
    n_workers: int = 10,
    checkpoints: Tuple[int, ...] = (1, 16, 32, 64, 128, 200, 256, 400, 600, 650, 700, 750),
) -> Dict:
    """Build an explicit adaptive Pythagorean phase-cone tree up to `max_leaves` with single-batch parallel solves."""
    t_start = time.perf_counter()
    q4_std = make_split4_cones(rotated=False)
    q4_rot = make_split4_cones(rotated=True)

    ctx = mp.get_context("fork")
    checkpoint_snapshots: Dict[int, List[List[ConeType]]] = {}
    lp_curve: Dict[int, float] = {}

    with ctx.Pool(processes=n_workers, initializer=_init_tree_worker, initargs=(P, R, lam, e_trig)) as pool:
        root_cones: List[ConeType] = [None] * R
        root_lam, root_diag = pool.map(_solve_task_worker, [(root_cones, True)])[0]
        assert root_diag is not None
        root_node = TreeNode(kind="leaf", cones=root_cones, lambda_lp=root_lam)

        uid = 0
        heap = [(-root_lam, uid, root_node, root_diag)]
        uid += 1

        if 1 in checkpoints:
            lp_curve[1] = root_lam
            checkpoint_snapshots[1] = [list(root_cones)]

        while len(heap) < max_leaves:
            neg_lam, _, b_node, b_diag = heapq.heappop(heap)
            parent_lam = -neg_lam
            b_cones = b_node.cones

            wp_loss = b_diag["unconed_wp_loss"].copy()
            adv_gap = b_diag["unconed_adv_gap"].copy()
            prox_sc = b_diag["unconed_prox_score"].copy()
            if multiples_only:
                for r_idx in range(R):
                    if (r_idx + 1) % P != 0:
                        wp_loss[r_idx] = 0.0
                        adv_gap[r_idx] = 0.0
                        prox_sc[r_idx] = 0.0

            # Guaranteed round-robin diverse unconed candidate slots across:
            # 1) active unconed wp_loss, 2) adversary modulus gap, 3) amplitude-weighted proximity (captures r=5, 7, 11)
            n_active_cones_on_leaf = sum(1 for c in b_cones if c is not None)
            if n_active_cones_on_leaf <= 2:
                eff_max_unconed = max_cand_unconed
                min_gap_open = 1e-4
            elif n_active_cones_on_leaf <= 4:
                eff_max_unconed = min(max_cand_unconed, 4)
                min_gap_open = 3e-4
            elif n_active_cones_on_leaf <= 6:
                eff_max_unconed = min(max_cand_unconed, 2)
                min_gap_open = 1.5e-3
            elif n_active_cones_on_leaf <= 8:
                eff_max_unconed = 1
                min_gap_open = 4e-3
            else:
                eff_max_unconed = 0
                min_gap_open = 1.0
            unconed_cands: List[int] = []
            if eff_max_unconed > 0 and len(heap) + 4 <= max_leaves:
                by_wp = sorted(
                    [r for r in range(R) if b_cones[r] is None and wp_loss[r] > max(1e-7, 0.2 * min_gap_open)],
                    key=lambda r: wp_loss[r],
                    reverse=True,
                )
                by_gap = sorted(
                    [r for r in range(R) if b_cones[r] is None and adv_gap[r] > min_gap_open],
                    key=lambda r: adv_gap[r],
                    reverse=True,
                )
                by_prox = sorted(
                    [r for r in range(R) if b_cones[r] is None and prox_sc[r] > max(1e-5, 0.2 * min_gap_open)],
                    key=lambda r: prox_sc[r],
                    reverse=True,
                )
                pools = [by_wp, by_gap, by_prox]
                ptrs = [0, 0, 0]
                while len(unconed_cands) < eff_max_unconed:
                    added_any = False
                    for p_idx, plist in enumerate(pools):
                        while ptrs[p_idx] < len(plist) and plist[ptrs[p_idx]] in unconed_cands:
                            ptrs[p_idx] += 1
                        if ptrs[p_idx] < len(plist) and len(unconed_cands) < eff_max_unconed:
                            unconed_cands.append(plist[ptrs[p_idx]])
                            ptrs[p_idx] += 1
                            added_any = True
                    if not added_any:
                        break

            bisect_scores = b_diag["bisect_gain_est"]
            active_coned = [
                r
                for r in range(R)
                if b_cones[r] is not None and bisect_scores[r] > 1e-12 and cone_angle_width(b_cones[r]) >= 0.010  # type: ignore
            ]
            active_coned.sort(key=lambda r: bisect_scores[r], reverse=True)
            bisect_cands = active_coned[:max_cand_bisect]

            if not unconed_cands and not bisect_cands:
                heapq.heappush(heap, (-parent_lam, uid, b_node, b_diag))
                break

            # Stage 1 parallel batch: all direct child candidates (with dual diagnostics)
            batch_tasks: List[Tuple[List[ConeType], bool]] = []
            bisect_meta = []
            for r_idx in bisect_cands:
                mid_ray, lc, rc = pdict.snap_bisector(b_cones[r_idx])  # type: ignore
                c_l = list(b_cones); c_l[r_idx] = lc
                c_r = list(b_cones); c_r[r_idx] = rc
                idx_s = len(batch_tasks)
                batch_tasks.extend([(c_l, True), (c_r, True)])
                bisect_meta.append((r_idx, mid_ray, [c_l, c_r], idx_s))

            split4_meta = []
            for r_idx in unconed_cands:
                for rot_flag, q4 in ((False, q4_std), (True, q4_rot)):
                    idx_s = len(batch_tasks)
                    q_cones = []
                    for qc in q4:
                        c_q = list(b_cones); c_q[r_idx] = qc
                        batch_tasks.append((c_q, True))
                        q_cones.append(c_q)
                    split4_meta.append((r_idx, rot_flag, q4, q_cones, idx_s))

            results = pool.map(_solve_task_worker, batch_tasks)

            floor_tie = max(0.420, parent_lam - 0.0025)
            prune_thresh = min(0.4215, parent_lam - 0.004)

            def clamped_mean(vals: List[float]) -> float:
                return sum(max(floor_tie, v) for v in vals) / len(vals)

            # Stage 2 parallel batch: run 2-level bisection lookahead ONLY on the top 4 (r_idx, rot_flag) pairs
            ranked_s4 = sorted(
                range(len(split4_meta)),
                key=lambda i: clamped_mean([results[split4_meta[i][4] + q][0] for q in range(4)]),
            )[:4]
            ranked_s4_set = set(ranked_s4)

            lookahead_tasks: List[Tuple[List[ConeType], bool]] = []
            lookahead_offsets: Dict[int, Tuple[List[int], int]] = {}
            for s4_i in ranked_s4:
                r_idx, rot_flag, q4, q_cones, idx_s = split4_meta[s4_i]
                l4 = [results[idx_s + q][0] for q in range(4)]
                order_q = sorted(range(4), key=lambda q: l4[q], reverse=True)
                q0, q1 = order_q[0], order_q[1]
                off = len(lookahead_tasks)
                _, q0_lc, q0_rc = pdict.snap_bisector(q4[q0])
                _, q1_lc, q1_rc = pdict.snap_bisector(q4[q1])
                _, q0_ll, q0_lr = pdict.snap_bisector(q0_lc)
                _, q0_rl, q0_rr = pdict.snap_bisector(q0_rc)
                for sub_c in (q0_lc, q0_rc, q1_lc, q1_rc, q0_ll, q0_lr, q0_rl, q0_rr):
                    c_sub = list(b_cones); c_sub[r_idx] = sub_c
                    lookahead_tasks.append((c_sub, False))
                lookahead_offsets[s4_i] = (order_q, off)

            lookahead_res = pool.map(_solve_task_worker, lookahead_tasks) if lookahead_tasks else []

            def active_branch_cost(vals: List[float], max_drop: float) -> float:
                if max_drop <= 1e-6:
                    return max(1.0, float(len(vals) - 1))
                # Active children (> prune_thresh) pay full leaf cost 1.0; terminal pruned children (<= 0.4215) pay 0.40
                w_sum = sum(0.40 if v <= prune_thresh else 1.0 for v in vals)
                return max(0.60, w_sum - 1.0)

            def score_drop(eff_max: float, vals: List[float]) -> float:
                max_drop = parent_lam - eff_max
                mean_drop = parent_lam - clamped_mean(vals)
                tie_w = 0.055 if max_drop > 1e-6 else 0.002
                return (max_drop + tie_w * mean_drop) / active_branch_cost(vals, max_drop)

            options = []  # (rate_per_active_branch, kind_str, r_idx, bisect_ray, child_cones, child_res)
            for r_idx, mid_ray, c_pair, idx_s in bisect_meta:
                l1, d1 = results[idx_s]
                l2, d2 = results[idx_s + 1]
                rate = score_drop(max(l1, l2), [l1, l2])
                options.append((rate, "bisect", r_idx, mid_ray, c_pair, [(l1, d1), (l2, d2)]))

            for s4_i, (r_idx, rot_flag, q4, q_cones, idx_s) in enumerate(split4_meta):
                ch_res = [results[idx_s + q] for q in range(4)]
                l4 = [ch_res[q][0] for q in range(4)]
                rate = score_drop(max(l4), l4)

                if s4_i in ranked_s4_set:
                    order_q, off = lookahead_offsets[s4_i]
                    b0_l = lookahead_res[off + 0][0]
                    b0_r = lookahead_res[off + 1][0]
                    rem1 = [l4[q] for q in order_q[1:]]
                    vals_5 = [b0_l, b0_r] + rem1
                    if len(heap) + 5 <= max_leaves:
                        rate = max(rate, score_drop(max(vals_5), vals_5))
                    if len(heap) + 6 <= max_leaves:
                        b1_l = lookahead_res[off + 2][0]
                        b1_r = lookahead_res[off + 3][0]
                        rem2 = [l4[q] for q in order_q[2:]]
                        vals_6 = [b0_l, b0_r, b1_l, b1_r] + rem2
                        rate = max(rate, score_drop(max(vals_6), vals_6))

                        if b0_l >= b0_r:
                            vals_6_deep = [lookahead_res[off + 4][0], lookahead_res[off + 5][0], b0_r] + rem1
                        else:
                            vals_6_deep = [b0_l, lookahead_res[off + 6][0], lookahead_res[off + 7][0]] + rem1
                        rate = max(rate, score_drop(max(vals_6_deep), vals_6_deep))

                kind_str = "split4_rot" if rot_flag else "split4"
                options.append((rate, kind_str, r_idx, None, q_cones, ch_res))

            options.sort(key=lambda x: x[0], reverse=True)
            _, win_kind, win_r_idx, win_ray, win_cones, win_res = options[0]

            b_node.kind = win_kind
            b_node.split_r = win_r_idx + 1
            b_node.bisect_ray = win_ray
            b_node.children = []
            for c_ch, (ch_lam, ch_diag) in zip(win_cones, win_res):
                assert ch_diag is not None
                ch_node = TreeNode(kind="leaf", cones=c_ch, lambda_lp=ch_lam)
                b_node.children.append(ch_node)
                heapq.heappush(heap, (-ch_lam, uid, ch_node, ch_diag))
                uid += 1

            n_cur = len(heap)
            for cp in checkpoints:
                if cp not in lp_curve and n_cur >= cp:
                    lp_curve[cp] = -heap[0][0]
                    snap = [(-nl, list(nd.cones)) for nl, _, nd, _ in heap]
                    snap.sort(key=lambda x: x[0], reverse=True)
                    checkpoint_snapshots[cp] = [c for _, c in snap]

    dt_build = time.perf_counter() - t_start
    all_leaves = [nd for _, _, nd, _ in heap]
    all_leaves.sort(key=lambda nd: nd.lambda_lp, reverse=True)
    used_harmonics = sorted(
        {r_idx + 1 for nd in all_leaves for r_idx, c in enumerate(nd.cones) if c is not None}
    )

    return {
        "P": P,
        "R": R,
        "lam": lam,
        "build_time_sec": round(dt_build, 2),
        "tree_root": root_node,
        "tree_stats": root_node.tree_stats(),
        "lp_curve": lp_curve,
        "checkpoint_snapshots": checkpoint_snapshots,
        "used_harmonics": used_harmonics,
        "sorted_leaves": all_leaves,
    }


def evaluate_snapshot_rigorous(
    P: int,
    R: int,
    lam: float,
    leaves_cones_sorted_by_lp: List[List[ConeType]],
    e_trig: Optional[Dict] = None,
    top_k_psd3w: int = 12,
    max_psd3w_cap: int = 20,
    top_k_socp: Optional[int] = None,
    n_workers: int = 10,
) -> Dict[str, float]:
    """Rigorously evaluate max_i lambda_i across all leaves via fast full-tree Clarabel SOCP + frontier-exact PSD3W."""
    n_total = len(leaves_cones_sorted_by_lp)
    k_socp = n_total if top_k_socp is None else min(n_total, max(top_k_socp, top_k_psd3w))

    ctx = mp.get_context("fork")
    with ctx.Pool(processes=n_workers, initializer=_init_clarabel_worker, initargs=(P, R, lam, e_trig)) as pool:
        socp_vals = list(pool.map(_eval_clarabel_socp_worker, leaves_cones_sorted_by_lp[:k_socp]))
        order_socp = sorted(range(k_socp), key=lambda i: socp_vals[i], reverse=True)
        hybrid_vals = list(socp_vals)

        checked = 0
        n_active_psd = 0
        batch_sz = min(k_socp, max(1, top_k_psd3w))
        while checked < k_socp:
            cur_rem_max = socp_vals[order_socp[checked]]
            cur_psd_max = max(hybrid_vals[order_socp[i]] for i in range(checked)) if checked > 0 else float("inf")
            if checked > 0 and (cur_rem_max <= cur_psd_max or checked >= max_psd3w_cap):
                break
            end_i = min(k_socp, checked + batch_sz)
            batch_idx = order_socp[checked:end_i]
            psd_res = pool.map(_eval_clarabel_psd_worker, [leaves_cones_sorted_by_lp[i] for i in batch_idx])
            for idx_leaf, p_val in zip(batch_idx, psd_res):
                if p_val < hybrid_vals[idx_leaf] - 1e-6:
                    n_active_psd += 1
                hybrid_vals[idx_leaf] = min(hybrid_vals[idx_leaf], p_val)
            checked = end_i

    return {
        "num_leaves": n_total,
        "max_lambda_socp_rigorous": float(max(socp_vals)),
        "max_lambda_hybrid_psd3w_rigorous": float(max(hybrid_vals)),
        "num_psd3w_checked": checked,
        "num_psd3w_active_gain": n_active_psd,
    }

#!/usr/bin/env python3
"""Exact column-generation Clarabel SOCP + integer-interval verifier for Part A."""

from fractions import Fraction as Q
from math import factorial, gcd, isqrt
import json
import math
from pathlib import Path
import time
import numpy as np
import cvxpy as cp


BASE_P = [(17, 10, 577674), (9, 4, 11380), (47, 12, 156100), (71, 12, 78657),
          (95, 12, 32329), (10, 1, 9721), (71, 6, 1586)]
BASE_N = [(11, 20, 103497, 57500, 86054), (59, 40, 59839, -33244, 49754),
          (3, 2, 475537, -264194, 395394), (3, 1, 142006, 27703, 139277),
          (19, 6, 32123, 0, 32123), (59, 12, 111448, 32351, 106648),
          (83, 12, 44376, 16981, 40998), (7, 1, 8618, 1681, 8452),
          (9, 1, 17977, 2751, 17743), (133, 12, 4580, 0, 4580)]


def build_candidate_pool(max_mult: int = 13):
    allowed_q = [1, 2, 4, 6, 8, 10, 12, 20, 24, 40]
    seen = set()
    pool = []
    for q in allowed_q:
        for p in range(1, max_mult * q + 1):
            g = gcd(p, q)
            pr, qr = p // g, q // g
            if (pr, qr) not in seen:
                seen.add((pr, qr))
                pool.append((pr, qr))
    pool.sort(key=lambda x: x[0] / x[1])
    return pool


def solve_socp_subset(sub_pool, t_val: float, d_mid: float, D_mesh: int,
                      f_indices, g_indices, l1_reg: float = 0.0):
    """Solve exact Clarabel SOCP on a small subset of frequencies (e.g. L <= 80)."""
    L = len(sub_pool)
    thetas = np.array([math.pi * p / q for p, q in sub_pool], dtype=np.float64)
    theta_hi_sq = np.array([(22.0 * p / (7.0 * q)) ** 2 for p, q in sub_pool], dtype=np.float64)
    chord_vec = theta_hi_sq / (8.0 * (D_mesh ** 2))

    U_re = np.sin(thetas) / thetas
    U_im = (1.0 - np.cos(thetas)) / thetas
    U_abs = np.hypot(U_re, U_im)

    u_pts = np.array(f_indices, dtype=np.float64) / D_mesh
    y_pts = np.array(g_indices, dtype=np.float64) / D_mesh

    cos_F = np.cos(np.outer(u_pts, thetas))
    ang_G = np.outer(y_pts, thetas)
    Z_re = t_val * U_re[None, :] + (1.0 - t_val) * np.cos(ang_G)
    Z_im = t_val * U_im[None, :] + (1.0 - t_val) * np.sin(ang_G)
    Z_abs = np.hypot(Z_re, Z_im)

    k0 = max(2, int(math.ceil((2.0 * d_mid - 1.0) / (1.0 - t_val) - 1e-12)))
    while k0 > 1 and 0.5 * (k0 - 1) * k0 >= 0.5 * t_val * ((k0 - 1) ** 2) + d_mid * (k0 - 1):
        k0 -= 1
    N0_min = max(1, int(math.floor(0.5 * t_val * (k0 ** 2) + d_mid * k0)))
    slope_mult = (2.0 * d_mid - t_val) / (1.0 - t_val)

    a0 = cp.Variable()
    ap = cp.Variable(L, nonneg=True)
    an = cp.Variable(L, nonneg=True)
    rn = cp.Variable(L)
    vn = cp.Variable(L)
    eps = cp.Variable()

    W1 = cp.sum(ap + an)
    W2_hi = theta_hi_sq @ (ap + an)
    chord_term = chord_vec @ (ap + an)
    G1 = a0 + U_abs @ ap - (U_re @ rn + U_im @ vn)
    fk = slope_mult * G1 + W1 - a0 + W2_hi / (12.0 * N0_min * k0)

    c_F = (a0 + cos_F @ (ap - an) - chord_term >= eps)
    c_G = (a0 + Z_abs @ ap - (Z_re @ rn + Z_im @ vn) + (1.0 - t_val) * chord_term <= -eps)
    c_G1 = (G1 <= -0.01 * eps)
    c_fk = (fk <= -10.0 * eps)
    c_eq = (a0 + W1 == 2.0)
    soc_list = [cp.SOC(an[m], cp.hstack([rn[m], vn[m]])) for m in range(L)]

    prob = cp.Problem(cp.Maximize(eps - l1_reg * W1), [c_eq, c_F, c_G, c_G1, c_fk] + soc_list)
    prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-11, tol_gap_rel=1e-11, tol_feas=1e-11, time_limit=15.0)
    return {
        "status": prob.status,
        "eps": float(eps.value),
        "a0": float(a0.value),
        "ap": np.array(ap.value, dtype=np.float64),
        "an": np.array(an.value, dtype=np.float64),
        "rn": np.array(rn.value, dtype=np.float64),
        "vn": np.array(vn.value, dtype=np.float64),
        "dual_eq": float(c_eq.dual_value),
        "dual_F": np.array(c_F.dual_value, dtype=np.float64),
        "dual_G": np.array(c_G.dual_value, dtype=np.float64),
        "dual_G1": float(c_G1.dual_value),
        "dual_fk": float(c_fk.dual_value),
        "k0": k0,
        "N0_min": N0_min,
        "slope_mult": slope_mult,
    }


def solve_full_pool_colgen(pool, t_val: float, d_mid: float = 2.0, D_mesh: int = 2048):
    """Exact column-generation + grid-refinement Clarabel SOCP over all 728 frequencies."""
    L_all = len(pool)
    thetas_all = np.array([math.pi * p / q for p, q in pool], dtype=np.float64)
    theta_hi_sq_all = np.array([(22.0 * p / (7.0 * q)) ** 2 for p, q in pool], dtype=np.float64)
    chord_all = theta_hi_sq_all / (8.0 * (D_mesh ** 2))
    U_re_all = np.sin(thetas_all) / thetas_all
    U_im_all = (1.0 - np.cos(thetas_all)) / thetas_all
    U_abs_all = np.hypot(U_re_all, U_im_all)

    u_full = np.arange(D_mesh + 1, dtype=np.float64) / D_mesh
    y_full = np.arange(2 * D_mesh + 1, dtype=np.float64) / D_mesh

    # Initial frequency subset: Eriksson's 17 + evenly spaced rational multiples
    base_set = {(p, q) for p, q, *_ in BASE_P + BASE_N}
    active_freq_idx = sorted(
        {i for i, pq in enumerate(pool) if pq in base_set}
        | set(range(0, L_all, max(1, L_all // 35)))
    )

    f_idx = sorted(set(range(0, D_mesh + 1, D_mesh // 128)) | {D_mesh})
    g_idx = sorted(set(range(0, 2 * D_mesh + 1, (2 * D_mesh) // 256)) | {2 * D_mesh})

    sol = None
    for round_id in range(6):
        sub_pool = [pool[i] for i in active_freq_idx]
        sol = solve_socp_subset(sub_pool, t_val, d_mid, D_mesh, f_idx, g_idx)

        # Price all 728 columns using dual multipliers.
        # Lagrangian for maximization:
        # L = eps + lam_eq * (2 - a0 - sum(ap + an))
        #     + mu_F^T (a0 + cos_F (ap - an) - chord*(ap+an) - eps)
        #     + mu_G^T (-a0 - Z_abs ap + Z_re rn + Z_im vn - (1-t)*chord*(ap+an) - eps)
        #     + mu_G1 * (-a0 - U_abs ap + U_re rn + U_im vn - 0.01*eps)
        #     + mu_fk * (-slope*G1 - W1 + a0 - W2/(12 N0 k0) - 10*eps)
        mu_F = sol["dual_F"]
        mu_G = sol["dual_G"]
        mu_G1 = sol["dual_G1"]
        mu_fk = sol["dual_fk"]
        # Note CVXPY dual sign for a0 + W1 == 2: check gradient wrt a0 == 0:
        # dL/da0 = -lam_eq + sum(mu_F) - sum(mu_G) - mu_G1 - (slope - 1)*mu_fk == 0
        slope = sol["slope_mult"]
        lam_eq = float(np.sum(mu_F) - np.sum(mu_G) - mu_G1 - (slope - 1.0) * mu_fk)

        u_sub = np.array(f_idx, dtype=np.float64) / D_mesh
        y_sub = np.array(g_idx, dtype=np.float64) / D_mesh
        cos_F_sub_all = np.cos(np.outer(u_sub, thetas_all))
        ang_G_sub_all = np.outer(y_sub, thetas_all)
        Z_re_sub_all = t_val * U_re_all[None, :] + (1.0 - t_val) * np.cos(ang_G_sub_all)
        Z_im_sub_all = t_val * U_im_all[None, :] + (1.0 - t_val) * np.sin(ang_G_sub_all)
        Z_abs_sub_all = np.hypot(Z_re_sub_all, Z_im_sub_all)

        fk_w_all = 1.0 + theta_hi_sq_all / (12.0 * sol["N0_min"] * sol["k0"])

        # Reduced gradient for ap_m >= 0:
        rc_pos = (
            -lam_eq
            + (mu_F @ cos_F_sub_all)
            - float(np.sum(mu_F)) * chord_all
            - (mu_G @ Z_abs_sub_all)
            - float(np.sum(mu_G)) * (1.0 - t_val) * chord_all
            - (mu_G1 + slope * mu_fk) * U_abs_all
            - mu_fk * fk_w_all
        )

        # Reduced gradient for (an_m, rn_m, vn_m) with ||(rn, vn)|| <= an:
        vec_re = (mu_G @ Z_re_sub_all) + (mu_G1 + slope * mu_fk) * U_re_all
        vec_im = (mu_G @ Z_im_sub_all) + (mu_G1 + slope * mu_fk) * U_im_all
        rc_neg = (
            -lam_eq
            - (mu_F @ cos_F_sub_all)
            - float(np.sum(mu_F)) * chord_all
            - float(np.sum(mu_G)) * (1.0 - t_val) * chord_all
            - mu_fk * fk_w_all
            + np.hypot(vec_re, vec_im)
        )

        best_rc = np.maximum(rc_pos, rc_neg)
        cur_set = set(active_freq_idx)
        cand_cols = [int(i) for i in np.argsort(-best_rc) if best_rc[i] > 1e-8 and int(i) not in cur_set][:15]

        # Check full D_mesh grid violations on current sub_pool
        sub_thetas = thetas_all[active_freq_idx]
        sub_chord = chord_all[active_freq_idx]
        sub_U_re = U_re_all[active_freq_idx]
        sub_U_im = U_im_all[active_freq_idx]

        ap_v, an_v, rn_v, vn_v = sol["ap"], sol["an"], sol["rn"], sol["vn"]
        # Enforce strict Euclidean feasibility
        norms = np.hypot(rn_v, vn_v)
        sc = np.minimum(1.0, np.divide(an_v, np.maximum(norms, 1e-30)))
        rn_v = rn_v * sc
        vn_v = vn_v * sc

        c_term = float(sub_chord @ (ap_v + an_v))
        F_full = sol["a0"] + np.cos(np.outer(u_full, sub_thetas)) @ (ap_v - an_v) - c_term
        ang_full = np.outer(y_full, sub_thetas)
        Zr_f = t_val * sub_U_re[None, :] + (1.0 - t_val) * np.cos(ang_full)
        Zi_f = t_val * sub_U_im[None, :] + (1.0 - t_val) * np.sin(ang_full)
        G_full = sol["a0"] + np.hypot(Zr_f, Zi_f) @ ap_v - (Zr_f @ rn_v + Zi_f @ vn_v) + (1.0 - t_val) * c_term

        f_cur = set(f_idx)
        g_cur = set(g_idx)
        bad_f = [int(i) for i in np.argsort(F_full)[:15] if F_full[i] < sol["eps"] - 1e-8 and int(i) not in f_cur]
        bad_g = [int(i) for i in np.argsort(-G_full)[:20] if -G_full[i] < sol["eps"] - 1e-8 and int(i) not in g_cur]

        true_eps = min(float(np.min(F_full)), float(np.min(-G_full)))
        sol["true_eps"] = true_eps
        sol["active_freq_idx"] = active_freq_idx

        if not cand_cols and not bad_f and not bad_g:
            break
        active_freq_idx = sorted(cur_set | set(cand_cols))
        f_idx = sorted(f_cur | set(bad_f))
        g_idx = sorted(g_cur | set(bad_g))

        # Prune dead frequencies (< 1e-9) every 2 rounds if active_freq_idx > 75
        if len(active_freq_idx) > 75 and round_id < 4:
            keep = {active_freq_idx[m] for m in range(len(sub_pool)) if (ap_v[m] + an_v[m]) > 1e-7}
            active_freq_idx = sorted(keep | set(cand_cols) | {i for i, pq in enumerate(pool) if pq in base_set})

    return sol, f_idx, g_idx


def exact_integer_verify(P_list, N_list, a0_int: int, M_scale: int, t_frac: Q, d_mid_frac: Q, D_mesh: int = 2048):
    """Run the exact integer-interval proof verification modeled 1-for-1 on verify_eriksson.py."""
    S = 10 ** 18
    PI = 3141592653589793238

    assert all(a > 0 for _, _, a in P_list)
    assert all(a > 0 and r * r + v * v <= a * a for _, _, a, r, v in N_list)

    W1 = Q(sum(a for _, _, a, *_ in P_list + N_list), M_scale)
    W2hi = sum(Q(a, M_scale) * Q(22 * p, 7 * q) ** 2 for p, q, a, *_ in P_list + N_list)
    W2_cap = int(W2hi) + 1
    assert W2hi < W2_cap

    def trig(p, q):
        p = (p + q) % (2 * q) - q
        x = PI * p // q
        term = c = S
        s = 0
        for j in range(1, 45):
            term = term * x // (j * S)
            if j % 2:
                s += -term if j % 4 == 3 else term
            else:
                c += -term if j % 4 == 2 else term
        return (c - 1000, c + 1000), (s - 1000, s + 1000)

    def quotient(u, p, q):
        return (min(v * S * q // (b * p) for v in u for b in (PI, PI + 1)),
                -min(-v * S * q // (b * p) for v in u for b in (PI, PI + 1)))

    def uniform(p, q):
        c, s = trig(p, q)
        return quotient(s, p, q), quotient((S - c[1], S - c[0]), p, q)

    U = {(p, q): uniform(p, q) for p, q, *_ in P_list + N_list}

    def mix(u, v, h):
        a, b = h.numerator, h.denominator
        return ((u[0] * a + v[0] * (b - a)) // b, -((-u[1] * a - v[1] * (b - a)) // b))

    def G_upper(i, D, h):
        hi = a0_int * S
        for p, q, a, *phase in P_list + N_list:
            c, s = trig(p * i, q * D)
            ur, ui = U[p, q]
            x, y = mix(ur, c, h), mix(ui, s, h)
            if phase:
                r, v = phase
                hi -= min(r * x[0], r * x[1]) + min(v * y[0], v * y[1])
            else:
                hi += a * (isqrt(max(l * l for l in x) + max(l * l for l in y)) + 1)
        return hi

    def F_lower(i, D):
        return (a0_int * S
                + sum(a * trig(p * i, q * D)[0][0] for p, q, a in P_list)
                - sum(a * trig(p * i, q * D)[0][1] for p, q, a, *_ in N_list))

    Fmin = Q(min(F_lower(i, D_mesh) for i in range(D_mesh + 1)), M_scale * S) - Q(W2_cap, 8 * D_mesh * D_mesh)
    Gmax = Q(max(G_upper(i, D_mesh, t_frac) for i in range(2 * D_mesh + 1)), M_scale * S) + (1 - t_frac) * Q(W2_cap, 8 * D_mesh * D_mesh)
    G1 = Q(G_upper(0, 1, Q(1)), M_scale * S)

    # Choose exact rational alpha_slope < -G1 / (1 - t_frac)
    if G1 >= 0:
        return {"passed": False, "Fmin": float(Fmin), "Gmax": float(Gmax), "G1": float(G1)}
    alpha_exact = (-G1) / (1 - t_frac)
    # Round alpha_slope down slightly to a clean 4-digit rational
    alpha_num = int((alpha_exact * 10000) // 1) - 1
    alpha_slope = Q(alpha_num, 10000)
    assert alpha_slope > 0 and G1 < -alpha_slope * (1 - t_frac)

    # Find smallest k0 >= 1 such that counting covers 1 <= k < k0
    k0 = 1
    while Q(k0 * (k0 + 1), 2) < t_frac * k0 * k0 / 2 + d_mid_frac * k0:
        k0 += 1
    N_cut = int((t_frac * k0 * k0 / 2 + d_mid_frac * k0) // 1)
    assert t_frac * k0 * k0 / 2 + d_mid_frac * k0 >= N_cut

    fk_lhs = -alpha_slope * (2 * d_mid_frac - t_frac) + W1 - Q(a0_int, M_scale) + Q(W2_cap, 12 * N_cut * k0)
    passed = (Fmin > 0) and (Gmax < 0) and (G1 < -alpha_slope * (1 - t_frac)) and (fk_lhs < 0)
    return {
        "passed": passed,
        "Fmin_1e9": int(Fmin * 10 ** 9 // 1),
        "Gmax_1e9": int(-((-Gmax * 10 ** 9) // 1)),
        "G1_1e9": int(-((-G1 * 10 ** 9) // 1)),
        "Fmin_float": float(Fmin),
        "Gmax_float": float(Gmax),
        "G1_float": float(G1),
        "alpha_slope_num": alpha_num,
        "alpha_slope_den": 10000,
        "W1_num": W1.numerator,
        "W1_den": W1.denominator,
        "W2_cap": W2_cap,
        "k0": k0,
        "N_cut": N_cut,
        "fk_lhs_float": float(fk_lhs),
    }


def quantize_and_sparsify(pool, sol, f_idx, g_idx, t_frac: Q, d_mid_frac: Q,
                          max_freqs: int = 24, D_mesh: int = 2048, M_scale: int = 10 ** 6):
    """Prune to <= max_freqs frequencies, re-solve exact Clarabel SOCP, quantize to M_scale, and verify."""
    act_idx = sol["active_freq_idx"]
    weights = sol["ap"] + sol["an"]
    order = np.argsort(-weights)
    chosen_local = [int(i) for i in order if weights[i] > 1e-6][:max_freqs]
    sub_pool = [pool[act_idx[i]] for i in chosen_local]

    t_val = float(t_frac)
    d_mid = float(d_mid_frac)

    # Polish on chosen <= 24 frequencies with 2 rounds of full D_mesh grid refinement
    f_cur = list(f_idx)
    g_cur = list(g_idx)
    u_full = np.arange(D_mesh + 1, dtype=np.float64) / D_mesh
    y_full = np.arange(2 * D_mesh + 1, dtype=np.float64) / D_mesh
    sub_thetas = np.array([math.pi * p / q for p, q in sub_pool], dtype=np.float64)
    sub_chord = np.array([(22.0 * p / (7.0 * q)) ** 2 for p, q in sub_pool], dtype=np.float64) / (8.0 * D_mesh * D_mesh)
    sub_Ur = np.sin(sub_thetas) / sub_thetas
    sub_Ui = (1.0 - np.cos(sub_thetas)) / sub_thetas

    for _ in range(3):
        s24 = solve_socp_subset(sub_pool, t_val, d_mid, D_mesh, f_cur, g_cur)
        ap_v, an_v, rn_v, vn_v = s24["ap"], s24["an"], s24["rn"], s24["vn"]
        norms = np.hypot(rn_v, vn_v)
        sc = np.minimum(1.0, np.divide(an_v, np.maximum(norms, 1e-30)))
        rn_v, vn_v = rn_v * sc, vn_v * sc
        ct = float(sub_chord @ (ap_v + an_v))
        Ff = s24["a0"] + np.cos(np.outer(u_full, sub_thetas)) @ (ap_v - an_v) - ct
        ang = np.outer(y_full, sub_thetas)
        Zr = t_val * sub_Ur[None, :] + (1.0 - t_val) * np.cos(ang)
        Zi = t_val * sub_Ui[None, :] + (1.0 - t_val) * np.sin(ang)
        Gf = s24["a0"] + np.hypot(Zr, Zi) @ ap_v - (Zr @ rn_v + Zi @ vn_v) + (1.0 - t_val) * ct
        bf = [int(i) for i in np.argsort(Ff)[:15] if int(i) not in set(f_cur)]
        bg = [int(i) for i in np.argsort(-Gf)[:20] if int(i) not in set(g_cur)]
        f_cur = sorted(set(f_cur) | set(bf))
        g_cur = sorted(set(g_cur) | set(bg))

    # Quantize to integers scaled by M_scale
    a0_int = int(round(s24["a0"] * M_scale))
    P_list = []
    N_list = []
    for (p, q), ap_m, an_m, rn_m, vn_m in zip(sub_pool, s24["ap"], s24["an"], s24["rn"], s24["vn"]):
        if ap_m >= an_m:
            net = ap_m - an_m
            ai = int(round(net * M_scale))
            if ai > 0:
                P_list.append((p, q, ai))
        else:
            # Pure negative frequency (or an_m > ap_m)
            ai = int(round(an_m * M_scale))
            if ai <= 0:
                continue
            ri = int(round(rn_m * M_scale))
            vi = int(round(vn_m * M_scale))
            while ri * ri + vi * vi > ai * ai:
                if abs(ri) >= abs(vi) and ri != 0:
                    ri -= 1 if ri > 0 else -1
                elif vi != 0:
                    vi -= 1 if vi > 0 else -1
            N_list.append((p, q, ai, ri, vi))

    return P_list, N_list, a0_int, float(np.min(Ff)), float(np.max(Gf))


def main():
    pool = build_candidate_pool(13)
    print(f"Candidate pool size: {len(pool)}", flush=True)

    # Sweep exact Clarabel SOCP across c_mid from 0.4484 down to 0.4475.
    candidates = [
        (Q(4484, 10000), Q(2, 1), 2048),
        (Q(4483, 10000), Q(2, 1), 2048),
        (Q(4482, 10000), Q(2, 1), 2048),
        (Q(4481, 10000), Q(2, 1), 2048),
        (Q(4480, 10000), Q(2, 1), 2048),
        (Q(4479, 10000), Q(2, 1), 2048),
        (Q(4478, 10000), Q(2, 1), 2048),
        (Q(4475, 10000), Q(2, 1), 2048),
    ]

    best_verified = None
    for c_frac, d_frac, D_mesh in candidates:
        t0 = time.time()
        t_frac = 2 * c_frac
        sol, f_idx, g_idx = solve_full_pool_colgen(pool, float(t_frac), d_mid=float(d_frac), D_mesh=D_mesh)
        act_cnt = int(np.sum((sol["ap"] + sol["an"]) > 1e-6))
        print(f"[Exact 728-SOCP] c_mid={float(c_frac):.5f} (t={t_frac}): "
              f"true_eps={sol['true_eps']:+.6e}, active={act_cnt} ({time.time()-t0:.2f}s)", flush=True)

        if sol["true_eps"] > 2e-6:
            # Test pruning to <= 24 frequencies and running exact integer interval verification.
            for dm_try in [Q(3, 2), Q(2, 1)]:
                s_try, fi_try, gi_try = (sol, f_idx, g_idx) if dm_try == d_frac else solve_full_pool_colgen(
                    pool, float(t_frac), d_mid=float(dm_try), D_mesh=D_mesh
                )
                if s_try["true_eps"] <= 2e-6:
                    continue
                P_l, N_l, a0_i, f_flt, g_flt = quantize_and_sparsify(
                    pool, s_try, fi_try, gi_try, t_frac, dm_try, max_freqs=24, D_mesh=D_mesh
                )
                ver = exact_integer_verify(P_l, N_l, a0_i, 10 ** 6, t_frac, dm_try, D_mesh=D_mesh)
                print(f"   -> [<=24-freq Exact Int Verify] c_mid={float(c_frac):.5f}, d_mid={float(dm_try):.2f}, "
                      f"n_freq={len(P_l)+len(N_l)}, passed={ver['passed']}, "
                      f"Fmin={ver.get('Fmin_1e9')}e-9, Gmax={ver.get('Gmax_1e9')}e-9", flush=True)
                if ver["passed"]:
                    if (best_verified is None
                            or c_frac < best_verified["c_frac"]
                            or (c_frac == best_verified["c_frac"] and dm_try < best_verified["d_frac"])):
                        best_verified = {
                            "c_frac": c_frac,
                            "t_frac": t_frac,
                            "d_frac": dm_try,
                            "D_mesh": D_mesh,
                            "P": P_l,
                            "N": N_l,
                            "a0": a0_i,
                            "M": 10 ** 6,
                            "verify": ver,
                        }
        elif sol["true_eps"] < -1e-5:
            # Monotone in c_mid; once exact 728-freq SOCP is strictly negative, smaller c_mid are also negative
            break

    out_json = Path(__file__).resolve().parent / "optimized_fourier_bridge_cert.json"
    if best_verified is not None:
        payload = {
            "c_mid_num": best_verified["c_frac"].numerator,
            "c_mid_den": best_verified["c_frac"].denominator,
            "c_mid_float": float(best_verified["c_frac"]),
            "t_num": best_verified["t_frac"].numerator,
            "t_den": best_verified["t_frac"].denominator,
            "d_mid_num": best_verified["d_frac"].numerator,
            "d_mid_den": best_verified["d_frac"].denominator,
            "d_mid_float": float(best_verified["d_frac"]),
            "D_mesh": best_verified["D_mesh"],
            "M_scale": best_verified["M"],
            "a0": best_verified["a0"],
            "num_frequencies": len(best_verified["P"]) + len(best_verified["N"]),
            "num_pos_frequencies": len(best_verified["P"]),
            "num_neg_frequencies": len(best_verified["N"]),
            "P": [list(x) for x in best_verified["P"]],
            "N": [list(x) for x in best_verified["N"]],
            "exact_verification": best_verified["verify"],
        }
        out_json.write_text(json.dumps(payload, indent=2) + "\n")
        print(f"\nSAVED BEST EXACT-VERIFIED CERTIFICATE: c_mid={best_verified['c_frac']} "
              f"({float(best_verified['c_frac']):.6f}), d_mid={best_verified['d_frac']}, "
              f"freqs={payload['num_frequencies']} -> {out_json}", flush=True)


if __name__ == "__main__":
    main()

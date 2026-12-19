#!/usr/bin/env python3
"""50-Digit Arbitrary-Precision Interval Verifier (`mpmath.iv`) for `nextgen_certificate.json`.

Uses 50-digit intervals for the continuous integral and envelope calculations and 50-digit
point arithmetic for numerical diagnostics such as eigenvalues. The separate K, G and W
grids use NumPy binary64. Continuous positivity follows from the exact SOS checks.
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import sys
import time
from typing import Any, Dict, List, Sequence, Tuple

from mpmath import iv, mp
import numpy as np

mp.dps = 50
iv.dps = 50

PROD_DIR = Path(__file__).resolve().parent
REPO_ROOT = PROD_DIR.parent.parent
DEFAULT_CERT_PATH = PROD_DIR / "nextgen_certificate.json"
MPMATH_REPORT_PATH = PROD_DIR / "mpmath50_verification_report.json"


def iv_frac(num: int, den: int = 1) -> Any:
    return iv.mpf(int(num)) / iv.mpf(int(den))


def mp_frac(num: int, den: int = 1) -> Any:
    return mp.mpf(int(num)) / mp.mpf(int(den))


def sym_3x3_min_eig_mp50(Q_int: List[List[int]], scale_den: int) -> mp.mpf:
    """Compute smallest eigenvalue of symmetric 3x3 matrix Q_int / scale_den at 50-digit precision."""
    M = mp.matrix(3, 3)
    s = mp.mpf(scale_den)
    for i in range(3):
        for j in range(3):
            M[i, j] = mp.mpf(int(Q_int[i][j])) / s
    eigs, _ = mp.eigsy(M)
    return min(eigs[0], eigs[1], eigs[2])


def trig_sq_real_int(ps: Sequence[int]) -> Tuple[int, List[int]]:
    c0 = 0
    acc: List[int] = []
    for idx, a in enumerate(ps):
        c0 += a * a
        rest = ps[idx + 1 :]
        n = max(len(rest), len(acc))
        acc = [(acc[j] if j < len(acc) else 0) + (a * rest[j] if j < len(rest) else 0) for j in range(n)]
    return c0, acc


def mul_lin_real_int(q0: int, qs: Sequence[int]) -> Tuple[int, List[int]]:
    def go(p2: int, p1: int, seq: Sequence[int]) -> List[int]:
        if not seq:
            return [p2 - p1, p1]
        q = seq[0]
        return [p2 - p1 + q] + go(p1, q, seq[1:])

    res = go(0, 0, qs)
    if not res:
        return -q0, [q0]
    n = max(1, len(res) - 1)
    rest = res[1:]
    added = [(q0 if i == 0 else 0) + (rest[i] if i < len(rest) else 0) for i in range(n)]
    return 2 * res[0] - q0, added


def trig_sq_complex_int(ps: Sequence[Tuple[int, int]]) -> Tuple[int, List[Tuple[int, int]]]:
    c0 = 0
    acc: List[Tuple[int, int]] = []
    for idx, (a, b) in enumerate(ps):
        c0 += a * a + b * b
        s0, d0 = a + b, b - a
        rest = ps[idx + 1 :]
        n = max(len(rest), len(acc))
        new_acc: List[Tuple[int, int]] = []
        for j in range(n):
            c_old, s_old = acc[j] if j < len(acc) else (0, 0)
            if j < len(rest):
                ar, br = rest[j]
                p1 = a * (ar - br)
                new_acc.append((c_old + p1 + br * s0, s_old + p1 + ar * d0))
            else:
                new_acc.append((c_old, s_old))
        acc = new_acc
    return c0, acc


def mul_lin_complex_int(ha: int, hb: int, g: int, q0: int, qs: Sequence[Tuple[int, int]]) -> Tuple[int, List[Tuple[int, int]]]:
    c2, s2, c1, s1 = 0, 0, 0, 0
    out_lin: List[Tuple[int, int]] = []
    for u, v in qs:
        out_lin.append((c2 + ha * u + hb * v, s2 + ha * v - hb * u))
        c2, s2, c1, s1 = c1 + g * u, s1 + g * v, ha * u - hb * v, ha * v + hb * u
    out_lin.append((c2, s2))
    out_lin.append((c1, s1))
    rest = out_lin[1:]
    n = max(1, len(rest))
    added = [
        ((ha * q0 if i == 0 else 0) + (rest[i][0] if i < len(rest) else 0),
         (hb * q0 if i == 0 else 0) + (rest[i][1] if i < len(rest) else 0))
        for i in range(n)
    ]
    return g * q0 + 2 * out_lin[0][0], added


def verify_mpmath50(cert_path: Path) -> Dict[str, Any]:
    t0 = time.perf_counter()
    cert = json.loads(cert_path.read_text())

    params = cert["params"]
    metrics = cert["summary_metrics"]
    env = cert["envelope_cert"]
    itab = cert["laplace_table"]
    leaves = cert["leaves"]

    P = int(params["period_P"])
    R = int(params["horizon_R"])
    deg_E = int(params["envelope_degree"])
    M_tilt = int(params["M_tilt"])
    p_tilt = int(params["p_tilt"])
    N0 = int(params["N0_cutoff"])
    K_min = int(params["K_min"])

    D_coeff = int(params["D_coeff"])
    D_wm = int(params["D_wm"])
    D_E = int(params["D_E"])
    D_Mbase = int(params["D_Mbase"])
    D_G = int(params["D_G"])
    D_I = int(params["D_I"])
    wm_to_G = D_G // D_wm
    coeff_to_G = D_G // D_coeff
    mbase_to_wm = D_wm // D_Mbase

    lam_iv = iv_frac(2 * p_tilt, M_tilt)
    alpha_rat_iv = iv_frac(params["alpha_num"], params["alpha_den"])
    alpha_true_iv = (2 * iv.pi) / iv.mpf(P)

    # ------------------------------------------------------------------------
    # 1. 50-Digit Interval Audit of True Continuous Laplace Integrals
    # ------------------------------------------------------------------------
    I0_true_iv = (iv.mpf(1) - iv.exp(-lam_iv)) / lam_iv
    I0_cert_iv = iv_frac(itab["I0_ub_int"], D_I)
    if not (I0_true_iv.b <= I0_cert_iv.a + iv.mpf("1e-8").b):
        raise AssertionError(f"I0_ub_int below true continuous integral: {I0_true_iv} vs {I0_cert_iv}")

    I_true_re_iv: List[Any] = []
    I_true_im_iv: List[Any] = []
    I_true_abs_iv: List[Any] = []
    max_itable_vs_true_pi3_err = mp.mpf(0)
    max_itable_vs_alpha_rat_err = mp.mpf(0)

    for r in range(1, R + 1):
        # True continuous integral at alpha_true = pi / 3
        th_true = iv.mpf(r) * alpha_true_iv
        exp_neg_lam = iv.exp(-lam_iv)
        ar_t = exp_neg_lam * iv.cos(th_true) - iv.mpf(1)
        ai_t = exp_neg_lam * iv.sin(th_true)
        den_t = lam_iv * lam_iv + th_true * th_true
        ire_t = (-ar_t * lam_iv + ai_t * th_true) / den_t
        iim_t = (-ar_t * th_true - ai_t * lam_iv) / den_t
        iabs_t = iv.sqrt(ire_t * ire_t + iim_t * iim_t)
        I_true_re_iv.append(ire_t)
        I_true_im_iv.append(iim_t)
        I_true_abs_iv.append(iabs_t)

        # True continuous integral at alpha_rat
        th_r = iv.mpf(r) * alpha_rat_iv
        ar_r = exp_neg_lam * iv.cos(th_r) - iv.mpf(1)
        ai_r = exp_neg_lam * iv.sin(th_r)
        den_r = lam_iv * lam_iv + th_r * th_r
        ire_r = (-ar_r * lam_iv + ai_r * th_r) / den_r
        iim_r = (-ar_r * th_r - ai_r * lam_iv) / den_r

        cert_re = iv_frac(itab["I_re_list"][r - 1], D_I)
        cert_im = iv_frac(itab["I_im_list"][r - 1], D_I)
        cert_ub = iv_frac(itab["I_abs_ub_list"][r - 1], D_I)

        diff_true = iv.sqrt((ire_t - cert_re) ** 2 + (iim_t - cert_im) ** 2)
        diff_rat = iv.sqrt((ire_r - cert_re) ** 2 + (iim_r - cert_im) ** 2)
        if mp.mpf(diff_true.b) > max_itable_vs_true_pi3_err:
            max_itable_vs_true_pi3_err = mp.mpf(diff_true.b)
        if mp.mpf(diff_rat.b) > max_itable_vs_alpha_rat_err:
            max_itable_vs_alpha_rat_err = mp.mpf(diff_rat.b)

        # Check certified finite-N0 allowance covers true continuous discrepancy
        eps_Sn_iv = iv_frac(itab["eps_Sn_Ia_num"], itab["eps_Sn_Ia_den"])
        if not (diff_rat.b <= eps_Sn_iv.a):
            raise AssertionError(f"Continuous alpha_rat Laplace integral discrepancy exceeded eps_Sn_Ia at r={r}")
        if not (iv.sqrt(cert_re ** 2 + cert_im ** 2).b <= cert_ub.a + mp.mpf("1e-45")):
            raise AssertionError(f"I_abs_ub failed in 50-digit iv at r={r}")

    # ------------------------------------------------------------------------
    # 2. 50-Digit Interval Subdivision Proof of Continuous Envelope Bound:
    #      sup_{t in [0, 2]} exp(-lam * t) * funcE(alpha_rat * t) < 1
    #    and Derivative Inequality:
    #      sup_{theta in [0, 2*atan(7/4)]} (alpha_rat * funcE'(theta) - lam * funcE(theta)) <= B_up / D_wm
    # ------------------------------------------------------------------------
    e0_iv = iv_frac(env["e0_E_int"], D_E)
    aE_iv = [iv_frac(x, D_E) for x in env["aE_list"]]
    bE_iv = [iv_frac(x, D_E) for x in env["bE_list"]]

    def eval_env_and_deriv_iv(th_iv: Any) -> Tuple[Any, Any]:
        val = e0_iv
        der = iv.mpf(0)
        for k in range(1, deg_E + 1):
            k_iv = iv.mpf(k)
            c_k = iv.cos(k_iv * th_iv)
            s_k = iv.sin(k_iv * th_iv)
            val += aE_iv[k - 1] * c_k + bE_iv[k - 1] * s_k
            der += k_iv * (bE_iv[k - 1] * c_k - aE_iv[k - 1] * s_k)
        return val, der

    n_sub_env = 1024
    max_cont_env_prod_ub = mp.mpf(0)
    min_cont_env_ratio_lb = mp.mpf(10)
    for j in range(n_sub_env):
        t_mid = iv_frac(2 * j + 1, n_sub_env)
        dt_half = iv_frac(1, n_sub_env)
        t_box = t_mid + iv.mpf([-1, 1]) * dt_half
        # Mean-value centered interval enclosure f(t_box) <= f(t_mid) + [-dt_half, dt_half] * f'(t_box)
        e_mid, _ = eval_env_and_deriv_iv(alpha_rat_iv * t_mid)
        g_mid = iv.exp(-lam_iv * t_mid) * e_mid
        e_box, ed_box = eval_env_and_deriv_iv(alpha_rat_iv * t_box)
        gd_box = iv.exp(-lam_iv * t_box) * (alpha_rat_iv * ed_box - lam_iv * e_box)
        g_encl = g_mid + iv.mpf([-1, 1]) * dt_half * gd_box
        if mp.mpf(g_encl.b) > max_cont_env_prod_ub:
            max_cont_env_prod_ub = mp.mpf(g_encl.b)
        if mp.mpf(g_encl.a) < min_cont_env_ratio_lb:
            min_cont_env_ratio_lb = mp.mpf(g_encl.a)

    if not (max_cont_env_prod_ub < mp.mpf(1)):
        raise AssertionError(f"50-digit continuous envelope product exceeded 1: {max_cont_env_prod_ub}")

    th_g_end_iv = 2 * iv.atan2(iv.mpf(7), iv.mpf(4))
    B_up_iv = iv_frac(env["B_up_int"], D_wm)
    max_diff_op_ub = mp.mpf("-1e9")
    n_sub_der = 2048
    for j in range(n_sub_der):
        th_mid = th_g_end_iv * iv_frac(2 * j + 1, 2 * n_sub_der)
        dth_half = th_g_end_iv * iv_frac(1, 2 * n_sub_der)
        th_box = th_mid + iv.mpf([-1, 1]) * dth_half
        e_m, ed_m = eval_env_and_deriv_iv(th_mid)
        op_m = alpha_rat_iv * ed_m - lam_iv * e_m
        # Exact first derivative of op at midpoint + second derivative enclosure on th_box:
        edd_m = iv.mpf(0)
        edd_box = iv.mpf(0)
        eddd_box = iv.mpf(0)
        for k in range(1, deg_E + 1):
            k_iv = iv.mpf(k)
            k2_iv = k_iv * k_iv
            k3_iv = k2_iv * k_iv
            edd_m -= k2_iv * (aE_iv[k - 1] * iv.cos(k_iv * th_mid) + bE_iv[k - 1] * iv.sin(k_iv * th_mid))
            c_box = iv.cos(k_iv * th_box)
            s_box = iv.sin(k_iv * th_box)
            edd_box -= k2_iv * (aE_iv[k - 1] * c_box + bE_iv[k - 1] * s_box)
            eddd_box += k3_iv * (aE_iv[k - 1] * s_box - bE_iv[k - 1] * c_box)
        op_d1_m = alpha_rat_iv * edd_m - lam_iv * ed_m
        op_d2_box = alpha_rat_iv * eddd_box - lam_iv * edd_box
        delta_iv = iv.mpf([-1, 1]) * dth_half
        op_encl = op_m + delta_iv * op_d1_m + iv.mpf("0.5") * (dth_half * dth_half) * iv.mpf([-1, 1]) * op_d2_box
        if mp.mpf(op_encl.b) > max_diff_op_ub:
            max_diff_op_ub = mp.mpf(op_encl.b)

    if not (max_diff_op_ub <= mp.mpf(B_up_iv.a) + mp.mpf("1e-40")):
        raise AssertionError(f"50-digit derivative operator exceeded B_up/D_wm: {max_diff_op_ub} > {B_up_iv}")

    # ------------------------------------------------------------------------
    # 3. 50-Digit Interval & Eigenvalue Audit Across All Leaves
    # ------------------------------------------------------------------------
    c_new_iv = iv_frac(metrics["c_new_num"], metrics["c_new_den"])
    d_large_iv = iv_frac(metrics["d_large_num"], metrics["d_large_den"])
    eps_S0_iv = iv_frac(itab["eps_S0_num"], itab["eps_S0_den"])
    eps_Sn_iv = iv_frac(itab["eps_Sn_Ia_num"], itab["eps_Sn_Ia_den"])

    max_true_cont_asymp_ub = mp.mpf(0)
    worst_true_cont_leaf = -1
    max_formal_fin_ub = mp.mpf(0)
    min_formal_c_new_margin = mp.mpf(10)
    min_formal_d_large_margin = mp.mpf("1e9")
    min_cone_dot_margin = mp.mpf("1e9")
    min_socp_margin = mp.mpf("1e9")
    min_psd_eig_50 = mp.mpf("1e9")
    min_k_sos_margin_50 = mp.mpf("1e9")
    min_g_sos_margin_50 = mp.mpf("1e9")
    min_w_sos_margin_50 = mp.mpf("1e9")

    leaf_formal_ratios: List[Tuple[float, int]] = []

    for idx, lf in enumerate(leaves):
        cones = lf["cones"]
        wp = lf["wp_num"]
        wm = lf["wm_num"]
        ur = lf["ur_num"]
        vr = lf["vr_num"]
        ar = lf["ar_num"]
        br = lf["br_num"]
        ue = lf["u_eff_num"]
        ve = lf["v_eff_num"]
        w0_num = int(lf["w0_num"])
        w0eff_num = int(lf["w0eff_num"])
        M_base_num = int(lf["M_base_num"])
        delta_M_num = int(lf["delta_M_num"])
        mFin_num = mbase_to_wm * M_base_num + delta_M_num

        # 50-digit iv dual-cone ray inequalities
        for r in range(R):
            c = cones[r]
            if c is not None:
                x1, y1, d1, x2, y2, d2 = [int(v) for v in c]
                # Unit ray verification in 50-digit iv
                n1 = iv.sqrt(iv_frac(x1 * x1 + y1 * y1, d1 * d1))
                n2 = iv.sqrt(iv_frac(x2 * x2 + y2 * y2, d2 * d2))
                if not (iv.mpf(1) in n1 and iv.mpf(1) in n2):
                    raise AssertionError(f"Leaf {idx} r={r+1} ray not unit length in 50-digit iv")
                dot1 = iv_frac(ar[r] * x1 + br[r] * y1 - 2 * wp[r] * d1, D_coeff * d1)
                dot2 = iv_frac(ar[r] * x2 + br[r] * y2 - 2 * wp[r] * d2, D_coeff * d2)
                if mp.mpf(dot1.b) < 0 or mp.mpf(dot2.b) < 0 or mp.mpf(dot1.a) < -mp.mpf("1e-45") or mp.mpf(dot2.a) < -mp.mpf("1e-45"):
                    raise AssertionError(f"Leaf {idx} r={r+1} dual-cone dot negative in 50-digit iv")
                min_cone_dot_margin = min(min_cone_dot_margin, max(mp.mpf(0), mp.mpf(dot1.a)), max(mp.mpf(0), mp.mpf(dot2.a)))

        # 50-digit iv SOCP or 3x3 PSD eigenvalue + congruence check
        if not lf["has_psd"]:
            for r in range(R):
                rad = iv_frac(2 * wm[r], D_coeff) - iv.sqrt(iv_frac(ur[r] * ur[r] + vr[r] * vr[r], D_coeff * D_coeff))
                if mp.mpf(rad.a) < -mp.mpf("1e-45"):
                    raise AssertionError(f"Leaf {idx} r={r+1} SOCP failed in 50-digit iv: {rad}")
                min_socp_margin = min(min_socp_margin, mp.mpf(rad.a))
        else:
            psd = lf["psd"]
            for blk in psd["psd_blocks"]:
                min_ev = sym_3x3_min_eig_mp50(blk["Q_int"], D_coeff)
                if min_ev < -mp.mpf("1e-42"):
                    raise AssertionError(f"Leaf {idx} PSD block r={blk['r']} negative 50-digit eigenvalue: {min_ev}")
                if min_ev < min_psd_eig_50:
                    min_psd_eig_50 = min_ev

            # 50-digit SOS remainder margin for W <= Wmax
            D_pqW = int(psd["D_pqW"])
            D2W = D_pqW * D_pqW
            hsc_w = D2W // (2 * D_coeff)
            sc_w = D2W // D_coeff
            PW = [(int(p[0]), int(p[1])) for p in psd["PW"]]
            QW = [(int(q[0]), int(q[1])) for q in psd["QW"]]
            p0w, psw = trig_sq_complex_int(PW)
            q0w, qsw = trig_sq_complex_int(QW)
            m0w, msw = mul_lin_complex_int(12, 7, -24, q0w, qsw)
            t0w = p0w + m0w
            n_w = max(len(psw), len(msw), R)
            err_w = 0
            for i in range(n_w):
                cv = (psw[i][0] if i < len(psw) else 0) + (msw[i][0] if i < len(msw) else 0)
                sv = (psw[i][1] if i < len(psw) else 0) + (msw[i][1] if i < len(msw) else 0)
                uv = -int(psd["pr_num"][i]) if i < R else 0
                vv = -int(psd["qr_num"][i]) if i < R else 0
                err_w += abs(cv - hsc_w * uv) + abs(sv - hsc_w * vv)
            w_rem_iv = iv_frac(int(psd["Wmax_num"]) * sc_w - (t0w + 2 * err_w), D2W)
            if mp.mpf(w_rem_iv.a) < 0:
                raise AssertionError(f"Leaf {idx} W SOS remainder negative in 50-digit iv")
            min_w_sos_margin_50 = min(min_w_sos_margin_50, mp.mpf(w_rem_iv.a))

        # 50-digit SOS remainder margin for K >= 0
        D_pqK = int(lf["D_pqK"])
        D2K = D_pqK * D_pqK
        sc_ck = D2K // D_coeff
        sc_wk = D2K // D_wm
        p0k, psk = trig_sq_real_int([int(x) for x in lf["PKr"]])
        q0k, qsk = trig_sq_real_int([int(x) for x in lf["QKr"]])
        m0k, msk = mul_lin_real_int(q0k, qsk)
        t0k = p0k + m0k
        n_k = max(len(psk), len(msk), R)
        err_k = 0
        for i in range(n_k):
            cv = (psk[i] if i < len(psk) else 0) + (msk[i] if i < len(msk) else 0)
            wd = (int(wp[i]) - int(wm[i])) if i < R else 0
            err_k += abs(cv - sc_ck * wd)
        k_rem_iv = iv_frac(w0_num * sc_wk - (t0k + 2 * err_k), D2K)
        if mp.mpf(k_rem_iv.a) < 0:
            raise AssertionError(f"Leaf {idx} K SOS remainder negative in 50-digit iv")
        min_k_sos_margin_50 = min(min_k_sos_margin_50, mp.mpf(k_rem_iv.a))

        # 50-digit SOS remainder margin for G_laplace
        D_pqG = int(lf["D_pqG"])
        D2G = D_pqG * D_pqG
        hsc_g = D2G // (2 * D_G)
        sc_g = D2G // D_G
        sw_int = sum(int(wp[r]) for r in range(R) if cones[r] is None)
        uG_int = [coeff_to_G * int(ue[r]) + (M_base_num * int(env["aE_list"][r]) if r < deg_E else 0) for r in range(R)]
        vG_int = [coeff_to_G * int(ve[r]) + (M_base_num * int(env["bE_list"][r]) if r < deg_E else 0) for r in range(R)]
        c0_G_int = M_base_num * int(env["e0_E_int"]) + wm_to_G * delta_M_num - wm_to_G * w0eff_num - 2 * coeff_to_G * sw_int
        PG = [(int(p[0]), int(p[1])) for p in lf["PG"]]
        QG = [(int(q[0]), int(q[1])) for q in lf["QG"]]
        p0g, psg = trig_sq_complex_int(PG)
        q0g, qsg = trig_sq_complex_int(QG)
        m0g, msg = mul_lin_complex_int(4, 7, -8, q0g, qsg)
        t0g = p0g + m0g
        n_g = max(len(psg), len(msg), R)
        err_g = 0
        for i in range(n_g):
            cv = (psg[i][0] if i < len(psg) else 0) + (msg[i][0] if i < len(msg) else 0)
            sv = (psg[i][1] if i < len(psg) else 0) + (msg[i][1] if i < len(msg) else 0)
            uv = uG_int[i] if i < R else 0
            vv = vG_int[i] if i < R else 0
            err_g += abs(cv - hsc_g * uv) + abs(sv - hsc_g * vv)
        g_rem_iv = iv_frac(c0_G_int * sc_g - (t0g + 2 * err_g), D2G)
        if mp.mpf(g_rem_iv.a) < 0:
            raise AssertionError(f"Leaf {idx} G SOS remainder negative in 50-digit iv")
        min_g_sos_margin_50 = min(min_g_sos_margin_50, mp.mpf(g_rem_iv.a))

        # 50-digit iv enclosure of BOTH true continuous asymptotic ratio AND formal finite-N0 ratio
        A_iv = iv_frac(mFin_num, D_wm)
        w0eff_iv = iv_frac(w0eff_num, D_wm)
        sw_iv = iv_frac(sw_int, D_coeff)
        su_int = sum(abs(int(ue[r])) + abs(int(ve[r])) for r in range(R))
        su_iv = iv_frac(su_int, D_coeff)

        # True continuous asymptotic denominator (with true pi/3 and exp(-5/4))
        swI_true_iv = iv.mpf(0)
        bi_true_iv = iv.mpf(0)
        for r in range(R):
            if cones[r] is None and wp[r] > 0:
                swI_true_iv += iv_frac(wp[r], D_coeff) * I_true_abs_iv[r]
            bi_true_iv += iv_frac(ue[r], D_coeff) * I_true_re_iv[r] + iv_frac(ve[r], D_coeff) * I_true_im_iv[r]
        B_true_cont_iv = 2 * (A_iv - w0eff_iv * I0_true_iv - 2 * swI_true_iv + bi_true_iv)
        if mp.mpf(B_true_cont_iv.a) <= 0:
            raise AssertionError(f"Leaf {idx} nonpositive true continuous denominator: {B_true_cont_iv}")
        ratio_true_cont_iv = A_iv / B_true_cont_iv
        if mp.mpf(ratio_true_cont_iv.b) > max_true_cont_asymp_ub:
            max_true_cont_asymp_ub = mp.mpf(ratio_true_cont_iv.b)
            worst_true_cont_leaf = idx

        # Formal Lean finite-N0 denominator in 50-digit iv
        swI_int = sum(int(wp[r]) * int(itab["I_abs_ub_list"][r]) for r in range(R) if cones[r] is None)
        bi_int = sum(int(ue[r]) * int(itab["I_re_list"][r]) + int(ve[r]) * int(itab["I_im_list"][r]) for r in range(R))
        B_asymp_cert_iv = 2 * (
            A_iv
            - w0eff_iv * iv_frac(itab["I0_ub_int"], D_I)
            - 2 * iv_frac(swI_int, D_coeff * D_I)
            + iv_frac(bi_int, D_coeff * D_I)
        )
        B_fin_iv = B_asymp_cert_iv - 2 * eps_S0_iv * w0eff_iv - 4 * eps_Sn_iv * sw_iv - 2 * eps_Sn_iv * su_iv
        if mp.mpf(B_fin_iv.a) <= 0:
            raise AssertionError(f"Leaf {idx} nonpositive finite-N0 denominator in 50-digit iv")
        ratio_fin_iv = A_iv / B_fin_iv
        if mp.mpf(ratio_fin_iv.b) > max_formal_fin_ub:
            max_formal_fin_ub = mp.mpf(ratio_fin_iv.b)

        c_margin_iv = c_new_iv - ratio_fin_iv
        if mp.mpf(c_margin_iv.a) < 0:
            raise AssertionError(f"Leaf {idx} exceeded c_new in 50-digit iv: {ratio_fin_iv} > {c_new_iv}")
        min_formal_c_new_margin = min(min_formal_c_new_margin, mp.mpf(c_margin_iv.a))

        C_fin_iv = A_iv + 2 * sw_iv + su_iv
        d_req_iv = ((A_iv - c_new_iv * B_fin_iv) * iv.mpf(K_min) + C_fin_iv) / B_fin_iv
        d_margin_iv = d_large_iv - d_req_iv
        if mp.mpf(d_margin_iv.a) < 0:
            raise AssertionError(f"Leaf {idx} exceeded d_large in 50-digit iv")
        min_formal_d_large_margin = min(min_formal_d_large_margin, mp.mpf(d_margin_iv.a))

        leaf_formal_ratios.append((float(mp.mpf(ratio_fin_iv.b)), idx))

    # ------------------------------------------------------------------------
    # 4. Approximate binary64 grids on all applicable leaves and the top-25 subset
    # ------------------------------------------------------------------------
    leaf_formal_ratios.sort(reverse=True)
    top25_indices = [idx for _, idx in leaf_formal_ratios[: min(25, len(leaves))]]

    th_k_grid = np.linspace(0.0, float(mp.pi / 3), 16385)
    th_g_grid = np.linspace(0.0, 2.0 * float(mp.atan(mp_frac(7, 4))), 16385)
    th_w_grid = np.linspace(0.0, 2.0 * float(mp.atan(mp_frac(7, 12))), 16385)
    ks_r = np.arange(1, R + 1, dtype=np.float64)[None, :]
    ks_e = np.arange(1, deg_E + 1, dtype=np.float64)[None, :]

    cos_k = np.cos(th_k_grid[:, None] * ks_r)
    cos_g = np.cos(th_g_grid[:, None] * ks_r)
    sin_g = np.sin(th_g_grid[:, None] * ks_r)
    cos_w = np.cos(th_w_grid[:, None] * ks_r)
    sin_w = np.sin(th_w_grid[:, None] * ks_r)
    E_g_vals = (
        float(env["e0_E_int"]) / D_E
        + np.cos(th_g_grid[:, None] * ks_e) @ (np.array(env["aE_list"], dtype=np.float64) / D_E)
        + np.sin(th_g_grid[:, None] * ks_e) @ (np.array(env["bE_list"], dtype=np.float64) / D_E)
    )

    min_num_K_all = float("inf")
    min_num_G_all = float("inf")
    min_num_W_all = float("inf")
    min_num_K_top25 = float("inf")
    min_num_G_top25 = float("inf")
    min_num_W_top25 = float("inf")
    grid_minimizers: Dict[str, List[int]] = {}
    top25_set = set(top25_indices)
    for idx, lf in enumerate(leaves):
        c_diff = 2.0 * (np.array(lf["wp_num"], dtype=np.float64) - np.array(lf["wm_num"], dtype=np.float64)) / D_coeff
        k_vals = (float(lf["w0_num"]) / D_wm) + cos_k @ c_diff
        mk = float(np.min(k_vals))
        if mk < min_num_K_all:
            min_num_K_all = mk
            grid_minimizers["K"] = [idx, int(np.argmin(k_vals))]
        if idx in top25_set:
            min_num_K_top25 = min(min_num_K_top25, mk)

        sw_f = sum(float(lf["wp_num"][r]) for r in range(R) if lf["cones"][r] is None) / D_coeff
        ue_f = np.array(lf["u_eff_num"], dtype=np.float64) / D_coeff
        ve_f = np.array(lf["v_eff_num"], dtype=np.float64) / D_coeff
        mBase_f = float(mbase_to_wm * int(lf["M_base_num"])) / D_wm
        dM_f = float(int(lf["delta_M_num"])) / D_wm
        g_vals = (mBase_f * E_g_vals + dM_f) - ((float(lf["w0eff_num"]) / D_wm) + 2.0 * sw_f - (cos_g @ ue_f + sin_g @ ve_f))
        mg = float(np.min(g_vals))
        if mg < min_num_G_all:
            min_num_G_all = mg
            grid_minimizers["G"] = [idx, int(np.argmin(g_vals))]
        if idx in top25_set:
            min_num_G_top25 = min(min_num_G_top25, mg)

        if lf["has_psd"]:
            psd = lf["psd"]
            pf = np.array(psd["pr_num"], dtype=np.float64) / D_coeff
            qf = np.array(psd["qr_num"], dtype=np.float64) / D_coeff
            w_vals = (float(psd["Wmax_num"]) / D_coeff) - (cos_w @ pf + sin_w @ qf)
            mw = float(np.min(w_vals))
            if mw < min_num_W_all:
                min_num_W_all = mw
                grid_minimizers["W"] = [idx, int(np.argmin(w_vals))]
            if idx in top25_set:
                min_num_W_top25 = min(min_num_W_top25, mw)

    # Side-by-side comparison with exact formal Lean rational margins
    c_new_rat = Fraction(int(metrics["c_new_num"]), int(metrics["c_new_den"]))
    worst_rat = Fraction(int(metrics["worst_leaf_exact_num"]), int(metrics["worst_leaf_exact_den"]))
    formal_c_slack_rat = c_new_rat - worst_rat

    elapsed = time.perf_counter() - t0
    try:
        cert_rel_str = cert_path.resolve().relative_to(REPO_ROOT).as_posix()
    except ValueError:
        cert_rel_str = str(cert_path)
    report: Dict[str, Any] = {
        "mpmath50_verifier_passed": True,
        "precision_digits": 50,
        "certificate_path": cert_rel_str,
        "continuous_50digit_interval_audit": {
            "max_true_continuous_asymptotic_ratio_50d_str": mp.nstr(max_true_cont_asymp_ub, 25),
            "max_true_continuous_asymptotic_ratio_float": float(max_true_cont_asymp_ub),
            "worst_true_continuous_leaf_index": worst_true_cont_leaf,
            "max_formal_finite_N0_ratio_50d_str": mp.nstr(max_formal_fin_ub, 25),
            "sup_exp_neg_lam_t_mul_funcE_50d_ub_str": mp.nstr(max_cont_env_prod_ub, 25),
            "continuous_envelope_headroom_below_1_float": float(mp.mpf(1) - max_cont_env_prod_ub),
            "min_exp_neg_lam_t_mul_funcE_50d_lb_float": float(min_cont_env_ratio_lb),
            "max_deriv_operator_ub_float": float(max_diff_op_ub),
            "certified_B_up_over_D_wm_float": float(mp_frac(env["B_up_int"], D_wm)),
            "max_ITable_vs_true_pi3_err_float": float(max_itable_vs_true_pi3_err),
            "max_ITable_vs_alpha_rat_err_float": float(max_itable_vs_alpha_rat_err),
        },
        "sampled_grid_diagnostics": {
            "arithmetic": "NumPy binary64, approximate minima only. Exact SOS slacks certify the arcs.",
            "nodes_per_arc_including_endpoints": len(th_k_grid),
            "applicable_leaves": {"K": len(leaves), "G": len(leaves), "W": sum(bool(lf["has_psd"]) for lf in leaves)},
            "minimizers_zero_based_leaf_and_node": grid_minimizers,
        },
        "numerical_floating_point_margins": {
            "c_new_minus_true_continuous_asymptotic_float": float(mp_frac(metrics["c_new_num"], metrics["c_new_den"]) - max_true_cont_asymp_ub),
            "c_new_minus_finite_N0_worst_leaf_float": float(min_formal_c_new_margin),
            "d_large_minus_max_leaf_paired_d_req_float": float(min_formal_d_large_margin),
            "min_dual_cone_ray_dot_margin_float": float(min_cone_dot_margin),
            "min_socp_disk_radius_margin_float": float(min_socp_margin) if min_socp_margin < mp.mpf("1e8") else 0.0,
            "min_psd_3x3_eigenvalue_50d_str": mp.nstr(min_psd_eig_50, 20) if min_psd_eig_50 < mp.mpf("1e8") else "N/A",
            "all748_sampled_binary64_min_K_grid_float": min_num_K_all,
            "all748_sampled_binary64_min_G_grid_float": min_num_G_all,
            "all171_psd_sampled_binary64_min_W_grid_float": min_num_W_all if min_num_W_all < 1e8 else None,
            "top25_bottleneck_min_K_grid_value_float": min_num_K_top25,
            "top25_bottleneck_min_G_grid_margin_float": min_num_G_top25,
            "top25_bottleneck_min_W_grid_margin_float": min_num_W_top25 if min_num_W_top25 < 1e8 else None,
        },
        "formal_lean_rational_margins": {
            "c_new_exact_rational": f"{c_new_rat.numerator}/{c_new_rat.denominator}",
            "worst_leaf_exact_rational": f"{worst_rat.numerator}/{worst_rat.denominator}",
            "c_new_minus_worst_leaf_exact_rational": f"{formal_c_slack_rat.numerator}/{formal_c_slack_rat.denominator}",
            "c_new_minus_worst_leaf_ppm": float(formal_c_slack_rat * 1_000_000),
            "formal_envelope_anchor_slack_ppm": env["exact_norms"]["formal_env_slack_ppm"],
            "min_leaf_K_sos_remainder_margin_50d_str": mp.nstr(min_k_sos_margin_50, 18),
            "min_leaf_G_sos_remainder_margin_50d_str": mp.nstr(min_g_sos_margin_50, 18),
            "min_leaf_W_sos_remainder_margin_50d_str": (
                mp.nstr(min_w_sos_margin_50, 18) if min_w_sos_margin_50 < mp.mpf("1e8") else "N/A"
            ),
        },
    }
    MPMATH_REPORT_PATH.write_text(json.dumps(report, indent=2) + "\n")

    print("=" * 96)
    print("50-DIGIT MPMATH INTERVAL VERIFICATION PASSED (`mp.dps = 50`, `iv.dps = 50`)")
    print("=" * 96)
    print(f"  True continuous asymptotic max : {mp.nstr(max_true_cont_asymp_ub, 15)} (leaf_{worst_true_cont_leaf})")
    print(f"  Formal finite-N0 certified max : {mp.nstr(max_formal_fin_ub, 15)} <= c_new = {c_new_rat.numerator}/{c_new_rat.denominator}")
    print(f"  50d envelope sup exp(-lt)E(at) : {mp.nstr(max_cont_env_prod_ub, 15)} < 1")
    print(f"  Min 3x3 PSD eigenvalue (50d)   : {report['numerical_floating_point_margins']['min_psd_3x3_eigenvalue_50d_str']}")
    print(f"  All-leaf binary64 grid minima  : K={min_num_K_all:+.8e}, G={min_num_G_all:+.8e}, W={min_num_W_all:+.8e}")
    print(f"  Top-25 binary64 grid minima    : K={min_num_K_top25:+.3e}, G={min_num_G_top25:+.3e}, W={min_num_W_top25 if min_num_W_top25 < 1e8 else 0.0:+.3e}")
    print(f"  Verification elapsed time      : {elapsed:.3f}s")
    print(f"  Report written to              : {MPMATH_REPORT_PATH.relative_to(REPO_ROOT).as_posix()}")
    print("=" * 96)
    return report


def main() -> None:
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_CERT_PATH
    verify_mpmath50(cert_path)


if __name__ == "__main__":
    main()

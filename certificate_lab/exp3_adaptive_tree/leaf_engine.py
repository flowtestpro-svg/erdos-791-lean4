"""Core leaf LP/SOCP/SDP solvers using exact B=1 normalization (2*(M - Phi) = 1, M >= 0.01 => lambda = M, never unbounded)."""

from __future__ import annotations

import math
from typing import Dict, List, Optional, Tuple

import clarabel
import highspy
import numpy as np
from scipy import sparse

from pythagorean_rays import Cone


ConeType = Optional[Cone]


def compute_laplace_integrals(P: int, R: int, lam: float) -> Tuple[float, np.ndarray, np.ndarray, np.ndarray]:
    """Compute exact continuous Laplace-Fourier integrals I_0(lam) and I_r(lam) for r = 1..R."""
    alpha = 2.0 * math.pi / P
    if abs(lam) < 1e-12:
        I0 = 1.0
    else:
        I0 = (1.0 - math.exp(-lam)) / lam

    rs = np.arange(1, R + 1, dtype=np.float64)
    omegas = rs * alpha
    z_end = np.exp(-lam) * (np.cos(omegas) + 1j * np.sin(omegas)) - 1.0
    denom = -lam + 1j * omegas
    I_complex = z_end / denom
    return I0, np.real(I_complex), np.imag(I_complex), np.abs(I_complex)


def fit_certified_trig_approx_exp(
    P: int,
    exponent_two_end: float,
    deg: int = 6,
    mode: str = "approx",
    t_end: float = 2.0,
) -> Dict:
    """Fit a low-degree trigonometric polynomial on theta in [0, t_end * 2*pi/P] to exp(c * t)."""
    alpha = 2.0 * math.pi / P
    if abs(exponent_two_end) < 1e-12:
        return {
            "deg": deg,
            "c0": 1.0,
            "a": np.zeros(deg, dtype=np.float64),
            "b": np.zeros(deg, dtype=np.float64),
            "max_err": 0.0,
            "l1_coeffs": 1.0,
        }

    n_fit = 800
    t_fit = np.linspace(0.0, t_end, n_fit + 1)
    th_fit = alpha * t_fit
    target = np.exp(exponent_two_end * t_fit)
    ks = np.arange(1, deg + 1, dtype=np.float64)[None, :]
    cos_M = np.cos(th_fit[:, None] * ks)
    sin_M = np.sin(th_fit[:, None] * ks)

    n_design = 2 * deg + 1
    X = np.hstack([np.ones((n_fit + 1, 1)), cos_M, sin_M])

    n_col = n_design + 1
    idx_eps = n_design
    inf = highspy.kHighsInf
    col_cost = np.zeros(n_col)
    col_cost[idx_eps] = 1.0
    box_lim = 150.0 if deg <= 10 else 250.0
    col_lower = np.full(n_col, -box_lim)
    col_upper = np.full(n_col, +box_lim)
    col_lower[idx_eps] = 0.0
    col_upper[idx_eps] = inf

    if mode == "approx":
        A1 = np.hstack([X, -np.ones((n_fit + 1, 1))])
        A2 = np.hstack([-X, -np.ones((n_fit + 1, 1))])
        A_all = sparse.csc_matrix(np.vstack([A1, A2]))
        row_lo = np.full(2 * (n_fit + 1), -inf)
        row_hi = np.concatenate([target, -target])
    elif mode == "lower":
        margin = 1e-6
        A1 = np.hstack([X, np.zeros((n_fit + 1, 1))])
        A2 = np.hstack([-X, -np.ones((n_fit + 1, 1))])
        A_all = sparse.csc_matrix(np.vstack([A1, A2]))
        row_lo = np.full(2 * (n_fit + 1), -inf)
        row_hi = np.concatenate([target - margin, -target])
    else:
        raise ValueError(f"Unknown mode: {mode}")

    lp = highspy.HighsLp()
    lp.num_col_ = n_col
    lp.num_row_ = A_all.shape[0]
    lp.col_cost_ = col_cost
    lp.col_lower_ = col_lower
    lp.col_upper_ = col_upper
    lp.row_lower_ = row_lo
    lp.row_upper_ = row_hi
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A_all.indptr
    lp.a_matrix_.index_ = A_all.indices
    lp.a_matrix_.value_ = A_all.data

    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.passModel(lp)
    h.run()
    sol = np.array(h.getSolution().col_value, dtype=np.float64)
    c0 = float(sol[0])
    a = sol[1 : deg + 1].copy()
    b = sol[deg + 1 : 2 * deg + 1].copy()

    n_ver = 65536
    t_ver = np.linspace(0.0, t_end, n_ver + 1)
    th_ver = alpha * t_ver
    val_ver = c0 + np.cos(th_ver[:, None] * ks) @ a + np.sin(th_ver[:, None] * ks) @ b
    targ_ver = np.exp(exponent_two_end * t_ver)
    dt = t_end / n_ver
    ks_1d = np.arange(1, deg + 1, dtype=np.float64)
    # Exact C^2 piecewise-linear interpolation error bound: (dt^2 / 8) * ||g''||_infty
    d2_trig = (alpha * alpha) * float(np.sum((ks_1d * ks_1d) * (np.abs(a) + np.abs(b))))
    d2_exp = (exponent_two_end * exponent_two_end) * float(np.max(targ_ver))
    bernstein_pad = 0.125 * (dt * dt) * (d2_trig + d2_exp)

    if mode == "lower":
        # Certify val_ver(t) <= exp(c * t) for all t in [0, 2]:
        # Let g(t) = val_ver(t) - exp(c * t); sup_{t in [0,2]} g(t) <= max_j g(t_j) + bernstein_pad <= 0
        sup_excess = float(np.max(val_ver - targ_ver)) + bernstein_pad
        if sup_excess > -1e-8:
            c0 -= sup_excess + 1e-7
            val_ver -= sup_excess + 1e-7
        max_err = float(np.max(np.abs(targ_ver - val_ver)) + bernstein_pad)
    else:
        max_err = float(np.max(np.abs(targ_ver - val_ver)) + bernstein_pad)

    return {
        "deg": deg,
        "c0": c0,
        "a": a,
        "b": b,
        "max_err": max_err,
        "l1_coeffs": float(abs(c0) + np.sum(np.abs(a)) + np.sum(np.abs(b))),
    }


def rigorous_continuous_verify_leaf(
    P: int,
    R: int,
    lam: float,
    cones: List[ConeType],
    sol: Dict,
    e_trig: Optional[Dict] = None,
    n_dense: int = 4096,
) -> float:
    """Rigorously verify and polish a leaf dual solution on a 4096-point dense grid with Bernstein padding."""
    alpha = 2.0 * math.pi / P
    I0, I_re, I_im, I_abs = compute_laplace_integrals(P, R, lam)

    w0 = float(sol["w0"])
    wp = np.maximum(0.0, np.array(sol["wp"], dtype=np.float64))
    wm = np.maximum(0.0, np.array(sol["wm"], dtype=np.float64))
    a = np.zeros(R, dtype=np.float64)
    b = np.zeros(R, dtype=np.float64)

    is_free = np.ones(R, dtype=bool)
    for r_idx, c in enumerate(cones):
        if c is not None:
            is_free[r_idx] = False
            x1, y1, d1, x2, y2, d2 = c
            ar = float(sol["a"][r_idx])
            br = float(sol["b"][r_idx])
            dot1 = ar * (x1 / d1) + br * (y1 / d1)
            dot2 = ar * (x2 / d2) + br * (y2 / d2)
            min_dot = min(dot1, dot2)
            if min_dot < 2.0 * wp[r_idx]:
                e1x, e1y = x1 / d1, y1 / d1
                e2x, e2y = x2 / d2, y2 / d2
                bx, by = e1x + e2x, e1y + e2y
                bnorm2 = bx * bx + by * by
                deficit = 2.0 * wp[r_idx] - min_dot + 1e-13
                step = deficit / (0.5 * bnorm2)
                ar += step * bx
                br += step * by
            a[r_idx] = ar
            b[r_idx] = br

    ue = np.array(sol["u_eff"], dtype=np.float64)
    ve = np.array(sol["v_eff"], dtype=np.float64)
    u = ue + a
    v = ve + b

    has_psd = "s" in sol and sol["s"] is not None
    if not has_psd:
        norms = np.hypot(u, v)
        wm = np.maximum(wm, 0.5 * norms)
        s_vec = np.zeros(R, dtype=np.float64)
        p_vec = np.zeros(R, dtype=np.float64)
        q_vec = np.zeros(R, dtype=np.float64)
    else:
        s_vec = np.maximum(0.0, np.array(sol["s"], dtype=np.float64))
        p_vec = np.array(sol["p"], dtype=np.float64)
        q_vec = np.array(sol["q"], dtype=np.float64)
        for r_idx in range(R):
            if abs(p_vec[r_idx]) < 1e-13 and abs(q_vec[r_idx]) < 1e-13 and s_vec[r_idx] < 1e-13:
                s_vec[r_idx] = 0.0
                p_vec[r_idx] = 0.0
                q_vec[r_idx] = 0.0
                wm[r_idx] = max(wm[r_idx], 0.5 * math.hypot(u[r_idx], v[r_idx]))
            else:
                Q_mat = np.array(
                    [
                        [2.0 * s_vec[r_idx], p_vec[r_idx], q_vec[r_idx]],
                        [p_vec[r_idx], 4.0 * wm[r_idx] - 2.0 * u[r_idx], -2.0 * v[r_idx]],
                        [q_vec[r_idx], -2.0 * v[r_idx], 4.0 * wm[r_idx] + 2.0 * u[r_idx]],
                    ],
                    dtype=np.float64,
                )
                min_eig = float(np.min(np.linalg.eigvalsh(Q_mat)))
                if min_eig < 0.0:
                    shift = -min_eig + 1e-12
                    s_vec[r_idx] += 0.5 * shift
                    wm[r_idx] += 0.25 * shift

    rs = np.arange(1, R + 1, dtype=np.float64)
    th_K = np.linspace(0.0, alpha, n_dense + 1)
    h_K = alpha / n_dense
    c_diff = 2.0 * (wp - wm)
    K_vals = w0 + np.cos(th_K[:, None] * rs[None, :]) @ c_diff
    K_d2_max = float(np.sum((rs * rs) * np.abs(c_diff)))
    K_pad = 0.125 * (h_K * h_K) * K_d2_max
    min_K = float(np.min(K_vals)) - K_pad
    if min_K < 0.0:
        w0 += -min_K + 1e-13

    if has_psd:
        W_vals = np.cos(th_K[:, None] * rs[None, :]) @ p_vec + np.sin(th_K[:, None] * rs[None, :]) @ q_vec
        W_d2_max = float(np.sum((rs * rs) * (np.abs(p_vec) + np.abs(q_vec))))
        W_pad = 0.125 * (h_K * h_K) * W_d2_max
        Wmax = float(np.max(W_vals)) + W_pad
    else:
        Wmax = 0.0

    w0_eff = max(0.0, w0 + Wmax + float(np.sum(s_vec)))
    sw = float(np.sum(wp[is_free]))

    th_G = np.linspace(0.0, 2.0 * alpha, 2 * n_dense + 1)
    t_G = th_G / alpha
    h_G = (2.0 * alpha) / (2 * n_dense)
    G_vals = np.cos(th_G[:, None] * rs[None, :]) @ ue + np.sin(th_G[:, None] * rs[None, :]) @ ve
    G_d2_max = float(np.sum((rs * rs) * (np.abs(ue) + np.abs(ve))))
    G_pad = 0.125 * (h_G * h_G) * G_d2_max

    H_upper = (w0_eff + 2.0 * sw) - G_vals + G_pad
    if e_trig is not None:
        ks = np.arange(1, e_trig["deg"] + 1, dtype=np.float64)
        E_vals = (
            e_trig["c0"]
            + np.cos(th_G[:, None] * ks[None, :]) @ e_trig["a"]
            + np.sin(th_G[:, None] * ks[None, :]) @ e_trig["b"]
        )
        E_d2_max = float(np.sum((ks * ks) * (np.abs(e_trig["a"]) + np.abs(e_trig["b"]))))
        E_lower = np.maximum(1e-6, E_vals - 0.125 * (h_G * h_G) * E_d2_max)
        M_rig = max(0.0, float(np.max(H_upper / E_lower)))
    else:
        dt_G = 2.0 / (2 * n_dense)
        f_vals = np.exp(-lam * t_G) * ((w0_eff + 2.0 * sw) - G_vals)
        H_max = float(w0_eff + 2.0 * sw + np.sum(np.abs(ue) + np.abs(ve)))
        G_d1_max = float(np.sum(rs * (np.abs(ue) + np.abs(ve))))
        f_d2_max = (lam * lam) * H_max + 2.0 * abs(lam) * alpha * G_d1_max + (alpha * alpha) * G_d2_max
        M_rig = max(0.0, float(np.max(f_vals)) + 0.125 * (dt_G * dt_G) * f_d2_max)

    Phi = (
        w0_eff * I0
        + 2.0 * float(np.sum(wp[is_free] * I_abs[is_free]))
        - float(np.dot(ue, I_re) + np.dot(ve, I_im))
    )
    B_rig = 2.0 * (M_rig - Phi)
    if B_rig <= 0.0:
        return float("inf")
    return M_rig / B_rig


class PersistentWarmHighsLeafSolver:
    """Stateless HiGHS LP solver normalized by B = 2*(M - Phi) = 1, minimizing M >= 0.01 (lambda = M directly!)."""

    def __init__(
        self,
        P: int = 6,
        R: int = 48,
        lam: float = 0.5,
        n_grid_K: Optional[int] = None,
        n_grid_G: Optional[int] = None,
        n_poly: int = 32,
        inscribed_polygon: bool = True,
        e_trig: Optional[Dict] = None,
    ) -> None:
        self.P = P
        self.R = R
        self.lam = lam
        self.alpha = 2.0 * math.pi / P
        self.n_poly = n_poly
        self.e_trig = e_trig
        self.I0, self.I_re, self.I_im, self.I_abs = compute_laplace_integrals(P, R, lam)

        if n_grid_K is None:
            n_grid_K = max(144, 3 * R)
        if n_grid_G is None:
            n_grid_G = max(288, 6 * R)

        self.theta_K = np.linspace(0.0, self.alpha, n_grid_K + 1)
        self.theta_G = np.linspace(0.0, 2.0 * self.alpha, n_grid_G + 1)
        rs = np.arange(1, R + 1, dtype=np.float64)[None, :]

        self.cos_K = np.cos(self.theta_K[:, None] * rs)
        self.cos_G = np.cos(self.theta_G[:, None] * rs)
        self.sin_G = np.sin(self.theta_G[:, None] * rs)
        if e_trig is not None:
            ks = np.arange(1, e_trig["deg"] + 1, dtype=np.float64)[None, :]
            self.env_G = (
                e_trig["c0"]
                + np.cos(self.theta_G[:, None] * ks) @ e_trig["a"]
                + np.sin(self.theta_G[:, None] * ks) @ e_trig["b"]
            )
        else:
            self.env_G = np.exp(self.lam * (self.theta_G / self.alpha))

        ang = 2.0 * math.pi * np.arange(n_poly, dtype=np.float64) / n_poly
        self.poly_c = np.cos(ang)
        self.poly_s = np.sin(ang)
        if inscribed_polygon:
            self.poly_scale = 2.0 * math.cos(math.pi / n_poly)
        else:
            self.poly_scale = 2.0 * math.cos(math.pi / (2 * n_poly))

        # Base variables (5*R + 3):
        # 0: M (>= 0.01)  <-- objective is simply 1.0 * M!
        # 1: w0 (>= 0)
        # 2: sw (>= 0)
        # 3..R+2: wp
        # R+3..2R+2: wm
        # 2R+3..3R+2: c
        # 3R+3..4R+2: ue
        # 4R+3..5R+2: ve
        self.idx_M = 0
        self.idx_w0 = 1
        self.idx_sw = 2
        self.idx_wp = np.arange(3, R + 3)
        self.idx_wm = np.arange(R + 3, 2 * R + 3)
        self.idx_c = np.arange(2 * R + 3, 3 * R + 3)
        self.idx_ue = np.arange(3 * R + 3, 4 * R + 3)
        self.idx_ve = np.arange(4 * R + 3, 5 * R + 3)
        self.n_base = 5 * R + 3

        nK = len(self.theta_K)
        nG = len(self.theta_G)
        M_p = n_poly

        # Static rows:
        # 1) R rows: c_r - wp_r + wm_r = 0
        rr = np.arange(R)
        A_cdef = sparse.csc_matrix(
            (
                np.concatenate([np.ones(R), -np.ones(R), np.ones(R)]),
                (np.concatenate([rr, rr, rr]), np.concatenate([self.idx_c, self.idx_wp, self.idx_wm])),
            ),
            shape=(R, self.n_base),
        )
        # 2) nK rows: K(theta_K) >= 0
        AK = np.zeros((nK, self.n_base), dtype=np.float64)
        AK[:, self.idx_w0] = 1.0
        AK[:, self.idx_c] = 2.0 * self.cos_K
        # 3) nG rows: -M * env_G + w0 + 2*sw - cos_G @ ue - sin_G @ ve <= 0
        AG = np.zeros((nG, self.n_base), dtype=np.float64)
        AG[:, self.idx_M] = -self.env_G
        AG[:, self.idx_w0] = 1.0
        AG[:, self.idx_sw] = 2.0
        AG[:, self.idx_ue] = -self.cos_G
        AG[:, self.idx_ve] = -self.sin_G
        # 4) R*M_p rows: polygon SOC base
        r_arr = np.repeat(np.arange(R), M_p)
        m_arr = np.tile(np.arange(M_p), R)
        row_ids = np.arange(R * M_p)
        A_poly_base = sparse.csc_matrix(
            (
                np.concatenate([np.full(R * M_p, -self.poly_scale), self.poly_c[m_arr], self.poly_s[m_arr]]),
                (
                    np.concatenate([row_ids, row_ids, row_ids]),
                    np.concatenate([self.idx_wm[r_arr], self.idx_ue[r_arr], self.idx_ve[r_arr]]),
                ),
            ),
            shape=(R * M_p, self.n_base),
        )

        self.A_static_base = sparse.vstack([A_cdef, sparse.csc_matrix(AK), sparse.csc_matrix(AG), A_poly_base], format="csc")
        inf = highspy.kHighsInf
        self.lo_static = np.concatenate([np.zeros(R), np.zeros(nK), np.full(nG, -inf), np.full(R * M_p, -inf)])
        self.hi_static = np.concatenate([np.zeros(R), np.full(nK, +inf), np.zeros(nG), np.zeros(R * M_p)])
        self.row_offset_K = R
        self.row_offset_G = R + nK
        self.row_offset_poly = R + nK + nG

    def solve_leaf(self, cones: List[ConeType], verify_continuous: bool = False, return_duals: bool = False) -> Dict:
        R = self.R
        M_p = self.n_poly
        inf = highspy.kHighsInf
        coned_idx = [r for r, c in enumerate(cones) if c is not None]
        n_coned = len(coned_idx)
        is_free = np.array([c is None for c in cones], dtype=bool)
        free_idx = np.where(is_free)[0]

        n_vars = self.n_base + 2 * n_coned
        idx_ac = np.arange(self.n_base, self.n_base + n_coned)
        idx_bc = np.arange(self.n_base + n_coned, self.n_base + 2 * n_coned)

        n_static_rows = self.A_static_base.shape[0]
        if n_coned > 0:
            er, ec, ev = [], [], []
            for k, r_idx in enumerate(coned_idx):
                p_rows = self.row_offset_poly + np.arange(r_idx * M_p, (r_idx + 1) * M_p)
                er.extend([p_rows, p_rows])
                ec.extend([np.full(M_p, k, dtype=int), np.full(M_p, n_coned + k, dtype=int)])
                ev.extend([self.poly_c, self.poly_s])
            A_extra_static = sparse.csc_matrix(
                (np.concatenate(ev), (np.concatenate(er), np.concatenate(ec))),
                shape=(n_static_rows, 2 * n_coned),
            )
            A_top = sparse.hstack([self.A_static_base, A_extra_static], format="csc")
        else:
            A_top = self.A_static_base

        # Dynamic rows:
        # 1) Normalization row: 2*(M - Phi) = 1
        #    2*M - 2*I0*w0 - 4*sum_{free} |I_r|*wp_r + 2*sum(I_re*ue + I_im*ve) = 1
        norm_cols = np.concatenate([[self.idx_M, self.idx_w0], self.idx_wp[free_idx], self.idx_ue, self.idx_ve])
        norm_vals = np.concatenate([
            [2.0, -2.0 * self.I0],
            -4.0 * self.I_abs[free_idx],
            2.0 * self.I_re,
            2.0 * self.I_im,
        ])
        A_norm = sparse.csc_matrix((norm_vals, (np.zeros(len(norm_cols), dtype=int), norm_cols)), shape=(1, n_vars))

        # 2) sw - sum_{free} wp_r = 0
        sw_cols = np.concatenate([[self.idx_sw], self.idx_wp[free_idx]])
        sw_vals = np.concatenate([[1.0], -np.ones(len(free_idx))])
        A_sw = sparse.csc_matrix((sw_vals, (np.zeros(len(sw_cols), dtype=int), sw_cols)), shape=(1, n_vars))

        dyn_rows = [A_norm, A_sw]
        dyn_lo = [np.array([1.0]), np.array([0.0])]
        dyn_hi = [np.array([1.0]), np.array([0.0])]

        if n_coned > 0:
            rc, cc, vc = [], [], []
            for k, r_idx in enumerate(coned_idx):
                x1, y1, d1, x2, y2, d2 = cones[r_idx]  # type: ignore
                rc.extend([2 * k, 2 * k, 2 * k, 2 * k + 1, 2 * k + 1, 2 * k + 1])
                cc.extend([self.idx_wp[r_idx], idx_ac[k], idx_bc[k], self.idx_wp[r_idx], idx_ac[k], idx_bc[k]])
                vc.extend([-2.0, x1 / d1, y1 / d1, -2.0, x2 / d2, y2 / d2])
            dyn_rows.append(sparse.csc_matrix((vc, (rc, cc)), shape=(2 * n_coned, n_vars)))
            dyn_lo.append(np.zeros(2 * n_coned))
            dyn_hi.append(np.full(2 * n_coned, +inf))

        A_csc = sparse.vstack([A_top] + dyn_rows, format="csc")
        row_lo = np.concatenate([self.lo_static] + dyn_lo)
        row_hi = np.concatenate([self.hi_static] + dyn_hi)

        col_cost = np.zeros(n_vars, dtype=np.float64)
        col_cost[self.idx_M] = 1.0

        col_lo = np.full(n_vars, -inf, dtype=np.float64)
        col_hi = np.full(n_vars, +inf, dtype=np.float64)
        col_lo[self.idx_M] = 0.01  # Strictly positive M; Farkas-infeasible leaves hit M = 0.01 cleanly!
        col_lo[self.idx_w0] = 0.0
        col_lo[self.idx_sw] = 0.0
        col_lo[self.idx_wp] = 0.0
        col_lo[self.idx_wm] = 0.0

        lp = highspy.HighsLp()
        lp.num_col_ = n_vars
        lp.num_row_ = A_csc.shape[0]
        lp.col_cost_ = col_cost
        lp.col_lower_ = col_lo
        lp.col_upper_ = col_hi
        lp.row_lower_ = row_lo
        lp.row_upper_ = row_hi
        lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
        lp.a_matrix_.start_ = A_csc.indptr
        lp.a_matrix_.index_ = A_csc.indices
        lp.a_matrix_.value_ = A_csc.data

        h = highspy.Highs()
        h.setOptionValue("output_flag", False)
        h.setOptionValue("threads", 1)
        h.setOptionValue("time_limit", 10.0)
        h.passModel(lp)
        h.run()
        status = h.getModelStatus()
        if status != highspy.HighsModelStatus.kOptimal:
            h.setOptionValue("solver", "ipm")
            h.run()
            status = h.getModelStatus()
        assert status == highspy.HighsModelStatus.kOptimal, f"HiGHS non-optimal status: {status}"

        sol = h.getSolution()
        x = np.array(sol.col_value, dtype=np.float64)
        M_val = float(x[self.idx_M])
        lam_grid = M_val  # Because B = 2*(M - Phi) = 1.0, lambda = M / B = M directly!

        a_full = np.zeros(R, dtype=np.float64)
        b_full = np.zeros(R, dtype=np.float64)
        for k, r_idx in enumerate(coned_idx):
            a_full[r_idx] = x[idx_ac[k]]
            b_full[r_idx] = x[idx_bc[k]]

        out = {
            "M": M_val,
            "phi": M_val - 0.5,
            "lambda_grid": lam_grid,
            "lambda": lam_grid,
            "w0": float(x[self.idx_w0]),
            "wp": x[self.idx_wp].copy(),
            "wm": x[self.idx_wm].copy(),
            "u_eff": x[self.idx_ue].copy(),
            "v_eff": x[self.idx_ve].copy(),
            "a": a_full,
            "b": b_full,
        }
        if return_duals:
            row_dual = np.array(sol.row_dual, dtype=np.float64)
            nK = len(self.theta_K)
            nG = len(self.theta_G)
            # Rescale duals by 1 / (2 * dual_norm) so they remain in physical Fourier measure units:
            dual_norm = max(1e-6, float(row_dual[n_static_rows]))  # dual of 2*(M - Phi) = 1 is ~ lambda_leaf > 0
            out["pi_K"] = np.maximum(0.0, row_dual[self.row_offset_K : self.row_offset_K + nK]) / (2.0 * dual_norm)
            out["pi_G"] = np.maximum(0.0, -row_dual[self.row_offset_G : self.row_offset_G + nG]) / (2.0 * dual_norm)
        if verify_continuous:
            out["lambda_continuous"] = rigorous_continuous_verify_leaf(
                self.P, self.R, self.lam, cones, out, e_trig=self.e_trig
            )
            out["lambda"] = out["lambda_continuous"]
        return out


class ClarabelExactLeafSolver:
    """Exact Clarabel SOCP and 3x3 Sylvester-Minor PSD3W leaf solver using B = 2*(M - Phi) = 1 normalization."""

    def __init__(
        self,
        P: int = 6,
        R: int = 48,
        lam: float = 0.5,
        use_psd3w: bool = False,
        n_grid_K: Optional[int] = None,
        n_grid_G: Optional[int] = None,
        n_grid_W: Optional[int] = None,
        e_trig: Optional[Dict] = None,
    ) -> None:
        self.P = P
        self.R = R
        self.lam = lam
        self.alpha = 2.0 * math.pi / P
        self.use_psd3w = use_psd3w
        self.e_trig = e_trig
        self.I0, self.I_re, self.I_im, self.I_abs = compute_laplace_integrals(P, R, lam)

        if n_grid_K is None:
            n_grid_K = max(160, 4 * R)
        if n_grid_G is None:
            n_grid_G = max(320, 8 * R)
        if n_grid_W is None:
            n_grid_W = max(140, 3 * R)

        self.theta_K = np.linspace(0.0, self.alpha, n_grid_K + 1)
        self.theta_G = np.linspace(0.0, 2.0 * self.alpha, n_grid_G + 1)
        rs = np.arange(1, R + 1, dtype=np.float64)[None, :]

        self.cos_K = np.cos(self.theta_K[:, None] * rs)
        self.cos_G = np.cos(self.theta_G[:, None] * rs)
        self.sin_G = np.sin(self.theta_G[:, None] * rs)
        if e_trig is not None:
            ks = np.arange(1, e_trig["deg"] + 1, dtype=np.float64)[None, :]
            self.env_G = (
                e_trig["c0"]
                + np.cos(self.theta_G[:, None] * ks) @ e_trig["a"]
                + np.sin(self.theta_G[:, None] * ks) @ e_trig["b"]
            )
        else:
            self.env_G = np.exp(self.lam * (self.theta_G / self.alpha))

        if use_psd3w:
            self.theta_W = np.linspace(0.0, self.alpha, n_grid_W + 1)
            self.cos_W = np.cos(self.theta_W[:, None] * rs)
            self.sin_W = np.sin(self.theta_W[:, None] * rs)

    def solve_leaf(self, cones: List[ConeType], verify_continuous: bool = True, max_time_sec: float = 10.0) -> Dict:
        R = self.R
        coned_idx = [r for r, c in enumerate(cones) if c is not None]
        n_coned = len(coned_idx)
        coned_pos = {r: k for k, r in enumerate(coned_idx)}
        is_free = np.array([c is None for c in cones], dtype=bool)
        free_idx = np.where(is_free)[0]

        idx_M = 0
        idx_w0 = 1
        idx_w0eff = 2
        idx_sw = 3
        idx_wp = np.arange(4, R + 4)
        idx_wm = np.arange(R + 4, 2 * R + 4)
        idx_c = np.arange(2 * R + 4, 3 * R + 4)
        idx_ue = np.arange(3 * R + 4, 4 * R + 4)
        idx_ve = np.arange(4 * R + 4, 5 * R + 4)
        if self.use_psd3w:
            idx_Wmax = 5 * R + 4
            idx_s = np.arange(5 * R + 5, 6 * R + 5)
            idx_p = np.arange(6 * R + 5, 7 * R + 5)
            idx_q = np.arange(7 * R + 5, 8 * R + 5)
            n_base = 8 * R + 5
        else:
            n_base = 5 * R + 4
        idx_ac = np.arange(n_base, n_base + n_coned)
        idx_bc = np.arange(n_base + n_coned, n_base + 2 * n_coned)
        n_vars = n_base + 2 * n_coned

        q_obj = np.zeros(n_vars, dtype=np.float64)
        q_obj[idx_M] = 1.0

        blocks_A = []
        blocks_b = []
        cone_specs = []

        # ZeroConeT(R + 3):
        # row 0: 2*M - 2*I0*w0eff - 4*sum_{free} |I_r|*wp_r + 2*sum(I_re*ue + I_im*ve) = 1.0
        # row 1: w0eff - w0 (- Wmax - sum s_r) = 0
        # row 2: sw - sum_{free} wp_r = 0
        # rows 3..R+2: c_r - wp_r + wm_r = 0
        zr, zc, zv = [], [], []
        norm_cols = np.concatenate([[idx_M, idx_w0eff], idx_wp[free_idx], idx_ue, idx_ve])
        norm_vals = np.concatenate([[2.0, -2.0 * self.I0], -4.0 * self.I_abs[free_idx], 2.0 * self.I_re, 2.0 * self.I_im])
        zr.extend([0] * len(norm_cols))
        zc.extend([int(c) for c in norm_cols])
        zv.extend([float(v) for v in norm_vals])

        zr.extend([1, 1])
        zc.extend([idx_w0eff, idx_w0])
        zv.extend([1.0, -1.0])
        if self.use_psd3w:
            zr.append(1)
            zc.append(idx_Wmax)
            zv.append(-1.0)
            for r_idx in range(R):
                zr.append(1)
                zc.append(int(idx_s[r_idx]))
                zv.append(-1.0)

        zr.append(2)
        zc.append(idx_sw)
        zv.append(1.0)
        for r_idx in free_idx:
            zr.append(2)
            zc.append(int(idx_wp[r_idx]))
            zv.append(-1.0)

        for r_idx in range(R):
            zr.extend([3 + r_idx, 3 + r_idx, 3 + r_idx])
            zc.extend([int(idx_c[r_idx]), int(idx_wp[r_idx]), int(idx_wm[r_idx])])
            zv.extend([1.0, -1.0, 1.0])

        z_rhs = np.zeros(R + 3, dtype=np.float64)
        z_rhs[0] = 1.0
        blocks_A.append(sparse.csc_matrix((zv, (zr, zc)), shape=(R + 3, n_vars)))
        blocks_b.append(z_rhs)
        cone_specs.append(clarabel.ZeroConeT(R + 3))

        nn_list = []
        b_nn_list = []

        # M >= 0.01 (-M <= -0.01), w0eff >= 0, wp >= 0, wm >= 0
        sign_cols = np.concatenate([[idx_M, idx_w0eff], idx_wp, idx_wm])
        sign_b = np.zeros(len(sign_cols), dtype=np.float64)
        sign_b[0] = -0.01
        nn_list.append(
            sparse.csc_matrix(
                (-np.ones(len(sign_cols)), (np.arange(len(sign_cols)), sign_cols)),
                shape=(len(sign_cols), n_vars),
            )
        )
        b_nn_list.append(sign_b)

        if n_coned > 0:
            rc, cc, vc = [], [], []
            for k, r_idx in enumerate(coned_idx):
                x1, y1, d1, x2, y2, d2 = cones[r_idx]  # type: ignore
                rc.extend([2 * k, 2 * k, 2 * k, 2 * k + 1, 2 * k + 1, 2 * k + 1])
                cc.extend([idx_wp[r_idx], idx_ac[k], idx_bc[k], idx_wp[r_idx], idx_ac[k], idx_bc[k]])
                vc.extend([2.0, -x1 / d1, -y1 / d1, 2.0, -x2 / d2, -y2 / d2])
            nn_list.append(sparse.csc_matrix((vc, (rc, cc)), shape=(2 * n_coned, n_vars)))
            b_nn_list.append(np.zeros(2 * n_coned))

        nK = len(self.theta_K)
        AK = np.zeros((nK, n_vars), dtype=np.float64)
        AK[:, idx_w0] = -1.0
        AK[:, idx_c] = -2.0 * self.cos_K
        nn_list.append(sparse.csc_matrix(AK))
        b_nn_list.append(np.zeros(nK))

        nG = len(self.theta_G)
        AG = np.zeros((nG, n_vars), dtype=np.float64)
        AG[:, idx_M] = -self.env_G
        AG[:, idx_w0eff] = 1.0
        AG[:, idx_sw] = 2.0
        AG[:, idx_ue] = -self.cos_G
        AG[:, idx_ve] = -self.sin_G
        nn_list.append(sparse.csc_matrix(AG))
        b_nn_list.append(np.zeros(nG))

        if self.use_psd3w:
            nW = len(self.theta_W)
            AW = np.zeros((nW, n_vars), dtype=np.float64)
            AW[:, idx_Wmax] = -1.0
            AW[:, idx_p] = self.cos_W
            AW[:, idx_q] = self.sin_W
            nn_list.append(sparse.csc_matrix(AW))
            b_nn_list.append(np.zeros(nW))

        A_nn = sparse.vstack(nn_list, format="csc")
        b_nn = np.concatenate(b_nn_list)
        blocks_A.append(A_nn)
        blocks_b.append(b_nn)
        cone_specs.append(clarabel.NonnegativeConeT(A_nn.shape[0]))

        sr, sc, sv = [], [], []
        if not self.use_psd3w:
            for r_idx in range(R):
                br = 3 * r_idx
                sr.extend([br, br + 1, br + 2])
                sc.extend([idx_wm[r_idx], idx_ue[r_idx], idx_ve[r_idx]])
                sv.extend([-2.0, -1.0, -1.0])
                if r_idx in coned_pos:
                    k = coned_pos[r_idx]
                    sr.extend([br + 1, br + 2])
                    sc.extend([idx_ac[k], idx_bc[k]])
                    sv.extend([-1.0, -1.0])
                cone_specs.append(clarabel.SecondOrderConeT(3))
            blocks_A.append(sparse.csc_matrix((sv, (sr, sc)), shape=(3 * R, n_vars)))
            blocks_b.append(np.zeros(3 * R))
        else:
            rt2 = math.sqrt(2.0)
            for r_idx in range(R):
                br = 6 * r_idx
                sr.extend([br, br + 1, br + 2, br + 2, br + 3, br + 4, br + 5, br + 5])
                sc.extend([
                    idx_s[r_idx],
                    idx_p[r_idx],
                    idx_wm[r_idx],
                    idx_ue[r_idx],
                    idx_q[r_idx],
                    idx_ve[r_idx],
                    idx_wm[r_idx],
                    idx_ue[r_idx],
                ])
                sv.extend([-2.0, -rt2, -4.0, +2.0, -rt2, +2.0 * rt2, -4.0, -2.0])
                if r_idx in coned_pos:
                    k = coned_pos[r_idx]
                    sr.extend([br + 2, br + 4, br + 5])
                    sc.extend([idx_ac[k], idx_bc[k], idx_ac[k]])
                    sv.extend([+2.0, +2.0 * rt2, -2.0])
                cone_specs.append(clarabel.PSDTriangleConeT(3))
            blocks_A.append(sparse.csc_matrix((sv, (sr, sc)), shape=(6 * R, n_vars)))
            blocks_b.append(np.zeros(6 * R))

        A_mat = sparse.vstack(blocks_A, format="csc")
        b_vec = np.concatenate(blocks_b)
        P_mat = sparse.csc_matrix((n_vars, n_vars), dtype=np.float64)

        settings = clarabel.DefaultSettings()
        settings.verbose = False
        settings.time_limit = max_time_sec
        settings.tol_gap_abs = 1e-9
        settings.tol_gap_rel = 1e-9
        settings.tol_feas = 1e-9

        solver = clarabel.DefaultSolver(P_mat, q_obj, A_mat, b_vec, cone_specs, settings)
        sol = solver.solve()
        x = np.array(sol.x, dtype=np.float64)
        M_val = float(x[idx_M])
        lam_grid = M_val

        a_full = np.zeros(R, dtype=np.float64)
        b_full = np.zeros(R, dtype=np.float64)
        for k, r_idx in enumerate(coned_idx):
            a_full[r_idx] = x[idx_ac[k]]
            b_full[r_idx] = x[idx_bc[k]]

        out = {
            "status": str(sol.status),
            "M": M_val,
            "phi": M_val - 0.5,
            "lambda_grid": lam_grid,
            "lambda": lam_grid,
            "w0": float(x[idx_w0]),
            "w0_eff": float(x[idx_w0eff]),
            "wp": x[idx_wp].copy(),
            "wm": x[idx_wm].copy(),
            "u_eff": x[idx_ue].copy(),
            "v_eff": x[idx_ve].copy(),
            "u": x[idx_ue] + a_full,
            "v": x[idx_ve] + b_full,
            "a": a_full,
            "b": b_full,
        }
        if self.use_psd3w:
            out["Wmax"] = float(x[idx_Wmax])
            out["s"] = x[idx_s].copy()
            out["p"] = x[idx_p].copy()
            out["q"] = x[idx_q].copy()
        if verify_continuous:
            out["lambda_continuous"] = rigorous_continuous_verify_leaf(
                self.P, self.R, self.lam, cones, out, e_trig=self.e_trig
            )
            out["lambda"] = out["lambda_continuous"]
        return out

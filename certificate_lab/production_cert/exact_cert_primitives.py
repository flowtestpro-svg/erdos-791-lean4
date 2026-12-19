"""Exact rational and integer primitives for Laplace-Fourier dual certificates in Erdos Problem 791.

Implements:
1. Univariate and bivariate integer polynomial arithmetic mirroring standalone Lean 4 rational
   kernel operations (`pEval`, `pShift`, `pEval2BoundInt`, `pEvalBox`, `pEvalFracInt`).
2. Derivative-constrained smooth trigonometric lower-envelope construction (`funcE`) of degree
   d_E >= 8..16, certified via Fejer-Riesz-Lukacs sum-of-squares (SOS) factorization on the
   discrete-derivative operator and outward-rounded interval-box anchor tables (`EnvAnchorWit`).
3. Zero-pivot-safe full-diagonal-pivoted rational LDL^T congruence factorization cleared to
   primitive integer outer products:
       D_Q * Q_int = sum_{j=1}^m d_j * (v_j @ v_j^T),   D_Q > 0,  d_j >= 0,  v_j in Z^d.
4. High-precision Kolmogorov-Szego minimum-phase cepstral Fejer-Riesz-Lukacs integer SOS
   quantization for difference-arc real cosine kernels (`checkTrigArcReal`) and general
   rational-chord trigonometric inequalities (`checkTrigArcGen`).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
import math
from typing import Any, Dict, List, Optional, Sequence, Tuple

import clarabel
import cvxpy as cp
import highspy
import numpy as np
from scipy import sparse


_HIGHS_SINGLE_THREAD_READY = False


def ensure_highs_single_thread() -> None:
    """Initialize HiGHS global scheduler in single-thread mode to prevent worker thread contention."""
    global _HIGHS_SINGLE_THREAD_READY
    if not _HIGHS_SINGLE_THREAD_READY:
        h_init = highspy.Highs()
        h_init.setOptionValue("output_flag", False)
        h_init.setOptionValue("threads", 1)
        highspy.Highs.resetGlobalScheduler(True)
        _HIGHS_SINGLE_THREAD_READY = True


# ============================================================================
# Section 1: Exact Integer Polynomial & Interval-Box Primitives
# ============================================================================

def poly_trim(p: List[int]) -> List[int]:
    out = list(p)
    while out and out[-1] == 0:
        out.pop()
    return out


def poly_add(p: Sequence[int], q: Sequence[int]) -> List[int]:
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def poly_sub(p: Sequence[int], q: Sequence[int]) -> List[int]:
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) - (q[i] if i < len(q) else 0) for i in range(n)]


def poly_scale(s: int, p: Sequence[int]) -> List[int]:
    return [int(s) * int(c) for c in p]


def poly_add2(P: Sequence[Sequence[int]], Q: Sequence[Sequence[int]]) -> List[List[int]]:
    n = max(len(P), len(Q))
    return [
        poly_add(P[i] if i < len(P) else [], Q[i] if i < len(Q) else [])
        for i in range(n)
    ]


def poly_sub2(P: Sequence[Sequence[int]], Q: Sequence[Sequence[int]]) -> List[List[int]]:
    n = max(len(P), len(Q))
    return [
        poly_sub(P[i] if i < len(P) else [], Q[i] if i < len(Q) else [])
        for i in range(n)
    ]


def poly_scale2(s: int, P: Sequence[Sequence[int]]) -> List[List[int]]:
    return [poly_scale(s, col) for col in P]


def poly_mul_theta(P: Sequence[Sequence[int]]) -> List[List[int]]:
    return [[0] + list(col) for col in P]


def poly_shift(p: Sequence[int]) -> List[List[int]]:
    """Expand p(theta + h) = sum_{j>=0} col_j(theta) * h^j as exact integer columns."""
    if not p:
        return []
    a0 = int(p[0])
    sr = poly_shift(p[1:])
    return poly_add2([[a0]], poly_add2(poly_mul_theta(sr), [[]] + sr))


def poly_eval_frac(p: Sequence[int], x: Fraction) -> Fraction:
    acc = Fraction(0, 1)
    for coeff in reversed(p):
        acc = Fraction(int(coeff), 1) + x * acc
    return acc


def poly_eval_abs_frac(p: Sequence[int], x: Fraction) -> Fraction:
    acc = Fraction(0, 1)
    for coeff in reversed(p):
        acc = Fraction(abs(int(coeff)), 1) + x * acc
    return acc


def poly_eval2_bound_frac(
    cols: Sequence[Sequence[int]],
    theta_ub: Fraction,
    h_ub: Fraction,
) -> Fraction:
    """Exact rational upper bound on |sum_{j>=0} col_j(theta) h^j| for 0 <= theta <= theta_ub, 0 <= h <= h_ub."""
    acc = Fraction(0, 1)
    for col in reversed(cols):
        acc = poly_eval_abs_frac(col, theta_ub) + h_ub * acc
    return acc


def int_ediv(a: int, b: int) -> int:
    """Euclidean floor division matching Lean Int.ediv for positive b > 0."""
    assert b > 0
    return a // b


def int_cdiv(a: int, b: int) -> int:
    """Outward ceiling division (a + b - 1).ediv(b) matching Lean for positive b > 0."""
    assert b > 0
    return (a + b - 1) // b


def poly_eval_box(x_num: int, x_den: int, p: Sequence[int]) -> Tuple[int, int]:
    """Outward integer interval enclosure of p(x_num / x_den) for x_num >= 0, x_den > 0."""
    assert x_num >= 0 and x_den > 0
    lo, hi = 0, 0
    for coeff in reversed(p):
        c = int(coeff)
        lo = c + int_ediv(x_num * lo, x_den)
        hi = c + int_cdiv(x_num * hi, x_den)
    return lo, hi


def scale_box(d_scale: int, box: Tuple[int, int], d_box: int) -> Tuple[int, int]:
    assert d_scale > 0 and d_box > 0
    return int_ediv(box[0] * d_box, d_scale), int_cdiv(box[1] * d_box, d_scale)


def box_add(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    return a[0] + b[0], a[1] + b[1]


def box_sub(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    return a[0] - b[1], a[1] - b[0]


def box_mul(a: Tuple[int, int], b: Tuple[int, int], d_box: int) -> Tuple[int, int]:
    products = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return int_ediv(min(products), d_box), int_cdiv(max(products), d_box)


def box_scale_coeff(c: int, a: Tuple[int, int], d_scale: int) -> Tuple[int, int]:
    p1, p2 = c * a[0], c * a[1]
    return int_ediv(min(p1, p2), d_scale), int_cdiv(max(p1, p2), d_scale)


def box_qi_mul(
    x: Tuple[Tuple[int, int], Tuple[int, int]],
    y: Tuple[Tuple[int, int], Tuple[int, int]],
    d_box: int,
) -> Tuple[Tuple[int, int], Tuple[int, int]]:
    re_b = box_sub(box_mul(x[0], y[0], d_box), box_mul(x[1], y[1], d_box))
    im_b = box_add(box_mul(x[0], y[1], d_box), box_mul(x[1], y[0], d_box))
    return re_b, im_b


def box_eval_func_e(
    z_box: Tuple[Tuple[int, int], Tuple[int, int]],
    e0_int: int,
    aE_list: Sequence[int],
    bE_list: Sequence[int],
    d_e: int,
    d_box: int,
) -> Tuple[int, int]:
    """Outward interval evaluation of funcE(z) over D_box for arbitrary degree len(aE_list)."""
    assert len(aE_list) == len(bE_list)
    acc = scale_box(d_e, (e0_int, e0_int), d_box)
    if not aE_list:
        return acc
    z_pow = z_box
    for k in range(len(aE_list)):
        if k > 0:
            z_pow = box_qi_mul(z_box, z_pow, d_box)
        term_re = box_scale_coeff(int(aE_list[k]), z_pow[0], d_e)
        term_im = box_scale_coeff(int(bE_list[k]), z_pow[1], d_e)
        acc = box_add(acc, box_add(term_re, term_im))
    return acc


# ============================================================================
# Section 2: Zero-Pivot-Safe Exact Integer Congruence Factorization
# ============================================================================

def _lcm(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return 0
    return abs(a * b) // math.gcd(a, b)


def _lcm_many(values: Sequence[int]) -> int:
    return reduce(_lcm, values, 1) if values else 1


def _gcd_many(values: Sequence[int]) -> int:
    res = 0
    for val in values:
        res = math.gcd(res, abs(val))
    return res


def exact_ldl_congruence_factor(Q_int_in: Sequence[Sequence[int]]) -> Dict[str, Any]:
    """Certify Q_int >= 0 via full-diagonal-pivoted rational LDL^T cleared to primitive integer vectors:
        D_Q * Q_int = sum_{j=1}^m d_j * (v_j @ v_j^T),  D_Q > 0, d_j > 0, v_j in Z^d.
    """
    d = len(Q_int_in)
    if d == 0:
        raise ValueError("Matrix dimension must be positive.")
    Q_int = [[int(Q_int_in[i][j]) for j in range(d)] for i in range(d)]
    for i in range(d):
        if len(Q_int[i]) != d:
            raise ValueError("Matrix must be square.")
        for j in range(i + 1, d):
            if Q_int[i][j] != Q_int[j][i]:
                raise ValueError(f"Matrix is asymmetric at ({i}, {j}).")

    rem = [[Fraction(Q_int[i][j], 1) for j in range(d)] for i in range(d)]
    for i in range(d):
        if rem[i][i] < 0:
            raise ValueError(f"Negative diagonal entry Q[{i},{i}] = {rem[i][i]}.")

    rational_weights: List[Fraction] = []
    primitive_vectors: List[List[int]] = []
    pivot_order: List[int] = []
    eliminated = [False] * d

    for _ in range(d):
        best_idx = -1
        best_diag = Fraction(-1, 1)
        for i in range(d):
            if rem[i][i] < 0:
                raise ValueError(f"Negative Schur diagonal rem[{i},{i}] = {rem[i][i]}.")
            if not eliminated[i] and rem[i][i] > best_diag:
                best_diag = rem[i][i]
                best_idx = i

        if best_idx == -1 or best_diag == 0:
            for i in range(d):
                for j in range(d):
                    if rem[i][j] != 0:
                        raise ValueError(f"Zero diagonal pivot with nonzero off-diagonal rem[{i},{j}] = {rem[i][j]}.")
            break

        p = best_idx
        alpha = rem[p][p]
        eliminated[p] = True
        pivot_order.append(p)
        col = [rem[i][p] / alpha for i in range(d)]

        for i in range(d):
            ci = col[i]
            if ci == 0:
                continue
            alpha_ci = alpha * ci
            for j in range(i, d):
                val = rem[i][j] - alpha_ci * col[j]
                rem[i][j] = val
                rem[j][i] = val

        den_lcm = _lcm_many([c.denominator for c in col])
        scaled_vec = [int(c.numerator * (den_lcm // c.denominator)) for c in col]
        vec_gcd = _gcd_many(scaled_vec)
        sign = 1 if scaled_vec[p] >= 0 else -1
        prim_vec = [sign * (x // vec_gcd) for x in scaled_vec]

        scale_ratio = Fraction(vec_gcd, den_lcm)
        rational_weights.append(alpha * scale_ratio * scale_ratio)
        primitive_vectors.append(prim_vec)

    for i in range(d):
        for j in range(d):
            if rem[i][j] != 0:
                raise ValueError("Nonzero elimination residual.")

    if not rational_weights:
        D_Q = 1
        weights_d: List[int] = []
        vectors_v: List[List[int]] = []
    else:
        D_Q = _lcm_many([w.denominator for w in rational_weights])
        weights_d = [int(w.numerator * (D_Q // w.denominator)) for w in rational_weights]
        g = math.gcd(D_Q, _gcd_many(weights_d))
        if g > 1:
            D_Q //= g
            weights_d = [w // g for w in weights_d]
        vectors_v = primitive_vectors

    # Immediate exact integer self-check
    assert D_Q > 0
    for a in range(d):
        for b in range(d):
            lhs = D_Q * Q_int[a][b]
            rhs = sum(dj * vj[a] * vj[b] for dj, vj in zip(weights_d, vectors_v))
            assert lhs == rhs, f"Congruence mismatch at ({a},{b}): {lhs} != {rhs}"

    return {
        "dim": d,
        "rank": len(weights_d),
        "D_Q": int(D_Q),
        "Q_int": Q_int,
        "d_weights": weights_d,
        "v_vectors": vectors_v,
        "pivot_order": pivot_order,
    }


# ============================================================================
# Section 3: Exact Lean-Mirroring Fejer-Riesz-Lukacs 1D Integer SOS Operations
# ============================================================================

def lean_trig_sq_real(ps: Sequence[int]) -> Tuple[int, List[int]]:
    c0 = 0
    acc: List[int] = []
    for idx, a in enumerate(ps):
        a_i = int(a)
        c0 += a_i * a_i
        rest = ps[idx + 1 :]
        n = max(len(rest), len(acc))
        acc = [(acc[j] if j < len(acc) else 0) + (a_i * int(rest[j]) if j < len(rest) else 0) for j in range(n)]
    return c0, acc


def lean_mul_lin_real(q0: int, qs: Sequence[int]) -> Tuple[int, List[int]]:
    """Multiply real symmetric trigonometric square (q0 + 2 sum_{r>=1} qs_r cos(r theta)) by (2 cos theta - 1)."""
    def go(p2: int, p1: int, seq: Sequence[int]) -> List[int]:
        if not seq:
            return [p2 - p1, p1]
        q = int(seq[0])
        return [p2 - p1 + q] + go(p1, q, seq[1:])

    res = go(0, 0, qs)
    if not res:
        return -q0, [q0]
    c0 = res[0]
    rest = res[1:]
    return 2 * c0 - q0, poly_add([q0], rest)


def lean_trig_err_real(sc: int, ts: Sequence[int], wps: Sequence[int], wms: Sequence[int]) -> int:
    n = max(len(ts), len(wps))
    err = 0
    for i in range(n):
        c_val = int(ts[i]) if i < len(ts) else 0
        w_diff = (int(wps[i]) - int(wms[i])) if i < len(wps) else 0
        err += abs(c_val - sc * w_diff)
    return err


def lean_pair_add(p: Sequence[Tuple[int, int]], q: Sequence[Tuple[int, int]]) -> List[Tuple[int, int]]:
    n = max(len(p), len(q))
    out: List[Tuple[int, int]] = []
    for i in range(n):
        a1, b1 = p[i] if i < len(p) else (0, 0)
        a2, b2 = q[i] if i < len(q) else (0, 0)
        out.append((int(a1) + int(a2), int(b1) + int(b2)))
    return out


def lean_trig_sq_complex(ps: Sequence[Tuple[int, int]]) -> Tuple[int, List[Tuple[int, int]]]:
    c0 = 0
    acc: List[Tuple[int, int]] = []
    for idx, (a0, b0) in enumerate(ps):
        a, b = int(a0), int(b0)
        c0 += a * a + b * b
        s0, d0 = a + b, b - a
        rest = ps[idx + 1 :]
        n = max(len(rest), len(acc))
        new_acc: List[Tuple[int, int]] = []
        for j in range(n):
            c_old, s_old = acc[j] if j < len(acc) else (0, 0)
            if j < len(rest):
                ar, br = int(rest[j][0]), int(rest[j][1])
                p1 = a * (ar - br)
                new_acc.append((c_old + p1 + br * s0, s_old + p1 + ar * d0))
            else:
                new_acc.append((c_old, s_old))
        acc = new_acc
    return c0, acc


def lean_mul_lin_complex(
    ha: int,
    hb: int,
    g: int,
    q0: int,
    qs: Sequence[Tuple[int, int]],
) -> Tuple[int, List[Tuple[int, int]]]:
    """Multiply complex trigonometric square by (2*ha*cos(theta) + 2*hb*sin(theta) + g)."""
    c2, s2, c1, s1 = 0, 0, 0, 0
    out_lin: List[Tuple[int, int]] = []
    for u0, v0 in qs:
        u, v = int(u0), int(v0)
        out_lin.append((c2 + ha * u + hb * v, s2 + ha * v - hb * u))
        c2, s2, c1, s1 = (
            c1 + g * u,
            s1 + g * v,
            ha * u - hb * v,
            ha * v + hb * u,
        )
    out_lin.append((c2, s2))
    out_lin.append((c1, s1))
    first_c0 = out_lin[0][0]
    rest = out_lin[1:]
    return g * q0 + 2 * first_c0, lean_pair_add([(ha * q0, hb * q0)], rest)


def lean_trig_err_l1(sc: int, ts: Sequence[Tuple[int, int]], us: Sequence[int], vs: Sequence[int]) -> int:
    n = max(len(ts), len(us))
    err = 0
    for i in range(n):
        c_v, s_v = ts[i] if i < len(ts) else (0, 0)
        u_v = int(us[i]) if i < len(us) else 0
        v_v = int(vs[i]) if i < len(vs) else 0
        err += abs(int(c_v) - sc * u_v) + abs(int(s_v) - sc * v_v)
    return err


# ============================================================================
# Section 4: High-Precision Kolmogorov-Szego Cepstral SOS Factorizer
# ============================================================================

def _spectral_factor_circle(c0: float, c_harmonics: np.ndarray, is_real: bool = False, n_fft: int = 32768) -> np.ndarray:
    """Compute causal minimum-phase spectral factor P(z) of T(theta) = c0 + 2 sum_{r=1}^deg Re(c_r e^{-i r theta}) >= 0."""
    deg = len(c_harmonics)
    if deg == 0:
        val0 = math.sqrt(max(0.0, float(c0)))
        return np.array([val0], dtype=np.float64 if is_real else np.complex128)

    theta = (2.0 * math.pi / n_fft) * np.arange(n_fft, dtype=np.float64)
    ks = np.arange(1, deg + 1, dtype=np.float64)
    # Vectorized FFT evaluation on S^1!
    spec = np.zeros(n_fft, dtype=np.complex128)
    spec[0] = float(c0)
    if is_real:
        ch = np.asarray(c_harmonics, dtype=np.float64)
        spec[1 : deg + 1] = ch
        spec[n_fft - deg : n_fft] = ch[::-1]
    else:
        # 2 * (re * cos(r th) + im * sin(r th)) = (re - i im) e^{i r th} + (re + i im) e^{-i r th}
        ch = np.asarray(c_harmonics, dtype=np.complex128)
        spec[1 : deg + 1] = np.conj(ch)
        spec[n_fft - deg : n_fft] = ch[::-1]
    val = np.real(np.fft.ifft(spec) * n_fft)
    val_clamped = np.maximum(val, 1e-16)
    log_amp = 0.5 * np.log(val_clamped)

    cep = np.fft.ifft(log_amp)
    cep_causal = np.zeros(n_fft, dtype=np.complex128)
    cep_causal[0] = cep[0]
    cep_causal[1 : n_fft // 2] = 2.0 * cep[1 : n_fft // 2]
    cep_causal[n_fft // 2] = cep[n_fft // 2]

    H_outer = np.exp(np.fft.fft(cep_causal))
    p_all = np.fft.ifft(H_outer)
    p_poly = p_all[: deg + 1]
    if is_real:
        return np.real(p_poly)
    return np.conj(p_poly)


def _eval_trig_circle_fft(c0: float, c_harmonics: np.ndarray, is_real: bool = False, n_eval: int = 16384) -> np.ndarray:
    """Evaluate c0 + 2 sum_{r=1}^deg Re(c_r e^{-i r theta}) on n_eval equispaced points of S^1 via FFT."""
    deg = len(c_harmonics)
    if deg == 0:
        return np.full(n_eval, float(c0), dtype=np.float64)
    spec = np.zeros(n_eval, dtype=np.complex128)
    spec[0] = float(c0)
    if is_real:
        ch = np.asarray(c_harmonics, dtype=np.float64)
        spec[1 : deg + 1] = ch
        spec[n_eval - deg : n_eval] = ch[::-1]
    else:
        ch = np.asarray(c_harmonics, dtype=np.complex128)
        spec[1 : deg + 1] = np.conj(ch)
        spec[n_eval - deg : n_eval] = ch[::-1]
    return np.real(np.fft.ifft(spec) * n_eval)


def fit_high_precision_arc_sos(
    c0_target: float,
    u_target: np.ndarray,
    v_target: Optional[np.ndarray],
    ha: int,
    hb: int,
    g: int,
    is_real_K: bool = False,
    D_pq: int = 100_000_000,
) -> Dict[str, Any]:
    """Decompose F(theta) = c0 + sum_{r=1}^R (u_r cos(r theta) + v_r sin(r theta)) >= 0 on
    {2*ha*cos(theta) + 2*hb*sin(theta) + g >= 0} into high-precision H1-regularized integer
    Kolmogorov-Szego SOS polynomials (P_int, Q_int).
    """
    ensure_highs_single_thread()
    R = len(u_target)
    if R == 0:
        p0_val = int(math.floor(math.sqrt(max(0.0, c0_target)) * D_pq))
        if is_real_K:
            return {"P_int": [p0_val], "Q_int": [], "t0_int": p0_val * p0_val, "ts_int": [], "D_pq": D_pq}
        return {"P_int": [(p0_val, 0)], "Q_int": [], "t0_int": p0_val * p0_val, "ts_int": [], "D_pq": D_pq}

    eps_grid = 1.5e-5
    if is_real_K:
        n_half = max(1024, 18 * R)
        th_unif = np.linspace(0.0, math.pi, n_half + 1)
        th_arc = np.linspace(0.0, min(math.pi, math.pi / 3.0 + 0.08), 513)
        th = np.unique(np.concatenate([th_unif, th_arc]))
        W_chord = 2.0 * np.cos(th) - 1.0
        ks_F = np.arange(1, R + 1, dtype=np.float64)[None, :]
        F_vals = c0_target + np.cos(th[:, None] * ks_F) @ u_target
        if R > 1:
            ks_Q = np.arange(1, R, dtype=np.float64)[None, :]
            B_Q = np.hstack([np.ones((len(th), 1)), 2.0 * np.cos(th[:, None] * ks_Q)])
            h1_diag = 1.0 + 0.02 * (np.arange(1, R, dtype=np.float64) ** 2)
        else:
            B_Q = np.ones((len(th), 1))
            h1_diag = np.zeros(0, dtype=np.float64)
    else:
        assert v_target is not None
        n_unif = max(1536, 24 * R)
        th_unif = np.linspace(0.0, 2.0 * math.pi, n_unif, endpoint=False)
        th_end = 2.0 * math.atan2(float(hb), float(ha)) if (ha != 0 or hb != 0) else math.pi
        th_arc = np.mod(np.linspace(-0.08, th_end + 0.08, 641), 2.0 * math.pi)
        th = np.unique(np.concatenate([th_unif, th_arc]))
        W_chord = 2.0 * ha * np.cos(th) + 2.0 * hb * np.sin(th) + float(g)
        ks_F = np.arange(1, R + 1, dtype=np.float64)[None, :]
        F_vals = c0_target + np.cos(th[:, None] * ks_F) @ u_target + np.sin(th[:, None] * ks_F) @ v_target
        if R > 1:
            ks_Q = np.arange(1, R, dtype=np.float64)[None, :]
            B_Q = np.hstack([np.ones((len(th), 1)), 2.0 * np.cos(th[:, None] * ks_Q), 2.0 * np.sin(th[:, None] * ks_Q)])
            k_1d = 1.0 + 0.02 * (np.arange(1, R, dtype=np.float64) ** 2)
            h1_diag = np.concatenate([k_1d, k_1d])
        else:
            B_Q = np.ones((len(th), 1))
            h1_diag = np.zeros(0, dtype=np.float64)

    # Strictly convex H1-regularized QP solved via Clarabel:
    # Columns: q (n_q), s_c0 (1)
    n_q = B_Q.shape[1]
    idx_s = n_q
    n_col = n_q + 1
    n_pts = len(th)

    reg_weight = 1.0e-6
    q_cost = np.zeros(n_col, dtype=np.float64)
    q_cost[0] = reg_weight
    q_cost[idx_s] = 1.0

    p_diag = np.zeros(n_col, dtype=np.float64)
    p_diag[0] = 1.0e-8
    if n_q > 1:
        p_diag[1:n_q] = reg_weight * h1_diag
    p_diag[idx_s] = 1.0e-8
    P_qp = sparse.diags(p_diag, format="csc")

    # Constraints (A_qp @ x <= b_qp):
    # 1) -B_Q @ q <= -eps_grid
    # 2) (W_chord * B_Q) @ q - s_c0 <= F_vals - eps_grid
    # 3) -q_0 <= 0, -s_c0 <= 0
    A_q_stack = sparse.csc_matrix(np.vstack([-B_Q, W_chord[:, None] * B_Q]))
    s_rows = np.arange(n_pts, 2 * n_pts, dtype=np.int32)
    A_s_col = sparse.csc_matrix(
        (-np.ones(n_pts, dtype=np.float64), (s_rows, np.zeros(n_pts, dtype=np.int32))),
        shape=(2 * n_pts, 1),
    )
    A_main = sparse.hstack([A_q_stack, A_s_col], format="csc")
    A_sign = sparse.csc_matrix(
        ([-1.0, -1.0], ([0, 1], [0, idx_s])),
        shape=(2, n_col),
    )
    A_qp = sparse.vstack([A_main, A_sign], format="csc")
    b_qp = np.concatenate([
        np.full(n_pts, -eps_grid, dtype=np.float64),
        F_vals - eps_grid,
        np.zeros(2, dtype=np.float64),
    ])

    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.time_limit = 10.0
    settings.tol_gap_abs = 1e-9
    settings.tol_gap_rel = 1e-9
    settings.tol_feas = 1e-9

    qp_solver = clarabel.DefaultSolver(P_qp, q_cost, A_qp, b_qp, [clarabel.NonnegativeConeT(A_qp.shape[0])], settings)
    qp_res = qp_solver.solve()
    sol = np.array(qp_res.x, dtype=np.float64)
    q_vec = sol[:n_q]
    s_c0 = max(0.0, float(sol[idx_s]))

    c0_work = c0_target + s_c0 + 2.0e-6
    D2 = float(D_pq * D_pq)

    if is_real_K:
        q0 = max(1e-7, float(q_vec[0]))
        q_harm = q_vec[1:] if R > 1 else np.zeros(0, dtype=np.float64)
        tq_vals = _eval_trig_circle_fft(q0, q_harm, is_real=True, n_eval=16384)
        min_tq = float(np.min(tq_vals))
        if min_tq < 1.5e-6:
            q0 += (1.5e-6 - min_tq) + 5.0e-7
        Q_float = _spectral_factor_circle(q0, q_harm, is_real=True, n_fft=65536)
        QK_int = [int(round(v * D_pq)) for v in Q_float]

        q0_int, qs_int = lean_trig_sq_real(QK_int)
        m0_int, ms_int = lean_mul_lin_real(q0_int, qs_int)
        p0_rem = c0_work - (m0_int / D2)
        ps_rem = np.array(
            [0.5 * u_target[r_idx] - ((ms_int[r_idx] / D2) if r_idx < len(ms_int) else 0.0) for r_idx in range(R)],
            dtype=np.float64,
        )
        tp_vals = _eval_trig_circle_fft(p0_rem, ps_rem, is_real=True, n_eval=16384)
        min_tp = float(np.min(tp_vals))
        if min_tp < 1.5e-6:
            p0_rem += (1.5e-6 - min_tp) + 5.0e-7
        P_float = _spectral_factor_circle(p0_rem, ps_rem, is_real=True, n_fft=65536)
        PK_int = [int(round(v * D_pq)) for v in P_float]

        p0_i, ps_i = lean_trig_sq_real(PK_int)
        t0_i = p0_i + m0_int
        ts_i = poly_add(ps_i, ms_int)
        return {"P_int": PK_int, "Q_int": QK_int, "t0_int": t0_i, "ts_int": ts_i, "D_pq": D_pq}

    assert v_target is not None
    q0 = max(1e-7, float(q_vec[0]))
    if R > 1:
        q_harm = q_vec[1:R] + 1j * q_vec[R:]
    else:
        q_harm = np.zeros(0, dtype=np.complex128)
    tq_vals = _eval_trig_circle_fft(q0, q_harm, is_real=False, n_eval=16384)
    min_tq = float(np.min(tq_vals))
    if min_tq < 1.5e-6:
        q0 += (1.5e-6 - min_tq) + 5.0e-7
    Q_float = _spectral_factor_circle(q0, q_harm, is_real=False, n_fft=65536)
    QG_int = [(int(round(np.real(z) * D_pq)), int(round(np.imag(z) * D_pq))) for z in Q_float]

    q0_i, qs_i = lean_trig_sq_complex(QG_int)
    m0_i, ms_i = lean_mul_lin_complex(ha, hb, g, q0_i, qs_i)
    p0_rem = c0_work - (m0_i / D2)
    ps_rem = np.zeros(R, dtype=np.complex128)
    for r_idx in range(R):
        mc, ms_v = ms_i[r_idx] if r_idx < len(ms_i) else (0, 0)
        ps_rem[r_idx] = (0.5 * u_target[r_idx] - mc / D2) + 1j * (0.5 * v_target[r_idx] - ms_v / D2)

    tp_vals = _eval_trig_circle_fft(p0_rem, ps_rem, is_real=False, n_eval=16384)
    min_tp = float(np.min(tp_vals))
    if min_tp < 1.5e-6:
        p0_rem += (1.5e-6 - min_tp) + 5.0e-7
    P_float = _spectral_factor_circle(p0_rem, ps_rem, is_real=False, n_fft=65536)
    PG_int = [(int(round(np.real(z) * D_pq)), int(round(np.imag(z) * D_pq))) for z in P_float]

    p0_i, ps_i = lean_trig_sq_complex(PG_int)
    t0_i = p0_i + m0_i
    ts_i = lean_pair_add(ps_i, ms_i)
    return {"P_int": PG_int, "Q_int": QG_int, "t0_int": t0_i, "ts_int": ts_i, "D_pq": D_pq}


# ============================================================================
# Section 5: Smooth Derivative-Constrained Envelope Builder & Exact Leaf Quantizer
# ============================================================================

def build_certified_envelope_data(
    alpha_num: int = 10_471_974,
    alpha_den: int = 10_000_000,
    M_tilt: int = 8,
    p_tilt: int = 5,
    deg_E: int = 12,
    D_E: int = 100_000,
    D_wm: int = 1_000_000,
    D_box: int = 100_000_000,
    D_pq_env: int = 100_000_000,
    K_grid: int = 32,
    N0: int = 10_000_000,
    c6_int: int = 236_052_993,
    s6_int: int = 408_855_776,
    d6_int: int = 472_105_985,
    e_base_num: int = 286_504_797,
    e_base_den: int = 1_000_000_000,
    polyC_int: Optional[List[int]] = None,
    D_tay_int: int = 6_227_020_800,
    polyS_int: Optional[List[int]] = None,
    polyE_int: Optional[List[int]] = None,
    D_etay_int: int = 87_178_291_200,
    e0_shave_int: int = 0,
) -> Dict[str, Any]:
    """Construct an exact integer-certified degree-`deg_E` trigonometric Laplace envelope `funcE`
    together with its Fejer-Riesz-Lukacs discrete-derivative SOS certificate and `K_grid` anchor boxes
    proving rho_n^m * funcE(zeta_n^m) <= 1 for all 0 <= m <= 2n and n >= N0.
    """
    if polyC_int is None:
        polyC_int = [6227020800, 0, -3113510400, 0, 259459200, 0, -8648640, 0, 154440, 0, -1716, 0, 13]
    if polyS_int is None:
        polyS_int = [0, 6227020800, 0, -1037836800, 0, 51891840, 0, -1235520, 0, 17160, 0, -156, 0, 1]
    if polyE_int is None:
        # Degree-14 Taylor polynomial of exp(-y) scaled by 14! = 87178291200
        fact14 = math.factorial(14)
        polyE_int = [((-1) ** k) * (fact14 // math.factorial(k)) for k in range(15)]
        D_etay_int = fact14

    alpha_rat = Fraction(alpha_num, alpha_den)
    alpha_f = float(alpha_rat)
    lam_rat = Fraction(2 * p_tilt, M_tilt)
    lam_f = float(lam_rat)

    th_chord = 2.0 * math.atan2(7.0, 4.0)
    th = np.linspace(0.0, th_chord, 1025)
    t = th / alpha_f
    targ = np.exp(lam_f * t)
    ks = np.arange(1, deg_E + 1, dtype=np.float64)
    C = np.cos(th[:, None] * ks[None, :])
    S = np.sin(th[:, None] * ks[None, :])

    e0_v = cp.Variable()
    a_v = cp.Variable(deg_E)
    b_v = cp.Variable(deg_E)
    eps_v = cp.Variable(nonneg=True)

    E_val = e0_v + C @ a_v + S @ b_v
    E_der = (C * ks[None, :]) @ b_v - (S * ks[None, :]) @ a_v
    diff_op = alpha_f * E_der - lam_f * E_val

    prob = cp.Problem(
        cp.Minimize(eps_v),
        [
            E_val <= (1.0 - 4.0e-5) * targ,
            E_val >= (1.0 - eps_v) * targ,
            diff_op <= 1.5e-5,
            cp.sum(cp.multiply(ks ** 2, cp.abs(a_v) + cp.abs(b_v))) <= 75.0,
        ],
    )
    prob.solve(solver=cp.CLARABEL)
    assert prob.status in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE)

    aE_int = [int(round(float(v) * D_E)) for v in a_v.value]
    bE_int = [int(round(float(v) * D_E)) for v in b_v.value]
    round_l1 = sum(
        abs(aE_int[k] / D_E - float(a_v.value[k])) + abs(bE_int[k] / D_E - float(b_v.value[k]))
        for k in range(deg_E)
    )
    e0_E_int = int(math.floor((float(e0_v.value) - round_l1 - 5.0e-6) * D_E)) - int(e0_shave_int)

    # 1. Exact integer derivative SOS on chord 8*cos + 14*sin - 8 >= 0 (`ha=4, hb=7, g=-8`):
    #    Check B_up / D_wm - (alpha_rat * E'(z) - lam * E(z)) >= 0.
    #    Clear denominators with D_H = D_E * alpha_den * M_tilt:
    #    alpha_rat = alpha_num / alpha_den, lam = (2 * p_tilt) / M_tilt
    #    uH_k = (2 * p_tilt * alpha_den) * aE_k - k * (alpha_num * M_tilt) * bE_k
    #    vH_k = (2 * p_tilt * alpha_den) * bE_k + k * (alpha_num * M_tilt) * aE_k
    #    Wait: D_H = D_E * alpha_den * M_tilt = 10^5 * 10^8 * 8 = 8 * 10^13.
    #    Notice gcd(2 * p_tilt * alpha_den, alpha_num * M_tilt):
    #    Let g_hm = gcd(2 * p_tilt * alpha_den, alpha_num * M_tilt) to keep D_H compact!
    num_lam_part = 2 * p_tilt * alpha_den
    num_alp_part = alpha_num * M_tilt
    g_hm = math.gcd(num_lam_part, num_alp_part)
    c_lam_i = num_lam_part // g_hm
    c_alp_i = num_alp_part // g_hm
    D_H_base = (D_E * alpha_den * M_tilt) // g_hm
    # Ensure D_pq_env^2 is divisible by 2 * D_H_int:
    # Check factors of D_H_base: D_E = 10^5, alpha_den = 10^8, M_tilt = 8 => D_E * alpha_den * M_tilt = 8 * 10^13!
    # If D_pq_env = 40_000_000 (4 * 10^7), D_pq_env^2 = 16 * 10^14, divisible by 2 * (8 * 10^13) = 16 * 10^13!
    # Let's avoid dividing out powers of 2/5 in g_hm that don't hurt, or set D_H_int = D_E * alpha_den * M_tilt // gcd_pow!
    # Even simpler: D_E * alpha_den * M_tilt = 8 * 10^13 (for D_E=10^5, alpha_den=10^8, M_tilt=8).
    # Divide by g_25 = gcd(g_hm, 8 * 10^13): for p_tilt=5, alpha_num=104719755,
    # num_lam_part = 10 * 10^8 = 10^9, num_alp_part = 837758040, gcd = 40!
    # (8 * 10^13) // 40 = 2 * 10^12!
    # Then 2 * D_H_int = 4 * 10^12, which divides D_pq_env^2 = (10^8)^2 = 10^16 with hsc = 2500, sc = 5000!!
    assert (D_pq_env * D_pq_env) % (2 * D_H_base) == 0, f"D_pq_env^2 not divisible by 2*D_H_base ({D_H_base})"
    assert (D_H_base % D_wm) == 0, f"D_H_base ({D_H_base}) not divisible by D_wm ({D_wm})"
    wm_to_H = D_H_base // D_wm

    uH_int = [c_lam_i * aE_int[k] - (k + 1) * c_alp_i * bE_int[k] for k in range(deg_E)]
    vH_int = [c_lam_i * bE_int[k] + (k + 1) * c_alp_i * aE_int[k] for k in range(deg_E)]
    uH_f = np.array(uH_int, dtype=np.float64) / D_H_base
    vH_f = np.array(vH_int, dtype=np.float64) / D_H_base

    th_dense = np.linspace(0.0, th_chord, 4096)
    base_h0_f = (c_lam_i * e0_E_int) / D_H_base
    min_h_grid = float(
        np.min(base_h0_f + np.cos(th_dense[:, None] * ks[None, :]) @ uH_f + np.sin(th_dense[:, None] * ks[None, :]) @ vH_f)
    )
    c0_h_target = max(base_h0_f + 1.0e-5, base_h0_f - min_h_grid + 1.5e-5)

    env_sos = fit_high_precision_arc_sos(
        c0_target=c0_h_target,
        u_target=uH_f,
        v_target=vH_f,
        ha=4,
        hb=7,
        g=-8,
        is_real_K=False,
        D_pq=D_pq_env,
    )
    hsc_env = (D_pq_env * D_pq_env) // (2 * D_H_base)
    sc_env = (D_pq_env * D_pq_env) // D_H_base
    err_env = lean_trig_err_l1(hsc_env, env_sos["ts_int"], uH_int, vH_int)
    req_c0_H = int_cdiv(env_sos["t0_int"] + 2 * err_env, sc_env)
    B_up_int = max(1, int_cdiv(req_c0_H - c_lam_i * e0_E_int, wm_to_H))
    c0_H_int = B_up_int * wm_to_H + c_lam_i * e0_E_int
    assert env_sos["t0_int"] + 2 * err_env <= c0_H_int * sc_env

    # 2. Exact rational norms M_E, M_E', M_E'', Lipschitz L_E, and one-step envelope error eps_env_step:
    M_E = Fraction(abs(e0_E_int) + sum(abs(a) + abs(b) for a, b in zip(aE_int, bE_int)), D_E)
    M_E1 = Fraction(sum((k + 1) * (abs(a) + abs(b)) for k, (a, b) in enumerate(zip(aE_int, bE_int))), D_E)
    M_E2 = Fraction(sum(((k + 1) ** 2) * (abs(a) + abs(b)) for k, (a, b) in enumerate(zip(aE_int, bE_int))), D_E)

    # Exact Lipschitz constant of funcE on ||z - w|| <= eps <= 1/1000 (|z| = 1 => |w| <= 1001/1000):
    r_lip = Fraction(1001, 1000)
    L_E = Fraction(0, 1)
    for k in range(1, deg_E + 1):
        ck = sum(r_lip ** j for j in range(k))
        L_E += Fraction(abs(aE_int[k - 1]) + abs(bE_int[k - 1]), D_E) * ck

    # Exact one-step envelope error for n >= N0:
    # rho*E(zeta*z) - E(z) = rho*(E(zeta*z) - E(z) - h*E'(z)) + (rho - 1)*h*E'(z) + ((rho - 1) + lam/n)*E(z) + (alpha*E'(z) - lam*E(z))/n
    # Note (rho - 1) + lam/n = (2*p_tilt / M_tilt) * p_tilt / (n * (M_tilt * n + p_tilt)) <= (lam^2 / 2) / (N0 * n)
    # and |1 - rho| <= lam / N0.
    eps_env_step_exact = (
        M_E2 * (alpha_rat ** 2) / N0
        + lam_rat * M_E1 * alpha_rat / N0
        + (lam_rat ** 2) * M_E / (2 * N0)
    )

    # 3. Exact Taylor & anchor-shift bounds at N0:
    # Check Taylor step error for zeta_n:
    shC = poly_shift(polyC_int)
    shS = poly_shift(polyS_int)
    E_re_cols = poly_sub2(
        poly_add2(poly_scale2(4, shC), [[], []] + shC),
        poly_sub2(poly_sub2([poly_scale(4, polyC_int)], [[], [], polyC_int]), [[], poly_scale(4, polyS_int)]),
    )
    E_im_cols = poly_sub2(
        poly_add2(poly_scale2(4, shS), [[], []] + shS),
        poly_add2(poly_sub2([poly_scale(4, polyS_int)], [[], [], polyS_int]), [[], poly_scale(4, polyC_int)]),
    )
    assert poly_trim(E_re_cols[0]) == [] and poly_trim(E_im_cols[0]) == []
    h_zeta_ub = alpha_rat / N0
    re_step_bd = poly_eval2_bound_frac(E_re_cols[1:], alpha_rat, h_zeta_ub) / (4 * D_tay_int)
    im_step_bd = poly_eval2_bound_frac(E_im_cols[1:], alpha_rat, h_zeta_ub) / (4 * D_tay_int)
    eps_tay_step = Fraction(
        max(1, int(math.ceil(math.hypot(float(re_step_bd), float(im_step_bd)) * 1_000_000_000)) + 1),
        1_000_000_000,
    )
    assert re_step_bd ** 2 + im_step_bd ** 2 <= eps_tay_step ** 2

    # Exponential Pade-Taylor step error for rho_n = (2 - h_tilde)/(2 + h_tilde), h_tilde = lam / n:
    shE = poly_shift(polyE_int)
    E_exp_cols = poly_sub2(
        poly_add2(poly_scale2(2, shE), [[]] + shE),
        poly_sub2([poly_scale(2, polyE_int)], [[], polyE_int]),
    )
    assert poly_trim(E_exp_cols[0]) == []
    h_exp_ub = lam_rat / N0
    eps_exp_step_exact = poly_eval2_bound_frac(E_exp_cols[1:], lam_rat, h_exp_ub) / (2 * D_etay_int)
    eps_exp_step = Fraction(1, 1_000_000_000)
    if eps_exp_step_exact > eps_exp_step:
        eps_exp_step = Fraction(int(math.ceil(float(eps_exp_step_exact * 1_000_000_000))), 1_000_000_000)
    assert eps_exp_step_exact <= eps_exp_step

    # Exact w6 vs tayQi(alpha_rat), chord margins, and e_base vs E_tay(lam_rat):
    c_alp = poly_eval_frac(polyC_int, alpha_rat) / D_tay_int
    s_alp = poly_eval_frac(polyS_int, alpha_rat) / D_tay_int
    assert c_alp - Fraction(1, 2) - eps_tay_step * alpha_rat > 0, "Difference-arc rational chord margin must be strictly positive"
    tay_w6_norm_sq = (c_alp - Fraction(c6_int, d6_int)) ** 2 + (s_alp - Fraction(s6_int, d6_int)) ** 2
    eps_tay_w6 = Fraction(int(math.ceil(math.sqrt(float(tay_w6_norm_sq)) * 1_000_000_000)) + 1, 1_000_000_000)
    assert tay_w6_norm_sq <= eps_tay_w6 ** 2

    e_tay_lam = poly_eval_frac(polyE_int, lam_rat) / D_etay_int
    e_base_rat = Fraction(e_base_num, e_base_den)
    eps_ebase = abs(e_tay_lam - e_base_rat)

    # ||zeta^n - w6|| <= eps_tay_step * alpha_rat + eps_tay_w6
    eps_zn_w6 = eps_tay_step * alpha_rat + eps_tay_w6
    # |rho^n - e_base| <= eps_exp_step * lam_rat + eps_ebase
    eps_rhon_eb = eps_exp_step * lam_rat + eps_ebase

    # Anchor proximity for kj = (j * n) // K_grid (0 <= xj - xm <= alpha_rat / N0, 0 <= yj - ym <= lam_rat / N0):
    # C_tay, S_tay have abs-Taylor Lipschitz <= 2 on [0, alpha_rat]; E_tay has abs-Taylor Lipschitz <= 4 on [0, 5/4] (e^{1.25} = 3.49 < 4):
    assert poly_eval2_bound_frac(shC[1:], alpha_rat, Fraction(1, 100)) <= 2 * D_tay_int
    assert poly_eval2_bound_frac(shS[1:], alpha_rat, Fraction(1, 100)) <= 2 * D_tay_int
    assert poly_eval2_bound_frac(shE[1:], lam_rat, Fraction(1, 100)) <= 4 * D_etay_int

    # ||tayQi(xm) - tayQi(xj)|| <= 3 * (alpha_rat / N0) (since sqrt(2^2 + 2^2) = sqrt(8) < 3)
    hz1_near = eps_tay_step * alpha_rat + 3 * (alpha_rat / N0)
    hrho1_near = eps_exp_step * lam_rat + 4 * (lam_rat / N0)
    hz2_near = eps_zn_w6 + hz1_near
    hrho2_near = eps_rhon_eb + e_base_rat * hrho1_near
    assert hz2_near <= Fraction(1, 1000)

    # Maximum anchor-to-discrete discrepancy across both halves:
    # Half 1: hrho1_near * M_E + (11/10) * L_E * hz1_near
    # Half 2: hrho2_near * M_E + (11/10) * L_E * hz2_near (strictly dominates Half 1!)
    eps_anchor_shift = hrho2_near * M_E + Fraction(11, 10) * L_E * hz2_near

    # Step drift over at most n / K_grid + 1 steps:
    step_drift = (Fraction(1, K_grid) + Fraction(1, N0)) * (Fraction(B_up_int, D_wm) + eps_env_step_exact)

    # Check K_grid anchor boxes over D_box:
    w6_box = (scale_box(d6_int, (c6_int, c6_int), D_box), scale_box(d6_int, (s6_int, s6_int), D_box))
    ebase_box = scale_box(e_base_den, (e_base_num, e_base_num), D_box)

    anchor_witnesses = []
    max_g_hi = 0
    for j in range(K_grid):
        cB = scale_box(D_tay_int, poly_eval_box(j * alpha_num, K_grid * alpha_den, polyC_int), D_box)
        sB = scale_box(D_tay_int, poly_eval_box(j * alpha_num, K_grid * alpha_den, polyS_int), D_box)
        eB = scale_box(D_etay_int, poly_eval_box(j * 2 * p_tilt, K_grid * M_tilt, polyE_int), D_box)
        wzB = box_qi_mul(w6_box, (cB, sB), D_box)
        fe1 = box_eval_func_e((cB, sB), e0_E_int, aE_int, bE_int, D_E, D_box)
        fe2 = box_eval_func_e(wzB, e0_E_int, aE_int, bE_int, D_E, D_box)
        ebE = box_mul(ebase_box, eB, D_box)
        g1 = box_mul(eB, fe1, D_box)
        g2 = box_mul(ebE, fe2, D_box)
        max_g_hi = max(max_g_hi, g1[1], g2[1])
        anchor_witnesses.append({
            "j": j,
            "cB": list(cB),
            "sB": list(sB),
            "eB": list(eB),
            "wzB": [list(wzB[0]), list(wzB[1])],
            "fe1": list(fe1),
            "fe2": list(fe2),
            "ebE": list(ebE),
            "g1_hi": g1[1],
            "g2_hi": g2[1],
        })

    # Verify total upper bound on rho_n^m * funcE(zeta_n^m) <= 1!
    env_grid_thresh = max_g_hi
    total_env_ub = Fraction(env_grid_thresh, D_box) + eps_anchor_shift + step_drift
    if total_env_ub > Fraction(1, 1):
        assert e0_shave_int < 500, f"Envelope shave exceeded bound: {float(total_env_ub)}"
        deficit = float(total_env_ub - Fraction(1, 1)) + 4.0e-6
        extra_shave = int(math.ceil(deficit * D_E)) + 1
        return build_certified_envelope_data(
            alpha_num=alpha_num, alpha_den=alpha_den, M_tilt=M_tilt, p_tilt=p_tilt,
            deg_E=deg_E, D_E=D_E, D_wm=D_wm, D_box=D_box, D_pq_env=D_pq_env,
            K_grid=K_grid, N0=N0, c6_int=c6_int, s6_int=s6_int, d6_int=d6_int,
            e_base_num=e_base_num, e_base_den=e_base_den,
            polyC_int=polyC_int, D_tay_int=D_tay_int, polyS_int=polyS_int,
            polyE_int=polyE_int, D_etay_int=D_etay_int,
            e0_shave_int=e0_shave_int + extra_shave,
        )

    assert total_env_ub <= Fraction(1, 1), f"Envelope bound exceeded 1: {float(total_env_ub)}"

    return {
        "deg_E": deg_E,
        "D_E": D_E,
        "e0_E_int": e0_E_int,
        "aE_list": aE_int,
        "bE_list": bE_int,
        "D_H_int": D_H_base,
        "c_lam_int": c_lam_i,
        "c_alp_int": c_alp_i,
        "B_up_int": B_up_int,
        "D_pq_env_int": D_pq_env,
        "P_env_list": [list(p) for p in env_sos["P_int"]],
        "Q_env_list": [list(q) for q in env_sos["Q_int"]],
        "D_box_int": D_box,
        "K_grid": K_grid,
        "env_grid_thresh": env_grid_thresh,
        "anchor_witnesses": anchor_witnesses,
        "taylor_data": {
            "D_tay_int": D_tay_int,
            "polyC_int": polyC_int,
            "polyS_int": polyS_int,
            "D_etay_int": D_etay_int,
            "polyE_int": polyE_int,
            "eps_tay_step_num": eps_tay_step.numerator,
            "eps_tay_step_den": eps_tay_step.denominator,
            "eps_tay_w6_num": eps_tay_w6.numerator,
            "eps_tay_w6_den": eps_tay_w6.denominator,
            "eps_exp_step_num": eps_exp_step.numerator,
            "eps_exp_step_den": eps_exp_step.denominator,
            "eps_ebase_num": eps_ebase.numerator,
            "eps_ebase_den": eps_ebase.denominator,
        },
        "exact_norms": {
            "M_E_float": float(M_E),
            "M_E1_float": float(M_E1),
            "M_E2_float": float(M_E2),
            "L_E_float": float(L_E),
            "eps_tay_step_float": float(eps_tay_step),
            "eps_exp_step_float": float(eps_exp_step),
            "eps_anchor_shift_ppm": float(eps_anchor_shift * 1_000_000),
            "step_drift_ppm": float(step_drift * 1_000_000),
            "total_env_ub_float": float(total_env_ub),
            "formal_env_slack_ppm": float((Fraction(1, 1) - total_env_ub) * 1_000_000),
        },
    }


# ============================================================================
# Section 6: Exact Rational Laplace Integral Table & Bug-Free Leaf Quantizer
# ============================================================================

D_COEFF_DEFAULT = 1_000_000
D_WM_DEFAULT = 1_000_000
D_E_DEFAULT = 100_000
D_MBASE_DEFAULT = 100_000
D_G_DEFAULT = 10_000_000_000
D_I_DEFAULT = 100_000_000
D_PQ_DEFAULT = 100_000_000


def hex_pow_rat(r: int, c6_int: int, s6_int: int, d6_int: int) -> Tuple[Fraction, Fraction]:
    """Exact rational period-6 unit-circle table hexPow(r) with normSq == 1."""
    m = r % 6
    c = Fraction(c6_int, d6_int)
    s = Fraction(s6_int, d6_int)
    if m == 0:
        return Fraction(1, 1), Fraction(0, 1)
    if m == 1:
        return c, s
    if m == 2:
        return -c, s
    if m == 3:
        return Fraction(-1, 1), Fraction(0, 1)
    if m == 4:
        return -c, -s
    return c, -s


def build_exact_laplace_table(
    R: int = 72,
    alpha_num: int = 10_471_974,
    alpha_den: int = 10_000_000,
    M_tilt: int = 8,
    p_tilt: int = 5,
    c6_int: int = 236_052_993,
    s6_int: int = 408_855_776,
    d6_int: int = 472_105_985,
    e_base_num: int = 286_504_797,
    e_base_den: int = 1_000_000_000,
    D_I: int = D_I_DEFAULT,
    N0: int = 10_000_000,
    eps_tay_step: Fraction = Fraction(2, 1_000_000_000),
    eps_tay_w6: Fraction = Fraction(152, 1_000_000_000),
    eps_exp_step: Fraction = Fraction(1, 1_000_000_000),
    eps_ebase: Fraction = Fraction(1, 1_000_000_000),
) -> Dict[str, Any]:
    """Construct exact integer Laplace table (I0_ub_int, I_re_list, I_im_list, I_abs_ub_list)
    and exact finite-N0 geometric-sum allowances (eps_S0_cert, eps_Sn_Ia_cert) in pure Fraction arithmetic.
    """
    assert c6_int * c6_int + s6_int * s6_int == d6_int * d6_int
    alpha_rat = Fraction(alpha_num, alpha_den)
    lam_rat = Fraction(2 * p_tilt, M_tilt)
    e_base = Fraction(e_base_num, e_base_den)

    # 1. Zero-harmonic integral I0_rat = (1 - e_base) / lam_rat <= I0_ub_int / D_I
    I0_rat = (Fraction(1, 1) - e_base) / lam_rat
    I0_scaled = I0_rat * D_I
    I0_ub_int = int(I0_scaled.numerator // I0_scaled.denominator)
    if Fraction(I0_ub_int, D_I) < I0_rat:
        I0_ub_int += 1
    assert I0_rat <= Fraction(I0_ub_int, D_I)

    # 2. Nonzero harmonics r = 1..R: I_lam(r) = (e_base * hexPow(r) - 1) / (-lam + i r alpha_rat)
    ir_list: List[int] = []
    ii_list: List[int] = []
    ub_list: List[int] = []
    inv_DI_sq = Fraction(1, D_I * D_I)

    for r in range(1, R + 1):
        hr, hi = hex_pow_rat(r, c6_int, s6_int, d6_int)
        ar = e_base * hr - Fraction(1, 1)
        ai = e_base * hi
        w = Fraction(r, 1) * alpha_rat
        den = lam_rat * lam_rat + w * w
        ire_exact = (-ar * lam_rat + ai * w) / den
        iim_exact = (-ar * w - ai * lam_rat) / den

        rn = int(round(float(ire_exact * D_I)))
        in_ = int(round(float(iim_exact * D_I)))
        err_sq = (ire_exact - Fraction(rn, D_I)) ** 2 + (iim_exact - Fraction(in_, D_I)) ** 2
        assert err_sq <= inv_DI_sq, f"ITable rounding exceeded 1/D_I at r={r}"

        norm_sq = rn * rn + in_ * in_
        ub = int(math.isqrt(norm_sq))
        while ub * ub < norm_sq:
            ub += 1
        assert ub >= 0 and rn * rn + in_ * in_ <= ub * ub
        ir_list.append(rn)
        ii_list.append(in_)
        ub_list.append(ub)

    # 3. Exact hexPow step error max_{0<=k<6} ||w6 * hexPow(k) - hexPow(k+1)||:
    #    Only nontrivial transitions are k=1 -> 2 and k=4 -> 5, where:
    #    (c6/d6)^2 - (s6/d6)^2 - (-c6/d6) and 2*(c6/d6)*(s6/d6) - s6/d6
    re_w6_err = Fraction(c6_int * c6_int - s6_int * s6_int + c6_int * d6_int, d6_int * d6_int)
    im_w6_err = Fraction(2 * c6_int * s6_int - s6_int * d6_int, d6_int * d6_int)
    hex_step_sq = re_w6_err ** 2 + im_w6_err ** 2
    eps_hex_step = Fraction(int(math.ceil(math.sqrt(float(hex_step_sq)) * 1_000_000_000)) + 1, 1_000_000_000)
    assert hex_step_sq <= eps_hex_step ** 2

    # 4. Exact O(1/N0) geometric-sum allowances for n >= N0:
    eps_rho_n = eps_exp_step * lam_rat + eps_ebase
    eps_rho_n1 = eps_rho_n + Fraction(2 * p_tilt, M_tilt * N0 + p_tilt)

    eps_S0_exact = (Fraction(1, 1) / lam_rat) * eps_rho_n1 + Fraction(1, 2) * (Fraction(1, 1) + eps_rho_n1) / N0
    # Clean certified rational allowance in units of 10^-7:
    eps_S0_num_1e7 = max(2, int(math.ceil(float(eps_S0_exact * 10_000_000))))
    eps_S0_cert = Fraction(eps_S0_num_1e7, 10_000_000)
    assert eps_S0_exact <= eps_S0_cert

    # Nonzero-harmonic geometric sum bound for 1 <= r <= R, n >= N0:
    # Require 2 * c_lin * (R * alpha_rat / N0) <= 1 / 1000 so ||wr - 1|| >= (99/100) * r * h:
    # Check linear step discrepancy ||(wr - 1) - (-lam/n + i r h)||:
    #   wr - 1 = rho*(zeta^r - 1) + (rho - 1)
    #          = (zeta^r - 1 - i r h) + ((rho - 1) - (-lam/n)) + (rho - 1)*(zeta^r - 1)
    #   ||(zeta^r - 1) - i r h|| <= (r h)^2
    #   |(rho - 1) + lam/n| = (lam * p_tilt) / (n * (M_tilt * n + p_tilt)) <= (lam^2 / 2) / n^2 <= (lam^2 / (2 * alpha_rat^2)) * (r h)^2
    #   |(rho - 1)| * ||zeta^r - 1|| <= (lam / n) * (r h) <= (lam / alpha_rat) * (r h)^2
    c_lin = Fraction(1, 1) + (lam_rat ** 2) / (2 * (alpha_rat ** 2)) + (lam_rat / alpha_rat)
    rh_max = Fraction(R, 1) * alpha_rat / N0
    assert c_lin * rh_max <= Fraction(1, 1000), "N0 too small for 99/100 denominator factor"

    eps_zn1_w6 = eps_tay_step * alpha_rat + eps_tay_w6 + (alpha_rat / N0)
    eps_zrn1_per_r = eps_zn1_w6 + eps_hex_step
    # ||wr^(n+1) - e_base * hexPow(r)|| <= eps_rho_n1 + e_base * r * eps_zrn1_per_r <= r * (eps_rho_n1 + e_base * eps_zrn1_per_r)
    # ||((wr - 1) - (-lam/n + i r h)) * n * I_lam(r)|| <= c_lin * (r h)^2 * n * (2 / (r * alpha_rat)) = r * (2 * c_lin * alpha_rat / N0)
    eps_rhs_per_r = eps_rho_n1 + e_base * eps_zrn1_per_r + (2 * c_lin * alpha_rat) / N0
    eps_geom_exact = eps_rhs_per_r / (Fraction(99, 100) * alpha_rat)
    eps_Sn_Ia_exact = eps_geom_exact + Fraction(1, D_I)

    eps_Sn_num_1e7 = max(10, int(math.ceil(float(eps_Sn_Ia_exact * 10_000_000))))
    eps_Sn_Ia_cert = Fraction(eps_Sn_num_1e7, 10_000_000)
    assert eps_Sn_Ia_exact <= eps_Sn_Ia_cert

    return {
        "D_I": D_I,
        "I0_ub_int": I0_ub_int,
        "I_re_list": ir_list,
        "I_im_list": ii_list,
        "I_abs_ub_list": ub_list,
        "eps_S0_num": eps_S0_cert.numerator,
        "eps_S0_den": eps_S0_cert.denominator,
        "eps_S0_exact_float": float(eps_S0_exact),
        "eps_S0_cert_float": float(eps_S0_cert),
        "eps_Sn_Ia_num": eps_Sn_Ia_cert.numerator,
        "eps_Sn_Ia_den": eps_Sn_Ia_cert.denominator,
        "eps_Sn_Ia_exact_float": float(eps_Sn_Ia_exact),
        "eps_Sn_Ia_cert_float": float(eps_Sn_Ia_cert),
        "c_lin_num": c_lin.numerator,
        "c_lin_den": c_lin.denominator,
        "eps_hex_step_num": eps_hex_step.numerator,
        "eps_hex_step_den": eps_hex_step.denominator,
    }


def quantize_leaf_exact(
    P: int,
    R: int,
    cones: List[Optional[Tuple[int, int, int, int, int, int]]],
    sol: Dict[str, Any],
    e0_E_int: int,
    aE_int: Sequence[int],
    bE_int: Sequence[int],
    i_table: Dict[str, Any],
    D_coeff: int = D_COEFF_DEFAULT,
    D_wm: int = D_WM_DEFAULT,
    D_E: int = D_E_DEFAULT,
    D_Mbase: int = D_MBASE_DEFAULT,
    D_G: int = D_G_DEFAULT,
    D_pq: int = D_PQ_DEFAULT,
) -> Dict[str, Any]:
    """Quantize a continuous Clarabel SOCP or 3x3 PSD leaf certificate into an exact integer
    LeafCert with zero-pivot-safe exact integer LDL^T congruence factorizations for all PSD blocks.
    """
    assert D_Mbase * D_E == D_G
    assert D_G % D_wm == 0 and D_G % D_coeff == 0
    assert (D_pq * D_pq) % (2 * D_G) == 0
    wm_to_G = D_G // D_wm
    coeff_to_G = D_G // D_coeff
    mbase_to_wm = D_wm // D_Mbase
    assert mbase_to_wm * D_Mbase == D_wm

    M_raw = max(0.05, float(sol.get("M", 1.0)))
    scale_norm = 0.86 / M_raw

    wp_f = np.maximum(0.0, np.array(sol["wp"], dtype=np.float64)) * scale_norm
    wm_f = np.maximum(0.0, np.array(sol["wm"], dtype=np.float64)) * scale_norm
    ue_f = np.array(sol["u_eff"], dtype=np.float64) * scale_norm
    ve_f = np.array(sol["v_eff"], dtype=np.float64) * scale_norm
    a_f = np.array(sol["a"], dtype=np.float64) * scale_norm
    b_f = np.array(sol["b"], dtype=np.float64) * scale_norm
    w0_f = max(0.0, float(sol["w0"])) * scale_norm

    wp_num = [max(0, int(round(v * D_coeff))) for v in wp_f]
    ar_num = [0] * R
    br_num = [0] * R

    # 1. Exact integer dual-cone inequalities: 2 * wp * d_i <= a * x_i + b * y_i (minimal-ulp repair)
    for r_idx, c in enumerate(cones):
        if c is not None and wp_num[r_idx] > 0:
            x1, y1, d1, x2, y2, d2 = c
            ai = int(round(a_f[r_idx] * D_coeff))
            bi = int(round(b_f[r_idx] * D_coeff))
            def1 = 2 * wp_num[r_idx] * d1 - (ai * x1 + bi * y1)
            def2 = 2 * wp_num[r_idx] * d2 - (ai * x2 + bi * y2)
            if def1 > 0 or def2 > 0:
                e1x, e1y = x1 / d1, y1 / d1
                e2x, e2y = x2 / d2, y2 / d2
                bx, by = e1x + e2x, e1y + e2y
                bnorm = max(1e-12, math.hypot(bx, by))
                ux, uy = bx / bnorm, by / bnorm
                proj1 = max(1e-6, (ux * x1 + uy * y1))
                proj2 = max(1e-6, (ux * x2 + uy * y2))
                need = max(0.0, def1 / proj1, def2 / proj2) + 1.5
                ai += int(round(need * ux))
                bi += int(round(need * uy))
                while (2 * wp_num[r_idx] * d1 > ai * x1 + bi * y1) or (2 * wp_num[r_idx] * d2 > ai * x2 + bi * y2):
                    ai += (1 if ux >= 0 else -1) if abs(ux) >= 0.25 else 0
                    bi += (1 if uy >= 0 else -1) if abs(uy) >= 0.25 else 0
            ar_num[r_idx] = ai
            br_num[r_idx] = bi

    # Preserve u_eff_num, v_eff_num closely around scaled ue_f, ve_f:
    u_eff_num = [int(round(ue_f[r] * D_coeff)) for r in range(R)]
    v_eff_num = [int(round(ve_f[r] * D_coeff)) for r in range(R)]
    ur_num = [u_eff_num[r] + ar_num[r] for r in range(R)]
    vr_num = [v_eff_num[r] + br_num[r] for r in range(R)]

    has_psd = ("s" in sol) and (sol["s"] is not None)
    psd_cert: Optional[Dict[str, Any]] = None
    wm_num = [0] * R

    if not has_psd:
        for r_idx in range(R):
            u_i, v_i = ur_num[r_idx], vr_num[r_idx]
            norm_sq = u_i * u_i + v_i * v_i
            req_2wm = int(math.isqrt(norm_sq))
            while req_2wm * req_2wm < norm_sq:
                req_2wm += 1
            wm_i = max(int(round(wm_f[r_idx] * D_coeff)), (req_2wm + 1) // 2)
            assert u_i * u_i + v_i * v_i <= (2 * wm_i) * (2 * wm_i)
            wm_num[r_idx] = wm_i
    else:
        s_f = np.maximum(0.0, np.array(sol["s"], dtype=np.float64)) * scale_norm
        p_f = np.array(sol["p"], dtype=np.float64) * scale_norm
        q_f = np.array(sol["q"], dtype=np.float64) * scale_norm
        sr_num = [0] * R
        pr_num = [0] * R
        qr_num = [0] * R
        psd_blocks: List[Dict[str, Any]] = []

        for r_idx in range(R):
            u_i, v_i = ur_num[r_idx], vr_num[r_idx]
            s_i = max(0, int(round(s_f[r_idx] * D_coeff)))
            p_i = int(round(p_f[r_idx] * D_coeff))
            q_i = int(round(q_f[r_idx] * D_coeff))
            if s_i == 0 and abs(p_i) <= 2 and abs(q_i) <= 2:
                p_i = 0
                q_i = 0

            if s_i == 0 and p_i == 0 and q_i == 0:
                norm_sq = u_i * u_i + v_i * v_i
                req_2wm = int(math.isqrt(norm_sq))
                while req_2wm * req_2wm < norm_sq:
                    req_2wm += 1
                wm_i = max(int(round(wm_f[r_idx] * D_coeff)), (req_2wm + 1) // 2)
                Q_int = [
                    [0, 0, 0],
                    [0, 4 * wm_i - 2 * u_i, -2 * v_i],
                    [0, -2 * v_i, 4 * wm_i + 2 * u_i],
                ]
                fac = exact_ldl_congruence_factor(Q_int)
            else:
                if s_i == 0:
                    s_i = 1
                wm_i = max(int(round(wm_f[r_idx] * D_coeff)), (abs(u_i) + 1) // 2)
                Q_arr = np.array(
                    [
                        [2.0 * s_i, float(p_i), float(q_i)],
                        [float(p_i), 4.0 * wm_i - 2.0 * u_i, -2.0 * v_i],
                        [float(q_i), -2.0 * v_i, 4.0 * wm_i + 2.0 * u_i],
                    ],
                    dtype=np.float64,
                )
                min_eig = float(np.min(np.linalg.eigvalsh(Q_arr)))
                if min_eig < 0.25:
                    shift = -min_eig + 1.5
                    s_i += max(1, int(math.ceil(0.5 * shift)))
                    wm_i += max(1, int(math.ceil(0.25 * shift)))
                while True:
                    Q_int = [
                        [2 * s_i, p_i, q_i],
                        [p_i, 4 * wm_i - 2 * u_i, -2 * v_i],
                        [q_i, -2 * v_i, 4 * wm_i + 2 * u_i],
                    ]
                    try:
                        fac = exact_ldl_congruence_factor(Q_int)
                        break
                    except ValueError:
                        s_i += 1
                        wm_i += 1

            sr_num[r_idx] = s_i
            pr_num[r_idx] = p_i
            qr_num[r_idx] = q_i
            wm_num[r_idx] = wm_i
            psd_blocks.append({
                "r": r_idx + 1,
                "dim": 3,
                "rank": fac["rank"],
                "D_Q": fac["D_Q"],
                "Q_int": fac["Q_int"],
                "d_weights": fac["d_weights"],
                "v_vectors": fac["v_vectors"],
            })

        # Factorize Wmax - W(theta) >= 0 on chord 24*cos + 14*sin - 24 >= 0 (`ha=12, hb=7, g=-24`)
        active_w_len = max([1] + [r + 1 for r in range(R) if pr_num[r] != 0 or qr_num[r] != 0])
        th_w = np.linspace(0.0, 2.0 * math.atan2(7.0, 12.0), 4096)
        ks_w = np.arange(1, active_w_len + 1, dtype=np.float64)[None, :]
        p_act = np.array(pr_num[:active_w_len], dtype=np.float64) / D_coeff
        q_act = np.array(qr_num[:active_w_len], dtype=np.float64) / D_coeff
        w_vals = np.cos(th_w[:, None] * ks_w) @ p_act + np.sin(th_w[:, None] * ks_w) @ q_act
        h_w = (2.0 * math.atan2(7.0, 12.0)) / 4095.0
        w_d2 = float(np.sum((ks_w[0] ** 2) * (np.abs(p_act) + np.abs(q_act))))
        w_max_est = float(np.max(w_vals)) + 0.125 * (h_w * h_w) * w_d2 + 4.0e-6

        w_sos = fit_high_precision_arc_sos(
            c0_target=w_max_est,
            u_target=-p_act,
            v_target=-q_act,
            ha=12,
            hb=7,
            g=-24,
            is_real_K=False,
            D_pq=D_pq,
        )
        hsc_w = (D_pq * D_pq) // (2 * D_coeff)
        sc_w = (D_pq * D_pq) // D_coeff
        err_w = lean_trig_err_l1(hsc_w, w_sos["ts_int"], [-x for x in pr_num], [-x for x in qr_num])
        Wmax_num = int_cdiv(w_sos["t0_int"] + 2 * err_w, sc_w)
        assert w_sos["t0_int"] + 2 * err_w <= Wmax_num * sc_w

        psd_cert = {
            "D_pqW": D_pq,
            "Wmax_num": int(Wmax_num),
            "sr_num": sr_num,
            "pr_num": pr_num,
            "qr_num": qr_num,
            "PW": [list(p) for p in w_sos["P_int"]],
            "QW": [list(q) for q in w_sos["Q_int"]],
            "psd_blocks": psd_blocks,
        }

    # 2. Factorize K(theta) >= 0 on [0, pi/3] (`checkTrigArcReal`, chord 2*cos - 1 >= 0)
    uK_float = np.array([2.0 * (wp_num[r] - wm_num[r]) / D_coeff for r in range(R)], dtype=np.float64)
    th_k = np.linspace(0.0, 2.0 * math.pi / P, 4096)
    ks_r = np.arange(1, R + 1, dtype=np.float64)[None, :]
    h_k = (2.0 * math.pi / P) / 4095.0
    k_d2 = float(np.sum((ks_r[0] ** 2) * np.abs(uK_float)))
    min_k = float(np.min(w0_f + np.cos(th_k[:, None] * ks_r) @ uK_float)) - 0.125 * (h_k * h_k) * k_d2
    w0_target = w0_f + max(0.0, -min_k) + 4.0e-6

    k_sos = fit_high_precision_arc_sos(
        c0_target=w0_target,
        u_target=uK_float,
        v_target=None,
        ha=1,
        hb=0,
        g=-1,
        is_real_K=True,
        D_pq=D_pq,
    )
    sc_coeff_k = (D_pq * D_pq) // D_coeff
    sc_wm_k = (D_pq * D_pq) // D_wm
    err_k = lean_trig_err_real(sc_coeff_k, k_sos["ts_int"], wp_num, wm_num)
    w0_num = max(1, int_cdiv(k_sos["t0_int"] + 2 * err_k, sc_wm_k))
    if psd_cert is not None:
        w0eff_int = w0_num + psd_cert["Wmax_num"] + sum(psd_cert["sr_num"])
        if w0eff_int <= 0:
            add_w = 1 - w0eff_int
            w0_num += add_w
            w0eff_int += add_w
    else:
        w0eff_int = w0_num
    assert k_sos["t0_int"] + 2 * err_k <= w0_num * sc_wm_k

    # 3. Factorize G Laplace envelope on chord 8*cos + 14*sin - 8 >= 0 ([0, 2*atan(7/4)])
    sw_int = sum(wp_num[r] for r in range(R) if cones[r] is None)
    th_g = np.linspace(0.0, 2.0 * math.atan2(7.0, 4.0), 8192)
    ks_e = np.arange(1, len(aE_int) + 1, dtype=np.float64)[None, :]
    G_grid = (
        np.cos(th_g[:, None] * ks_r) @ (np.array(u_eff_num, dtype=np.float64) / D_coeff)
        + np.sin(th_g[:, None] * ks_r) @ (np.array(v_eff_num, dtype=np.float64) / D_coeff)
    )
    E_grid = (
        (e0_E_int / D_E)
        + np.cos(th_g[:, None] * ks_e) @ (np.array(aE_int, dtype=np.float64) / D_E)
        + np.sin(th_g[:, None] * ks_e) @ (np.array(bE_int, dtype=np.float64) / D_E)
    )
    H_grid = (w0eff_int / D_wm) + 2.0 * (sw_int / D_coeff) - G_grid
    M_needed = max(0.01, float(np.max(H_grid / np.maximum(1e-6, E_grid))))
    M_base_num = max(1, int(math.floor(M_needed * D_Mbase)))

    uG_int = [coeff_to_G * u_eff_num[r] + (M_base_num * int(aE_int[r]) if r < len(aE_int) else 0) for r in range(R)]
    vG_int = [coeff_to_G * v_eff_num[r] + (M_base_num * int(bE_int[r]) if r < len(bE_int) else 0) for r in range(R)]
    uG_f = np.array(uG_int, dtype=np.float64) / D_G
    vG_f = np.array(vG_int, dtype=np.float64) / D_G

    base_c0_int = M_base_num * e0_E_int - wm_to_G * w0eff_int - 2 * coeff_to_G * sw_int
    base_c0_f = base_c0_int / D_G
    h_g = (2.0 * math.atan2(7.0, 4.0)) / 8191.0
    g_d2 = float(np.sum((ks_r[0] ** 2) * (np.abs(uG_f) + np.abs(vG_f))))
    rem_min = float(np.min(base_c0_f + np.cos(th_g[:, None] * ks_r) @ uG_f + np.sin(th_g[:, None] * ks_r) @ vG_f)) - 0.125 * (h_g * h_g) * g_d2
    c0_g_target = base_c0_f + max(0.0, -rem_min) + 5.0e-6

    g_sos = fit_high_precision_arc_sos(
        c0_target=c0_g_target,
        u_target=uG_f,
        v_target=vG_f,
        ha=4,
        hb=7,
        g=-8,
        is_real_K=False,
        D_pq=D_pq,
    )
    hsc_g = (D_pq * D_pq) // (2 * D_G)
    sc_g = (D_pq * D_pq) // D_G
    err_g = lean_trig_err_l1(hsc_g, g_sos["ts_int"], uG_int, vG_int)
    req_c0_G = int_cdiv(g_sos["t0_int"] + 2 * err_g, sc_g)
    delta_M_num = max(0, int_cdiv(req_c0_G - base_c0_int, wm_to_G))
    c0_G_int = base_c0_int + wm_to_G * delta_M_num
    assert g_sos["t0_int"] + 2 * err_g <= c0_G_int * sc_g

    # 4. Exact rational finite-N0 leaf quantities A_i, B_i, C_i:
    D_I = i_table["D_I"]
    I0_ub_int = i_table["I0_ub_int"]
    ir_list = i_table["I_re_list"]
    ii_list = i_table["I_im_list"]
    ub_list = i_table["I_abs_ub_list"]
    eps_S0 = Fraction(i_table["eps_S0_num"], i_table["eps_S0_den"])
    eps_Sn = Fraction(i_table["eps_Sn_Ia_num"], i_table["eps_Sn_Ia_den"])

    su_int = sum(abs(u) + abs(v) for u, v in zip(u_eff_num, v_eff_num))
    swI_int = sum(wp_num[r] * ub_list[r] for r in range(R) if cones[r] is None)
    bi_int = sum(u_eff_num[r] * ir_list[r] + v_eff_num[r] * ii_list[r] for r in range(R))
    mFin_int = mbase_to_wm * M_base_num + delta_M_num

    A_rat = Fraction(mFin_int, D_wm)
    w0eff_rat = Fraction(w0eff_int, D_wm)
    sw_rat = Fraction(sw_int, D_coeff)
    su_rat = Fraction(su_int, D_coeff)
    swI_rat = Fraction(swI_int, D_coeff * D_I)
    bi_rat = Fraction(bi_int, D_coeff * D_I)
    I0_rat = Fraction(I0_ub_int, D_I)

    B_asymp = 2 * (A_rat - w0eff_rat * I0_rat - 2 * swI_rat + bi_rat)
    B_fin = B_asymp - 2 * eps_S0 * w0eff_rat - 4 * eps_Sn * sw_rat - 2 * eps_Sn * su_rat
    C_fin = A_rat + 2 * sw_rat + su_rat

    ratio_fin = float(A_rat / B_fin) if B_fin > 0 else float("inf")
    ratio_asymp = float(A_rat / B_asymp) if B_asymp > 0 else float("inf")

    return {
        "cones": [list(c) if c is not None else None for c in cones],
        "D_pqK": D_pq,
        "D_pqG": D_pq,
        "w0_num": int(w0_num),
        "w0eff_num": int(w0eff_int),
        "M_base_num": int(M_base_num),
        "delta_M_num": int(delta_M_num),
        "mFin_num": int(mFin_int),
        "wp_num": wp_num,
        "wm_num": wm_num,
        "ur_num": ur_num,
        "vr_num": vr_num,
        "ar_num": ar_num,
        "br_num": br_num,
        "u_eff_num": u_eff_num,
        "v_eff_num": v_eff_num,
        "PKr": k_sos["P_int"],
        "QKr": k_sos["Q_int"],
        "PG": [list(p) for p in g_sos["P_int"]],
        "QG": [list(q) for q in g_sos["Q_int"]],
        "has_psd": has_psd,
        "psd": psd_cert,
        "A_num": A_rat.numerator,
        "A_den": A_rat.denominator,
        "B_fin_num": B_fin.numerator,
        "B_fin_den": B_fin.denominator,
        "C_fin_num": C_fin.numerator,
        "C_fin_den": C_fin.denominator,
        "ratio_asymptotic_float": ratio_asymp,
        "ratio_finite_N0_float": ratio_fin,
        "C_over_B_float": float(C_fin / B_fin) if B_fin > 0 else float("inf"),
    }


# ============================================================================
# Section 7: Chord-Aligned Finite-N0 Clarabel SOCP / 3x3 PSD Leaf Solver
# ============================================================================

class ChordAlignedClarabelLeafSolver:
    """Clarabel SOCP / 3x3 PSD leaf solver aligned directly with the rational Lean chords
    ([0, pi/3], [0, 2*atan(7/4)], [0, 2*atan(7/12)]), the exact integer-certified `funcE`,
    and the exact finite-N0 denominator `B_fin = 1.0`.
    """

    def __init__(
        self,
        P: int,
        R: int,
        e0_E_int: int,
        aE_int: Sequence[int],
        bE_int: Sequence[int],
        D_E: int,
        i_table: Dict[str, Any],
        use_psd3w: bool = False,
        su_reg_weight: float = 1.0e-7,
    ) -> None:
        assert P == 6, "ChordAlignedClarabelLeafSolver is specialized to Period P = 6 rational chords."
        self.P = P
        self.R = R
        self.use_psd3w = use_psd3w
        self.su_reg_weight = su_reg_weight

        D_I = float(i_table["D_I"])
        eps_S0 = float(i_table["eps_S0_num"]) / float(i_table["eps_S0_den"])
        eps_Sn = float(i_table["eps_Sn_Ia_num"]) / float(i_table["eps_Sn_Ia_den"])

        self.eps_Sn = eps_Sn
        self.I0_eff = (float(i_table["I0_ub_int"]) / D_I) + eps_S0
        self.I_re = np.array(i_table["I_re_list"], dtype=np.float64) / D_I
        self.I_im = np.array(i_table["I_im_list"], dtype=np.float64) / D_I
        self.I_abs_eff = (np.array(i_table["I_abs_ub_list"], dtype=np.float64) / D_I) + eps_Sn

        n_grid_K = max(216, 4 * R)
        n_grid_G = max(432, 8 * R)
        n_grid_W = max(216, 4 * R)

        self.theta_K = np.linspace(0.0, math.pi / 3.0, n_grid_K + 1)
        self.theta_G = np.linspace(0.0, 2.0 * math.atan2(7.0, 4.0), n_grid_G + 1)
        rs = np.arange(1, R + 1, dtype=np.float64)[None, :]

        self.cos_K = np.cos(self.theta_K[:, None] * rs)
        self.cos_G = np.cos(self.theta_G[:, None] * rs)
        self.sin_G = np.sin(self.theta_G[:, None] * rs)

        ks_e = np.arange(1, len(aE_int) + 1, dtype=np.float64)[None, :]
        aE_f = np.array(aE_int, dtype=np.float64) / float(D_E)
        bE_f = np.array(bE_int, dtype=np.float64) / float(D_E)
        self.env_G = (
            (float(e0_E_int) / float(D_E))
            + np.cos(self.theta_G[:, None] * ks_e) @ aE_f
            + np.sin(self.theta_G[:, None] * ks_e) @ bE_f
        )

        if use_psd3w:
            self.theta_W = np.linspace(0.0, 2.0 * math.atan2(7.0, 12.0), n_grid_W + 1)
            self.cos_W = np.cos(self.theta_W[:, None] * rs)
            self.sin_W = np.sin(self.theta_W[:, None] * rs)

    def solve_leaf(
        self,
        cones: Sequence[Optional[Tuple[int, int, int, int, int, int]]],
        max_time_sec: float = 15.0,
    ) -> Dict[str, Any]:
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
        idx_tue = np.arange(5 * R + 4, 6 * R + 4)
        idx_tve = np.arange(6 * R + 4, 7 * R + 4)

        if self.use_psd3w:
            idx_Wmax = 7 * R + 4
            idx_s = np.arange(7 * R + 5, 8 * R + 5)
            idx_p = np.arange(8 * R + 5, 9 * R + 5)
            idx_q = np.arange(9 * R + 5, 10 * R + 5)
            n_base = 10 * R + 5
        else:
            n_base = 7 * R + 4

        idx_ac = np.arange(n_base, n_base + n_coned)
        idx_bc = np.arange(n_base + n_coned, n_base + 2 * n_coned)
        n_vars = n_base + 2 * n_coned

        q_obj = np.zeros(n_vars, dtype=np.float64)
        q_obj[idx_M] = 1.0
        if self.su_reg_weight > 0.0:
            q_obj[idx_tue] = self.su_reg_weight
            q_obj[idx_tve] = self.su_reg_weight

        blocks_A = []
        blocks_b = []
        cone_specs = []

        # ZeroConeT(R + 3):
        # row 0: B_fin = 2*M - 2*I0_eff*w0eff - 4*sum_{free} I_abs_eff*wp + 2*sum(I_re*ue + I_im*ve) - 2*eps_Sn*sum(tue + tve) = 1.0
        zr, zc, zv = [], [], []
        norm_cols = np.concatenate([[idx_M, idx_w0eff], idx_wp[free_idx], idx_ue, idx_ve, idx_tue, idx_tve])
        norm_vals = np.concatenate([
            [2.0, -2.0 * self.I0_eff],
            -4.0 * self.I_abs_eff[free_idx],
            2.0 * self.I_re,
            2.0 * self.I_im,
            np.full(R, -2.0 * self.eps_Sn, dtype=np.float64),
            np.full(R, -2.0 * self.eps_Sn, dtype=np.float64),
        ])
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

        # Sign constraints: M >= 0.01, w0eff >= 0, wp >= 0, wm >= 0, tue >= 0, tve >= 0
        sign_cols = np.concatenate([[idx_M, idx_w0eff], idx_wp, idx_wm, idx_tue, idx_tve])
        sign_b = np.zeros(len(sign_cols), dtype=np.float64)
        sign_b[0] = -0.01
        nn_list.append(
            sparse.csc_matrix(
                (-np.ones(len(sign_cols)), (np.arange(len(sign_cols)), sign_cols)),
                shape=(len(sign_cols), n_vars),
            )
        )
        b_nn_list.append(sign_b)

        # L1 epigraph bounds: |ue_r| <= tue_r and |ve_r| <= tve_r
        r_idx_arr = np.arange(R, dtype=np.int32)
        l1_rows = np.concatenate([r_idx_arr, r_idx_arr, R + r_idx_arr, R + r_idx_arr, 2 * R + r_idx_arr, 2 * R + r_idx_arr, 3 * R + r_idx_arr, 3 * R + r_idx_arr])
        l1_cols = np.concatenate([idx_ue, idx_tue, idx_ue, idx_tue, idx_ve, idx_tve, idx_ve, idx_tve])
        l1_vals = np.concatenate([
            np.ones(R), -np.ones(R),
            -np.ones(R), -np.ones(R),
            np.ones(R), -np.ones(R),
            -np.ones(R), -np.ones(R),
        ])
        nn_list.append(sparse.csc_matrix((l1_vals, (l1_rows, l1_cols)), shape=(4 * R, n_vars)))
        b_nn_list.append(np.zeros(4 * R, dtype=np.float64))

        # Dual-cone constraints
        if n_coned > 0:
            rc, cc, vc = [], [], []
            for k, r_idx in enumerate(coned_idx):
                c_tup = cones[r_idx]
                assert c_tup is not None
                x1, y1, d1, x2, y2, d2 = c_tup
                rc.extend([2 * k, 2 * k, 2 * k, 2 * k + 1, 2 * k + 1, 2 * k + 1])
                cc.extend([idx_wp[r_idx], idx_ac[k], idx_bc[k], idx_wp[r_idx], idx_ac[k], idx_bc[k]])
                vc.extend([2.0, -x1 / d1, -y1 / d1, 2.0, -x2 / d2, -y2 / d2])
            nn_list.append(sparse.csc_matrix((vc, (rc, cc)), shape=(2 * n_coned, n_vars)))
            b_nn_list.append(np.zeros(2 * n_coned, dtype=np.float64))

        # K(theta) >= 0 on [0, pi/3]
        nK = len(self.theta_K)
        AK = np.zeros((nK, n_vars), dtype=np.float64)
        AK[:, idx_w0] = -1.0
        AK[:, idx_c] = -2.0 * self.cos_K
        nn_list.append(sparse.csc_matrix(AK))
        b_nn_list.append(np.zeros(nK, dtype=np.float64))

        # H(theta) <= M * funcE(theta) on [0, 2*atan(7/4)]
        nG = len(self.theta_G)
        AG = np.zeros((nG, n_vars), dtype=np.float64)
        AG[:, idx_M] = -self.env_G
        AG[:, idx_w0eff] = 1.0
        AG[:, idx_sw] = 2.0
        AG[:, idx_ue] = -self.cos_G
        AG[:, idx_ve] = -self.sin_G
        nn_list.append(sparse.csc_matrix(AG))
        b_nn_list.append(np.zeros(nG, dtype=np.float64))

        # W(theta) <= Wmax on [0, 2*atan(7/12)]
        if self.use_psd3w:
            nW = len(self.theta_W)
            AW = np.zeros((nW, n_vars), dtype=np.float64)
            AW[:, idx_Wmax] = -1.0
            AW[:, idx_p] = self.cos_W
            AW[:, idx_q] = self.sin_W
            nn_list.append(sparse.csc_matrix(AW))
            b_nn_list.append(np.zeros(nW, dtype=np.float64))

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
            blocks_b.append(np.zeros(3 * R, dtype=np.float64))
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
            blocks_b.append(np.zeros(6 * R, dtype=np.float64))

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

        a_full = np.zeros(R, dtype=np.float64)
        b_full = np.zeros(R, dtype=np.float64)
        for k, r_idx in enumerate(coned_idx):
            a_full[r_idx] = x[idx_ac[k]]
            b_full[r_idx] = x[idx_bc[k]]

        out: Dict[str, Any] = {
            "status": str(sol.status),
            "M": M_val,
            "lambda_fin_grid": M_val,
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
        return out

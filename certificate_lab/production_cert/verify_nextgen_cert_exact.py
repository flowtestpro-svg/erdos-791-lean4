#!/usr/bin/env python3
"""Independent Exact Rational & Integer Verifier for `nextgen_certificate.json` (Erdos Problem 791).

STRICT ARITHMETIC ISOLATION:
  This verifier uses ONLY Python `int` and `fractions.Fraction` arithmetic.
  Zero floating-point operations, zero external scientific libraries (`numpy`, `scipy`, `mpmath`),
  and zero leading Sylvester-minor tests are used in any proof obligation check.

Verified Obligations:
  1. Global scale divisibility, tilt Pade parameters, and Pythagorean unit-circle identity w6 in S^1(Q[i]).
  2. Exact truncated factorial Taylor polynomials (`polyC_int`, `polyS_int`, `polyE_int`), Pade one-step
     bivariate remainder polynomial bounds (`zeta_n` and `rho_n`), `hexPow` step bounds, and rational
     chord inclusion margins (`2 Re(z) - 1 >= 0`, `24 Re(z) + 14 Im(z) - 24 >= 0`, `8 Re(z) + 14 Im(z) - 8 >= 0`).
  3. Every Laplace integral table entry (`I0_ub_int`, `I_re_list`, `I_im_list`, `I_abs_ub_list`) and
     exact finite-N0 geometric-sum error allowances (`eps_S0`, `eps_Sn_Ia`).
  4. Global degree-12 `funcE` discrete-derivative Fejer-Riesz-Lukacs SOS remainder bound and all
     K_grid = 32 outward-rounded interval-box anchor witnesses proving `rho_n^m * funcE(zeta_n^m) <= 1`
     for all `0 <= m <= 2n`, `n >= N_0`.
  5. Complete Pythagorean phase-cone tree coverage from the root `[None]^R` across all
     `num_leaves` leaves (`split4`, `split4_rot`, `bisect`).
  6. Per-leaf verification across all `num_leaves` leaves:
       - Pythagorean ray equations `x^2 + y^2 == d^2`, `d > 0`, strict convexity `x1*y2 - y1*x2 > 0`,
         and dual-cone dot inequalities `2 * wp * d_i <= a * x_i + b * y_i`;
       - SOCP disk bounds `u^2 + v^2 <= (2 * wm)^2` on plain leaves;
       - Zero-pivot-safe exact integer sum-of-squares congruence identity
             D_Q * Q_int == sum_{j=1}^m d_j * (v_j @ v_j^T),   D_Q > 0,  d_j >= 0,  v_j in Z^3
         on every 3x3 harmonic block of every PSD leaf, plus 1D `W <= W_max` SOS remainder;
       - 1D real `K >= 0` SOS remainder (`checkTrigArcReal`) and 1D complex `G_laplace` SOS remainder
         (`checkTrigArcGen`);
       - Strict denominator positivity `B_i > 0`, record upper bound `A_i <= c_new * B_i`, and
         leaf-paired large-n linear bound `(A_i - c_new * B_i) * K_min + C_i <= d_large * B_i`.
  7. Elementary counting cutoff `K_min * (K_min + 1) >= 2 * (N_0 + 1)` and exact intermediate Fourier
     bridge join at `N_0` establishing `n <= c_new * k^2 + d_unif * k` for all `k >= 1` with `d_unif <= 242`.
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple


PROD_DIR = Path(__file__).resolve().parent
REPO_ROOT = PROD_DIR.parent.parent
DEFAULT_CERT_PATH = PROD_DIR / "nextgen_certificate.json"
EXACT_REPORT_PATH = PROD_DIR / "exact_verification_report.json"


# ============================================================================
# Pure `int` and `Fraction` Algebraic Primitives
# ============================================================================

def require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(f"EXACT VERIFICATION FAILURE: {msg}")


def require_int_list(seq: Any, name: str) -> List[int]:
    require(isinstance(seq, list), f"{name} must be a list")
    out: List[int] = []
    for x in seq:
        require(isinstance(x, int) and not isinstance(x, bool), f"{name} element {x!r} is not an int")
        out.append(x)
    return out


def verify_record_metadata(meta: Dict[str, Any], c_new: Fraction) -> None:
    """Check decimal claims by exact inequalities, independently of the generator."""
    require(c_new == Fraction(422777, 1_000_000), "Production coefficient mismatch")
    require(meta["new_record_c"] == "422777/1000000 (0.42277700)", "New coefficient label mismatch")
    require(meta["previous_record_c"].startswith("432333/1000000 (0.432333,"), "Certified baseline mismatch")
    previous = meta["previous_unrounded_c_approx"]
    require(previous == Fraction("0.432332159219"), "Unrounded predecessor estimate mismatch")
    approx_delta = meta["improvement_delta_c_vs_unrounded_approx"]
    require((10**9 * approx_delta).denominator == 1
            and abs(c_new - previous - approx_delta) < Fraction(1, 2 * 10**9),
            "Approximate change from the unrounded predecessor is incorrect")
    require(meta["improvement_delta_c_vs_certified"] == c_new - Fraction(432333, 1_000_000),
            "Certified-to-certified change is incorrect")
    gamma = meta["new_gamma_star_lower_bound"]
    require((10**8 * gamma).denominator == 1 and gamma * c_new < 1 < (gamma + Fraction(1, 10**8)) * c_new,
            "The reported reciprocal must be the eight-place lower decimal")


def integer_rank_3x3(matrix: List[List[int]]) -> int:
    """Fraction-free row elimination for rank reporting, independent of the PSD proof."""
    rows = [row[:] for row in matrix]
    rank = 0
    for col in range(3):
        pivot = next((i for i in range(rank, 3) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        for i in range(rank + 1, 3):
            rows[i] = [rows[rank][col] * x - rows[i][col] * y for x, y in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def factorial_int(n: int) -> int:
    acc = 1
    for k in range(2, n + 1):
        acc *= k
    return acc


def poly_trim(p: Sequence[int]) -> List[int]:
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
    return [s * c for c in p]


def poly_add2(P: Sequence[Sequence[int]], Q: Sequence[Sequence[int]]) -> List[List[int]]:
    n = max(len(P), len(Q))
    return [poly_add(P[i] if i < len(P) else [], Q[i] if i < len(Q) else []) for i in range(n)]


def poly_sub2(P: Sequence[Sequence[int]], Q: Sequence[Sequence[int]]) -> List[List[int]]:
    n = max(len(P), len(Q))
    return [poly_sub(P[i] if i < len(P) else [], Q[i] if i < len(Q) else []) for i in range(n)]


def poly_scale2(s: int, P: Sequence[Sequence[int]]) -> List[List[int]]:
    return [poly_scale(s, col) for col in P]


def poly_mul_theta(P: Sequence[Sequence[int]]) -> List[List[int]]:
    return [[0] + list(col) for col in P]


def poly_shift(p: Sequence[int]) -> List[List[int]]:
    if not p:
        return []
    a0 = p[0]
    sr = poly_shift(p[1:])
    return poly_add2([[a0]], poly_add2(poly_mul_theta(sr), [[]] + sr))


def poly_eval_frac(p: Sequence[int], x: Fraction) -> Fraction:
    acc = Fraction(0, 1)
    for c in reversed(p):
        acc = Fraction(c, 1) + x * acc
    return acc


def poly_eval_abs_frac(p: Sequence[int], x: Fraction) -> Fraction:
    acc = Fraction(0, 1)
    for c in reversed(p):
        acc = Fraction(abs(c), 1) + x * acc
    return acc


def poly_eval2_bound_frac(cols: Sequence[Sequence[int]], theta_ub: Fraction, h_ub: Fraction) -> Fraction:
    acc = Fraction(0, 1)
    for col in reversed(cols):
        acc = poly_eval_abs_frac(col, theta_ub) + h_ub * acc
    return acc


def int_ediv(a: int, b: int) -> int:
    require(b > 0, "int_ediv requires b > 0")
    return a // b


def int_cdiv(a: int, b: int) -> int:
    require(b > 0, "int_cdiv requires b > 0")
    return (a + b - 1) // b


def poly_eval_box(x_num: int, x_den: int, p: Sequence[int]) -> Tuple[int, int]:
    require(x_num >= 0 and x_den > 0, "poly_eval_box requires x_num >= 0, x_den > 0")
    lo, hi = 0, 0
    for c in reversed(p):
        lo = c + int_ediv(x_num * lo, x_den)
        hi = c + int_cdiv(x_num * hi, x_den)
    return lo, hi


def scale_box(d_scale: int, box: Tuple[int, int], d_box: int) -> Tuple[int, int]:
    return int_ediv(box[0] * d_box, d_scale), int_cdiv(box[1] * d_box, d_scale)


def box_add(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    return a[0] + b[0], a[1] + b[1]


def box_sub(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    return a[0] - b[1], a[1] - b[0]


def box_mul(a: Tuple[int, int], b: Tuple[int, int], d_box: int) -> Tuple[int, int]:
    prods = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return int_ediv(min(prods), d_box), int_cdiv(max(prods), d_box)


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
    acc = scale_box(d_e, (e0_int, e0_int), d_box)
    if not aE_list:
        return acc
    z_pow = z_box
    for k in range(len(aE_list)):
        if k > 0:
            z_pow = box_qi_mul(z_box, z_pow, d_box)
        acc = box_add(
            acc,
            box_add(
                box_scale_coeff(aE_list[k], z_pow[0], d_e),
                box_scale_coeff(bE_list[k], z_pow[1], d_e),
            ),
        )
    return acc


def trig_sq_real(ps: Sequence[int]) -> Tuple[int, List[int]]:
    c0 = 0
    acc: List[int] = []
    for idx, a in enumerate(ps):
        c0 += a * a
        rest = ps[idx + 1 :]
        n = max(len(rest), len(acc))
        acc = [(acc[j] if j < len(acc) else 0) + (a * rest[j] if j < len(rest) else 0) for j in range(n)]
    return c0, acc


def mul_lin_real(q0: int, qs: Sequence[int]) -> Tuple[int, List[int]]:
    def go(p2: int, p1: int, seq: Sequence[int]) -> List[int]:
        if not seq:
            return [p2 - p1, p1]
        q = seq[0]
        return [p2 - p1 + q] + go(p1, q, seq[1:])

    res = go(0, 0, qs)
    if not res:
        return -q0, [q0]
    return 2 * res[0] - q0, poly_add([q0], res[1:])


def trig_err_real(sc: int, ts: Sequence[int], wps: Sequence[int], wms: Sequence[int]) -> int:
    n = max(len(ts), len(wps))
    err = 0
    for i in range(n):
        c_val = ts[i] if i < len(ts) else 0
        w_diff = (wps[i] - wms[i]) if i < len(wps) else 0
        err += abs(c_val - sc * w_diff)
    return err


def pair_add(p: Sequence[Tuple[int, int]], q: Sequence[Tuple[int, int]]) -> List[Tuple[int, int]]:
    n = max(len(p), len(q))
    out: List[Tuple[int, int]] = []
    for i in range(n):
        a1, b1 = p[i] if i < len(p) else (0, 0)
        a2, b2 = q[i] if i < len(q) else (0, 0)
        out.append((a1 + a2, b1 + b2))
    return out


def trig_sq_complex(ps: Sequence[Tuple[int, int]]) -> Tuple[int, List[Tuple[int, int]]]:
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


def mul_lin_complex(
    ha: int,
    hb: int,
    g: int,
    q0: int,
    qs: Sequence[Tuple[int, int]],
) -> Tuple[int, List[Tuple[int, int]]]:
    c2, s2, c1, s1 = 0, 0, 0, 0
    out_lin: List[Tuple[int, int]] = []
    for u, v in qs:
        out_lin.append((c2 + ha * u + hb * v, s2 + ha * v - hb * u))
        c2, s2, c1, s1 = c1 + g * u, s1 + g * v, ha * u - hb * v, ha * v + hb * u
    out_lin.append((c2, s2))
    out_lin.append((c1, s1))
    return g * q0 + 2 * out_lin[0][0], pair_add([(ha * q0, hb * q0)], out_lin[1:])


def trig_err_l1(sc: int, ts: Sequence[Tuple[int, int]], us: Sequence[int], vs: Sequence[int]) -> int:
    n = max(len(ts), len(us))
    err = 0
    for i in range(n):
        c_v, s_v = ts[i] if i < len(ts) else (0, 0)
        u_v = us[i] if i < len(us) else 0
        v_v = vs[i] if i < len(vs) else 0
        err += abs(c_v - sc * u_v) + abs(s_v - sc * v_v)
    return err


def check_trig_arc_real_exact(
    D_pq: int,
    D_coeff: int,
    D_wm: int,
    w0_num: int,
    PK: Sequence[int],
    QK: Sequence[int],
    wps: Sequence[int],
    wms: Sequence[int],
) -> Fraction:
    """Verify checkTrigArcReal in exact int arithmetic and return formal rational slack."""
    require(D_pq > 0, "D_pqK must be positive")
    D2 = D_pq * D_pq
    require(D2 % D_coeff == 0 and D2 % D_wm == 0, "D_pqK^2 divisibility failed")
    sc_coeff = D2 // D_coeff
    sc_wm = D2 // D_wm
    require(len(wps) == len(wms), "wps/wms length mismatch")
    p0, ps = trig_sq_real(PK)
    q0, qs = trig_sq_real(QK)
    m0, ms = mul_lin_real(q0, qs)
    t0 = p0 + m0
    ts = poly_add(ps, ms)
    err = trig_err_real(sc_coeff, ts, wps, wms)
    lhs = t0 + 2 * err
    rhs = w0_num * sc_wm
    require(lhs <= rhs, f"checkTrigArcReal failed: {lhs} > {rhs}")
    return Fraction(rhs - lhs, D2)


def check_trig_arc_gen_exact(
    D_pq: int,
    D_target: int,
    ha: int,
    hb: int,
    g: int,
    c0_num: int,
    P_pairs: Sequence[Tuple[int, int]],
    Q_pairs: Sequence[Tuple[int, int]],
    us: Sequence[int],
    vs: Sequence[int],
) -> Fraction:
    """Verify checkTrigArcGen in exact int arithmetic and return formal rational slack."""
    require(D_pq > 0 and D_target > 0, "D_pq and D_target must be positive")
    D2 = D_pq * D_pq
    require(D2 % (2 * D_target) == 0, f"D_pq^2 ({D2}) not divisible by 2*D_target ({2 * D_target})")
    hsc = D2 // (2 * D_target)
    sc = D2 // D_target
    require(len(us) == len(vs), "us/vs length mismatch")
    p0, ps = trig_sq_complex(P_pairs)
    q0, qs = trig_sq_complex(Q_pairs)
    m0, ms = mul_lin_complex(ha, hb, g, q0, qs)
    t0 = p0 + m0
    ts = pair_add(ps, ms)
    err = trig_err_l1(hsc, ts, us, vs)
    lhs = t0 + 2 * err
    rhs = c0_num * sc
    require(lhs <= rhs, f"checkTrigArcGen failed: {lhs} > {rhs}")
    return Fraction(rhs - lhs, D2)


def hex_pow_rat(r: int, c6: int, s6: int, d6: int) -> Tuple[Fraction, Fraction]:
    m = r % 6
    c = Fraction(c6, d6)
    s = Fraction(s6, d6)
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


def parse_pair_list(raw: Any, name: str) -> List[Tuple[int, int]]:
    require(isinstance(raw, list), f"{name} must be a list")
    out: List[Tuple[int, int]] = []
    for item in raw:
        require(isinstance(item, list) and len(item) == 2, f"{name} item must be a 2-list")
        a, b = item[0], item[1]
        require(isinstance(a, int) and isinstance(b, int) and not isinstance(a, bool) and not isinstance(b, bool), f"{name} pair must contain ints")
        out.append((a, b))
    return out


# ============================================================================
# Main Independent Exact Verifier
# ============================================================================

def verify_certificate_exact(cert_path: Path) -> Dict[str, Any]:
    t_start = time.perf_counter()
    cert = json.loads(cert_path.read_text(), parse_float=Fraction)

    params = cert["params"]
    metrics = cert["summary_metrics"]
    env = cert["envelope_cert"]
    itab = cert["laplace_table"]
    tree_ast = cert["tree_ast"]
    leaves = cert["leaves"]
    bridge_info = cert["intermediate_bridge"]

    # ------------------------------------------------------------------------
    # 1. Global Parameters & Scale Divisibility
    # ------------------------------------------------------------------------
    P = int(params["period_P"])
    R = int(params["horizon_R"])
    deg_E = int(params["envelope_degree"])
    require(P == 6 and R >= 36 and deg_E == int(env["deg_E"]), "Invalid P/R/deg_E parameters")

    M_tilt = int(params["M_tilt"])
    p_tilt = int(params["p_tilt"])
    require(M_tilt > 0 and p_tilt > 0, "M_tilt and p_tilt must be positive")
    lam_rat = Fraction(2 * p_tilt, M_tilt)
    require(lam_rat == Fraction(int(params["lambda_num"]), int(params["lambda_den"])), "lambda rational mismatch")

    alpha_num = int(params["alpha_num"])
    alpha_den = int(params["alpha_den"])
    require(alpha_num > 0 and alpha_den > 0, "alpha_rat must be positive")
    alpha_rat = Fraction(alpha_num, alpha_den)

    c6_int = int(params["c6_int"])
    s6_int = int(params["s6_int"])
    d6_int = int(params["d6_int"])
    require(d6_int > 0 and c6_int * c6_int + s6_int * s6_int == d6_int * d6_int, "w6 Pythagorean equation failed")

    # A rational unit approximation to the sixth turn has a small, nonzero real offset.
    anchor_offset = Fraction(2 * c6_int - d6_int, d6_int)
    require(anchor_offset == Fraction(1, 472105985), "Unexpected sixth-turn anchor offset")

    e_base_num = int(params["e_base_num"])
    e_base_den = int(params["e_base_den"])
    require(0 < e_base_num < e_base_den, "e_base must lie in (0, 1)")
    e_base = Fraction(e_base_num, e_base_den)

    D_coeff = int(params["D_coeff"])
    D_wm = int(params["D_wm"])
    D_E = int(params["D_E"])
    D_Mbase = int(params["D_Mbase"])
    D_G = int(params["D_G"])
    D_I = int(params["D_I"])
    N0 = int(params["N0_cutoff"])
    K_min = int(params["K_min"])

    require(all(x > 0 for x in (D_coeff, D_wm, D_E, D_Mbase, D_G, D_I, N0, K_min)), "Scales and N0 must be positive")
    require(M_tilt * N0 - p_tilt > 0, "rho_n must be strictly positive for all n >= N0")
    require(D_Mbase * D_E == D_G, "D_Mbase * D_E == D_G failed")
    require(D_G % D_wm == 0 and D_G % D_coeff == 0 and D_wm % D_Mbase == 0, "Scale divisibility failed")
    require(D_E == int(env["D_E"]) and D_I == int(itab["D_I"]), "Envelope/ITable scale mismatch")

    wm_to_G = D_G // D_wm
    coeff_to_G = D_G // D_coeff
    mbase_to_wm = D_wm // D_Mbase

    # ------------------------------------------------------------------------
    # 2. Taylor Polynomials, Pade Step Remainder Bounds, and Chord Inclusions
    # ------------------------------------------------------------------------
    td = env["taylor_data"]
    D_tay = int(td["D_tay_int"])
    polyC = require_int_list(td["polyC_int"], "polyC_int")
    polyS = require_int_list(td["polyS_int"], "polyS_int")
    D_etay = int(td["D_etay_int"])
    polyE = require_int_list(td["polyE_int"], "polyE_int")

    # Verify polyC, polyS, polyE are exact truncated factorial Taylor polynomials!
    require(D_tay == factorial_int(13), "D_tay_int != 13!")
    expected_polyC = [(((-1) ** (k // 2)) * (D_tay // factorial_int(k))) if k % 2 == 0 else 0 for k in range(13)]
    expected_polyS = [(((-1) ** ((k - 1) // 2)) * (D_tay // factorial_int(k))) if k % 2 == 1 else 0 for k in range(14)]
    require(polyC == expected_polyC, "polyC_int does not match exact degree-12 cosine Taylor series")
    require(polyS == expected_polyS, "polyS_int does not match exact degree-13 sine Taylor series")

    require(D_etay == factorial_int(14), "D_etay_int != 14!")
    expected_polyE = [((-1) ** k) * (D_etay // factorial_int(k)) for k in range(15)]
    require(polyE == expected_polyE, "polyE_int does not match exact degree-14 exp(-y) Taylor series")

    eps_tay_step = Fraction(int(td["eps_tay_step_num"]), int(td["eps_tay_step_den"]))
    eps_tay_w6 = Fraction(int(td["eps_tay_w6_num"]), int(td["eps_tay_w6_den"]))
    eps_exp_step = Fraction(int(td["eps_exp_step_num"]), int(td["eps_exp_step_den"]))
    eps_ebase = Fraction(int(td["eps_ebase_num"]), int(td["eps_ebase_den"]))
    require(all(e >= 0 for e in (eps_tay_step, eps_tay_w6, eps_exp_step, eps_ebase)), "Negative Taylor error tolerance")

    shC = poly_shift(polyC)
    shS = poly_shift(polyS)
    E_re_cols = poly_sub2(
        poly_add2(poly_scale2(4, shC), [[], []] + shC),
        poly_sub2(poly_sub2([poly_scale(4, polyC)], [[], [], polyC]), [[], poly_scale(4, polyS)]),
    )
    E_im_cols = poly_sub2(
        poly_add2(poly_scale2(4, shS), [[], []] + shS),
        poly_add2(poly_sub2([poly_scale(4, polyS)], [[], [], polyS]), [[], poly_scale(4, polyC)]),
    )
    require(poly_trim(E_re_cols[0]) == [] and poly_trim(E_im_cols[0]) == [], "zeta_n Pade h^0 term failed to vanish")

    h_zeta_ub = alpha_rat / N0
    re_step_bd = poly_eval2_bound_frac(E_re_cols[1:], alpha_rat, h_zeta_ub) / (4 * D_tay)
    im_step_bd = poly_eval2_bound_frac(E_im_cols[1:], alpha_rat, h_zeta_ub) / (4 * D_tay)
    require(re_step_bd * re_step_bd + im_step_bd * im_step_bd <= eps_tay_step * eps_tay_step, "zeta_n step error exceeded eps_tay_step")

    shE = poly_shift(polyE)
    E_exp_cols = poly_sub2(
        poly_add2(poly_scale2(2, shE), [[]] + shE),
        poly_sub2([poly_scale(2, polyE)], [[], polyE]),
    )
    require(poly_trim(E_exp_cols[0]) == [], "rho_n Pade h^0 term failed to vanish")
    h_exp_ub = lam_rat / N0
    exp_step_bd = poly_eval2_bound_frac(E_exp_cols[1:], lam_rat, h_exp_ub) / (2 * D_etay)
    require(exp_step_bd <= eps_exp_step, "rho_n step error exceeded eps_exp_step")

    c_alp = poly_eval_frac(polyC, alpha_rat) / D_tay
    s_alp = poly_eval_frac(polyS, alpha_rat) / D_tay
    tay_w6_sq = (c_alp - Fraction(c6_int, d6_int)) ** 2 + (s_alp - Fraction(s6_int, d6_int)) ** 2
    require(tay_w6_sq <= eps_tay_w6 * eps_tay_w6, "||tayQi(alpha_rat) - w6|| exceeded eps_tay_w6")

    e_tay_lam = poly_eval_frac(polyE, lam_rat) / D_etay
    require(abs(e_tay_lam - e_base) <= eps_ebase, "|E_tay(lam_rat) - e_base| exceeded eps_ebase")

    # Rational chord inclusion endpoint checks for zeta_n^m:
    # (a) Difference chord 2*Re(z) - 1 >= 0 on [0, alpha_rat]:
    chord_K_end_margin = 2 * (c_alp - eps_tay_step * alpha_rat) - Fraction(1, 1)
    require(chord_K_end_margin > 0, f"Difference-arc rational chord failed at alpha_rat: {chord_K_end_margin}")
    # (b) W-envelope chord 24*Re(z) + 14*Im(z) - 24 >= 0 on [0, alpha_rat]:
    chord_W_end_margin = 24 * c_alp + 14 * s_alp - Fraction(24, 1) - 38 * eps_tay_step * alpha_rat
    require(chord_W_end_margin > 0, f"W-arc rational chord failed at alpha_rat: {chord_W_end_margin}")
    # (c) Sum-arc chord 8*Re(z) + 14*Im(z) - 8 >= 0 at 2*alpha_rat:
    eps_zn_w6 = eps_tay_step * alpha_rat + eps_tay_w6
    z2_re = Fraction(c6_int, d6_int) * c_alp - Fraction(s6_int, d6_int) * s_alp
    z2_im = Fraction(c6_int, d6_int) * s_alp + Fraction(s6_int, d6_int) * c_alp
    chord_G_end_margin = 8 * z2_re + 14 * z2_im - Fraction(8, 1) - 22 * (eps_zn_w6 + eps_tay_step * alpha_rat)
    require(chord_G_end_margin > 0, f"Sum-arc rational chord failed at 2*alpha_rat: {chord_G_end_margin}")

    # ------------------------------------------------------------------------
    # 3. Exact Laplace Integral Table & Finite-N0 Geometric-Sum Allowances
    # ------------------------------------------------------------------------
    I0_ub_int = int(itab["I0_ub_int"])
    ir_list = require_int_list(itab["I_re_list"], "I_re_list")
    ii_list = require_int_list(itab["I_im_list"], "I_im_list")
    ub_list = require_int_list(itab["I_abs_ub_list"], "I_abs_ub_list")
    require(len(ir_list) == R and len(ii_list) == R and len(ub_list) == R, "ITable length != R")

    I0_exact_rat = (Fraction(1, 1) - e_base) / lam_rat
    require(I0_exact_rat <= Fraction(I0_ub_int, D_I), "I0_ub_int underestimates (1 - e_base) / lam")

    inv_DI_sq = Fraction(1, D_I * D_I)
    for r in range(1, R + 1):
        hr, hi = hex_pow_rat(r, c6_int, s6_int, d6_int)
        require(hr * hr + hi * hi == Fraction(1, 1), f"hexPow({r}) not on unit circle")
        ar = e_base * hr - Fraction(1, 1)
        ai = e_base * hi
        w = Fraction(r, 1) * alpha_rat
        den = lam_rat * lam_rat + w * w
        ire_ex = (-ar * lam_rat + ai * w) / den
        iim_ex = (-ar * w - ai * lam_rat) / den
        rn = ir_list[r - 1]
        in_ = ii_list[r - 1]
        ub = ub_list[r - 1]
        err_sq = (ire_ex - Fraction(rn, D_I)) ** 2 + (iim_ex - Fraction(in_, D_I)) ** 2
        require(err_sq <= inv_DI_sq, f"ITable rounding exceeded 1/D_I at r={r}")
        require(ub >= 0 and rn * rn + in_ * in_ <= ub * ub, f"I_abs_ub_list[{r-1}]^2 < I_re^2 + I_im^2")

    eps_hex_step = Fraction(int(itab["eps_hex_step_num"]), int(itab["eps_hex_step_den"]))
    for k_mod in range(6):
        h0r, h0i = hex_pow_rat(k_mod, c6_int, s6_int, d6_int)
        h1r, h1i = hex_pow_rat(k_mod + 1, c6_int, s6_int, d6_int)
        wr = Fraction(c6_int, d6_int) * h0r - Fraction(s6_int, d6_int) * h0i - h1r
        wi = Fraction(c6_int, d6_int) * h0i + Fraction(s6_int, d6_int) * h0r - h1i
        require(wr * wr + wi * wi <= eps_hex_step * eps_hex_step, f"hexPow step error exceeded bound at k={k_mod}")

    eps_S0_cert = Fraction(int(itab["eps_S0_num"]), int(itab["eps_S0_den"]))
    eps_Sn_cert = Fraction(int(itab["eps_Sn_Ia_num"]), int(itab["eps_Sn_Ia_den"]))

    eps_rhon_eb = eps_exp_step * lam_rat + eps_ebase
    eps_rho_n1 = eps_rhon_eb + Fraction(2 * p_tilt, M_tilt * N0 + p_tilt)
    eps_S0_exact = (Fraction(1, 1) / lam_rat) * eps_rho_n1 + Fraction(1, 2) * (Fraction(1, 1) + eps_rho_n1) / N0
    require(eps_S0_exact <= eps_S0_cert, f"eps_S0_exact ({eps_S0_exact}) > eps_S0_cert ({eps_S0_cert})")

    c_lin = Fraction(1, 1) + (lam_rat * lam_rat) / (2 * alpha_rat * alpha_rat) + (lam_rat / alpha_rat)
    require(c_lin == Fraction(int(itab["c_lin_num"]), int(itab["c_lin_den"])), "c_lin mismatch")
    require(c_lin * (Fraction(R, 1) * alpha_rat / N0) <= Fraction(1, 1000), "99/100 denominator condition failed")

    eps_zn1_w6 = eps_zn_w6 + (alpha_rat / N0)
    eps_zrn1_per_r = eps_zn1_w6 + eps_hex_step
    eps_rhs_per_r = eps_rho_n1 + e_base * eps_zrn1_per_r + (2 * c_lin * alpha_rat) / N0
    eps_Sn_exact = eps_rhs_per_r / (Fraction(99, 100) * alpha_rat) + Fraction(1, D_I)
    require(eps_Sn_exact <= eps_Sn_cert, f"eps_Sn_exact ({eps_Sn_exact}) > eps_Sn_cert ({eps_Sn_cert})")

    # ------------------------------------------------------------------------
    # 4. Global `funcE` Discrete-Derivative SOS & 32 Interval-Box Anchors
    # ------------------------------------------------------------------------
    e0_E_int = int(env["e0_E_int"])
    aE_list = require_int_list(env["aE_list"], "aE_list")
    bE_list = require_int_list(env["bE_list"], "bE_list")
    require(len(aE_list) == deg_E and len(bE_list) == deg_E, "aE_list/bE_list length != deg_E")

    D_H_int = int(env["D_H_int"])
    c_lam_int = int(env["c_lam_int"])
    c_alp_int = int(env["c_alp_int"])
    B_up_int = int(env["B_up_int"])
    D_pq_env = int(env["D_pq_env_int"])
    P_env = parse_pair_list(env["P_env_list"], "P_env_list")
    Q_env = parse_pair_list(env["Q_env_list"], "Q_env_list")

    require(D_H_int > 0 and D_H_int % D_wm == 0, "D_H_int must be divisible by D_wm")
    require(Fraction(c_lam_int, D_H_int) == lam_rat / D_E, "c_lam_int / D_H_int != lam / D_E")
    require(Fraction(c_alp_int, D_H_int) == alpha_rat / D_E, "c_alp_int / D_H_int != alpha / D_E")

    uH_int = [c_lam_int * aE_list[k] - (k + 1) * c_alp_int * bE_list[k] for k in range(deg_E)]
    vH_int = [c_lam_int * bE_list[k] + (k + 1) * c_alp_int * aE_list[k] for k in range(deg_E)]
    c0_H_int = B_up_int * (D_H_int // D_wm) + c_lam_int * e0_E_int
    env_deriv_sos_slack = check_trig_arc_gen_exact(
        D_pq=D_pq_env,
        D_target=D_H_int,
        ha=4,
        hb=7,
        g=-8,
        c0_num=c0_H_int,
        P_pairs=P_env,
        Q_pairs=Q_env,
        us=uH_int,
        vs=vH_int,
    )

    D_box = int(env["D_box_int"])
    K_grid = int(env["K_grid"])
    env_grid_thresh = int(env["env_grid_thresh"])
    anchor_witnesses = env["anchor_witnesses"]
    require(D_box > 0 and K_grid >= 16 and len(anchor_witnesses) == K_grid, "Invalid K_grid anchor table")

    w6_box = (scale_box(d6_int, (c6_int, c6_int), D_box), scale_box(d6_int, (s6_int, s6_int), D_box))
    ebase_box = scale_box(e_base_den, (e_base_num, e_base_num), D_box)
    for j in range(K_grid):
        wit = anchor_witnesses[j]
        require(int(wit["j"]) == j, f"Anchor witness index mismatch at j={j}")
        cB = scale_box(D_tay, poly_eval_box(j * alpha_num, K_grid * alpha_den, polyC), D_box)
        sB = scale_box(D_tay, poly_eval_box(j * alpha_num, K_grid * alpha_den, polyS), D_box)
        eB = scale_box(D_etay, poly_eval_box(j * 2 * p_tilt, K_grid * M_tilt, polyE), D_box)
        wzB = box_qi_mul(w6_box, (cB, sB), D_box)
        fe1 = box_eval_func_e((cB, sB), e0_E_int, aE_list, bE_list, D_E, D_box)
        fe2 = box_eval_func_e(wzB, e0_E_int, aE_list, bE_list, D_E, D_box)
        ebE = box_mul(ebase_box, eB, D_box)
        g1 = box_mul(eB, fe1, D_box)
        g2 = box_mul(ebE, fe2, D_box)

        require(list(cB) == wit["cB"] and list(sB) == wit["sB"] and list(eB) == wit["eB"], f"Anchor Taylor box mismatch at j={j}")
        require([list(wzB[0]), list(wzB[1])] == wit["wzB"], f"Anchor wzB mismatch at j={j}")
        require(list(fe1) == wit["fe1"] and list(fe2) == wit["fe2"], f"Anchor funcE box mismatch at j={j}")
        require(g1[1] == int(wit["g1_hi"]) and g2[1] == int(wit["g2_hi"]), f"Anchor upper bound mismatch at j={j}")
        require(g1[1] <= env_grid_thresh and g2[1] <= env_grid_thresh, f"Anchor box exceeded env_grid_thresh at j={j}")

    # Verify Taylor Lipschitz bounds and total discrete-to-anchor upper bound <= 1
    require(poly_eval2_bound_frac(shC[1:], alpha_rat, Fraction(1, 100)) <= 2 * D_tay, "C_tay Lipschitz > 2")
    require(poly_eval2_bound_frac(shS[1:], alpha_rat, Fraction(1, 100)) <= 2 * D_tay, "S_tay Lipschitz > 2")
    require(poly_eval2_bound_frac(shE[1:], lam_rat, Fraction(1, 100)) <= 4 * D_etay, "E_tay Lipschitz > 4")

    M_E = Fraction(abs(e0_E_int) + sum(abs(a) + abs(b) for a, b in zip(aE_list, bE_list)), D_E)
    M_E1 = Fraction(sum((k + 1) * (abs(a) + abs(b)) for k, (a, b) in enumerate(zip(aE_list, bE_list))), D_E)
    M_E2 = Fraction(sum(((k + 1) ** 2) * (abs(a) + abs(b)) for k, (a, b) in enumerate(zip(aE_list, bE_list))), D_E)
    r_lip = Fraction(1001, 1000)
    L_E = sum(
        Fraction(abs(aE_list[k - 1]) + abs(bE_list[k - 1]), D_E) * sum(r_lip ** p for p in range(k))
        for k in range(1, deg_E + 1)
    )
    eps_env_step_exact = (
        M_E2 * (alpha_rat * alpha_rat) / N0
        + lam_rat * M_E1 * alpha_rat / N0
        + (lam_rat * lam_rat) * M_E / (2 * N0)
    )
    hz1_near = eps_tay_step * alpha_rat + 3 * (alpha_rat / N0)
    hrho1_near = eps_exp_step * lam_rat + 4 * (lam_rat / N0)
    hz2_near = eps_zn_w6 + hz1_near
    hrho2_near = eps_rhon_eb + e_base * hrho1_near
    require(hz2_near <= Fraction(1, 1000), "hz2_near exceeded 1/1000 Lipschitz radius")

    eps_anchor_shift_half1 = hrho1_near * M_E + Fraction(11, 10) * L_E * hz1_near
    eps_anchor_shift_half2 = hrho2_near * M_E + Fraction(11, 10) * L_E * hz2_near
    step_drift = (Fraction(1, K_grid) + Fraction(1, N0)) * (Fraction(B_up_int, D_wm) + eps_env_step_exact)
    max_g1_hi = max(int(w["g1_hi"]) for w in env["anchor_witnesses"])
    max_g2_hi = max(int(w["g2_hi"]) for w in env["anchor_witnesses"])
    ub_half1 = Fraction(max_g1_hi, D_box) + eps_anchor_shift_half1 + step_drift
    ub_half2 = Fraction(max_g2_hi, D_box) + eps_anchor_shift_half2 + step_drift
    total_env_ub_actual_anchors = max(ub_half1, ub_half2)
    total_env_ub = Fraction(env_grid_thresh, D_box) + eps_anchor_shift_half2 + step_drift
    require(total_env_ub_actual_anchors <= total_env_ub <= Fraction(1, 1), f"Envelope bound exceeded 1: {total_env_ub}")
    formal_env_slack = Fraction(1, 1) - total_env_ub
    require(formal_env_slack > Fraction(670, 10**8) > Fraction(5, 10**6), "Envelope slack too small")

    # ------------------------------------------------------------------------
    # 5. Complete Pythagorean Phase-Cone Tree Coverage (shared boundaries allowed)
    # ------------------------------------------------------------------------
    num_leaves = int(metrics["num_leaves"])
    require(len(leaves) == num_leaves and 1 <= num_leaves <= 750, f"Invalid num_leaves={num_leaves}")

    std_q4 = [
        [1, 0, 1, 0, 1, 1],
        [0, 1, 1, -1, 0, 1],
        [-1, 0, 1, 0, -1, 1],
        [0, -1, 1, 1, 0, 1],
    ]
    rot_q4 = [
        [21, 20, 29, -20, 21, 29],
        [-20, 21, 29, -21, -20, 29],
        [-21, -20, 29, 20, -21, 29],
        [20, -21, 29, 21, 20, 29],
    ]
    require(21 * 21 + 20 * 20 == 29 * 29, "rot_q4 Pythagorean identity failed")

    visited_cones: Dict[int, List[Optional[List[int]]]] = {}

    split_counts = {"split4": 0, "split4_rot": 0, "bisect": 0}
    split_harmonics = set()
    root_sizes: List[int] = []
    max_depth = 0
    max_hypotenuse = 1

    def verify_tree_node(node: Dict[str, Any], cur_cones: List[Optional[List[int]]], depth: int = 0) -> None:
        nonlocal max_depth, max_hypotenuse
        max_depth = max(max_depth, depth)
        kind = node["kind"]
        if kind == "leaf":
            l_idx = int(node["leaf_index"])
            require(l_idx not in visited_cones, f"Duplicate leaf_index {l_idx} in tree_ast")
            visited_cones[l_idx] = cur_cones
            return
        r_1based = int(node["split_r"])
        require(1 <= r_1based <= R, f"Invalid split_r={r_1based}")
        require(kind in split_counts, f"Unexpected tree node {kind!r}")
        split_counts[kind] += 1
        split_harmonics.add(r_1based)
        r_idx = r_1based - 1
        children = node["children"]
        if kind == "split4":
            require(cur_cones[r_idx] is None and len(children) == 4, f"Invalid split4 at r={r_1based}")
            for q_cone, ch in zip(std_q4, children):
                nxt = list(cur_cones)
                nxt[r_idx] = q_cone
                before = len(visited_cones)
                verify_tree_node(ch, nxt, depth + 1)
                if depth == 0:
                    root_sizes.append(len(visited_cones) - before)
        elif kind == "split4_rot":
            require(cur_cones[r_idx] is None and len(children) == 4, f"Invalid split4_rot at r={r_1based}")
            for q_cone, ch in zip(rot_q4, children):
                nxt = list(cur_cones)
                nxt[r_idx] = q_cone
                max_hypotenuse = max(max_hypotenuse, q_cone[2])
                verify_tree_node(ch, nxt, depth + 1)
        elif kind == "bisect":
            parent_cone = cur_cones[r_idx]
            require(parent_cone is not None and len(children) == 2, f"Invalid bisect at r={r_1based}")
            x1, y1, d1, x2, y2, d2 = parent_cone
            ray = require_int_list(node["bisect_ray"], "bisect_ray")
            require(len(ray) == 3, "bisect_ray must have 3 ints")
            mx, my, md = ray
            require(md > 0 and mx * mx + my * my == md * md, f"Invalid Pythagorean bisect_ray {ray}")
            require(x1 * my - y1 * mx > 0 and mx * y2 - my * x2 > 0, f"Bisect ray {ray} not strictly inside {parent_cone}")
            c_left = list(cur_cones)
            c_left[r_idx] = [x1, y1, d1, mx, my, md]
            c_right = list(cur_cones)
            c_right[r_idx] = [mx, my, md, x2, y2, d2]
            max_hypotenuse = max(max_hypotenuse, md)
            verify_tree_node(children[0], c_left, depth + 1)
            verify_tree_node(children[1], c_right, depth + 1)
        else:
            raise AssertionError(f"Unknown tree_ast node kind: {kind!r}")

    verify_tree_node(tree_ast, [None] * R)
    require(tree_ast["kind"] == "split4" and tree_ast["split_r"] == 5
            and root_sizes == [702, 44, 1, 1]
            and [child["kind"] for child in tree_ast["children"]] == ["bisect", "bisect", "leaf", "leaf"],
            "Unexpected root split or quadrant sizes")
    tree_stats = {
        "num_leaves": len(visited_cones),
        **{f"num_{kind}": count for kind, count in split_counts.items()},
        "max_tree_depth": max_depth,
        "max_pythagorean_hypotenuse_d": max_hypotenuse,
    }
    require(metrics["tree_stats"] == tree_stats, f"Tree summary mismatch: {tree_stats}")
    require(sorted(split_harmonics) == metrics["used_harmonics"], "Active harmonic list mismatch")
    require(sorted(visited_cones.keys()) == list(range(num_leaves)), "Tree leaves do not cover 0..num_leaves-1 bijectively")

    # ------------------------------------------------------------------------
    # 6. Per-Leaf Exact Verification Across All Leaves
    # ------------------------------------------------------------------------
    c_new = Fraction(int(metrics["c_new_num"]), int(metrics["c_new_den"]))
    verify_record_metadata(cert["metadata"], c_new)
    d_large = Fraction(int(metrics["d_large_num"]), int(metrics["d_large_den"]))
    I0_ub_rat = Fraction(I0_ub_int, D_I)

    verified_psd_leaves = 0
    verified_psd_blocks = 0
    verified_zero_pivot_blocks = 0
    verified_zero_matrix_blocks = 0
    positive_wmax: Dict[int, int] = {}
    negative_wmax = 0
    effective_increases: List[int] = []
    effective_decreases = 0
    rank_counts = [0] * 4
    max_exact_ratio = Fraction(0, 1)
    worst_leaf_idx = -1
    max_d_req = Fraction(-10**9, 1)
    min_k_sos_slack = Fraction(10**9, 1)
    min_g_sos_slack = Fraction(10**9, 1)
    min_w_sos_slack = Fraction(10**9, 1)

    for idx, lf in enumerate(leaves):
        require(int(lf.get("leaf_index", idx)) == idx, f"Leaf index mismatch at {idx}")
        expected_cones = visited_cones[idx]
        raw_cones = lf["cones"]
        require(isinstance(raw_cones, list) and len(raw_cones) == R, f"Leaf {idx} cones length != R")
        parsed_cones: List[Optional[List[int]]] = [
            require_int_list(c, f"leaf_{idx}.cone") if c is not None else None for c in raw_cones
        ]
        require(parsed_cones == expected_cones, f"Leaf {idx} cones do not match tree_ast leaf")

        wp_num = require_int_list(lf["wp_num"], f"leaf_{idx}.wp_num")
        wm_num = require_int_list(lf["wm_num"], f"leaf_{idx}.wm_num")
        ur_num = require_int_list(lf["ur_num"], f"leaf_{idx}.ur_num")
        vr_num = require_int_list(lf["vr_num"], f"leaf_{idx}.vr_num")
        ar_num = require_int_list(lf["ar_num"], f"leaf_{idx}.ar_num")
        br_num = require_int_list(lf["br_num"], f"leaf_{idx}.br_num")
        u_eff_num = require_int_list(lf["u_eff_num"], f"leaf_{idx}.u_eff_num")
        v_eff_num = require_int_list(lf["v_eff_num"], f"leaf_{idx}.v_eff_num")
        require(
            all(len(arr) == R for arr in (wp_num, wm_num, ur_num, vr_num, ar_num, br_num, u_eff_num, v_eff_num)),
            f"Leaf {idx} coefficient vector length != R",
        )

        w0_num = int(lf["w0_num"])
        M_base_num = int(lf["M_base_num"])
        delta_M_num = int(lf["delta_M_num"])
        require(M_base_num > 0 and delta_M_num >= 0, f"Leaf {idx} invalid M_base_num/delta_M_num")

        for r in range(R):
            require(wp_num[r] >= 0 and wm_num[r] >= 0, f"Leaf {idx} negative wp/wm at r={r+1}")
            require(
                u_eff_num[r] == ur_num[r] - ar_num[r] and v_eff_num[r] == vr_num[r] - br_num[r],
                f"Leaf {idx} u_eff/v_eff decomposition mismatch at r={r+1}",
            )
            c = parsed_cones[r]
            if c is None:
                require(ar_num[r] == 0 and br_num[r] == 0, f"Leaf {idx} nonzero dual-cone multiplier on unconed r={r+1}")
            else:
                require(len(c) == 6, f"Leaf {idx} cone tuple length != 6")
                x1, y1, d1, x2, y2, d2 = c
                require(d1 > 0 and d2 > 0, f"Leaf {idx} nonpositive cone hypotenuse at r={r+1}")
                require(x1 * x1 + y1 * y1 == d1 * d1 and x2 * x2 + y2 * y2 == d2 * d2, f"Leaf {idx} non-Pythagorean cone ray at r={r+1}")
                require(x1 * y2 - y1 * x2 > 0, f"Leaf {idx} non-convex cone det <= 0 at r={r+1}")
                require(2 * wp_num[r] * d1 <= ar_num[r] * x1 + br_num[r] * y1, f"Leaf {idx} ray-1 dot failed at r={r+1}")
                require(2 * wp_num[r] * d2 <= ar_num[r] * x2 + br_num[r] * y2, f"Leaf {idx} ray-2 dot failed at r={r+1}")

        has_psd = bool(lf["has_psd"])
        if not has_psd:
            require(lf["psd"] is None, f"Leaf {idx} has_psd=False but psd is not None")
            w0eff_num = w0_num
            for r in range(R):
                require(
                    ur_num[r] * ur_num[r] + vr_num[r] * vr_num[r] <= (2 * wm_num[r]) * (2 * wm_num[r]),
                    f"Leaf {idx} SOCP disk bound failed at r={r+1}",
                )
        else:
            verified_psd_leaves += 1
            psd = lf["psd"]
            require(psd is not None, f"Leaf {idx} has_psd=True but psd is None")
            Wmax_num = int(psd["Wmax_num"])
            if Wmax_num > 0:
                positive_wmax[idx] = Wmax_num
            elif Wmax_num < 0:
                negative_wmax += 1
            sr_num = require_int_list(psd["sr_num"], f"leaf_{idx}.sr_num")
            pr_num = require_int_list(psd["pr_num"], f"leaf_{idx}.pr_num")
            qr_num = require_int_list(psd["qr_num"], f"leaf_{idx}.qr_num")
            blocks = psd["psd_blocks"]
            require(len(sr_num) == R and len(pr_num) == R and len(qr_num) == R and len(blocks) == R, f"Leaf {idx} PSD array length != R")
            w0eff_num = w0_num + Wmax_num + sum(sr_num)
            if w0eff_num > w0_num:
                effective_increases.append(idx)
            elif w0eff_num < w0_num:
                effective_decreases += 1

            # Mandatory Zero-Pivot-Safe Exact Integer SOS Congruence Verification:
            #   D_Q * Q_int == sum_{j=1}^m d_j * (v_j @ v_j^T),  D_Q > 0,  d_j >= 0,  v_j in Z^3
            for r in range(R):
                require(sr_num[r] >= 0, f"Leaf {idx} negative sr_num at r={r+1}")
                blk = blocks[r]
                require(int(blk["r"]) == r + 1 and int(blk["dim"]) == 3, f"Leaf {idx} PSD block header mismatch at r={r+1}")
                D_Q = int(blk["D_Q"])
                require(D_Q > 0, f"Leaf {idx} D_Q <= 0 at r={r+1}")
                expected_Q = [
                    [2 * sr_num[r], pr_num[r], qr_num[r]],
                    [pr_num[r], 4 * wm_num[r] - 2 * ur_num[r], -2 * vr_num[r]],
                    [qr_num[r], -2 * vr_num[r], 4 * wm_num[r] + 2 * ur_num[r]],
                ]
                Q_int = [require_int_list(row, f"leaf_{idx}.Q_int") for row in blk["Q_int"]]
                require(Q_int == expected_Q, f"Leaf {idx} Q_int structural mismatch at r={r+1}")

                d_weights = require_int_list(blk["d_weights"], f"leaf_{idx}.d_weights")
                v_vectors = [require_int_list(vec, f"leaf_{idx}.v_vec") for vec in blk["v_vectors"]]
                require(len(d_weights) == len(v_vectors), f"Leaf {idx} d_weights/v_vectors count mismatch at r={r+1}")
                require(all(dj >= 0 for dj in d_weights), f"Leaf {idx} negative congruence weight d_j at r={r+1}")
                require(all(len(vj) == 3 for vj in v_vectors), f"Leaf {idx} congruence vector dim != 3 at r={r+1}")

                for a_i in range(3):
                    for b_i in range(3):
                        lhs_q = D_Q * Q_int[a_i][b_i]
                        rhs_q = sum(dj * vj[a_i] * vj[b_i] for dj, vj in zip(d_weights, v_vectors))
                        require(lhs_q == rhs_q, f"Leaf {idx} congruence identity failed at r={r+1}, ({a_i},{b_i}): {lhs_q} != {rhs_q}")

                rank = integer_rank_3x3(Q_int)
                require(rank == blk["rank"], f"Leaf {idx} incorrect block rank at r={r+1}")
                rank_counts[rank] += 1
                verified_psd_blocks += 1
                if Q_int[0][0] == 0:
                    verified_zero_pivot_blocks += 1
                    if all(x == 0 for row in Q_int for x in row):
                        verified_zero_matrix_blocks += 1

            # Verify 1D W(theta) <= Wmax SOS certificate on chord 24*cos + 14*sin - 24 >= 0
            PW = parse_pair_list(psd["PW"], f"leaf_{idx}.PW")
            QW = parse_pair_list(psd["QW"], f"leaf_{idx}.QW")
            w_slack = check_trig_arc_gen_exact(
                D_pq=int(psd["D_pqW"]),
                D_target=D_coeff,
                ha=12,
                hb=7,
                g=-24,
                c0_num=Wmax_num,
                P_pairs=PW,
                Q_pairs=QW,
                us=[-p for p in pr_num],
                vs=[-q for q in qr_num],
            )
            if w_slack < min_w_sos_slack:
                min_w_sos_slack = w_slack

        require(w0eff_num > 0 and w0eff_num == int(lf["w0eff_num"]), f"Leaf {idx} w0eff_num nonpositive or mismatched")

        # Verify 1D real K(theta) >= 0 SOS certificate on chord 2*cos - 1 >= 0
        PKr = require_int_list(lf["PKr"], f"leaf_{idx}.PKr")
        QKr = require_int_list(lf["QKr"], f"leaf_{idx}.QKr")
        k_slack = check_trig_arc_real_exact(
            D_pq=int(lf["D_pqK"]),
            D_coeff=D_coeff,
            D_wm=D_wm,
            w0_num=w0_num,
            PK=PKr,
            QK=QKr,
            wps=wp_num,
            wms=wm_num,
        )
        if k_slack < min_k_sos_slack:
            min_k_sos_slack = k_slack

        # Verify 1D complex G_laplace SOS certificate on chord 8*cos + 14*sin - 8 >= 0
        sw_int = sum(wp_num[r] for r in range(R) if parsed_cones[r] is None)
        uG_int = [coeff_to_G * u_eff_num[r] + (M_base_num * aE_list[r] if r < deg_E else 0) for r in range(R)]
        vG_int = [coeff_to_G * v_eff_num[r] + (M_base_num * bE_list[r] if r < deg_E else 0) for r in range(R)]
        c0_G_int = M_base_num * e0_E_int + wm_to_G * delta_M_num - wm_to_G * w0eff_num - 2 * coeff_to_G * sw_int
        PG = parse_pair_list(lf["PG"], f"leaf_{idx}.PG")
        QG = parse_pair_list(lf["QG"], f"leaf_{idx}.QG")
        g_slack = check_trig_arc_gen_exact(
            D_pq=int(lf["D_pqG"]),
            D_target=D_G,
            ha=4,
            hb=7,
            g=-8,
            c0_num=c0_G_int,
            P_pairs=PG,
            Q_pairs=QG,
            us=uG_int,
            vs=vG_int,
        )
        if g_slack < min_g_sos_slack:
            min_g_sos_slack = g_slack

        # Recompute exact rational A_i, B_i, C_i from certified integers and verify leaf-paired bounds
        su_int = sum(abs(u) + abs(v) for u, v in zip(u_eff_num, v_eff_num))
        swI_int = sum(wp_num[r] * ub_list[r] for r in range(R) if parsed_cones[r] is None)
        bi_int = sum(u_eff_num[r] * ir_list[r] + v_eff_num[r] * ii_list[r] for r in range(R))
        mFin_int = mbase_to_wm * M_base_num + delta_M_num
        require(mFin_int == int(lf["mFin_num"]), f"Leaf {idx} mFin_num mismatch")

        A_i = Fraction(mFin_int, D_wm)
        w0eff_rat = Fraction(w0eff_num, D_wm)
        sw_rat = Fraction(sw_int, D_coeff)
        su_rat = Fraction(su_int, D_coeff)
        swI_rat = Fraction(swI_int, D_coeff * D_I)
        bi_rat = Fraction(bi_int, D_coeff * D_I)

        B_asymp_i = 2 * (A_i - w0eff_rat * I0_ub_rat - 2 * swI_rat + bi_rat)
        B_i = B_asymp_i - 2 * eps_S0_cert * w0eff_rat - 4 * eps_Sn_cert * sw_rat - 2 * eps_Sn_cert * su_rat
        C_i = A_i + 2 * sw_rat + su_rat

        require(A_i == Fraction(int(lf["A_num"]), int(lf["A_den"])), f"Leaf {idx} A_i mismatch")
        require(B_i == Fraction(int(lf["B_fin_num"]), int(lf["B_fin_den"])), f"Leaf {idx} B_i mismatch")
        require(C_i == Fraction(int(lf["C_fin_num"]), int(lf["C_fin_den"])), f"Leaf {idx} C_i mismatch")

        require(B_i > 0, f"Leaf {idx} nonpositive denominator B_i = {B_i}")
        require(A_i <= c_new * B_i, f"Leaf {idx} failed A_i <= c_new * B_i: {A_i / B_i} > {c_new}")
        require(
            (A_i - c_new * B_i) * K_min + C_i <= d_large * B_i,
            f"Leaf {idx} failed leaf-paired d_large bound",
        )

        ratio_i = A_i / B_i
        if ratio_i > max_exact_ratio:
            max_exact_ratio = ratio_i
            worst_leaf_idx = idx
        d_req_i = ((A_i - c_new * B_i) * K_min + C_i) / B_i
        if d_req_i > max_d_req:
            max_d_req = d_req_i

    require(verified_psd_leaves == int(metrics["num_psd_leaves"]), "num_psd_leaves summary mismatch")
    require(verified_psd_blocks == metrics["total_psd_3x3_blocks"], "PSD block count mismatch")
    require(verified_zero_pivot_blocks == metrics["zero_leading_pivot_psd_blocks_certified"],
            "Zero-leading-pivot count mismatch")
    require(verified_zero_matrix_blocks == rank_counts[0] and rank_counts == [7378, 109, 676, 4149],
            "PSD rank distribution mismatch")
    require(D_coeff == D_wm == 10**6 and positive_wmax == {63: 62, 311: 64681, 609: 75}
            and negative_wmax == 168, "Observed Wmax diagnostics mismatch")
    require(effective_increases == [63, 311, 476, 609, 642, 649] and effective_decreases == 165,
            "Effective constant diagnostics mismatch")
    max_wmax_leaf = max(positive_wmax, key=positive_wmax.get)
    require(worst_leaf_idx == int(metrics["worst_leaf_index"]), "worst_leaf_index summary mismatch")
    require(
        max_exact_ratio == Fraction(int(metrics["worst_leaf_exact_num"]), int(metrics["worst_leaf_exact_den"])),
        "worst_leaf_exact rational summary mismatch",
    )

    # ------------------------------------------------------------------------
    # 7. Exact Cutoff Counting & Intermediate Fourier Bridge Verification
    # ------------------------------------------------------------------------
    require(K_min * (K_min + 1) >= 2 * (N0 + 1), "K_min * (K_min + 1) < 2 * (N0 + 1)")
    require((K_min - 1) * K_min < 2 * (N0 + 1), "K_min is not minimal")

    d_unif_int = int(metrics["d_unif_int"])
    K_join = int(metrics["K_join"])
    c_mid = Fraction(int(bridge_info["c_mid_num"]), int(bridge_info["c_mid_den"]))
    d_mid = Fraction(int(bridge_info["d_mid_num"]), int(bridge_info["d_mid_den"]))

    raw_bridge_path = Path(bridge_info["bridge_cert_path"])
    bridge_file = raw_bridge_path if raw_bridge_path.is_absolute() else (REPO_ROOT / raw_bridge_path)
    require(bridge_file.exists(), f"Bridge certificate missing at {bridge_file}")
    bridge_raw = json.loads(bridge_file.read_text(), parse_float=Fraction)
    require(
        c_mid == Fraction(int(bridge_raw["c_mid_num"]), int(bridge_raw["c_mid_den"]))
        and d_mid == Fraction(int(bridge_raw["d_mid_num"]), int(bridge_raw["d_mid_den"]))
        and bool(bridge_raw["exact_verification"]["passed"]) is True,
        "Bridge certificate cross-check failed",
    )

    d_unif_rat = Fraction(d_unif_int, 1)
    require(d_large <= d_unif_rat, "d_large > d_unif_int")
    require(K_join >= 1, "K_join < 1")
    require(c_new * (K_join * K_join) + d_unif_rat * K_join >= Fraction(N0, 1), "K_join quadratic threshold < N0")
    require(c_mid >= c_new and (c_mid - c_new) * K_join + d_mid <= d_unif_rat,
            "Intermediate Fourier bridge join failed on k <= K_join")
    require(c_new * (K_join + 1)**2 + d_unif_rat * (K_join + 1) >= N0, "High join failed at K_join + 1")
    require(d_unif_int <= 242, f"d_unif_int = {d_unif_int} > 242")

    elapsed = time.perf_counter() - t_start
    try:
        cert_rel_str = cert_path.resolve().relative_to(REPO_ROOT).as_posix()
    except ValueError:
        cert_rel_str = str(cert_path)
    report = {
        "exact_verifier_passed": True,
        "arithmetic_mode": "100% exact Python int and fractions.Fraction (zero float checks, zero Sylvester minors)",
        "certificate_path": cert_rel_str,
        "c_new": f"{c_new.numerator}/{c_new.denominator}",
        "worst_leaf_index": worst_leaf_idx,
        "worst_leaf_exact_ratio": f"{max_exact_ratio.numerator}/{max_exact_ratio.denominator}",
        "c_new_minus_worst_leaf_slack": f"{(c_new - max_exact_ratio).numerator}/{(c_new - max_exact_ratio).denominator}",
        "N0_cutoff": N0,
        "K_min": K_min,
        "d_large": f"{d_large.numerator}/{d_large.denominator}",
        "d_large_minus_max_d_req_slack": f"{(d_large - max_d_req).numerator}/{(d_large - max_d_req).denominator}",
        "d_unif_int": d_unif_int,
        "K_join": K_join,
        "num_leaves_verified": num_leaves,
        "num_psd_leaves_verified": verified_psd_leaves,
        "num_psd_3x3_congruence_blocks_verified": verified_psd_blocks,
        "num_zero_leading_pivot_blocks_verified": verified_zero_pivot_blocks,
        "num_identically_zero_blocks_verified": verified_zero_matrix_blocks,
        "num_nonzero_zero_pivot_blocks": verified_zero_pivot_blocks - verified_zero_matrix_blocks,
        "psd_block_counts_by_rank_0_to_3": rank_counts,
        "num_positive_Wmax_psd_leaves": len(positive_wmax),
        "num_negative_Wmax_psd_leaves": negative_wmax,
        "positive_Wmax_millionths_by_leaf": positive_wmax,
        "max_Wmax_leaf": max_wmax_leaf,
        "max_Wmax_exact": str(Fraction(positive_wmax[max_wmax_leaf], D_coeff)),
        "num_w0eff_increases": len(effective_increases),
        "w0eff_increase_leaves": effective_increases,
        "num_w0eff_decreases": effective_decreases,
        "metadata_verified": True,
        "twice_real_w6_minus_one": str(anchor_offset),
        "tree_stats_verified": tree_stats,
        "num_active_harmonics": len(split_harmonics),
        "root_split_r": tree_ast["split_r"],
        "root_quadrant_leaf_counts": root_sizes,
        "rotated_rays_x_y_d": [cone[:3] for cone in rot_q4],
        "formal_rational_margins": {
            "chord_K_end_margin": f"{chord_K_end_margin.numerator}/{chord_K_end_margin.denominator}",
            "chord_W_end_margin": f"{chord_W_end_margin.numerator}/{chord_W_end_margin.denominator}",
            "chord_G_end_margin": f"{chord_G_end_margin.numerator}/{chord_G_end_margin.denominator}",
            "envelope_deriv_sos_slack": f"{env_deriv_sos_slack.numerator}/{env_deriv_sos_slack.denominator}",
            "envelope_anchor_total_slack": f"{formal_env_slack.numerator}/{formal_env_slack.denominator}",
            "min_leaf_K_sos_slack": f"{min_k_sos_slack.numerator}/{min_k_sos_slack.denominator}",
            "min_leaf_G_sos_slack": f"{min_g_sos_slack.numerator}/{min_g_sos_slack.denominator}",
            "min_leaf_W_sos_slack": (
                f"{min_w_sos_slack.numerator}/{min_w_sos_slack.denominator}" if verified_psd_leaves > 0 else "N/A"
            ),
        },
    }
    EXACT_REPORT_PATH.write_text(json.dumps(report, indent=2) + "\n")

    print("=" * 96)
    print("EXACT RATIONAL & INTEGER VERIFICATION PASSED (100% EXACT `int` & `Fraction`)")
    print("=" * 96)
    print(f"  Certificate verified         : {cert_rel_str}")
    print(f"  Leaves & tree coverage       : {num_leaves} / {num_leaves} unique leaf indices in cover from root [None]^{R}")
    print(f"  PSD congruence factorizations: {verified_psd_leaves} PSD leaves ({verified_psd_blocks} 3x3 blocks, {verified_zero_pivot_blocks} zero-pivot blocks)")
    print(f"  Worst leaf exact ratio       : leaf_{worst_leaf_idx} -> {max_exact_ratio.numerator}/{max_exact_ratio.denominator}")
    print(f"  Certified record c_new       : {c_new.numerator}/{c_new.denominator} (bounds all {num_leaves} leaves)")
    print(f"  Large-n linear d_large       : {d_large.numerator}/{d_large.denominator} for n >= {N0:,} (K_min = {K_min})")
    print(f"  Uniform all-k linear d_unif  : {d_unif_int} <= 242 (K_join = {K_join})")
    print(f"  Verification elapsed time    : {elapsed:.3f}s")
    print(f"  Report written to            : {EXACT_REPORT_PATH.relative_to(REPO_ROOT).as_posix()}")
    print("=" * 96)
    return report


def main() -> None:
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_CERT_PATH
    verify_certificate_exact(cert_path)


if __name__ == "__main__":
    main()

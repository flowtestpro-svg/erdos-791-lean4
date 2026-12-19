"""Zero-pivot-safe exact integer congruence factorization for symmetric positive-semidefinite matrices.

Certifies positive semidefiniteness via exact rational full-diagonal-pivoted LDL^T
decomposition cleared to an exact integer sum-of-squares congruence identity:

    D_Q * Q_int = sum_{j=1}^m d_j * (v_j @ v_j^T),

with D_Q > 0 (int), d_j >= 0 (int), and v_j in Z^d, eliminating the failure mode
of leading principal (Sylvester) minor tests on singular or zero-pivot matrices.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
import math
from typing import List, Optional, Sequence, Tuple

import numpy as np


@dataclass(frozen=True)
class ExactPsdCertificate:
    """Exact integer sum-of-squares congruence certificate for a symmetric matrix Q_int."""

    dimension: int
    rank: int
    scale_D: int
    D_Q: int
    Q_int: List[List[int]]
    weights_d: List[int]
    vectors_v: List[List[int]]
    pivot_order: List[int]
    max_quantization_shift: float

    def verify_exact(self) -> bool:
        """Verify D_Q * Q_int == sum_j d_j * outer(v_j, v_j) using exact Python int arithmetic."""
        d = self.dimension
        if not isinstance(self.D_Q, int) or self.D_Q <= 0:
            return False
        if len(self.Q_int) != d or any(len(row) != d for row in self.Q_int):
            return False
        if len(self.weights_d) != len(self.vectors_v):
            return False

        # Verify symmetry and exact integer types of Q_int
        for i in range(d):
            for k in range(d):
                if not isinstance(self.Q_int[i][k], int):
                    return False
                if self.Q_int[i][k] != self.Q_int[k][i]:
                    return False

        for dj, vj in zip(self.weights_d, self.vectors_v):
            if not isinstance(dj, int) or dj < 0:
                return False
            if len(vj) != d or any(not isinstance(x, int) for x in vj):
                return False

        for i in range(d):
            for k in range(d):
                lhs = self.D_Q * self.Q_int[i][k]
                rhs = 0
                for dj, vj in zip(self.weights_d, self.vectors_v):
                    rhs += dj * vj[i] * vj[k]
                if lhs != rhs:
                    return False
        return True


def _lcm(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return 0
    return abs(a * b) // math.gcd(a, b)


def _lcm_many(values: Sequence[int]) -> int:
    if not values:
        return 1
    return reduce(_lcm, values, 1)


def _gcd_many(values: Sequence[int]) -> int:
    res = 0
    for val in values:
        res = math.gcd(res, abs(val))
    return res


def exact_ldl_congruence_int(
    Q_int_in: Sequence[Sequence[int]],
    scale_D: int = 1,
    max_quantization_shift: float = 0.0,
) -> ExactPsdCertificate:
    """Factorize an exact integer symmetric matrix Q_int via full-diagonal-pivoted rational LDL^T.

    Raises ValueError if Q_int_in is not symmetric or not positive semidefinite
    (including zero-leading-minor indefinite matrices such as diag(0, 0, -1) or [[0, 1], [1, 0]]).
    """
    d = len(Q_int_in)
    if d == 0:
        raise ValueError("Matrix dimension must be positive.")

    Q_int: List[List[int]] = [[int(Q_int_in[i][j]) for j in range(d)] for i in range(d)]
    for i in range(d):
        if len(Q_int_in[i]) != d:
            raise ValueError("Matrix must be square.")
        for j in range(i + 1, d):
            if Q_int[i][j] != Q_int[j][i]:
                raise ValueError(f"Matrix is not symmetric at ({i}, {j}): {Q_int[i][j]} != {Q_int[j][i]}.")

    # Initialize exact rational remainder matrix
    rem: List[List[Fraction]] = [[Fraction(Q_int[i][j], 1) for j in range(d)] for i in range(d)]

    # Quick necessary condition: all diagonal entries must be nonnegative
    for i in range(d):
        if rem[i][i] < 0:
            raise ValueError(f"Negative diagonal entry Q[{i},{i}] = {rem[i][i]}; matrix is not PSD.")

    rational_weights: List[Fraction] = []
    primitive_vectors: List[List[int]] = []
    pivot_order: List[int] = []
    eliminated = [False] * d

    for _ in range(d):
        # Full diagonal pivoting over remaining indices
        best_idx = -1
        best_diag = Fraction(-1, 1)
        for i in range(d):
            if rem[i][i] < 0:
                raise ValueError(
                    f"Negative Schur-complement diagonal rem[{i},{i}] = {rem[i][i]}; matrix is not PSD."
                )
            if not eliminated[i] and rem[i][i] > best_diag:
                best_diag = rem[i][i]
                best_idx = i

        if best_idx == -1 or best_diag == 0:
            # Maximum remaining diagonal entry is zero: PSD holds iff entire remainder is identically zero
            for i in range(d):
                for j in range(d):
                    if rem[i][j] != 0:
                        raise ValueError(
                            f"Zero maximum diagonal pivot with nonzero remainder rem[{i},{j}] = {rem[i][j]}; "
                            "matrix is indefinite."
                        )
            break

        p = best_idx
        alpha = rem[p][p]
        eliminated[p] = True
        pivot_order.append(p)

        col: List[Fraction] = [rem[i][p] / alpha for i in range(d)]

        # Exact rational rank-1 Schur update
        for i in range(d):
            ci = col[i]
            if ci == 0:
                continue
            alpha_ci = alpha * ci
            for j in range(i, d):
                val = rem[i][j] - alpha_ci * col[j]
                rem[i][j] = val
                rem[j][i] = val

        # Canonicalize column vector col into a primitive integer vector v_j in Z^d
        den_lcm = _lcm_many([c.denominator for c in col])
        scaled_vec = [int(c.numerator * (den_lcm // c.denominator)) for c in col]
        vec_gcd = _gcd_many(scaled_vec)
        if vec_gcd == 0:
            raise AssertionError("Pivot column has unit entry at p and cannot vanish.")
        # Normalize sign so that the pivot entry at p is strictly positive
        sign = 1 if scaled_vec[p] >= 0 else -1
        prim_vec = [sign * (x // vec_gcd) for x in scaled_vec]

        # col == (vec_gcd / den_lcm) * prim_vec  (up to sign, which squares to +1)
        scale_ratio = Fraction(vec_gcd, den_lcm)
        weight_q = alpha * scale_ratio * scale_ratio
        rational_weights.append(weight_q)
        primitive_vectors.append(prim_vec)

    # Final verification that remainder is identically zero after d steps
    for i in range(d):
        for j in range(d):
            if rem[i][j] != 0:
                raise ValueError(f"Nonzero residual rem[{i},{j}] = {rem[i][j]} after full elimination.")

    if not rational_weights:
        D_Q = 1
        weights_d: List[int] = []
        vectors_v: List[List[int]] = []
    else:
        D_Q = _lcm_many([w.denominator for w in rational_weights])
        weights_d = [int(w.numerator * (D_Q // w.denominator)) for w in rational_weights]
        common_g = math.gcd(D_Q, _gcd_many(weights_d))
        if common_g > 1:
            D_Q //= common_g
            weights_d = [w // common_g for w in weights_d]
        vectors_v = primitive_vectors

    cert = ExactPsdCertificate(
        dimension=d,
        rank=len(weights_d),
        scale_D=int(scale_D),
        D_Q=int(D_Q),
        Q_int=Q_int,
        weights_d=weights_d,
        vectors_v=vectors_v,
        pivot_order=pivot_order,
        max_quantization_shift=float(max_quantization_shift),
    )
    if not cert.verify_exact():
        raise AssertionError("Exact integer congruence verification failed unexpectedly.")
    return cert


def exact_psd_congruence_factor(
    Q_float: np.ndarray | Sequence[Sequence[float]],
    scale_D: int = 1_000_000,
    eps_rel: float = 1e-9,
    zero_axis_tol: float = 1e-12,
    preserve_zero_axes: bool = True,
) -> ExactPsdCertificate:
    """Regularize, quantize, and factorize a floating-point PSD matrix into an exact integer SOS identity.

    Parameters
    ----------
    Q_float : array-like of shape (d, d)
        Floating-point symmetric PSD matrix (e.g. from CLARABEL interior-point dual output),
        permitted to be singular, rank-deficient, or have slight solver noise (~ -1e-8).
    scale_D : int
        Positive integer scaling factor mapping Q_reg to integer matrix Q_int.
    eps_rel : float
        Small relative inward diagonal regularization margin prior to integer rounding.
    zero_axis_tol : float
        Threshold below which identically inactive rows/columns are snapped to exact zero.
    preserve_zero_axes : bool
        If True, preserves exact zero rows/columns so rank-deficient and zero-pivot structures
        are maintained without artificial full-rank inflation.
    """
    if scale_D <= 0:
        raise ValueError("scale_D must be a positive integer.")

    Q_arr = np.asarray(Q_float, dtype=np.float64)
    if Q_arr.ndim != 2 or Q_arr.shape[0] != Q_arr.shape[1]:
        raise ValueError(f"Expected square 2D matrix, got shape {Q_arr.shape}.")
    d = Q_arr.shape[0]

    # Step 1: Symmetrize
    Q_sym = 0.5 * (Q_arr + Q_arr.T)

    # Identify active vs identically-zero axes
    row_max = np.max(np.abs(Q_sym), axis=1)
    if preserve_zero_axes:
        active_mask = row_max > zero_axis_tol
    else:
        active_mask = np.ones(d, dtype=bool)

    active_idx = np.where(active_mask)[0]
    Q_work = np.zeros((d, d), dtype=np.float64)
    if len(active_idx) > 0:
        sub = Q_sym[np.ix_(active_idx, active_idx)]
        eigvals = np.linalg.eigvalsh(sub)
        min_eig = float(np.min(eigvals))
        max_eig = float(np.max(np.abs(eigvals)))
        # Reject genuinely indefinite inputs (far beyond numerical solver noise)
        if min_eig < -max(1e-3, 1e-3 * max_eig):
            raise ValueError(
                f"Input float matrix is genuinely indefinite (min eigenvalue = {min_eig:.6e})."
            )
        inward_shift = max(0.0, -min_eig) + eps_rel * max(1.0, max_eig) + (0.75 * d) / scale_D
        sub_reg = sub + inward_shift * np.eye(len(active_idx))
        Q_work[np.ix_(active_idx, active_idx)] = sub_reg

    # Quantize symmetrically to integers
    Q_int_arr = np.rint(scale_D * Q_work).astype(np.int64)
    for i in range(d):
        for j in range(i + 1, d):
            Q_int_arr[j, i] = Q_int_arr[i, j]

    # Guarantee exact rational PSD even under worst-case half-integer rounding perturbations
    if len(active_idx) > 0:
        for _ in range(8):
            try:
                max_shift = float(np.max(np.abs(Q_int_arr / float(scale_D) - Q_sym)))
                return exact_ldl_congruence_int(
                    Q_int_arr.tolist(),
                    scale_D=scale_D,
                    max_quantization_shift=max_shift,
                )
            except ValueError:
                sub_int = Q_int_arr[np.ix_(active_idx, active_idx)].astype(np.float64)
                min_eig_int = float(np.min(np.linalg.eigvalsh(sub_int)))
                bump = max(1, int(math.ceil(-min_eig_int)) + 1)
                for idx in active_idx:
                    Q_int_arr[idx, idx] += bump

    max_shift = float(np.max(np.abs(Q_int_arr / float(scale_D) - Q_sym)))
    return exact_ldl_congruence_int(
        Q_int_arr.tolist(),
        scale_D=scale_D,
        max_quantization_shift=max_shift,
    )


def quantize_structured_erdos_block(
    Q_float: np.ndarray,
    scale_D: int = 1_000_000,
) -> ExactPsdCertificate:
    """Quantize a structured 3x3 or 4x4 outer-product moment PSD block preserving exact 2x2 harmonic form.

    In the 3x3 ([L_0, Re L_r, Im L_r]) or 4x4 ([k, L_0, Re L_r, Im L_r]) outer-product block,
    the trailing 2x2 submatrix has the structured form [[2*wm - u, -v], [-v, 2*wm + u]].
    Scaling by 2 * scale_D makes every entry an integer while preserving the exact structural
    coupling (Q_int[-2,-2] + Q_int[-1,-1] == 8 * wm_int) by adjusting only wm_int and the
    leading diagonal slack(s) upward if needed.
    """
    Q_arr = np.asarray(Q_float, dtype=np.float64)
    d = Q_arr.shape[0]
    if d not in (3, 4):
        return exact_psd_congruence_factor(Q_arr, scale_D=scale_D)

    Q_sym = 0.5 * (Q_arr + Q_arr.T)
    if np.max(np.abs(Q_sym)) <= 1e-12:
        zeros = [[0] * d for _ in range(d)]
        return exact_ldl_congruence_int(zeros, scale_D=2 * scale_D, max_quantization_shift=0.0)

    # Scale by 2 * scale_D so half-integer off-diagonals (0.5 * p_r) map directly to integers P_r
    two_D = 2 * scale_D
    # Extract bottom-right 2x2 harmonic parameters:
    # Q[-2,-2] = 2*wm - u, Q[-1,-1] = 2*wm + u, Q[-2,-1] = -v
    wm_f = 0.25 * (Q_sym[-2, -2] + Q_sym[-1, -1])
    u_f = 0.5 * (Q_sym[-1, -1] - Q_sym[-2, -2])
    v_f = -Q_sym[-2, -1]

    U_int = int(round(scale_D * u_f))
    V_int = int(round(scale_D * v_f))
    # Minimum wm_int so (2*Wm_int)^2 >= U_int^2 + V_int^2 with strict margin if off-diagonals nonzero
    min_2wm = math.isqrt(U_int * U_int + V_int * V_int)
    if min_2wm * min_2wm < U_int * U_int + V_int * V_int:
        min_2wm += 1
    Wm_int = max(int(math.ceil(scale_D * wm_f)), (min_2wm + 1) // 2)

    Q_int = np.rint(two_D * Q_sym).astype(np.int64)
    for i in range(d):
        for j in range(i + 1, d):
            Q_int[j, i] = Q_int[i, j]

    # Enforce exact trailing 2x2 structure in 2*scale_D units:
    # [[4*Wm - 2*U, -2*V], [-2*V, 4*Wm + 2*U]]
    lead_k = d - 2  # 1 for 3x3, 2 for 4x4
    has_cross = any(Q_int[i, d - 2] != 0 or Q_int[i, d - 1] != 0 for i in range(lead_k))
    if has_cross and (2 * Wm_int) * (2 * Wm_int) == U_int * U_int + V_int * V_int:
        Wm_int += 1

    Q_int[-2, -2] = 4 * Wm_int - 2 * U_int
    Q_int[-1, -1] = 4 * Wm_int + 2 * U_int
    Q_int[-2, -1] = -2 * V_int
    Q_int[-1, -2] = -2 * V_int

    # Enforce leading diagonal entries >= exact Schur complement of trailing 2x2 block
    B22 = np.array(
        [[Fraction(int(Q_int[-2, -2]), 1), Fraction(int(Q_int[-2, -1]), 1)],
         [Fraction(int(Q_int[-1, -2]), 1), Fraction(int(Q_int[-1, -1]), 1)]],
        dtype=object,
    )
    det22 = B22[0, 0] * B22[1, 1] - B22[0, 1] * B22[1, 0]
    if det22 > 0:
        B22_inv = np.array([[B22[1, 1] / det22, -B22[0, 1] / det22],
                            [-B22[1, 0] / det22, B22[0, 0] / det22]], dtype=object)
        # Schur complement required in leading (d-2)x(d-2) block: S_lead >= B12 @ B22_inv @ B12.T
        B12 = np.array([[Fraction(int(Q_int[i, j]), 1) for j in (d - 2, d - 1)] for i in range(lead_k)], dtype=object)
        req = B12 @ B22_inv @ B12.T
        if lead_k == 1:
            min_s0 = math.ceil(req[0, 0])
            if Q_int[0, 0] < min_s0:
                Q_int[0, 0] = min_s0
        else:
            # 2x2 leading block: ensure Q_int[:2,:2] - req is PSD
            diff00 = Fraction(int(Q_int[0, 0]), 1) - req[0, 0]
            diff11 = Fraction(int(Q_int[1, 1]), 1) - req[1, 1]
            diff01 = Fraction(int(Q_int[0, 1]), 1) - req[0, 1]
            if diff00 <= 0:
                bump0 = int(math.ceil(-diff00)) + (1 if diff01 != 0 else 0)
                Q_int[0, 0] += bump0
                diff00 += bump0
            if diff11 < 0:
                bump1 = int(math.ceil(-diff11))
                Q_int[1, 1] += bump1
                diff11 += bump1
            if diff00 > 0 and diff00 * diff11 < diff01 * diff01:
                needed_d11 = (diff01 * diff01) / diff00
                bump1 = int(math.ceil(needed_d11 - diff11))
                Q_int[1, 1] += bump1
            elif diff00 == 0 and diff01 != 0:
                Q_int[0, 0] += 1
                diff00 = Fraction(1, 1)
                needed_d11 = (diff01 * diff01) / diff00
                bump1 = max(0, int(math.ceil(needed_d11 - diff11)))
                Q_int[1, 1] += bump1
    else:
        # det22 == 0: ensure any null vector of B22 is orthogonal to B12, or bump Wm_int by 1
        if has_cross:
            Wm_int += 1
            Q_int[-2, -2] = 4 * Wm_int - 2 * U_int
            Q_int[-1, -1] = 4 * Wm_int + 2 * U_int
            return quantize_structured_erdos_block(Q_int / float(two_D), scale_D=scale_D)
        # No cross terms with trailing 2x2: ensure leading block itself is PSD
        if lead_k == 1:
            Q_int[0, 0] = max(0, int(Q_int[0, 0]))
        else:
            Q_int[0, 0] = max(0, int(Q_int[0, 0]))
            Q_int[1, 1] = max(0, int(Q_int[1, 1]))
            if Q_int[0, 0] * Q_int[1, 1] < Q_int[0, 1] * Q_int[0, 1]:
                if Q_int[0, 0] == 0:
                    Q_int[0, 0] = 1
                Q_int[1, 1] = int(math.ceil((Q_int[0, 1] * Q_int[0, 1]) / Q_int[0, 0]))

    max_shift = float(np.max(np.abs(Q_int / float(two_D) - Q_sym)))
    return exact_ldl_congruence_int(Q_int.tolist(), scale_D=two_D, max_quantization_shift=max_shift)


def run_self_tests() -> dict:
    """Comprehensive unit test suite covering zero-pivot traps, singular PSD blocks, and random cones."""
    passed = 0
    rejected_traps = 0

    # 1. Sylvester leading-minor trap matrices that MUST be rejected
    traps = [
        [[0, 0, 0], [0, 0, 0], [0, 0, -1]],  # leading minors 0, 0, 0!
        [[0, 1], [1, 0]],                    # leading minor 0, off-diagonal nonzero!
        [[0, 0, 1], [0, 1, 0], [1, 0, 0]],   # leading minors 0, 0, -1 with zero (0,0) pivot
        [[1, 2, 0], [2, 4, 1], [0, 1, 0]],   # rank-1 leading 2x2 singular, nonzero Schur residual
    ]
    for trap in traps:
        try:
            exact_ldl_congruence_int(trap)
            raise AssertionError(f"Failed to reject indefinite trap matrix {trap}")
        except ValueError:
            rejected_traps += 1

    # 2. Singular & zero-pivot valid PSD matrices (ranks 0, 1, 2, 3 in dimensions 3 and 4)
    singular_valid = [
        [[0, 0, 0], [0, 0, 0], [0, 0, 0]],
        [[0, 0, 0], [0, 0, 0], [0, 0, 7]],
        [[0, 0, 0, 0], [0, 4, -6, 2], [0, -6, 9, -3], [0, 2, -3, 1]],
        [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 5, -5], [0, 0, -5, 5]],
    ]
    for mat in singular_valid:
        cert = exact_ldl_congruence_int(mat)
        assert cert.verify_exact()
        passed += 1

    # 3. Random rank-deficient and full-rank float PSD matrices + structured 3x3 and 4x4 blocks
    rng = np.random.default_rng(7912026)
    for dim in (3, 4, 6):
        for rank in range(0, dim + 1):
            for _ in range(10):
                if rank == 0:
                    M = np.zeros((dim, dim))
                else:
                    A = rng.standard_normal((dim, rank))
                    # Randomly zero out an entire axis half the time to force zero diagonal pivots
                    if rank < dim and rng.random() < 0.5:
                        zero_ax = int(rng.integers(0, dim))
                        A[zero_ax, :] = 0.0
                    M = A @ A.T
                    # Add tiny negative numerical noise (-1e-10) mimicking interior-point output
                    noise = rng.uniform(-1e-10, 1e-10, size=(dim, dim))
                    M = M + 0.5 * (noise + noise.T)
                cert = exact_psd_congruence_factor(M, scale_D=1_000_000)
                assert cert.verify_exact()
                passed += 1
                if dim in (3, 4):
                    scert = quantize_structured_erdos_block(np.maximum(0.0, 0.0) + (A @ A.T if rank > 0 else np.zeros((dim, dim))))
                    assert scert.verify_exact()
                    passed += 1

    return {
        "rejected_sylvester_traps": rejected_traps,
        "verified_psd_matrices": passed,
        "pass_rate": 1.0,
    }


if __name__ == "__main__":
    summary = run_self_tests()
    print("Exact PSD factorizer self-tests passed:", summary)

#!/usr/bin/env python3
"""Exact Integer Finite-Dominance Verification Across n in [1, 10^13] for Erdos Problem #791.

This script computes exact integer lower bounds on the minimal additive 2-basis supported on `{0, ..., n}`
cardinality g(n) implied by seven families of finite-size inequalities across a dense
logarithmic, crossover, and benchmark grid on n in [1, 10^13], and combines an exhaustive
block-endpoint scan with shifted quadratic forward differences to determine
exact crossover thresholds without floating-point approximation.

All comparisons use exact arbitrary-precision Python integers via monotone binary search.
"""

from __future__ import annotations

from fractions import Fraction
import csv
import json
import math
import time
from pathlib import Path
from typing import Callable, Dict, List, Optional, Tuple


# ---------------------------------------------------------------------------
# 1. Exact integer maximal-span caps max_n(k) for each proven / prior bound
# ---------------------------------------------------------------------------

def cap_elementary_counting(k: int) -> int:
    """2 * (n + 1) <= k * (k + 1)  [Basic.g_sq_add_g_ge, all n >= 0]."""
    return (k * (k + 1)) // 2 - 1


def cap_gunturk_nathanson(k: int) -> int:
    """n + 1 <= (24 / 49) * k^2 + k  [Gunturk-Nathanson / Moser-type classical]."""
    return (24 * k * k) // 49 + k - 1


def cap_v1_full_quadratic(k: int) -> int:
    """125 * n <= 56 * k^2 + 315000 * k  [v1 submitted full quadratic, all n >= 0]."""
    return (56 * k * k + 315_000 * k) // 125


def cap_v1_shifted_root(k: int) -> int:
    """sqrt((125 / 56) * n) - 5625 / 2 < k  <=>  500 * n < 56 * (2 * k + 5625)^2."""
    return (56 * (2 * k + 5625) ** 2 - 1) // 500


def cap_eriksson_dec9(k: int) -> int:
    """k^2 > (2500 / 1121) * (n + 1)  <=>  2500 * (n + 1) <= 1121 * k^2 - 1  [n >= 7.89e10]."""
    if k <= 1:
        return -1
    return (1121 * k * k - 1) // 2500 - 1


def cap_referee_appendix_a_04484(k: int) -> int:
    """n + 1 < 0.4484 * k^2 + 2 * k  <=>  2500 * (n + 1) < 1121 * k^2 + 5000 * k  [all n >= 0]."""
    return (1121 * k * k + 5000 * k - 1) // 2500 - 1


def cap_zaretsky_043234(k: int) -> int:
    """100000 * n <= 43234 * k^2  [Zaretsky Dec 14 for n >= 3e12; ZThreshold for n >= 339166099553]."""
    return (43_234 * k * k) // 100_000


def cap_referee_uniform_958(k: int) -> int:
    """1000000 * n <= 432333 * k^2 + 958000000 * k  [RefereeBridge.lean, all n >= 0]."""
    return (432_333 * k * k + 958_000_000 * k) // 1_000_000


def cap_referee_appendix_a_242(k: int) -> int:
    """1000000 * n <= 432333 * k^2 + 242000000 * k  [Referee Appendix A unformalized, all n >= 0]."""
    return (432_333 * k * k + 242_000_000 * k) // 1_000_000


def cap_referee_large_n_1e8(k: int) -> int:
    """1000000 * n <= 432333 * k^2 + 6200000 * k  [RefereeBridge.lean, n >= 10^8]."""
    return (432_333 * k * k + 6_200_000 * k) // 1_000_000


def cap_nextgen_intermediate(k: int) -> int:
    """5000 * (n + 1) < 2241 * k^2 + 8500 * k  [IntermediateBridge / MainTheorem, all n >= 0]."""
    return (2241 * k * k + 8500 * k - 1) // 5000 - 1


def cap_nextgen_uniform(k: int) -> int:
    """1000000 * n <= 422777 * k^2 + 122000000 * k  [MainTheorem.n2Flat_upper_all_k, all n >= 0]."""
    return (422_777 * k * k + 122_000_000 * k) // 1_000_000


def cap_nextgen_large_n_1e7(k: int) -> int:
    """1000000 * n <= 422777 * k^2 + 9780000 * k  [MainTheorem.basis_upper_large_n, n >= 10^7]."""
    return (422_777 * k * k + 9_780_000 * k) // 1_000_000


def cap_nextgen_pure_043233_1e7(k: int) -> int:
    """100000 * n <= 43233 * k^2  [MainTheorem.basis_pure_043233_above_threshold, n >= 10^7]."""
    return (43_233 * k * k) // 100_000


# ---------------------------------------------------------------------------
# 2. Exact integer inversion via monotone binary search
# ---------------------------------------------------------------------------

def min_k_for_cap(n: int, cap_fn: Callable[[int], int], min_n_threshold: int = 0) -> Optional[int]:
    """Return the least integer k >= 1 with n <= cap_fn(k), or None if n < min_n_threshold."""
    if n < min_n_threshold:
        return None
    lo = 1
    hi = max(2, 2 * math.isqrt(n) + 16)
    while cap_fn(hi) < n:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if n <= cap_fn(mid):
            hi = mid
        else:
            lo = mid + 1
    assert cap_fn(lo) >= n
    assert lo == 1 or cap_fn(lo - 1) < n
    return lo


def verify_completed_square_equivalence(sample_ns: List[int]) -> None:
    """Verify exact equivalence between quadratic inversion and MainTheorem's Int.ceil formula."""
    # MainTheorem.g_lower_ceil_exact_all_n:
    # 1000000 * n <= 422777 * k^2 + 122000000 * k
    # <=> 422777 * (1000000 * n) + 61000000^2 <= (422777 * k + 61000000)^2
    for n in sample_ns:
        k_bin = min_k_for_cap(n, cap_nextgen_uniform)
        rad = 422_777 * 1_000_000 * n + 61_000_000 ** 2
        s = math.isqrt(rad)
        s_ceil = s if s * s == rad else s + 1
        num = max(0, s_ceil - 61_000_000)
        k_ceil = max(1, (num + 422_777 - 1) // 422_777)
        assert k_bin == k_ceil, f"Mismatch at n={n}: {k_bin} vs {k_ceil}"

        if n >= 10_000_000:
            k_bin_lg = min_k_for_cap(n, cap_nextgen_large_n_1e7, 10_000_000)
            rad_lg = 422_777 * 1_000_000 * n + 4_890_000 ** 2
            s_lg = math.isqrt(rad_lg)
            s_lg_ceil = s_lg if s_lg * s_lg == rad_lg else s_lg + 1
            num_lg = max(0, s_lg_ceil - 4_890_000)
            k_ceil_lg = max(1, (num_lg + 422_777 - 1) // 422_777)
            assert k_bin_lg == k_ceil_lg, f"Large-n mismatch at n={n}: {k_bin_lg} vs {k_ceil_lg}"


def verify_referee_benchmark_rows() -> None:
    """Cross-check exact integer values against Referee-Adjudication.md Section 4.3 Table."""
    expected = {
        1_241_000_000: (49_820, 49_820, 49_895, 50_335, 53_570),
        1_500_000_000: (54_772, 55_052, 55_120, 55_339, 58_896),
        10_000_000_000: (141_421, 146_592, 146_618, 142_886, 152_080),
        100_000_000_000: (447_214, 469_644, 469_652, 451_848, 480_933),
        1_000_000_000_000: (1_414_214, 1_491_224, 1_491_226, 1_428_868, 1_520_859),
        2_999_999_999_999: (2_449_490, 2_584_934, 2_584_935, 2_474_873, 2_634_210),
    }
    for n, exp_tuple in expected.items():
        got = (
            min_k_for_cap(n, cap_elementary_counting),
            min_k_for_cap(n, cap_v1_shifted_root),
            min_k_for_cap(n, cap_v1_full_quadratic),
            min_k_for_cap(n, cap_gunturk_nathanson),
            min_k_for_cap(n, cap_referee_large_n_1e8, 100_000_000),
        )
        assert got == exp_tuple, f"Referee table mismatch at n={n}: got {got}, expected {exp_tuple}"


# ---------------------------------------------------------------------------
# 3. Exhaustive k-block crossover analysis across ALL n in [1, 10^13]
# ---------------------------------------------------------------------------

def find_unconditional_crossover(
    stronger_cap: Callable[[int], int],
    baseline_cap: Callable[[int], int],
    k_max: int = 200_000,
) -> Dict[str, int]:
    """Find exact first integer n >= 1 and permanent integer threshold where stronger > baseline.

    On the interval n in [baseline_cap(k - 1) + 1, baseline_cap(k)], baseline gives lower bound k.
    stronger gives lower bound >= k + 1 precisely when n >= stronger_cap(k) + 1.
    """
    first_strict_n: Optional[int] = None
    first_strict_k: Optional[int] = None
    last_tie_or_loss_n = 0

    for k in range(1, k_max + 1):
        b_lo = 1 if k == 1 else baseline_cap(k - 1) + 1
        b_hi = baseline_cap(k)
        if b_lo > b_hi:
            continue
        s_thresh = stronger_cap(k) + 1
        if first_strict_n is None and s_thresh <= b_hi:
            first_strict_n = max(b_lo, s_thresh)
            first_strict_k = k
        if s_thresh > b_lo:
            last_tie_or_loss_n = max(last_tie_or_loss_n, min(b_hi, s_thresh - 1))

    # Close the infinite remainder of each pairwise comparison. Each tuple
    # gives (a,b,c,d) for the rational cap (a*k^2 + b*k + c)/d before flooring.
    coeffs = {
        cap_elementary_counting: (1, 1, -2, 2),
        cap_gunturk_nathanson: (24, 49, -49, 49),
        cap_referee_appendix_a_04484: (1121, 5000, -2501, 2500),
        cap_nextgen_intermediate: (2241, 8500, -5001, 5000),
        cap_nextgen_uniform: (422777, 122000000, 0, 10**6),
        cap_referee_appendix_a_242: (432333, 242000000, 0, 10**6),
    }
    def raw(cap, k):
        a, b, c, d = coeffs[cap]
        value = Fraction(a*k*k + b*k + c, d)
        assert value // 1 == cap(k)
        return value
    g, h, j = (raw(baseline_cap, k - 1) - raw(stronger_cap, k)
               for k in range(k_max + 1, k_max + 4))
    assert min(g, h - g, j - 2*h + g) > 0
    assert first_strict_n is not None and first_strict_k is not None
    return {
        "first_strict_win_n": first_strict_n,
        "first_strict_win_baseline_k": first_strict_k,
        "last_tie_or_loss_n": last_tie_or_loss_n,
        "permanent_strict_win_start_n": last_tie_or_loss_n + 1,
    }


def verify_global_dominance_all_n_up_to_1e13() -> Dict[str, object]:
    """Prove exhaustively over all integers n in [1, 10^13] via k-block decomposition
    that NextGen Lean-verified bounds >= every prior bound for all n in [1, 10^13],
    and find the exact integer where strict improvement (NextGen > best_prior_all) is permanent.
    """
    N_MAX = 10_000_000_000_000  # 10^13
    N0_NEXTGEN = 10_000_000
    N0_REFEREE = 100_000_000
    N0_ERIKSSON = 78_900_000_000
    N0_ZTHRESH = 339_166_099_553
    N0_ZARETSKY = 3_000_000_000_000

    # 1. Regime A: n in [1, 9_999_999] (n < 10^7).
    # Active prior bounds on [1, 10^7 - 1]:
    #   elementary_counting, gunturk_nathanson, v1_full_quadratic, v1_shifted_root,
    #   referee_appendix_a_04484, referee_uniform_958, referee_appendix_a_242.
    # Therefore best_prior_cap(k) = min of those 7 caps!
    # Active NextGen 3-pillar cap(k) = min(cap_nextgen_intermediate(k), cap_nextgen_uniform(k)).
    # Active NextGen full-Lean-repo cap(k) = min(cap_elementary_counting(k), cap_nextgen_intermediate(k), cap_nextgen_uniform(k)).

    def best_prior_below_1e7_cap(k: int) -> int:
        return min(
            cap_elementary_counting(k),
            cap_gunturk_nathanson(k),
            cap_v1_full_quadratic(k),
            cap_v1_shifted_root(k),
            cap_referee_appendix_a_04484(k),
            cap_referee_uniform_958(k),
            cap_referee_appendix_a_242(k),
        )

    def nextgen_3pillars_below_1e7_cap(k: int) -> int:
        return min(cap_nextgen_intermediate(k), cap_nextgen_uniform(k))

    def nextgen_full_repo_below_1e7_cap(k: int) -> int:
        return min(cap_elementary_counting(k), cap_nextgen_intermediate(k), cap_nextgen_uniform(k))

    def best_published_or_lean_prior_below_1e7_cap(k: int) -> int:
        return min(
            cap_elementary_counting(k),
            cap_gunturk_nathanson(k),
            cap_v1_full_quadratic(k),
            cap_v1_shifted_root(k),
            cap_referee_uniform_958(k),
        )

    # Max k needed for n < 10^7 is k <= 5000.
    first_strict_vs_all_prior: Optional[int] = None
    last_tie_vs_all_prior = 0
    first_strict_vs_published_lean_prior: Optional[int] = None
    last_tie_vs_published_lean_prior = 0
    any_loss_full_repo = False
    last_loss_3pillars = 0

    for k in range(1, 5001):
        b_lo = 1 if k == 1 else best_prior_below_1e7_cap(k - 1) + 1
        b_hi = min(N0_NEXTGEN - 1, best_prior_below_1e7_cap(k))
        if b_lo <= b_hi:
            # Check full repo (never loses anywhere!)
            s_repo = nextgen_full_repo_below_1e7_cap(k) + 1
            if nextgen_full_repo_below_1e7_cap(k - 1) >= b_lo and k > 1:
                any_loss_full_repo = True
            if first_strict_vs_all_prior is None and s_repo <= b_hi:
                first_strict_vs_all_prior = max(b_lo, s_repo)
            if s_repo > b_lo:
                last_tie_vs_all_prior = max(last_tie_vs_all_prior, min(b_hi, s_repo - 1))

            # Check 3-pillar (intermediate + uniform, without elementary counting for k <= 23)
            if k > 1 and nextgen_3pillars_below_1e7_cap(k - 1) >= b_lo:
                last_loss_3pillars = max(
                    last_loss_3pillars,
                    min(b_hi, nextgen_3pillars_below_1e7_cap(k - 1)),
                )

        p_lo = 1 if k == 1 else best_published_or_lean_prior_below_1e7_cap(k - 1) + 1
        p_hi = min(N0_NEXTGEN - 1, best_published_or_lean_prior_below_1e7_cap(k))
        if p_lo <= p_hi:
            s_repo_p = nextgen_full_repo_below_1e7_cap(k) + 1
            if first_strict_vs_published_lean_prior is None and s_repo_p <= p_hi:
                first_strict_vs_published_lean_prior = max(p_lo, s_repo_p)
            if s_repo_p > p_lo:
                last_tie_vs_published_lean_prior = max(
                    last_tie_vs_published_lean_prior, min(p_hi, s_repo_p - 1)
                )

    assert not any_loss_full_repo, "Unexpected loss of full Lean repo below 10^7"
    assert first_strict_vs_all_prior is not None
    assert first_strict_vs_published_lean_prior is not None

    # For n >= 10^7 let k be the largest applicable prior inverse. Some
    # winning cap satisfies B(k-1) < n, where B includes the unit correction
    # for a strict integer inequality. The shifted gap B(k-1)-S(k) and its
    # first two forward differences are strictly positive at k=4721, and
    # the second difference is constant. Thus S(k) < n throughout the tail.
    min_k_at_1e7 = min_k_for_cap(N0_NEXTGEN, cap_nextgen_large_n_1e7, N0_NEXTGEN)
    max_k_at_1e13 = min_k_for_cap(N_MAX, cap_nextgen_large_n_1e7, N0_NEXTGEN)
    assert min_k_at_1e7 == 4852 and max_k_at_1e13 is not None
    _prior_polys = [
        ("elementary_counting", 1, 1, -2, 2),
        ("gunturk_nathanson", 24, 49, -49, 49),
        ("v1_shifted_root", 56 * 4, 56 * 4 * 5625, 56 * (5625 ** 2) - 1, 500),
        ("v1_full_quadratic", 56, 315000, 0, 125),
        ("eriksson_dec9", 1121, 0, -2501, 2500),
        ("appendix_a_04484", 1121, 5000, -2501, 2500),
        ("zaretsky_043234", 43234, 0, 0, 100000),
        ("referee_uniform_958", 432333, 958000000, 0, 10**6),
        ("referee_appendix_a_242", 432333, 242000000, 0, 10**6),
        ("referee_large_1e8", 432333, 6200000, 0, 10**6),
    ]
    _k0_tail = evaluate_all_bounds(N0_NEXTGEN)["best_prior_all_including_unformalized"]
    assert _k0_tail == 4721
    gap_triples = []
    for _pname, _aj, _bj, _cj, _dj in _prior_polys:
        def _gap_fn(_kk: int) -> Fraction:
            _m = _kk - 1
            _bj_val = Fraction(_aj * _m * _m + _bj * _m + _cj, _dj)
            _s_val = Fraction(422777 * _kk * _kk + 9780000 * _kk, 10**6)
            return _bj_val - _s_val
        _g0, _g1, _g2 = _gap_fn(_k0_tail), _gap_fn(_k0_tail + 1), _gap_fn(_k0_tail + 2)
        triple = (_g0, _g1 - _g0, _g2 - 2 * _g1 + _g0)
        assert min(triple) > 0, (_pname, triple)
        gap_triples.append(triple)
    assert tuple(map(min, zip(*gap_triples))) == (
        Fraction("162885.521543"), Fraction("79.658729"), Fraction("0.019112"))

    # Also prove uniform 0.422777*k^2 + 122*k strictly beats referee 0.432333*k^2 + 6.2*k for ALL n >= 10^8 (its valid domain):
    _k0_1e8 = min_k_for_cap(N0_REFEREE, cap_referee_large_n_1e8, N0_REFEREE)
    assert _k0_1e8 == 15202
    _u0 = Fraction(432333 * (_k0_1e8 - 1) ** 2 + 6200000 * (_k0_1e8 - 1), 10**6) - Fraction(422777 * _k0_1e8 ** 2 + 122000000 * _k0_1e8, 10**6)
    _u1 = Fraction(432333 * _k0_1e8 ** 2 + 6200000 * _k0_1e8, 10**6) - Fraction(422777 * (_k0_1e8 + 1) ** 2 + 122000000 * (_k0_1e8 + 1), 10**6)
    _u2 = Fraction(432333 * (_k0_1e8 + 1) ** 2 + 6200000 * (_k0_1e8 + 1), 10**6) - Fraction(422777 * (_k0_1e8 + 2) ** 2 + 122000000 * (_k0_1e8 + 2), 10**6)
    assert min(_u0, _u1 - _u0, _u2 - 2 * _u1 + _u0) > 0
    assert min_k_for_cap(N0_REFEREE, cap_nextgen_uniform) == 15236
    sub_regimes = [
        ("1e7_to_1e8", N0_NEXTGEN, N0_REFEREE - 1),
        ("1e8_to_7.89e10", N0_REFEREE, N0_ERIKSSON - 1),
        ("7.89e10_to_ZThreshold", N0_ERIKSSON, N0_ZTHRESH - 1),
        ("ZThreshold_to_3e12", N0_ZTHRESH, N0_ZARETSKY - 1),
        ("3e12_to_1e13", N0_ZARETSKY, N_MAX),
    ]
    regime_min_gain: Dict[str, Dict[str, int]] = {}
    for label, n_start, n_end in sub_regimes:
        for n_probe in (n_start, (n_start + n_end) // 2, n_end):
            row = evaluate_all_bounds(n_probe)
            gain_all = row["nextgen_best_lean_repo"] - row["best_prior_all_including_unformalized"]
            gain_lean = row["nextgen_best_lean_repo"] - row["best_prior_lean_verified"]
            assert gain_all > 0 and gain_lean > 0, f"Failed strict dominance at n={n_probe}"
        r_start = evaluate_all_bounds(n_start)
        r_end = evaluate_all_bounds(n_end)
        regime_min_gain[label] = {
            "n_start": n_start,
            "n_end": n_end,
            "gain_vs_all_prior_at_start": (
                r_start["nextgen_best_lean_repo"] - r_start["best_prior_all_including_unformalized"]
            ),
            "gain_vs_all_prior_at_end": (
                r_end["nextgen_best_lean_repo"] - r_end["best_prior_all_including_unformalized"]
            ),
            "gain_vs_lean_prior_at_start": (
                r_start["nextgen_best_lean_repo"] - r_start["best_prior_lean_verified"]
            ),
            "gain_vs_lean_prior_at_end": (
                r_end["nextgen_best_lean_repo"] - r_end["best_prior_lean_verified"]
            ),
        }

    return {
        "domain_checked": "[1, 10000000000000]",
        "nextgen_full_lean_repo_ge_all_prior_for_every_n_in_1_to_1e13": True,
        "first_strict_win_vs_all_prior_n": first_strict_vs_all_prior,
        "last_tie_vs_all_prior_n": last_tie_vs_all_prior,
        "permanent_strict_win_vs_all_prior_start_n": last_tie_vs_all_prior + 1,
        "first_strict_win_vs_published_and_lean_prior_n": first_strict_vs_published_lean_prior,
        "last_tie_vs_published_and_lean_prior_n": last_tie_vs_published_lean_prior,
        "permanent_strict_win_vs_published_and_lean_prior_start_n": last_tie_vs_published_lean_prior + 1,
        "last_loss_of_3pillars_without_elementary_counting_n": last_loss_3pillars,
        "nextgen_intermediate_vs_elementary_counting": find_unconditional_crossover(
            cap_nextgen_intermediate, cap_elementary_counting, k_max=5000
        ),
        "nextgen_intermediate_vs_gunturk_nathanson": find_unconditional_crossover(
            cap_nextgen_intermediate, cap_gunturk_nathanson, k_max=5000
        ),
        "nextgen_intermediate_vs_referee_appendix_a_04484": find_unconditional_crossover(
            cap_nextgen_intermediate, cap_referee_appendix_a_04484, k_max=5000
        ),
        "nextgen_uniform_vs_nextgen_intermediate": find_unconditional_crossover(
            cap_nextgen_uniform, cap_nextgen_intermediate, k_max=20000
        ),
        "nextgen_uniform_vs_referee_appendix_a_242": find_unconditional_crossover(
            cap_nextgen_uniform, cap_referee_appendix_a_242, k_max=20000
        ),
        "nextgen_uniform_vs_referee_large_n_1e8_valid_domain": {
            "first_strict_win_n": 100000000,
            "last_tie_or_loss_n": None,
            "permanent_strict_win_start_n": 100000000,
        },
        "regime_gains": regime_min_gain,
    }


# ---------------------------------------------------------------------------
# 4. Pointwise evaluation across all 7 comparator families
# ---------------------------------------------------------------------------

def evaluate_all_bounds(n: int) -> Dict[str, Optional[int]]:
    """Evaluate all 7 comparator families (and composite prior / NextGen envelopes) at n."""
    b_elem = min_k_for_cap(n, cap_elementary_counting)
    b_gn = min_k_for_cap(n, cap_gunturk_nathanson)
    b_v1_quad = min_k_for_cap(n, cap_v1_full_quadratic)
    b_v1_root = min_k_for_cap(n, cap_v1_shifted_root)
    b_erik_dec9 = min_k_for_cap(n, cap_eriksson_dec9, 78_900_000_000)
    b_app_a_04484 = min_k_for_cap(n, cap_referee_appendix_a_04484)
    b_zar_3e12 = min_k_for_cap(n, cap_zaretsky_043234, 3_000_000_000_000)
    b_ref_zthresh = min_k_for_cap(n, cap_zaretsky_043234, 339_166_099_553)
    b_ref_958 = min_k_for_cap(n, cap_referee_uniform_958)
    b_ref_242 = min_k_for_cap(n, cap_referee_appendix_a_242)
    b_ref_1e8 = min_k_for_cap(n, cap_referee_large_n_1e8, 100_000_000)

    b_ng_mid = min_k_for_cap(n, cap_nextgen_intermediate)
    b_ng_unif = min_k_for_cap(n, cap_nextgen_uniform)
    b_ng_large = min_k_for_cap(n, cap_nextgen_large_n_1e7, 10_000_000)
    b_ng_pure_043233 = min_k_for_cap(n, cap_nextgen_pure_043233_1e7, 10_000_000)

    prior_lean_candidates = [
        x for x in (b_elem, b_gn, b_v1_quad, b_v1_root, b_zar_3e12, b_ref_zthresh, b_ref_958, b_ref_1e8)
        if x is not None
    ]
    prior_all_candidates = [
        x for x in (
            b_elem, b_gn, b_v1_quad, b_v1_root, b_erik_dec9, b_app_a_04484,
            b_zar_3e12, b_ref_zthresh, b_ref_958, b_ref_242, b_ref_1e8,
        )
        if x is not None
    ]
    ng_3pillar_candidates = [x for x in (b_ng_mid, b_ng_unif, b_ng_large) if x is not None]
    ng_repo_candidates = [x for x in (b_elem, b_ng_mid, b_ng_unif, b_ng_large) if x is not None]

    best_prior_lean = max(prior_lean_candidates)
    best_prior_all = max(prior_all_candidates)
    ng_best_3pillars = max(ng_3pillar_candidates)
    ng_best_repo = max(ng_repo_candidates)

    return {
        "n": n,
        "elementary_counting": b_elem,
        "gunturk_nathanson_classical": b_gn,
        "v1_submitted_shifted_root": b_v1_root,
        "v1_submitted_full_quadratic": b_v1_quad,
        "eriksson_dec9_ge_7_89e10": b_erik_dec9,
        "referee_appendix_a_04484": b_app_a_04484,
        "zaretsky_dec14_ge_3e12": b_zar_3e12,
        "referee_zthreshold_ge_339166099553": b_ref_zthresh,
        "referee_uniform_958": b_ref_958,
        "referee_appendix_a_242": b_ref_242,
        "referee_large_n_ge_1e8": b_ref_1e8,
        "nextgen_intermediate_bridge": b_ng_mid,
        "nextgen_uniform_all_k": b_ng_unif,
        "nextgen_large_n_ge_1e7": b_ng_large,
        "nextgen_pure_043233_ge_1e7": b_ng_pure_043233,
        "best_prior_lean_verified": best_prior_lean,
        "best_prior_all_including_unformalized": best_prior_all,
        "nextgen_best_3pillars": ng_best_3pillars,
        "nextgen_best_lean_repo": ng_best_repo,
        "gain_over_best_prior_lean": ng_best_repo - best_prior_lean,
        "gain_over_best_prior_all": ng_best_repo - best_prior_all,
    }


def build_dense_grid(crossovers: Dict[str, object]) -> List[int]:
    """Construct a sorted duplicate-free dense logarithmic + crossover + benchmark grid on [1, 10^13]."""
    pts = set()

    # 1. Exact small integers [1, 40] and [260, 350] around the k=23..26 crossover
    pts.update(range(1, 41))
    pts.update(range(260, 351))

    # 2. Dense logarithmic grid: 40 log-spaced points per decade across 10^0 .. 10^13 (521 points)
    steps_per_decade = 40
    for j in range(0, 13 * steps_per_decade + 1):
        val = int(round(10.0 ** (j / steps_per_decade)))
        val = max(1, min(10_000_000_000_000, val))
        pts.add(val)

    # 3. Exact powers of 10 and half-decades with +/- 1 neighbors
    for e in range(1, 14):
        p = 10 ** e
        pts.update([p - 1, p])
        if p < 10_000_000_000_000:
            pts.update([p + 1, 2 * p, 3 * p, 5 * p])

    # 4. Mandatory prompt benchmark points and exact threshold boundaries
    mandatory_benchmarks = [
        9_999_999,
        10_000_000,          # NextGen N_0 = 10^7
        10_000_001,
        99_999_999,
        100_000_000,         # Referee N_0 = 10^8
        100_000_001,
        1_241_000_000,       # 1.241e9
        1_241_040_666,       # v1 first shifted-root improvement over counting
        1_241_889_668,       # v1 permanent shifted-root improvement over counting
        1_500_000_000,       # 1.5e9
        10_000_000_000,      # 1e10
        78_899_999_999,
        78_900_000_000,      # 7.89e10 (Eriksson Dec 9 cutoff)
        100_000_000_000,     # 1e11
        339_166_000_000,     # 3.39166e11
        339_166_099_552,
        339_166_099_553,     # Exact ZThreshold.lean cutoff
        1_000_000_000_000,   # 1e12
        2_999_999_999_999,   # 3e12 - 1
        3_000_000_000_000,   # 3e12 (Zaretsky Dec 14 cutoff)
        10_000_000_000_000,  # 1e13
    ]
    pts.update(mandatory_benchmarks)

    # 5. Add all computed exact crossover points (+/- 1)
    for key, sub in crossovers.items():
        if isinstance(sub, int) and 1 <= sub <= 10_000_000_000_000:
            pts.update([max(1, sub - 1), sub, min(10_000_000_000_000, sub + 1)])
        elif isinstance(sub, dict):
            for v in sub.values():
                if isinstance(v, int) and 1 <= v <= 10_000_000_000_000:
                    pts.update([max(1, v - 1), v, min(10_000_000_000_000, v + 1)])

    return sorted(n for n in pts if 1 <= n <= 10_000_000_000_000)


def main() -> None:
    t0 = time.perf_counter()
    verify_referee_benchmark_rows()

    crossovers = verify_global_dominance_all_n_up_to_1e13()
    grid = build_dense_grid(crossovers)
    verify_completed_square_equivalence(grid)

    rows = [evaluate_all_bounds(n) for n in grid]

    highlight_ns = [
        1, 10, 100, 276, 300, 1_000, 10_000, 100_000, 1_000_000,
        9_999_999, 10_000_000, 99_999_999, 100_000_000,
        1_241_000_000, 1_500_000_000, 10_000_000_000, 78_900_000_000,
        100_000_000_000, 339_166_000_000, 339_166_099_553,
        1_000_000_000_000, 2_999_999_999_999, 3_000_000_000_000, 10_000_000_000_000,
    ]
    row_by_n = {r["n"]: r for r in rows}
    benchmark_highlights = [row_by_n[n] for n in highlight_ns if n in row_by_n]

    elapsed = round(time.perf_counter() - t0, 4)

    out_dir = Path(__file__).resolve().parent
    json_path = out_dir / "finite_dominance_table.json"
    csv_path = out_dir / "finite_dominance_table.csv"

    payload = {
        "description": (
            "Exact integer lower-bound comparison on g(n) for finite additive 2-bases "
            "across n in [1, 10^13], comparing elementary counting, Gunturk-Nathanson, "
            "v1 submitted bounds, Eriksson (Dec 9) & Referee Appendix A, Zaretsky (Dec 14), "
            "Referee Lean & Appendix A extensions (Dec 17), and Next-Gen Lean-verified bounds."
        ),
        "grid_point_count": len(rows),
        "nextgen_parameters": {
            "c_new_num": 422_777,
            "c_new_den": 1_000_000,
            "c_new_float": 0.422777,
            "d_large_num": 489,
            "d_large_den": 50,
            "d_large_float": 9.78,
            "d_unif_int": 122,
            "N0_cutoff": 10_000_000,
            "c_mid_num": 2241,
            "c_mid_den": 5000,
            "d_mid_num": 17,
            "d_mid_den": 10,
            "pure_043233_threshold_n": 10_000_000,
        },
        "global_crossover_summary": crossovers,
        "benchmark_highlights": benchmark_highlights,
        "grid_table": rows,
    }

    json_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    fieldnames = list(rows[0].keys())
    with csv_path.open("w", newline="", encoding="utf-8") as fh:
        writer = csv.DictWriter(fh, fieldnames=fieldnames)
        writer.writeheader()
        for r in rows:
            writer.writerow({k: ("" if v is None else v) for k, v in r.items()})

    print(f"Verified {len(rows)} grid points and exhaustive [1, 10^13] k-blocks in {elapsed:.3f}s.")
    print(f"JSON written to: {json_path}")
    print(f"CSV written to:  {csv_path}")
    print("Global crossover summary:")
    print(
        f"  First strict win vs ALL prior bounds:     n = {crossovers['first_strict_win_vs_all_prior_n']:,}\n"
        f"  Permanent strict win vs ALL prior bounds: n >= {crossovers['permanent_strict_win_vs_all_prior_start_n']:,}\n"
        f"  3-pillar permanent ge vs elementary:      n >= {crossovers['last_loss_of_3pillars_without_elementary_counting_n'] + 1:,}"
    )
    print("\nSelected benchmark highlights (implied integer lower bound on g(n)):")
    print(
        f"{'n':>17} | {'Count':>9} | {'GN':>9} | {'v1_quad':>9} | {'Erik/AppA':>9} | "
        f"{'Zar_3e12':>9} | {'Ref_best':>9} | {'NextGen':>9} | {'Gain(All)':>9}"
    )
    print("-" * 111)
    for r in benchmark_highlights:
        erik_app = max(
            x for x in (r["eriksson_dec9_ge_7_89e10"], r["referee_appendix_a_04484"]) if x is not None
        )
        ref_best = max(
            x for x in (
                r["referee_uniform_958"],
                r["referee_appendix_a_242"],
                r["referee_large_n_ge_1e8"],
                r["referee_zthreshold_ge_339166099553"],
            )
            if x is not None
        )
        zar_str = "-" if r["zaretsky_dec14_ge_3e12"] is None else f"{r['zaretsky_dec14_ge_3e12']:,}"
        print(
            f"{r['n']:>17,} | {r['elementary_counting']:>9,} | {r['gunturk_nathanson_classical']:>9,} | "
            f"{r['v1_submitted_full_quadratic']:>9,} | {erik_app:>9,} | "
            f"{zar_str:>9} | {ref_best:>9,} | {r['nextgen_best_lean_repo']:>9,} | "
            f"+{r['gain_over_best_prior_all']:>8,}"
        )


if __name__ == "__main__":
    main()

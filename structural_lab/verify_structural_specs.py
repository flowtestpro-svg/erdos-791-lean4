#!/usr/bin/env python3
"""Deterministic exact verification and test-vector export for Part B (Structural Tiling & CRT Overflow).

Verifies:
1. TileCheck counterexample (t=4, m=4, I=J={0}, K={1}, L={2}) disproving the relaxed union premise.
2. Valid 4-segment placements satisfying the exact same-pair fourSegBasis_covers premise:
   - l=26, m=195 (ratio 15/52), confirming zero missing integers for all even t in [4, 24]
     and strictly positive missing integers for all odd t in {3, 5, 7, 9, 11}.
   - l=42, m=510 (ratio 85/294, s=5, v=17), checking zero missing integers at even t in [4, 12].
   - Theorem 11 in both manuscripts, with exact formula checks and 800 finite parameter pairs.
3. MixedTile local covering theorem (x-1 in K+L and x in J+K and x in J+L) across all even t in [4, 40],
   plus an explicit strict-separation witness failing same-pair while satisfying MixedTile.
4. Theorem 11 optimization identities on a finite grid, both optimizers and their exact gap.
5. Finite CRT Frobenius overflow counterexamples (r=8 and r=9) with instantaneous Bezout modular
   uniqueness certificates proving non-representability of y and y + U in [0, L_p) x [0, L_q),
   plus both branches of the positive CRT argument at and above the threshold.
"""

from fractions import Fraction
import itertools
import json
import math
import re
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled (without -O).")


def sumset(a, b):
    return {x + y for x in a for y in b}


def same_pair_gaps(sets, m: int):
    """Uncovered block indices x in [0, m) under Basic.lean's exact same-pair premise."""
    I, J, K, L = [set(s) for s in sets]
    direct = sumset(I, J) | sumset(I, K) | sumset(I, L)
    JK = sumset(J, K)
    JL = sumset(J, L)
    KL = sumset(K, L)
    return [
        x for x in range(m)
        if x not in direct
        and not (x >= 1 and ((x - 1 in JK and x in JK) or (x - 1 in JL and x in JL) or (x - 1 in KL and x in KL)))
    ]


def union_pair_gaps(sets, m: int):
    """Uncovered block indices x in [0, m) under the relaxed (false) union quantifier."""
    I, J, K, L = [set(s) for s in sets]
    direct = sumset(I, J) | sumset(I, K) | sumset(I, L)
    cross = sumset(J, K) | sumset(J, L) | sumset(K, L)
    return [x for x in range(m) if x not in direct and not (x >= 1 and (x - 1) in cross and x in cross)]


def four_seg_basis(t: int, sets):
    """Exact fourSegBasis(t, I, J, K, L) matching Basic.lean lines 668-679."""
    U = t * (t - 1)
    segV = list(range(t + 1))
    segH0 = [i * t for i in range(t)]
    segS1 = [i * (t + 1) for i in range(t)]
    segSm1 = [i * (t - 1) for i in range(t)]
    out = set()
    for seg, idx in zip((segV, segH0, segS1, segSm1), sets):
        for x in idx:
            for s in seg:
                out.add(s + U * x)
    return sorted(out)


def true_integer_gaps(sets, m: int, t: int):
    U = t * (t - 1)
    A = set(four_seg_basis(t, sets))
    AA = sumset(A, A)
    return sorted(x for x in range(m * U) if x not in AA)


def printed_shift(source: str, ext: str):
    """Check the ordered inline mathematics in Theorem 11, not a nearby comment or example."""
    opener = r"\label{thm:kohonen_opt}" if ext == "tex" else "**Theorem 11 ("
    assert source.count(opener) == 1, f"{ext}: no unique Theorem 11"
    body = source.split(opener, 1)[1]
    end = r"\end{theorem}" if ext == "tex" else "*Proof of coverage.*"
    assert end in body, f"{ext}: missing end of Theorem 11"
    body = body.split(end, 1)[0]
    _, sep, rest = body.partition("Define ")
    assert sep and "These sets satisfy" in rest, f"{ext}: missing construction"
    formulas = re.findall(r"\$([^$]+)\$", rest.split("These sets satisfy", 1)[0])
    expected = [
        r"\ell(s, v) := 4s + v + 5",
        r"m(s, v) := 4v(s + 1) + 2s^2 + 10s + 2",
        r"s, v \ge 1",
        r"a = 2s + (s + 1)v",
        r"b = a + s(s + 1)",
        r"d = 2a + b + 1",
        r"m(s, v) = d + b + 1",
        r"I(s, v) = \{0, s\} \cup \{a + sj : 0 \le j \le s\}",
        r"J(s, v) = [0, s - 1] \cup [d, d + s]",
        r"K(s, v) = \{2s + (s + 1)i : 0 \le i < v\}",
        r"L(s, v) = [2a, 2a + s]",
    ]
    assert len(formulas) == len(expected), f"{ext}: unexpected number of construction formulas"
    for actual, wanted in zip(formulas, expected):
        assert actual.split() == wanted.split(), f"{ext}: expected {wanted!r}, found {actual!r}"
    # Read the shift coefficients from the checked source without evaluating manuscript code.
    match = re.fullmatch(r"a=(\d+)s\+\(s\+(\d+)\)v", "".join(formulas[3].split()))
    assert match, f"{ext}: unrecognized shift"
    return tuple(map(int, match.groups()))


def check_printed_family(reference):
    """Evaluate the checked formulas for 20 x 40 pairs. The paper proves the general case."""
    paper = Path(__file__).resolve().parents[1] / "paper"
    shifts = []
    for ext in ("tex", "md"):
        source = (paper / ("erdos791_nextgen_paper." + ext)).read_text(encoding="utf-8")
        shifts.append(printed_shift(source, ext))
    assert shifts[0] == shifts[1] == (2, 1)
    alpha, beta = shifts[0]
    checked = 0
    for s in range(1, 21):
        for v in range(1, 41):
            a = alpha * s + (s + beta) * v
            b = a + s * (s + 1)
            d = 2 * a + b + 1
            m = d + b + 1
            I = sorted({0, s} | {a + s * j for j in range(s + 1)})
            J = sorted(set(range(s)) | set(range(d, d + s + 1)))
            K = [2 * s + (s + 1) * i for i in range(v)]
            L = list(range(2 * a, 2 * a + s + 1))
            sets = [I, J, K, L]
            assert m == 4 * v * (s + 1) + 2 * s * s + 10 * s + 2
            assert list(map(len, sets)) == [s + 3, 2 * s + 1, v, s + 1]
            assert sum(map(len, sets)) == 4 * s + v + 5
            assert same_pair_gaps(sets, m) == [], (s, v)
            if (s, v) == (1, 1):
                assert (a, b, d, m) == (4, 6, 15, 22)
                assert true_integer_gaps(sets, m, 4) == []
            if (s, v) == (5, 17):
                assert (a, b, d, m) == (112, 142, 367, 510)
                assert sets == reference
            checked += 1
    assert checked == 800
    return checked


def check_positive_crt():
    """Exercise both branches of Theorem 12, including (p, q, U) = (2, 3, 2)."""
    counts = {"direct": 0, "shifted": 0}
    for p, q in itertools.product(range(1, 13), repeat=2):
        if math.gcd(p, q) != 1:
            continue
        inv = pow(p, -1, q)
        threshold = (p - 1) * (q - 1)
        for U in range(threshold, threshold + q + 1):
            Lp, Lq = q, p + U // q + 1
            for r in range(U):
                i = (r * inv) % q
                if i * p <= r:
                    target = r
                    counts["direct"] += 1
                else:
                    assert r < i * p <= p * (q - 1)
                    target = U + r
                    i = (target * inv) % q
                    assert target - i * p >= 1 - q > -q
                    counts["shifted"] += 1
                j, rem = divmod(target - i * p, q)
                assert rem == 0 and i * p + j * q == target
                assert 0 <= i < Lp and 0 <= j < Lq
    assert all(counts.values())
    return counts


def verify_and_export(out_path: Path):
    # 1. TileCheck counterexample: t=4, m=4, I=J={0}, K={1}, L={2}
    tile_sets = [[0], [0], [1], [2]]
    basis_t4 = four_seg_basis(4, tile_sets)
    expected_basis_t4 = [0, 1, 2, 3, 4, 8, 12, 17, 22, 24, 27, 30, 33]
    assert basis_t4 == expected_basis_t4
    assert union_pair_gaps(tile_sets, 4) == []
    assert same_pair_gaps(tile_sets, 4) == [3]
    missing_t4 = true_integer_gaps(tile_sets, 4, 4)
    assert missing_t4 == [40, 43]

    # 2A. Valid 4-segment placement: l=26, m=195 (15/52), all four sets nonempty.
    p_26_195 = [
        [0, 4, 58, 59, 60, 61, 62],
        [0, 1, 2, 3],
        [116, 120, 124, 128, 132],
        [8, 13, 18, 23, 28, 33, 38, 43, 48, 53],
    ]
    assert all(len(s) > 0 for s in p_26_195)
    assert sum(len(s) for s in p_26_195) == 26
    assert Fraction(195, 26 * 26) == Fraction(15, 52)
    assert same_pair_gaps(p_26_195, 195) == []

    even_t_checked_26 = list(range(4, 26, 2))
    for t in even_t_checked_26:
        assert true_integer_gaps(p_26_195, 195, t) == []

    odd_t_gaps_26 = {}
    for t in (3, 5, 7, 9, 11):
        gaps_odd = true_integer_gaps(p_26_195, 195, t)
        assert len(gaps_odd) > 0, f"Expected odd t={t} to fail coverage on KL-dependent placement"
        odd_t_gaps_26[str(t)] = len(gaps_odd)

    # 2B. Valid 4-segment placement: l=42, m=510 (85/294, Kohonen s=5, v=17)
    q_42_510 = [
        [0, 5, 112, 117, 122, 127, 132, 137],
        [0, 1, 2, 3, 4, 367, 368, 369, 370, 371, 372],
        [10, 16, 22, 28, 34, 40, 46, 52, 58, 64, 70, 76, 82, 88, 94, 100, 106],
        [224, 225, 226, 227, 228, 229],
    ]
    assert all(len(s) > 0 for s in q_42_510)
    assert sum(len(s) for s in q_42_510) == 42
    assert Fraction(510, 42 * 42) == Fraction(85, 294)
    assert same_pair_gaps(q_42_510, 510) == []

    even_t_checked_42 = [4, 6, 8, 10, 12]
    for t in even_t_checked_42:
        assert true_integer_gaps(q_42_510, 510, t) == []


    # 2C. Reconstructed near-miss placements (Section 5.1) & constructive 4-segment (s, v) family realization
    nm_24_169 = [[0, 4] + list(range(48, 65, 4)), list(range(4)), list(range(8, 44, 5)), list(range(100, 105))]
    nm_42_511 = [[0, 7] + list(range(300, 350, 7)), list(range(7)), list(range(14, 143, 8)), [150, 156, 159, 160, 161, 162, 165, 171]]
    assert sum(len(s) for s in nm_24_169) == 24 and same_pair_gaps(nm_24_169, 169) == [96]
    assert sum(len(s) for s in nm_42_511) == 42 and same_pair_gaps(nm_42_511, 511) == [458]
    holes_24 = [len(true_integer_gaps(nm_24_169, 169, t)) for t in (4, 6, 8, 10)]
    holes_42 = [len(true_integer_gaps(nm_42_511, 511, t)) for t in (4, 6, 8, 10)]
    assert holes_24 == [3, 17, 39, 69] and holes_42 == [10, 28, 54, 88]
    near_miss_list = [
        {"l": 24, "m": 169, "I": nm_24_169[0], "J": nm_24_169[1], "K": nm_24_169[2], "L": nm_24_169[3], "failed_blocks": [96], "hole_counts_t_4_6_8_10": holes_24},
        {"l": 42, "m": 511, "I": nm_42_511[0], "J": nm_42_511[1], "K": nm_42_511[2], "L": nm_42_511[3], "failed_blocks": [458], "hole_counts_t_4_6_8_10": holes_42},
    ]

    pairs_checked = check_printed_family(q_42_510)

    # 3. MixedTile local covering theorem & strict separation witness
    mixed_checked_t = list(range(4, 42, 2))
    for t in mixed_checked_t:
        U = t * (t - 1)
        H0 = {i * t for i in range(t)}
        S1 = {i * (t + 1) for i in range(t)}
        Sm1 = {i * (t - 1) for i in range(t)}
        H0_S1 = sumset(H0, S1)
        H0_Sm1 = sumset(H0, Sm1)
        S1_Sm1 = sumset(S1, Sm1)
        for r in range(U):
            assert (r in H0_S1) or (r in H0_Sm1) or ((U + r) in S1_Sm1)

    mixed_demo_sets = [[0], [0, 2], [1], [1]]
    assert same_pair_gaps(mixed_demo_sets, 4) == [3]
    for t in (4, 6, 8, 10, 12, 14):
        assert true_integer_gaps(mixed_demo_sets, 4, t) == []

    # 4. Exact identities on the test grid and the two optimal values.
    def koh_L(s: int, v: int) -> int:
        return 4 * s + v + 5

    def koh_M(s: int, v: int) -> int:
        return 4 * v * (s + 1) + 2 * s * s + 10 * s + 2

    def koh_env(s: int) -> Fraction:
        return Fraction(2 * (s + 1) ** 2, 7 * s * s + 13 * s + 9)

    assert koh_L(5, 17) == 42 and koh_M(5, 17) == 510
    v_star = Fraction(33, 2)
    assert koh_M(5, v_star) / koh_L(5, v_star) ** 2 == koh_env(5) == Fraction(24, 83)
    assert koh_env(5) - Fraction(koh_M(5, 17), koh_L(5, 17) ** 2) == Fraction(1, 24402)
    assert koh_env(4) == Fraction(50, 173) < Fraction(85, 294)
    assert koh_env(6) == Fraction(98, 339) < Fraction(85, 294)
    assert Fraction(koh_M(5, 16), koh_L(5, 16) ** 2) == Fraction(486, 1681) < Fraction(85, 294)

    for s in range(0, 400):
        assert 24 * (7 * s * s + 13 * s + 9) - 83 * (2 * (s + 1) ** 2) == 2 * (s - 5) ** 2
        if s != 5:
            assert 85 * (7 * s * s + 13 * s + 9) - 294 * (2 * (s + 1) ** 2) == 7 * s * s - 71 * s + 177 > 0
        for v in range(0, 400):
            assert (2 * ((s + 1) ** 2) * (koh_L(s, v) ** 2)
                    - (7 * s * s + 13 * s + 9) * koh_M(s, v)
                    == 2 * ((s + 1) * v - (3 * s * s + 4 * s + 4)) ** 2)
            disc_margin = 85 * (koh_L(s, v) ** 2) - 294 * koh_M(s, v)
            assert disc_margin >= 0
            if s == 5:
                # At s=5: 85*(v+25)^2 - 294*(24*v+102) = 85*v^2 - 2806*v + 23137 = (v - 17)*(85*v - 1361).
                assert disc_margin == (v - 17) * (85 * v - 1361)
            if disc_margin == 0:
                assert (s, v) == (5, 17)

    # 5. Finite CRT Frobenius overflow counterexamples (r=8 and r=9) + instantaneous Bezout certificates
    branch_counts = check_positive_crt()
    crt_cases = []
    for r, t_base, modulus, ds in [
        (8, 128, 43890, [-57, -55, -49, -45, -33, -1, 0]),
        (9, 314, 30030, [-65, -55, -49, -45, -33, -25, -1, 0]),
    ]:
        t = t_base + modulus
        U = t * (t - 1)
        strides = [t + d for d in ds]
        assert all(math.gcd(a, b) == 1 for a, b in itertools.combinations(strides, 2))
        p, q = strides[0], strides[1]
        Lp = max(p, U // p + 102)
        Lq = max(q, U // q + 102)
        y = p * q - p - q
        assert 0 <= y < U

        inv_p_mod_q = pow(p, -1, q)
        k_bezout = (p * inv_p_mod_q - 1) // q
        assert p * inv_p_mod_q - q * k_bezout == 1

        # Unique i mod q for i*p + j*q = y:
        i0_y = (y * inv_p_mod_q) % q
        assert i0_y == q - 1
        assert i0_y * p > y  # Immediately rules out nonnegative solutions in Nat^2.

        # Unique i mod q for i*p + j*q = y + U:
        target = y + U
        i0_yU = (target * inv_p_mod_q) % q
        assert (target - i0_yU * p) % q == 0
        j0_yU = (target - i0_yU * p) // q
        i1_yU = i0_yU + q
        j1_yU = (target - i1_yU * p) // q
        i2_yU = i1_yU + q

        assert i0_yU * p + j0_yU * q == target
        assert i1_yU * p + j1_yU * q == target
        assert 0 <= i0_yU < Lp and j0_yU >= Lq
        assert i1_yU >= Lp and 0 <= j1_yU < Lq
        assert i2_yU * p > target

        crt_cases.append({
            "r": r,
            "t_decomposition": f"{t_base} + {modulus}",
            "t": t,
            "U": U,
            "offsets": ds,
            "strides": strides,
            "all_strides_pairwise_coprime": True,
            "p": p,
            "q": q,
            "L_p": Lp,
            "L_q": Lq,
            "y": y,
            "y_plus_U": target,
            "bezout_certificate": {
                "inv_p_mod_q": inv_p_mod_q,
                "k_bezout": k_bezout,
                "bezout_identity": f"{p} * {inv_p_mod_q} - {q} * {k_bezout} = 1",
                "y_unique_residue_i_mod_q": i0_y,
                "y_minimal_nonneg_ip": i0_y * p,
                "y_impossible_in_nat": f"i ≡ {i0_y} (mod {q}) => i >= {i0_y} => i*p >= {i0_y * p} > {y} = y",
                "y_plus_U_unique_residue_i_mod_q": i0_yU,
                "y_plus_U_all_nonneg_solutions": [
                    {"k_shift": 0, "i": i0_yU, "j": j0_yU, "overflows_bound": f"j = {j0_yU} >= L_q = {Lq}"},
                    {"k_shift": 1, "i": i1_yU, "j": j1_yU, "overflows_bound": f"i = {i1_yU} >= L_p = {Lp}"},
                ],
                "y_plus_U_k_ge_2_impossible": f"i >= {i2_yU} => i*p >= {i2_yU * p} > {target} = y + U",
            },
        })

    assert crt_cases[0]["t"] == 44018 and crt_cases[0]["y"] == 1932569519
    assert crt_cases[1]["t"] == 30344 and crt_cases[1]["y"] == 917060063

    specs = {
        "tile_check_counterexample": {
            "t": 4,
            "m": 4,
            "U": 12,
            "target_range_exclusive": 48,
            "I": [0],
            "J": [0],
            "K": [1],
            "L": [2],
            "fourSegBasis": basis_t4,
            "fourSegBasis_cardinality": len(basis_t4),
            "passes_relaxed_union_premise": True,
            "fails_same_pair_premise_at_blocks": [3],
            "missing_integers_in_0_to_47": missing_t4,
        },
        "verified_same_pair_placements": {
            "placement_26_195": {
                "l": 26,
                "m": 195,
                "ratio_num": 15,
                "ratio_den": 52,
                "ratio_float": 15 / 52,
                "I": p_26_195[0],
                "J": p_26_195[1],
                "K": p_26_195[2],
                "L": p_26_195[3],
                "cardinalities": [len(s) for s in p_26_195],
                "same_pair_uncovered_blocks": [],
                "even_t_zero_integer_gaps_checked": even_t_checked_26,
                "odd_t_missing_integer_counts": odd_t_gaps_26,
            },
            "placement_42_510": {
                "l": 42,
                "m": 510,
                "ratio_num": 85,
                "ratio_den": 294,
                "ratio_float": 85 / 294,
                "kohonen_s": 5,
                "kohonen_v": 17,
                "I": q_42_510[0],
                "J": q_42_510[1],
                "K": q_42_510[2],
                "L": q_42_510[3],
                "cardinalities": [len(s) for s in q_42_510],
                "same_pair_uncovered_blocks": [],
                "even_t_zero_integer_gaps_checked": even_t_checked_42,
            },
        },
        "near_miss_placements": near_miss_list,
        "constructive_4seg_family_realization": {
            "parameters": "s >= 1, v >= 1, a = 2*s + (s+1)*v, b = a + s*(s+1), d = 2*a + b + 1, m = d + b + 1 = 4*v*(s+1) + 2*s^2 + 10*s + 2",
            "I": "{0, s} U {a + j*s : 0 <= j <= s}",
            "J": "[0, s - 1] U [d, d + s]",
            "K": "{2*s + (s + 1)*i : 0 <= i < v}",
            "L": "[2*a, 2*a + s]",
            "checked_sources": ["paper/erdos791_nextgen_paper.tex", "paper/erdos791_nextgen_paper.md"],
            "total_blocks_l": "4*s + v + 5",
            "verified_grid": f"1 <= s <= 20, 1 <= v <= 40 ({pairs_checked} pairs, 0 uncovered blocks)"
        },
        "mixed_tile_theorem": {
            "premise": "1 <= x and (x - 1 in K + L) and (x in J + K) and (x in J + L)",
            "local_identity": "For even t >= 4 and 0 <= r < t*(t-1), r in (segH0 + segS1) or r in (segH0 + segSm1) or (t*(t-1) + r) in (segS1 + segSm1)",
            "verified_even_t_range": mixed_checked_t,
            "strict_separation_witness": {
                "description": "Minimal placement failing same-pair at x=3 but satisfying mixed-tile at x=3 and covering [0, 4*t*(t-1)) for all even t >= 4",
                "m": 4,
                "I": mixed_demo_sets[0],
                "J": mixed_demo_sets[1],
                "K": mixed_demo_sets[2],
                "L": mixed_demo_sets[3],
                "same_pair_uncovered_blocks": [3],
                "mixed_rule_holds_at_x": 3,
            },
        },
        "kohonen_s5_optimality": {
            "kohonenL_formula": "4*s + v + 5",
            "kohonenM_formula": "4*v*(s + 1) + 2*s^2 + 10*s + 2",
            "envelope_formula": "2*(s + 1)^2 / (7*s^2 + 13*s + 9)",
            "algebraic_identities_for_lean": {
                "envelope_bound_sos": "2*(s + 1)^2 * (4*s + v + 5)^2 - (7*s^2 + 13*s + 9)*(4*v*(s + 1) + 2*s^2 + 10*s + 2) = 2*((s + 1)*v - (3*s^2 + 4*s + 4))^2",
                "envelope_max_s5_sos": "24*(7*s^2 + 13*s + 9) - 83*(2*(s + 1)^2) = 2*(s - 5)^2",
                "discrete_s5_factorization": "85*(v + 25)^2 - 294*(24*v + 102) = (v - 17)*(85*v - 1361)",
                "discrete_s_ne_5_envelope_gap": "85*(7*s^2 + 13*s + 9) - 294*(2*(s + 1)^2) = 7*s^2 - 71*s + 177 (> 0 for all Nat s != 5; equals -3 at s = 5)",
            },
            "continuous_max_s": 5,
            "continuous_max_v": "33/2",
            "continuous_minus_discrete": "1/24402",
            "continuous_max_envelope_num": 24,
            "continuous_max_envelope_den": 83,
            "discrete_max_s": 5,
            "discrete_max_v": 17,
            "discrete_max_l": 42,
            "discrete_max_m": 510,
            "discrete_max_num": 85,
            "discrete_max_den": 294,
            "adjacent_values": {
                "E_4": "50/173",
                "E_5": "24/83",
                "E_6": "98/339",
                "s5_v16_ratio": "486/1681",
                "s5_v17_ratio": "85/294",
            },
        },
        "crt_frobenius_overflow_counterexamples": crt_cases,
        "positive_crt_sufficiency_theorem": {
            "theorem_name": "coprime_segments_cover_block",
            "hypotheses": "Nat.Coprime p q, 1 <= p, 1 <= q, q <= Lp, p + U / q + 1 <= Lq, (p - 1) * (q - 1) <= U",
            "conclusion": "For every r < U, there exist i < Lp and j < Lq such that i * p + j * q = r or i * p + j * q = U + r.",
            "proof_mechanism": (
                "Choose 0 <= i < q with i*p congruent to r modulo q. If i*p <= r, "
                "then j = (r - i*p)/q satisfies 0 <= j <= floor(U/q) < Lq. "
                "Otherwise r < i*p <= p*(q - 1). Choose 0 <= i' < q with i'*p congruent to U + r modulo q. "
                "Since U >= (p - 1)*(q - 1), the multiple U + r - i'*p of q is at least "
                "(p - 1)*(q - 1) - p*(q - 1) = 1 - q > -q, hence nonnegative. "
                "Thus j' = (U + r - i'*p)/q satisfies 0 <= j' <= (U + r)/q < U/q + p, "
                "so j' <= p + floor(U/q) < Lq. Both first indices are below q <= Lp."
            ),
            "finite_regression": {
                "domain": "1 <= p, q <= 12 coprime, (p-1)*(q-1) <= U <= (p-1)*(q-1)+q, 0 <= r < U",
                "offsets_by_case": branch_counts,
            },
        },
    }

    out_path.write_text(json.dumps(specs, indent=2) + "\n")
    print(f"Verified all 5 Part B structural and CRT suites and exported {out_path}")
    print(f"Theorem 11: printed TeX and Markdown formulas agree, {pairs_checked}/800 pairs covered")
    print("Theorem 12 positive CRT branches:", branch_counts)
    print("l=26, m=195 odd-t missing integer counts:", odd_t_gaps_26)


if __name__ == "__main__":
    target = Path(__file__).resolve().parent / "structural_specs.json"
    verify_and_export(target)

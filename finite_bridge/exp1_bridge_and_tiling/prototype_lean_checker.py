#!/usr/bin/env python3
"""Exact integer prototype of the Lean 4 kernel checker for IntermediateBridge.lean.

Verifies the 14-term direct-ediv Taylor enclosure and norm-contracting disk-rotation
mesh stepping at scale S = 10^15 on the 20-frequency certificate.
"""

from fractions import Fraction as Q
from math import factorial, isqrt

P = [
    (17, 10, 572308),
    (39, 10, 178702),
    (71, 12, 86029),
    (95, 12, 39024),
    (10, 1, 12819),
    (9, 4, 4749),
    (487, 40, 2953),
    (91, 40, 2523),
]
N = [
    (29, 20, 548036, -286731, 467042),
    (61, 20, 184604, 27664, 182519),
    (49, 10, 122721, 43583, 114721),
    (167, 24, 48436, 12507, 46793),
    (11, 20, 44672, 24695, 37225),
    (9, 1, 19866, 3447, 19564),
    (123, 40, 9329, 1078, 9266),
    (83, 12, 11988, 3963, 11314),
    (133, 12, 6101, -687, 6062),
    (361, 40, 2594, 319, 2574),
    (59, 12, 576, 191, 543),
    (517, 40, 1045, -1, 1044),
]

S = 10 ** 15
PI = 3141592653589793
M = 10 ** 6
a0 = 100925
t_num, t_den = 2241, 2500
D = 2048
W2_CAP = 229

# Check Taylor truncation bound at m = 14 on |x| <= 16/5:
assert Q(16, 5) ** 28 * S < factorial(28)
assert Q(16, 5) ** 29 * S < factorial(29)
assert (PI + 1) * 5 < 16 * S


def cos_poly_int(x: int, m: int = 14) -> int:
    total = 0
    for k in range(m):
        num = ((-1) ** k) * (x ** (2 * k)) * (S if k == 0 else 1)
        den = factorial(2 * k) * (1 if k == 0 else S ** (2 * k - 1))
        total += num // den
    return total


def sin_poly_int(x: int, m: int = 14) -> int:
    total = 0
    for k in range(m):
        num = ((-1) ** k) * (x ** (2 * k + 1))
        den = factorial(2 * k + 1) * (S ** (2 * k))
        total += num // den
    return total


def trig_iv(p: int, q: int):
    """Returns ((c_lo, c_hi), (s_lo, s_hi)) enclosing S*cos(pi*p/q), S*sin(pi*p/q).
    Error analysis:
      - p' = (p + q) % (2*q) - q in [-q, q], exact mod 2*q.
      - x = (PI * p') // q satisfies |x/S - pi*p'/q| <= 2/S.
      - |x/S| <= (PI + 1)/S < 16/5, so |cos(x/S) - cosPoly 14 (x/S)| < 1/S
        and |sin(x/S) - sinPoly 14 (x/S)| < 1/S.
      - 0 <= cosPoly 14 (x/S) * S - cos_poly_int(x) <= 14 (and similarly for sin).
      - Therefore cos_poly_int(x) - 3 <= S*cos(pi*p/q) <= cos_poly_int(x) + 17.
      We use symmetric +/- 20 around (c0 + 7, s0 + 7), or simply (c0 - 4, c0 + 18).
    """
    p_red = (p + q) % (2 * q) - q
    x = (PI * p_red) // q
    c0 = cos_poly_int(x, 14)
    s0 = sin_poly_int(x, 14)
    return (c0 - 4, c0 + 18), (s0 - 4, s0 + 18)


def quotient_iv(u, p: int, q: int):
    vals = [
        (v * S * q) // (b * p)
        for v in u
        for b in (PI, PI + 1)
    ]
    hi_vals = [
        -((-v * S * q) // (b * p))
        for v in u
        for b in (PI, PI + 1)
    ]
    return (min(vals), max(hi_vals))


def uniform_iv(p: int, q: int):
    c, s = trig_iv(p, q)
    return quotient_iv(s, p, q), quotient_iv((S - c[1], S - c[0]), p, q)


def step_rot_center(p: int, q: int):
    """Computes (wc, ws) with wc^2 + ws^2 <= S^2 and
    |wc - S*cos(pi*p/(q*D))| <= 25, |ws - S*sin(pi*p/(q*D))| <= 25.
    """
    c_iv, s_iv = trig_iv(p, q * D)
    # Subtract 3 from lower bound of wc (note wc > 0, ws >= 0 since 0 < p/(q*D) < 0.01)
    wc = c_iv[0] - 3
    ws = s_iv[0]
    assert wc > 0 and ws >= 0
    assert wc * wc + ws * ws <= S * S
    # Since c_iv[1] - c_iv[0] = 22, S*cos is in [c_iv[0], c_iv[0]+22], so |wc - S*cos| <= 25,
    # and |ws - S*sin| <= 22 <= 25.
    return wc, ws


# Precompute U and step centers for all 20 frequencies:
all_freqs = [(p, q, a, None) for p, q, a in P] + [(p, q, a, (r, v)) for p, q, a, r, v in N]
U_list = [uniform_iv(p, q) for p, q, _, _ in all_freqs]
W_list = [step_rot_center(p, q) for p, q, _, _ in all_freqs]

# At step i, let (c_i, s_i) be stepped via:
#   c_{i+1} = (c_i * wc - s_i * ws) // S
#   s_{i+1} = (c_i * ws + s_i * wc) // S
# With |wc - S*cos| <= 25 and |ws - S*sin| <= 25, ||w - w_exact||_2 <= 50 / S (since 25*sqrt(2) < 50).
# Truncation error of // S in two coordinates has Euclidean norm <= sqrt(2)/S < 2/S.
# Since wc^2 + ws^2 <= S^2 (||w||_2 <= 1), by induction on i:
#   ||(c_i/S, s_i/S) - (cos(i*alpha), sin(i*alpha))||_2 <= (52 * i) / S!
# Hence each coordinate is enclosed in [c_i - 52*i, c_i + 52*i] and [s_i - 52*i, s_i + 52*i]!

def mix_iv(u, v, a_num: int, b_den: int):
    lo = (u[0] * a_num + v[0] * (b_den - a_num)) // b_den
    hi = -((-u[1] * a_num - v[1] * (b_den - a_num)) // b_den)
    return (lo, hi)


states = [(S, 0) for _ in all_freqs]
min_F_scaled = None
max_Gt_scaled = None

for i in range(2 * D + 1):
    rad = 52 * i
    # Evaluate F_lower at i if i <= D:
    if i <= D:
        f_lo = a0 * S
        for idx, (p, q, a, phase) in enumerate(all_freqs):
            ci, _ = states[idx]
            c_lo, c_hi = ci - rad, ci + rad
            if phase is None:
                f_lo += a * c_lo
            else:
                f_lo -= a * c_hi
        if min_F_scaled is None or f_lo < min_F_scaled:
            min_F_scaled = f_lo

    # Evaluate G_t upper at i:
    g_hi = a0 * S
    for idx, (p, q, a, phase) in enumerate(all_freqs):
        ci, si = states[idx]
        c_iv = (ci - rad, ci + rad)
        s_iv = (si - rad, si + rad)
        ur, ui = U_list[idx]
        x_iv = mix_iv(ur, c_iv, t_num, t_den)
        y_iv = mix_iv(ui, s_iv, t_num, t_den)
        if phase is not None:
            r, v = phase
            g_hi -= min(r * x_iv[0], r * x_iv[1]) + min(v * y_iv[0], v * y_iv[1])
        else:
            max_x2 = max(x_iv[0] * x_iv[0], x_iv[1] * x_iv[1])
            max_y2 = max(y_iv[0] * y_iv[0], y_iv[1] * y_iv[1])
            g_hi += a * (isqrt(max_x2 + max_y2) + 1)
    if max_Gt_scaled is None or g_hi > max_Gt_scaled:
        max_Gt_scaled = g_hi

    # Advance states:
    states = [
        ((ci * wc - si * ws) // S, (ci * ws + si * wc) // S)
        for (ci, si), (wc, ws) in zip(states, W_list)
    ]

# Evaluate G_1(0) (at s = 1, mix is purely U_j!):
g1_hi = a0 * S
for idx, (p, q, a, phase) in enumerate(all_freqs):
    ur, ui = U_list[idx]
    if phase is not None:
        r, v = phase
        g1_hi -= min(r * ur[0], r * ur[1]) + min(v * ui[0], v * ui[1])
    else:
        max_x2 = max(ur[0] * ur[0], ur[1] * ur[1])
        max_y2 = max(ui[0] * ui[0], ui[1] * ui[1])
        g1_hi += a * (isqrt(max_x2 + max_y2) + 1)

Fmin = Q(min_F_scaled, M * S) - Q(W2_CAP, 8 * D * D)
Gmax = Q(max_Gt_scaled, M * S) + (1 - Q(t_num, t_den)) * Q(W2_CAP, 8 * D * D)
G1 = Q(g1_hi, M * S)
alpha_slope = Q(7396, 10000)

print(f"Fmin = {float(Fmin):.9f}")
print(f"Gmax = {float(Gmax):.9f}")
print(f"G1   = {float(G1):.9f}, -alpha*(1-t) = {float(-alpha_slope * (1 - Q(t_num, t_den))):.9f}")
assert Fmin > 0
assert Gmax < 0
assert G1 < -alpha_slope * (1 - Q(t_num, t_den))
print("ALL CHECKS PASSED WITH S = 10^15 AND NORM-CONTRACTING DISK STEPPING!")

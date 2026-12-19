#!/usr/bin/env python3
"""Standalone exact rational and integer-interval verifier for the optimized 20-frequency Fourier bridge.

Modeled directly on verify_eriksson.py using only the Python standard library (fractions, math)
with zero floating-point arithmetic. Run with Python 3.9+ and without -O.
"""

from fractions import Fraction as Q
from math import factorial, isqrt

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled (without -O).")

# Optimized 20-frequency rational-pi certificate (8 positive, 12 negative frequencies, <= 24 budget):
# Proves: n + 1 < (2241 / 5000) * k^2 + (17 / 10) * k = 0.4482 * k^2 + 1.7 * k for all integers k >= 1.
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

M = 10 ** 6
a0 = 100925
t = Q(2241, 2500)       # c_mid = t / 2 = 2241 / 5000 = 0.4482 < 0.4484
d_mid = Q(17, 10)       # d_mid = 1.7 < 2.0

assert len(P) + len(N) == 20 <= 24
W1 = Q(sum(a for p, q, a, *_ in P + N), M)
assert W1 == Q(1899075, M)
assert all(a > 0 for _, _, a in P)
assert all(a > 0 and r * r + v * v <= a * a for _, _, a, r, v in N)

# Closed integer interval enclosures in units of 1 / S (S = 10^18).
S = 10 ** 18
PI = 3141592653589793238


def atan_inv(x, J):
    return sum(Q((-1) ** i, (2 * i + 1) * x ** (2 * i + 1)) for i in range(J))


# Machin's identity pi = 16*atan(1/5) - 4*atan(1/239) and alternating series remainder.
assert PI < S * (16 * atan_inv(5, 16) - 4 * atan_inv(239, 17))
assert S * (16 * atan_inv(5, 17) - 4 * atan_inv(239, 16)) < PI + 1
assert Q(PI + 1, S) < Q(22, 7)

W2_CAP = 229
W2hi = sum(Q(a, M) * Q(22 * p, 7 * q) ** 2 for p, q, a, *_ in P + N)
assert W2hi < W2_CAP

# 45-term Taylor recurrence error verification for reduced argument |x/S| <= pi < 4.
err = total = Q(0)
for j in range(1, 45):
    err = err * Q(4, j) + 1
    total += err
assert 2 + total + S * Q(4 ** 45, factorial(45)) < 1000


def trig(p, q):
    """Certified enclosure of (cos(pi*p/q), sin(pi*p/q)) scaled by S."""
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
    """Divide scaled interval u by pi*p/q for p, q > 0."""
    return (
        min(v * S * q // (b * p) for v in u for b in (PI, PI + 1)),
        -min(-v * S * q // (b * p) for v in u for b in (PI, PI + 1)),
    )


def uniform(p, q):
    c, s = trig(p, q)
    return quotient(s, p, q), quotient((S - c[1], S - c[0]), p, q)


U = {(p, q): uniform(p, q) for p, q, *_ in P + N}


def mix(u, v, h):
    a, b = h.numerator, h.denominator
    return ((u[0] * a + v[0] * (b - a)) // b, -((-u[1] * a - v[1] * (b - a)) // b))


def G_upper(i, D, h):
    hi = a0 * S
    for p, q, a, *phase in P + N:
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
    return (
        a0 * S
        + sum(a * trig(p * i, q * D)[0][0] for p, q, a in P)
        - sum(a * trig(p * i, q * D)[0][1] for p, q, a, *_ in N)
    )


D = 2048
Fmin = Q(min(F_lower(i, D) for i in range(D + 1)), M * S) - Q(W2_CAP, 8 * D * D)
Gmax = Q(max(G_upper(i, D, t) for i in range(2 * D + 1)), M * S) + (1 - t) * Q(W2_CAP, 8 * D * D)
G1 = Q(G_upper(0, 1, Q(1)), M * S)

alpha_slope = Q(7396, 10000)
assert Fmin > Q(55, 1000000) and Gmax < -Q(55, 1000000)
assert G1 < -Q(76, 1000) and G1 < -alpha_slope * (1 - t)

print(
    "F lower, G_t upper, G_1 upper, outward in units 1e-9:",
    Fmin * 10 ** 9 // 1,
    -((-Gmax * 10 ** 9) // 1),
    -((-G1 * 10 ** 9) // 1),
)

# Elementary counting covers 1 <= k < 24: k*(k+1)/2 < (t/2)*k^2 + d_mid*k.
# For k >= 24, N = n + 1 >= (t/2)*24^2 + d_mid*24 = 258.1632 + 40.8 > 298.
k0 = 24
N_cut = 298
assert all(Q(k * (k + 1), 2) < (t / 2) * k * k + d_mid * k for k in range(1, k0))
assert (t / 2) * (k0 ** 2) + d_mid * k0 > N_cut
fk_bound = -alpha_slope * (2 * d_mid - t) + W1 - Q(a0, M) + Q(W2_CAP, 12 * N_cut * k0)
assert fk_bound < 0
print("Finite-k residual upper bound:", float(fk_bound))
print("Passed: phase disks, W1, W2, F, G_t, G_1, and finite constants for n + 1 < 0.4482*k^2 + 1.7*k (all k >= 1).")

# Endpoint checks for joining with large-n Laplace-Fourier-SDP bounds:
# 1) Baseline 64-leaf constant z = 0.432333 at recommended N_0 = 10^7 -> d_unif = 77 (vs 242 at N_0 = 10^8).
z_base = Q(432333, 10 ** 6)
assert (t / 2 - z_base) * 4721 + d_mid < 77
assert z_base * (4722 ** 2) + 77 * 4722 > 10 ** 7

# 2) Projected asymptotic constant z_proj = 0.427000 at recommended N_0 = 10^7 -> d_unif = 102 << 242.
z_proj = Q(427, 1000)
assert (t / 2 - z_proj) * 4721 + d_mid < 102
assert z_proj * (4722 ** 2) + 102 * 4722 > 10 ** 7
print("Both endpoints of the N_0 = 10^7 uniform bridge passed (+77k at 0.432333, +102k at 0.427000).")

# 3) Production 748-leaf constant z_prod = 422777 / 10^6 at N_0 = 10^7, K_join = 4722 -> d_unif = 122 (minimal integer).
z_prod = Q(422777, 10 ** 6)
assert (t / 2 - z_prod) * 4722 + d_mid == Q(121747406, 10 ** 6) <= 122
assert (t / 2 - z_prod) * 4722 + d_mid > 121
assert z_prod * (4723 ** 2) + 122 * 4723 == Q(10006977966433, 10 ** 6) >= 10 ** 7
# For d <= 121 the low join forces K <= 4692. The high join increases
# with K and d (for the admissible nonnegative d), and fails even there.
k_max_121 = (121 * 10**6 - 1_700_000) // 25_423
assert k_max_121 == 4692
k_high = k_max_121 + 1
assert z_prod * k_high**2 + 121 * k_high == Q(9879198919473, 10**6) < 10**7
print("Production join passes at K = 4722. The least integer d under both sufficient conditions is 122.")

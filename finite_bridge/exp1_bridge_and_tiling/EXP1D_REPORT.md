# Experiment 1D: Intermediate-Regime Fourier Bridge Optimization, Analytic Cutoff $N_0$ Trade-Off, and Structural Tiling Verification

## 1. Optimized All-$k \ge 1$ Rational-$\pi$ Intermediate Fourier Bridge

Using column-generation second-order cone programming (`cvxpy` + `CLARABEL`) over the 728-frequency rational-$\pi$ candidate pool $\{\pi p / q : q \in \{1, 2, 4, 6, 8, 10, 12, 20, 24, 40\},\; 0 < p/q \le 13\}$, we determined the exact global 1-leaf dual optimum of the midpoint-convexity proof architecture of `Referee-Adjudication.md` Appendix A:

- **Theoretical 1-Leaf SOCP Boundary:** Across all 728 candidate frequencies without phase-branching partitions, the 1-leaf feasibility margin $\varepsilon(c_{\mathrm{mid}})$ crosses zero at $c_{\mathrm{mid}} \approx 0.44810$ (consistent with the 209-leaf phase-branched continuous tree of Eriksson (Dec 10, 2026) reaching $0.4475$).
- **Certified 20-Frequency Integer Certificate (`optimized_fourier_bridge_cert.json` & `verify_intermediate_bridge.py`):**
  Pruning to $20 \le 24$ active nonzero frequencies ($8$ positive, $12$ negative, quantized in units of $M = 10^6$) and verifying on mesh $D = 2048$ via exact integer-interval arithmetic ($S = 10^{18}$, Machin's $\pi$ enclosure $3141592653589793238 < 10^{18}\pi < 3141592653589793239$, 45-term Taylor recurrence with $\pm 1000$ outward rounding, integer square-root upper bounds, and chord interpolation error $W_{2,\mathrm{cap}} / (8 D^2)$ with $W_{2,\mathrm{hi}} < 229$) proves the strictly sharper unconditional bound:
  $$n + 1 < \frac{2241}{5000} k^2 + \frac{17}{10} k = 0.4482\,k^2 + 1.7\,k \qquad \text{for all } k \ge 1,$$
  improving both the quadratic coefficient ($0.4482 < 0.4484$) and the linear coefficient ($1.7 < 2.0$) of the 17-frequency baseline ($n + 1 < 0.4484\,k^2 + 2\,k$).
- **Certified Integer Margins:**
  - $\min_{u \in [0, 1]} F_0(u) \ge +55{,}821 \times 10^{-9} > 5.5 \times 10^{-5} > 0$,
  - $\max_{y \in [0, 2]} G_t(y) \le -55{,}402 \times 10^{-9} < -5.5 \times 10^{-5} < 0$ at $t = \frac{2241}{2500}$,
  - $G_1(0) \le -0.076642913 < -\frac{7396}{10000}(1 - t)$,
  - Elementary counting $\frac{1}{2}k(k+1) < 0.4482\,k^2 + 1.7\,k$ holds for $1 \le k \le 23$; for $k \ge 24$, a hypothetical violation forces $N = n + 1 > 298$ and the finite-$k$ expectation residual satisfies
    $$-\frac{7396}{10000}\left(\frac{17}{5} - \frac{2241}{2500}\right) + \frac{1899075}{10^6} - \frac{100925}{10^6} + \frac{229}{12 \cdot 298 \cdot 24} \le -0.050844 < 0.$$
- **Lean 4 Formalization Note for Phase 3B:**
  1. Using step-rotation recurrence $z_{i+1} = z_i \cdot e^{i\pi p / (q D)}$ over $0 \le i \le 2D = 4096$ requires only $20$ calls to the 45-term Taylor enclosure (accumulating $< 10^{-14}$ rounding error against $> 5.5 \times 10^{-5}$ certified slack).
  2. The midpoint target-integral discrepancy admits an elementary closed-form geometric telescoping identity avoiding integration theory:
     $$U_j = \frac{e^{i\theta_j} - 1}{i\theta_j} = \frac{\sin(\theta_j / (2N))}{\theta_j / (2N)} \cdot \frac{1}{N}\sum_{r=0}^{N-1} e^{i\theta_j (r + 1/2)/N},$$
     so $|M_j - U_j| = \left(1 - \frac{\sin(\theta_j/(2N))}{\theta_j/(2N)}\right)|M_j| \le \frac{\theta_j^2}{24 N^2}$ follows directly from $\sin x \ge x - x^3/6$ for $x > 0$.

---

The trade-off table below records the earlier exploratory coefficients. The final production bridge uses $0.422777$, $K=4722$ and $d=122$ as verified by `verify_intermediate_bridge.py`.

## 2. Joint Analytic Cutoff $N_0$ vs. $O(1/n)$ Error Budget Trade-Off (`n0_cutoff_tradeoff.json`)

Auditing `ZCompat.lean` lines 3550–6050 confirms that `taylor_track` and `rho_track` already hold for all $n \ge 10^6$, while $n \ge N_0$ enters only in `rhoN_pow_n1_near_ebase`, `S0_laplace_bound`, `geomSum_laplace_approx`, `env_one_step`, and `rho_mul_funcE_le_one`. Evaluating the exact rational error formulas and leaf ratios across all 64 baseline leaves (`R_max <= 48`, `K_grid = 16`) yields:

| Cutoff $N_0$ | $\varepsilon_{S_0}$ (cert) | $\varepsilon_{S_n,I_a}$ (cert) | $\Delta c_{\mathrm{new}}$ vs. $10^8$ | Anchor Slack | $d_{\mathrm{unif}}$ ($c_{\mathrm{new}}=0.432333$) | $d_{\mathrm{unif}}$ ($c_{\mathrm{new}}=0.429$) | $d_{\mathrm{unif}}$ ($c_{\mathrm{new}}=0.427$) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| $100{,}000{,}000$ | $1.0\times 10^{-6}$ | $2.0\times 10^{-6}$ | $+0.000000000$ | $+238.9\text{ ppm}$ | $239$ ($K=14{,}935$) | $289$ ($K=14{,}935$) | $319$ ($K=14{,}935$) |
| $50{,}000{,}000$ | $1.0\times 10^{-6}$ | $2.0\times 10^{-6}$ | $+0.000000000$ | $+238.7\text{ ppm}$ | $170$ ($K=10{,}560$) | $205$ ($K=10{,}560$) | $226$ ($K=10{,}560$) |
| $25{,}000{,}000$ | $1.0\times 10^{-6}$ | $2.0\times 10^{-6}$ | $+0.000000000$ | $+238.3\text{ ppm}$ | $121$ ($K=7{,}466$) | $146$ ($K=7{,}466$) | $160$ ($K=7{,}467$) |
| $20{,}000{,}000$ | $1.0\times 10^{-6}$ | $2.0\times 10^{-6}$ | $+0.000000000$ | $+238.2\text{ ppm}$ | $108$ ($K=6{,}678$) | $130$ ($K=6{,}679$) | $144$ ($K=6{,}678$) |
| **$10{,}000{,}000$** | **$1.0\times 10^{-6}$** | **$2.0\times 10^{-6}$** | **$+0.000000000$** | **$+237.2\text{ ppm}$** | **$77$ ($K=4{,}722$)** | **$93$ ($K=4{,}721$)** | **$102$ ($K=4{,}722$)** |
| $5{,}000{,}000$ | $1.0\times 10^{-6}$ | $2.1\times 10^{-6}$ | $+0.000000278$ | $+235.4\text{ ppm}$ | $55$ ($K=3{,}338$) | $66$ ($K=3{,}338$) | $73$ ($K=3{,}338$) |
| $2{,}500{,}000$ | $1.0\times 10^{-6}$ | $3.2\times 10^{-6}$ | $+0.000003335$ | $+231.7\text{ ppm}$ | $40$ ($K=2{,}359$) | $47$ ($K=2{,}360$) | $52$ ($K=2{,}360$) |

**Recommendation for Phase 2 (`recommended_N0 = 10000000`):** Setting $N_0 = 10^7$ requires **zero widening** of the baseline leaf $O(1/n)$ allowances ($\varepsilon_{S_0} = 10^{-6}$ and $\varepsilon_{S_n,I_a} = 2\times 10^{-6}$ continue to hold rigorously at $n \ge 10^7$, incurring $\Delta c_{\mathrm{new}} = 0$), while cutting $d_{\mathrm{unif}}$ to $102 \ll 242$ even for an aggressive asymptotic constant $c_{\mathrm{new}} = 0.427$ (and $77$ at $0.432333$).

---

## 3. Structural 4-Segment Tiling, Four-Segment Optimality, and CRT Overflow (`structural_specs.json`)

Kohonen uses three segment types with period $t^2$ and size $42t+7$. The placements here use period $t(t-1)$ and four segment types. The general construction in Theorem 11 uses $a=2s+(s+1)v$. Its continuous maximum is $24/83$ at $(5,33/2)$ and the discrete maximum is $85/294$ at $(5,17)$. These differ by $1/24402$. The structural regression reads the formulas in both manuscripts.

All five discrete verification suites are exported in `structural_specs.json` and deterministically checked in `verify_structural_specs.py`:

1. **Relaxed-Union Counterexample (`TileCheck`):** At $t = 4, m = 4$ ($U = 12, mU = 48$), $I = J = \{0\}, K = \{1\}, L = \{2\}$ gives `fourSegBasis` $= \{0, 1, 2, 3, 4, 8, 12, 17, 22, 24, 27, 30, 33\}$, satisfies the relaxed union condition at $x = 3$ ($2 \in J+L$, $3 \in K+L$), fails the exact same-pair condition at $x = 3$, and omits $\{40, 43\} \subset [0, 47]$.
2. **Verified Same-Pair 4-Segment Placements (`fourSegBasis_covers`):**
   - $\ell = 26, m = 195$ ($195 / 26^2 = 15 / 52 \approx 0.288462$):
     $$I = \{0, 4, 58, 59, 60, 61, 62\},\quad J = \{0, 1, 2, 3\},\quad K = \{116, 120, 124, 128, 132\},\quad L = \{8, 13, 18, 23, 28, 33, 38, 43, 48, 53\}.$$
     All four sets are nonempty ($7 + 4 + 5 + 10 = 26$), every $x \in [0, 195)$ satisfies the exact same-pair premise, all tested even $t \in [4, 24]$ exhibit zero missing integers in $[0, 195 t(t-1))$, and odd $t \in \{3, 5, 7, 9, 11\}$ miss $(108, 365, 770, 1323, 2024)$ integers respectively due to parity collapse in $K + L$ ($\gcd(t+1, t-1) = 2$).
   - $\ell = 42, m = 510$ ($510 / 42^2 = 85 / 294 \approx 0.289116$, four-segment family at $s = 5, v = 17$):
     $$I = \{0, 5, 112, 117, 122, 127, 132, 137\},\quad J = \{0..4\} \cup \{367..372\},\quad K = \{10 + 6j : 0 \le j < 17\},\quad L = \{224..229\}.$$
     Satisfies the exact same-pair premise across $[0, 510)$ with zero missing integers for all even $t \ge 4$.
3. **Mixed-Pair Covering Theorem (`MixedTile`):** Verified for all even $t \in [4, 40]$ and all $0 \le r < t(t-1)$, together with a minimal strict-separation placement ($m = 4, I = \{0\}, J = \{0, 2\}, K = \{1\}, L = \{1\}$) failing same-pair at $x = 3$ while satisfying $2 \in K+L, 3 \in J+K, 3 \in J+L$ and covering $[0, 4 t(t-1))$ for all even $t \ge 4$.
4. **Four-Segment $s = 5$ Algebraic and Discrete Optimality:** Certified via exact polynomial sum-of-squares identities over $\mathbb{N}^2$:
   - $2(s+1)^2 (4s + v + 5)^2 - (7s^2 + 13s + 9)(4v(s+1) + 2s^2 + 10s + 2) = 2\big((s+1)v - (3s^2 + 4s + 4)\big)^2 \ge 0$,
   - $24(7s^2 + 13s + 9) - 83 \cdot 2(s+1)^2 = 2(s - 5)^2 \ge 0$,
   - For $s \ne 5$, $85(7s^2 + 13s + 9) - 294 \cdot 2(s+1)^2 = 7s^2 - 71s + 177 > 0$; for $s = 5$, $85(v + 25)^2 - 294(24v + 102) = (v - 17)(85v - 1361) \ge 0$ for all $v \in \mathbb{N}$ with equality uniquely at $(s, v) = (5, 17)$.
5. **Finite CRT Frobenius Overflow Counterexamples ($r = 8, 9$) with Instantaneous Bézout Certificates:**
   - $r = 8$: $t = 44018, U = 1937540306, p = 43961, q = 43963, L_p = 44176, L_q = 44174, y = pq - p - q = 1932569519 < U$. Bézout identity $43961 \cdot 21981 - 43963 \cdot 21980 = 1$ forces $i \equiv 43962 \pmod{43963}$ for $y$ ($43962 p > y$) and $i \equiv 42477 \pmod{43963}$ for $y + U$, yielding exactly two $\mathbb{N}^2$ solutions $(42477, 45556)$ ($j \ge L_q$) and $(86440, 1595)$ ($i \ge L_p$).
   - $r = 9$: $t = 30344, U = 920727992, p = 30279, q = 30289, L_p = 30510, L_q = 30500, y = 917060063 < U$. Bézout identity $30279 \cdot 27260 - 30289 \cdot 27251 = 1$ forces $i \equiv 30288 \pmod{30289}$ for $y$ ($30288 p > y$) and $i \equiv 29991 \pmod{30289}$ for $y + U$, yielding exactly two $\mathbb{N}^2$ solutions $(29991, 30694)$ ($j \ge L_q$) and $(60280, 415)$ ($i \ge L_p$).

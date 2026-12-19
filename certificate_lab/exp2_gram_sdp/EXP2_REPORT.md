# Systematic Positive-Semidefinite Gram-Matrix Dual Lifting and Zero-Pivot-Safe Exact Congruence Factorization for Erdős Problem #791

## Abstract

We develop and benchmark a hierarchy of Positive-Semidefinite (PSD) Gram-matrix dual relaxations for the asymptotic upper bound $\lambda^* = \limsup_{k \to \infty} F(k)/k^2$ in Erdős Problem #791 (finite additive $2$-bases covering $\{0, 1, \dots, n\}$), coupled with an unconditionally exact rational/integer Sum-of-Squares (SOS) congruence factorizer via full-diagonal-pivoted $L D L^T$ elimination. Evaluated on the Period-6 ($P = 6$, $R = 36$, $\alpha_6 = \pi/3$, primary Laplace decay $\gamma = 1/2$) Laplace–Fourier architecture across both Zaretsky's 64-leaf Pythagorean dual-cone partition and adaptively refined 128-, 256-, and 512-leaf Pythagorean partitions, systematic PSD Gram-matrix dual lifting reduces the rigorously certified continuous asymptotic bound from the $64$-leaf bottleneck estimate $\approx 0.432332159$ (certified coefficient $0.432333$, asymptotic estimate $0.432326065$) to the following experimental result.

$$\lambda^* \le 0.429504753 \qquad (\text{raw interior-point SDP optimum } 0.429489159),$$

a reduction of **$2{,}827\text{ ppm}$** ($\Delta \lambda = -0.0028274$, equivalently raising the reciprocal lower bound $\gamma^* = \liminf_{n \to \infty} g(n)^2 / n = 1/\lambda^*$ from $2.313032$ to **$2.328263$**). Across **$5{,}733$** floating-point SDP dual blocks ($2 \times 2$, $3 \times 3$, $4 \times 4$, and $38 \times 38$) extracted from `CLARABEL` certificates—including **$178$ nonzero rank-deficient or zero-leading-minor blocks** where classical leading Sylvester minor tests fail—our pivoted rational $L D L^T$ congruence factorizer achieves a **$100.0\%$ ($5{,}733 / 5{,}733$) exact integer verification rate**.

---

## 1. Mathematical Formulation of PSD Gram-Matrix Dual Hierarchies

Let $A \subseteq \{0, 1, \dots, n\}$ be a duplicate-free additive $2$-basis for $\{0, \dots, n\}$ with cardinality $k = |A|$. Define the diagonal indicator $d_m \in \{0, 1\}$ for $m \le n$ ($d_m = 1 \iff \exists a \in A,\, 2a = m$, so $\sum_{m=0}^n d_m \le k$) and the nonnegative representation surplus

$$\nu_m = \#\{(a, b) \in A^2 : a + b = m\} + d_m \mathbf{1}_{m \le n} - 2 \mathbf{1}_{m \le n} \ge 0 \qquad (0 \le m \le 2n),$$

which satisfies $\sum_{m=0}^{2n} \nu_m \le k^2 + k - 2n$ identically across all frequencies and decay rates. For any Laplace decay rate $\gamma_\ell \ge 0$, put $\rho_{n,\ell} = e^{-\gamma_\ell / n} + O(n^{-2})$, $\zeta_n = e^{i \alpha_6 / n}$ with $\alpha_6 = \pi / 3$, $z_{\ell, r} = \rho_{n,\ell} \zeta_n^r$, and define the tilted exponential sums

$$L_r(\rho_{n,\ell}) = \sum_{a \in A} z_{\ell, r}^a = \sum_{a \in A} \rho_{n,\ell}^a e^{i r \theta_a}, \qquad \theta_a = \alpha_6 \frac{a}{n} \in \left[0, \frac{\pi}{3}\right].$$

We maintain a strict algebraic separation between the Hermitian modulus square $|L_r(\rho)|^2$ (governed by difference pairs $a - b$) and the complex convolution square $L_r(\rho)^2$ (governed by sumset pairs $a + b$):

1. **Difference-Kernel Positivity ($|L_r(\rho)|^2$):** For any real cosine polynomial $K^{(\ell)}(\theta) = w_0^{(\ell)} + \sum_{r=1}^R 2(w_r^{(\ell)+} - w_r^{(\ell)-}) \cos(r\theta) \ge 0$ on $\theta \in [0, \pi/3]$, pointwise positivity of $\rho_{n,\ell}^{a+b} > 0$ yields
   $$0 \le \sum_{a, b \in A} \rho_{n,\ell}^{a+b} K^{(\ell)}(\theta_{|a-b|}) = w_0^{(\ell)} L_0(\rho_{n,\ell})^2 + \sum_{r=1}^R 2\big(w_r^{(\ell)+} - w_r^{(\ell)-}\big) |L_r(\rho_{n,\ell})|^2.$$
2. **Sumset Convolution Identity ($L_r(\rho)^2$):** Expanding $L_r(\rho_{n,\ell})^2$ over $m = a + b \in \{0, \dots, 2n\}$ yields
   $$L_r(\rho_{n,\ell})^2 = 2 \sum_{m=0}^n z_{\ell, r}^m + \sum_{m=0}^{2n} \nu_m z_{\ell, r}^m - \sum_{m=0}^n d_m z_{\ell, r}^m, \qquad \frac{1}{n} \sum_{m=0}^n z_{\ell, r}^m \xrightarrow{n \to \infty} I_r(\gamma_\ell) = \int_0^1 e^{(-\gamma_\ell + i r \pi / 3) x} \, dx.$$
3. **Pythagorean Dual-Cone Phase Retention for $+2 w_r^+ |L_r(\rho)|^2$:** Whenever $L_r(\rho)^2$ lies in a convex sector spanned by rational Pythagorean unit vectors $e_1 = (x_1/d_1, y_1/d_1)$ and $e_2 = (x_2/d_2, y_2/d_2)$ ($x_j^2 + y_j^2 = d_j^2$), any dual vector $a_r \in \mathbb{R}^2$ satisfying $a_r \cdot e_1 \ge 2 w_r^+$ and $a_r \cdot e_2 \ge 2 w_r^+$ bounds $2 w_r^+ |L_r(\rho)|^2 = 2 w_r^+ |L_r(\rho)^2| \le \langle a_r, L_r(\rho)^2 \rangle$ with full phase retention.

### 1.1 Hierarchy of Outer-Product Moment and Inner Measure Gram Liftings

In the unlifted LP/SOCP formulation (`socp_0psd`), negative kernel terms $-2 w_r^- |L_r(\rho)|^2$ are bounded via $2 \times 2$ second-order cones $\sqrt{u_r^2 + v_r^2} \le 2 w_r^-$, equivalent to $2 \times 2$ PSD blocks on $[\Re L_r(\rho), \Im L_r(\rho)]^T$. Whenever optimal $(u_r, v_r)$ lies strictly inside the disk of radius $2 w_r^-$, the positive-definite slack of $\begin{pmatrix} 2 w_r^- - u_r & -v_r \\ -v_r & 2 w_r^- + u_r \end{pmatrix}$ is discarded. We lift this $2 \times 2$ relaxation along four levels:

- **Level (a) — $3 \times 3$ Outer-Product Moment Blocks (`all_psd3_L0`):** On $v_r = [L_0(\rho), \Re L_r(\rho), \Im L_r(\rho)]^T$, requiring
  $$Q_r^{(3)} = \begin{pmatrix} s_r & \frac{1}{2} p_r & \frac{1}{2} q_r \\ \frac{1}{2} p_r & 2 w_r^- - u_r & -v_r \\ \frac{1}{2} q_r & -v_r & 2 w_r^- + u_r \end{pmatrix} \succeq 0 \qquad (r = 1, \dots, R)$$
  yields $-2 w_r^- |L_r(\rho)|^2 \le s_r L_0(\rho)^2 + L_0(\rho)(p_r \Re L_r(\rho) + q_r \Im L_r(\rho)) - \langle (u_r, v_r), L_r(\rho)^2 \rangle$. Because $\theta_a \in [0, \pi/3]$ spans only one-sixth of the unit circle, $W(\theta) = \sum_{r=1}^R (p_r \cos r\theta + q_r \sin r\theta)$ can have a negative upper bound $W_{\max}$. The effective constant $w_{0,\text{eff}}=w_0+\sum_{r=1}^R s_r+W_{\max}$ decreases precisely when $W_{\max}<-\sum_{r=1}^R s_r$. In the subsequent 748-leaf production certificate this happens on 165 of the 171 PSD leaves.

- **Level (b) — $4 \times 4$ Outer-Product Moment Blocks (`all_psd4_k_L0`) and Chordal Arrow-Head Equivalence:** Coupling unweighted cardinality $k = |A|$ with tilted mass $L_0(\rho)$ in a $(2 + 2R) \times (2 + 2R)$ arrow-head PSD matrix on $[k, L_0(\rho), \Re L_1(\rho), \Im L_1(\rho), \dots, \Re L_R(\rho), \Im L_R(\rho)]^T$ (with zero $(r_1, r_2)$ cross-harmonic blocks for $r_1 \neq r_2$, since $(\Re L_{r_1})(\Re L_{r_2})$ is not a function of $a \pm b$) defines a chordal sparsity graph whose maximal cliques are the $R$ cliques of size $4$. By the Grone–Johnson–Sá–Wolkowicz chordal PSD decomposition theorem, this arrow-head matrix is PSD if and only if it decomposes into $R$ $4 \times 4$ PSD blocks $Q_r^{(4)} \succeq 0$ on $V_r = [k, L_0(\rho), \Re L_r(\rho), \Im L_r(\rho)]^T$.

- **Proposition 1 (Single-Tilt Primal Collinearity Invariance):** *At any single Laplace tilt $\gamma > 0$ without untitled or squared-tilt coupling, the optimal asymptotic value $\lambda^*$ of the $4 \times 4$ outer-product relaxation `all_psd4_k_L0` equals that of the $3 \times 3$ relaxation `all_psd3_L0`.*
  *Proof Sketch:* In `all_psd4_k_L0`, both the $k$-multiplied single-element functional $k \sum_{a \in A} \rho_n^a (2C + \tilde{W}_1(\theta_a))$ and the $L_0$-multiplied functional $L_0(\rho) \sum_{a \in A} \rho_n^a W_L(\theta_a)$ integrate exclusively against the tilted measure $d\tilde{\mu}_1(x) = e^{-\gamma x} d\mu(x)$. For any optimal primal measure $\tilde{\mu}_1^*$ of `all_psd3_L0`, defining the probability measure $d\mu_0(x) = \alpha e^{+\gamma x} d\tilde{\mu}_1^*(x)$ with $\alpha = (\int_0^1 e^{+\gamma y} d\tilde{\mu}_1^*(y))^{-1}$ satisfies $\int_0^1 d\mu_0 = 1$ and $e^{-\gamma x} d\mu_0(x) = \alpha d\tilde{\mu}_1^*(x)$, making the first two rows of every $4 \times 4$ primal moment matrix collinear (rank $1$) even when $\alpha \neq 1$. $\square$

- **Level (c) — Coupled Multi-Tilt $(0, \gamma)$, $(\gamma, 2\gamma)$, and $(0, \gamma, 2\gamma)$ Single-Variable Measure Gram + Outer Moment Hierarchies:**
  To break single-tilt primal collinearity and enforce $d\tilde{\mu}_1(x) = e^{-\gamma x} d\mu_0(x)$ with $\int_0^1 d\mu_0(x) = 1$, we introduce **True Single-Variable Measure Gram-Matrix Blocks** $\mathrm{tr}(Q_{\text{in}} M_{\text{in}}) \ge 0$ on $\phi_r(a; \rho) = [1, \Re z_r^a, \Im z_r^a]^T$:
  $$0 \le k \sum_{a \in A} \phi_r(a; \rho)^T Q_{\text{in}, r} \phi_r(a; \rho) = q_{00,r} k^2 + 2 k \big(q_{01,r} \Re L_r(\rho) + q_{02,r} \Im L_r(\rho)\big) + \frac{q_{11,r} + q_{22,r}}{2} k L_0(\rho^2) + \frac{q_{11,r} - q_{22,r}}{2} k \Re L_{2r}(\rho^2) + q_{12,r} k \Im L_{2r}(\rho^2).$$
  - **Coupled Two-Tilt $(0, \gamma)$ (`coupled_2tilt_0_lam_exact_gram` and `coupled_2tilt_0_lam_full`):** Pairs untitled $\rho_0 = 1$ ($\gamma_0 = 0$, where $|z_{0,r}^a|^2 = 1$ and $L_0(1) = k$ identically, charging $w_0^{(0)} k^2$ directly without convolution inflation, and where $I_r(0) = 0$ vanishes identically for all $r \in 6\mathbb{Z}$) with $\rho_1 = \rho_n$ ($\gamma_1 = 1/2$). In `coupled_2tilt_0_lam_exact_gram`, all linear harmonic terms $k \Re L_s(1), k \Im L_s(1)$ cancel *identically to zero* between the $3 \times 3$ Measure Gram blocks $Q_{\text{in}, r}^{(0)} \succeq 0$ and the $3 \times 3$ Outer Moment blocks on $[k, \Re L_s(1), \Im L_s(1)]^T$ with zero $W_{\max}$ loss; in `coupled_2tilt_0_lam_full`, they combine further with $k \sum_{a \in A} (W_0(\theta_a) + \rho_n^a W_1(\theta_a)) \le W_{k,\max} k^2$ on $\theta_a \in [0, \pi/3]$, while sharing a single joint convolution surplus envelope over $\nu_m \ge 0$.
  - **Coupled Two-Tilt $(\gamma, 2\gamma)$ (`coupled_2tilt_lam_2lam_gram` and $38 \times 38$ `coupled_2tilt_lam_2lam_multigram`):** Couples $\gamma_1 = 1/2$ with squared decay $\gamma_2 = 1$ ($\rho_2 = \rho_n^2$) via $2 \times 2$ $[1, \rho_n^a]^T$ and $3 \times 3$ $[1, \Re z_r^a, \Im z_r^a]^T$ Measure Gram blocks (and, in `multigram`, the full $38 \times 38$ multi-harmonic Measure Gram block on $[1, \rho_n^a, \{\rho_n^a \cos r\theta_a, \rho_n^a \sin r\theta_a\}_{r=1}^{18}]^T$ generating all frequencies $|r_1 \pm r_2| \le 36$ at decay $\rho_n^2$) cancelled against $4 \times 4$ Outer Moment blocks at both tilts.
  - **Coupled Three-Tilt $(0, \gamma, 2\gamma)$ (`coupled_3tilt_0_lam_2lam`):** Combines all three tilts $\{0, 1/2, 1\}$ with both Measure Gram and Outer Moment Gram blocks.

### 1.2 Charnes–Cooper Conic Normalization & Rigorous Continuum Outward Certification

Because all dual constraints are $1$-homogeneous cones, normalizing the denominator $B_{\text{eff}} = 1$ transforms minimizing the exact linear-fractional ratio $\lambda = A_{\text{num}} / B_{\text{eff}}$ into a single convex conic SDP solved via `CLARABEL`. Every solution is subsequently certified on the continuum $[0, 1]$ and $[0, 2]$ independently of the optimization mesh:
1. Every PSD dual block $Q$ is shifted inward by $\max(0, -\lambda_{\min}(Q))$ so all matrix inequalities hold strictly in $\mathbb{S}_+^d$.
2. Every continuous functional inequality ($K^{(\ell)}(x) \ge 0$ on $[0, 1]$, $W_L^{(\ell)}(x) \le W_{L,\max}^{(\ell)}$ on $[0, 1]$, $W_{\text{joint}}(x) \le W_{k,\max}$ on $[0, 1]$, and $G_{\text{env}}(x) \le M$ on $[0, 2]$) is evaluated on a fine mesh of $N_1 = 25{,}000$ ($[0, 1]$) and $N_2 = 50{,}000$ ($[0, 2]$) subintervals ($h = 4 \times 10^{-5}$) and shifted outward by the analytic second-derivative interpolation bound $\frac{h^2}{8} \|f''\|_\infty$, using $|(e^{-\gamma x}\Re(z e^{i\omega x}))''| \le (\gamma^2 + \omega^2)|z|$. Thus every reported `CERT_LAMBDA` is a provably valid continuous asymptotic upper bound.

---

## 2. Comprehensive Benchmark Results (64 to 512 Leaves)

### 2.1 Declarative `cvxpy` + `CLARABEL` Cross-Verification

Table 1 confirms exact agreement (within $1.7 \times 10^{-8}$ to $3.5 \times 10^{-7}$) between the declarative `cvxpy` + `CLARABEL` implementation (`Ng = 360`) and the `ZeroCone`-minimized 3-pass Remez `clarabel` engine across single-tilt and coupled two-tilt hierarchies.

| Leaf | SDP Hierarchy | `cvxpy` + `CLARABEL` ($N_g=360$) | 3-Pass Remez Raw $\lambda$ | Rigorous Continuum $\lambda_{\text{cert}}$ | $|\Delta_{\text{cvxpy - remez}}|$ |
|---:|---|---:|---:|---:|---:|
| 57 | `socp_0psd` | `0.432329827` | `0.432330172` | `0.432334339` | $3.45 \times 10^{-7}$ |
| 12 | `all_psd3_L0` | `0.425322798` | `0.425322877` | `0.425334097` | $7.88 \times 10^{-8}$ |
| 57 | `all_psd4_k_L0` | `0.431871123` | `0.431871057` | `0.431880981` | $6.58 \times 10^{-8}$ |
| 56 | `coupled_2tilt_0_lam_full` | `0.431370443` | `0.431370516` | `0.431373616` | $7.22 \times 10^{-8}$ |
| 57 | `coupled_2tilt_0_lam_full` | `0.431256078` | `0.431255924` | `0.431270555` | $1.55 \times 10^{-7}$ |
| 57 | `coupled_2tilt_lam_2lam_gram` | `0.431867475` | `0.431867458` | `0.431877439` | $1.71 \times 10^{-8}$ |

### 2.2 Full Hierarchy Comparison on Zaretsky's 64-Leaf Tree

Table 2 summarizes all tested hierarchies across Zaretsky's exact 64-leaf Pythagorean cone partition.

| Hierarchy | Active PSD Leaves | Rigorous $\lambda_{\text{cert}}$ | Raw SDP $\lambda_{\text{raw}}$ | Bottleneck Leaf | Change vs 64-leaf estimate (`0.432332`) |
|---|---:|---:|---:|---:|---:|
| Zaretsky 64-leaf estimate (`ZCompat.lean`, $n \ge 10^8$) | 2 / 64 | `0.432332159` | `0.432326065` | Leaf 57 | Baseline |
| `socp_0psd` ($2 \times 2$ SOCP only) | 0 / 64 | `0.432334339` | `0.432330172` | Leaf 57 | $+2.2\text{ ppm}$ |
| `hybrid_2psd_12_57` (optimal $3 \times 3$ on L12, L57) | 2 / 64 | `0.431980106` | `0.431953506` | Leaf 15 | $-352.1\text{ ppm}$ |
| `all_psd3_L0` ($3 \times 3$ $[L_0, \Re L_r, \Im L_r]$) | 64 / 64 | `0.431976305` | `0.431972869` | Leaf 56 | $-355.9\text{ ppm}$ |
| `all_psd4_k_L0` ($4 \times 4$ $[k, L_0, \Re L_r, \Im L_r]$) | 64 / 64 | `0.431975855` | `0.431972682` | Leaf 56 | $-356.3\text{ ppm}$ |
| `coupled_2tilt_lam_2lam_multigram` ($38 \times 38$ inner) | 64 / 64 | `0.431976305` | `0.431972869` | Leaf 56 | $-355.9\text{ ppm}$ |
| `coupled_2tilt_lam_2lam_gram` ($3 \times 3$ inner + $4 \times 4$ outer) | 64 / 64 | `0.431973233` | `0.431970957` | Leaf 56 | $-358.9\text{ ppm}$ |
| `coupled_2tilt_0_lam_exact_gram` (exact cancel, zero $W_{\max}$) | 64 / 64 | **`0.431897409`** | **`0.431871013`** | Leaf 15 | **`-434.8 ppm`** |
| `coupled_2tilt_0_lam_full` (inner + outer + joint $W$) | 64 / 64 | **`0.431897413`** | **`0.431871021`** | Leaf 15 | **`-434.7 ppm`** |
| `coupled_3tilt_0_lam_2lam` ($\gamma \in \{0, 0.5, 1.0\}$) | 64 / 64 | **`0.431897418`** | **`0.431871016`** | Leaf 15 | **`-434.7 ppm`** |

**Per-Leaf Mechanism Analysis on the 64-Leaf Partition:**
- **Leaf 12:** Drops by **`-6,959 ppm`** under single-tilt $3 \times 3$ PSD lifting (`0.432293` $\to$ `0.425334`), proving that Zaretsky's published certificate (`Wmax = -0.264079`) captured the giant Schur-complement effect on Leaf 12 while leaving Leaf 57 (`Wmax = -0.000878`) and the remaining 62 leaves nearly unoptimized.
- **Leaf 57 (Zaretsky's global bottleneck):** Drops by **`-453 ppm`** under `all_psd3_L0` (`0.432334` $\to$ `0.431881`), by **`-902 ppm`** under `coupled_2tilt_0_lam_exact_gram` (`0.431432`), by **`-1,064 ppm`** under `coupled_2tilt_0_lam_full` (`0.431271`), and by **`-1,156 ppm`** under `coupled_3tilt_0_lam_2lam` (`0.431178`).
- **Leaf 56 (`all_psd3_L0`'s global bottleneck):** Unimproved by any single-tilt PSD block (`0.431976` in both `socp_0psd` and `all_psd3_L0` because its $r=6$ and $r=18$ cones span full $90^\circ$ quadrants), yet drops by **`-407 ppm`** (`0.431570`) under pure exact-cancellation `coupled_2tilt_0_lam_exact_gram` and by **`-603 ppm`** (`0.431374`) under `coupled_2tilt_0_lam_full`!

### 2.3 Scaling Across Adaptively Split Pythagorean Cone Trees (64, 128, 256, 512 Leaves)

Using exact stereographic rational Pythagorean cone bisectors ($x_m = q^2 - p^2,\, y_m = 2pq,\, d_m = q^2 + p^2 \implies x_m^2 + y_m^2 = d_m^2$, requiring zero square roots in Lean) and rotated 4-quadrant splits (`SPLIT4_ROT_CONES`, opening $r = 30$ and $r = 24$ where needed), Table 3 reports the rigorous continuum certified bounds $\lambda_{\text{cert}}$ across $64$, $128$, $256$, and $512$ leaves.

| SDP Hierarchy | 64 Leaves $\lambda_{\text{cert}}$ | 128 Leaves $\lambda_{\text{cert}}$ | 256 Leaves $\lambda_{\text{cert}}$ | 512 Leaves $\lambda_{\text{cert}}$ | 512 Leaves Raw $\lambda_{\text{raw}}$ |
|---|---:|---:|---:|---:|---:|
| `socp_0psd` ($0$ PSD leaves) | `0.432334339` | `0.432292827` | `0.432292827` | `0.432292827` | `0.432285899` |
| `all_psd3_L0` ($3 \times 3$ outer) | `0.431976305` | `0.430481853` | `0.429509471` | `0.429504991` | `0.429489242` |
| `all_psd4_k_L0` ($4 \times 4$ outer) | `0.431975855` | `0.430480872` | `0.429509471` | **`0.429504753`** | **`0.429489159`** |
| `coupled_2tilt_lam_2lam_gram` | `0.431973233` | `0.430472479` | `0.429509471` | `0.429504809` | `0.429489301` |
| `coupled_2tilt_0_lam_exact_gram` | **`0.431897409`** | `0.430053467` | `0.429509471` | `0.429504816` | `0.429489242` |
| `coupled_2tilt_0_lam_full` | `0.431897413` | **`0.430053449`** | `0.429509471` | `0.429504872` | `0.429489275` |
| `coupled_3tilt_0_lam_2lam` | `0.431897418` | `0.430053467` | `0.429509471` | `0.429504816` | `0.429489367` |

**Three Structural Regimes Revealed by Table 3:**
1. **Unlifted SOCP Stagnation (`0.432293` ceiling):** Without PSD blocks, adaptive cone refinement from $64$ to $512$ leaves stagnates permanently at `0.432292827` because first-harmonic phase slack on `leaf_12`-type sectors cannot be substituted by higher-harmonic $L_r^2$ sector cuts.
2. **Coarse-to-Medium Tree Regime ($64$–$128$ leaves — Multi-Tilt Dominance):** At $128$ leaves, Coupled Two-Tilt $(0, \gamma)$ (`0.430053449`, raw `0.430043357`) outperforms single-tilt `all_psd3_L0` (`0.430481853`) by **`-428.4 ppm`**, nearly crossing `0.4300` with only $128$ leaves by leveraging the untitled $\gamma_0 = 0$ Measure Gram + Outer Gram cancellation where $I_{6m}(0) = 0$.
3. **Fine-Partition Saddle-Point Convergence ($256$–$512$ leaves — Equilibration at `0.429489`):** Once adaptive splitting opens $r = 30$ (`split4_rot`) and bisects the active $r \in \{6, 12, 18, 24, 30\}$ sectors down to $256$ and $512$ leaves, the top $10$ bottleneck leaves equilibrate to within $0.3\text{ ppm}$ (`0.42950445`–`0.42950475` certified; `0.4294889`–`0.4294892` raw), and *all* PSD hierarchies—including single-tilt `all_psd3_L0`!—converge to the universal Period-6 ($R = 36, \gamma = 1/2$) saddle-point limit $\lambda_{\text{raw}}^* \approx 0.4294892$. This is a major practical advantage for formal verification in Lean 4: at $256$–$512$ leaves, single-tilt $3 \times 3$ / $4 \times 4$ PSD blocks capture **$100\%$ of the multi-tilt asymptotic gain** (`-2,827 ppm`) without requiring secondary-tilt envelope infrastructure in the formal kernel!

---

## 3. Zero-Pivot-Safe Exact Integer Sum-of-Squares Congruence Certification

### 3.1 Failure of Leading Sylvester Minors and Full-Pivoted Rational $L D L^T$

A real symmetric matrix $Q \in \mathbb{S}^d$ with vanishing leading principal minors need not be positive semidefinite (for example, $Q = \mathrm{diag}(0, 0, -1)$ has leading principal minors $\Delta_1 = 0, \Delta_2 = 0, \Delta_3 = 0$, and $Q = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ has $\Delta_1 = 0$ while indefinite). Conversely, genuine boundary-rank PSD dual blocks with $Q_{00} = 0$ (e.g., when $s_r = 0, p_r = q_r = 0$ on harmonics where $2 w_r^- > 0$) violate strict positivity of leading Sylvester minors (`0 < 2*s`, `0 < 2*s*(4*wm - 2*u) - p^2` in `ZCompat.lean`).

In `exact_psd_factorizer.py`, `exact_ldl_congruence_int` and `exact_psd_congruence_factor` eliminate this failure mode completely:
1. Symmetrize $Q_{\text{float}}$, preserve inactive zero axes, shift active principal submatrices inward by $\max(0, -\lambda_{\min}) + \varepsilon_{\text{reg}}$, and quantize to $Q_{\text{int}} \in \mathbb{Z}^{d \times d}$ at scale $D_{\text{in}} = 10^6$ (and via `quantize_structured_erdos_block` at scale $2 \cdot 10^6$ preserving exact $4 W_{m,r} \mp 2 U_r$ trailing harmonic coupling).
2. Perform exact `fractions.Fraction` symmetric $L D L^T$ elimination with **full diagonal pivoting** $p = \arg\max_i R_{i,i}$ at every step. Whenever $\max_i R_{i,i} = 0$, the algorithm asserts $R_{i,j} = 0$ for all $(i, j)$ (raising `ValueError` on any nonzero off-diagonal or negative remainder).
3. Canonicalize each rational pivot column $\ell^{(j)} \in \mathbb{Q}^d$ into a **primitive integer vector** $v_j \in \mathbb{Z}^d$ ($\gcd(v_j) = 1$) and clear the rational weights into the exact integer SOS congruence identity:
   $$D_Q \, Q_{\text{int}} = \sum_{j=1}^m d_j \, v_j v_j^T, \qquad D_Q \in \mathbb{Z}_{>0},\quad d_j \in \mathbb{Z}_{>0},\quad v_j \in \mathbb{Z}^d,\quad m = \mathrm{rank}(Q_{\text{int}}) \le d,$$
   verified entrywise in arbitrary-precision Python `int` arithmetic.

### 3.2 Empirical Audit Across $5{,}733$ Real SDP Dual Matrices

| Metric | Value |
|---|---:|
| Sylvester zero-leading-minor indefinite trap matrices rejected | `4 / 4` ($100.0\%$) |
| Synthetic singular/random PSD unit-test matrices certified | `254 / 254` ($100.0\%$) |
| Real `CLARABEL` SDP dual matrices factored (`exact_psd_congruence_factor`) | **`5,733 / 5,733` ($100.0\%$)** |
| Structured Erdős $3 \times 3$ and $4 \times 4$ outer blocks verified (`quantize_structured_erdos_block`) | **`4,716 / 4,716` ($100.0\%$)** |
| Nonzero SDP dual blocks with vanishing leading Sylvester minors ($\Delta_1 = 0$ or $\Delta_2 = 0$) | **`178` blocks** |
| Rank distribution ($2 \times 2$ / $3 \times 3$ / $4 \times 4$ / $38 \times 38$) | `dim2_r2: 22`; `dim3_r0..3: 109, 51, 57, 2357`; `dim4_r0..4: 2, 6, 20, 58, 3046`; `dim38_r38: 5` |
| Maximum quantization shift $\|Q_{\text{int}}/D_{\text{in}} - Q_{\text{float}}\|_\infty$ | $2.98 \times 10^{-5}$ |

**Sample Exact Integer Congruence Certificate (`64leaf_all_psd3_L0`, Leaf 56, `outer3_g0.5_r1`, pivot order `[2, 1, 0]`, $D_Q = 49$):**

$$49 \begin{pmatrix} 8 & -10 & 16 \\ -10 & 20 & -28 \\ 16 & -28 & 49 \end{pmatrix} = 1 \begin{pmatrix} 16 \\ -28 \\ 49 \end{pmatrix}\begin{pmatrix} 16 & -28 & 49 \end{pmatrix} + 1 \begin{pmatrix} -3 \\ 14 \\ 0 \end{pmatrix}\begin{pmatrix} -3 & 14 & 0 \end{pmatrix} + 127 \begin{pmatrix} 1 \\ 0 \\ 0 \end{pmatrix}\begin{pmatrix} 1 & 0 & 0 \end{pmatrix}.$$

In Lean 4, certifying $0 \le x^T Q_{\text{int}} x$ for all $x \in \mathbb{Q}^d$ reduces to checking $D_Q > 0$, $d_j \ge 0$, and the single finite polynomial identity $D_Q (x^T Q_{\text{int}} x) = \sum_{j=1}^m d_j (v_j^T x)^2 \ge 0$, handling arbitrary rank deficiency and zero leading minors uniformly without case-splitting on principal minor signs.

---

## 4. Reproducibility Manifest

All scripts, cone definitions, and JSON results reside in `certificate_lab/exp2_gram_sdp/`:
- `exact_psd_factorizer.py`: Zero-pivot-safe full-diagonal-pivoted rational $L D L^T$ factorizer and structured Erdős block quantizer.
- `sdp_gram_benchmark.py`: Declarative `cvxpy` + `CLARABEL` solver, `ZeroCone`-minimized 3-pass Remez `clarabel` engine, 50,001-point continuum $f''$ outward verifier, and bounded adaptive Pythagorean cone tree builder ($64 \to 512$ leaves).
- `exp2_results.json`: Complete numerical benchmark tables, top-10 bottleneck diagnostics per tree/hierarchy, and $5{,}733$-matrix congruence factorization audit.
- `adaptive_tree_512_cones.json`: Exact integer Pythagorean ray triples $(x_1, y_1, d_1, x_2, y_2, d_2)$ ($x_j^2 + y_j^2 = d_j^2$) for all $512$ leaves of the best partition.

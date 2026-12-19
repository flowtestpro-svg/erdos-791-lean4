# Machine-Verified Explicit and Asymptotic Bounds for Finite Additive $2$-Bases Supported on $[0, n]$ (Erdős Problem #791)

**Author:** Jamie Aten  
**Email:** flowtestpro@gmail.com  
**Date:** December 18, 2026

## Abstract

Let $g(n)$ denote the minimum cardinality of a finite additive $2$-basis $A \subseteq \{0, 1, \dots, n\}$ supported on $[0, n]$ (meaning $A + A \supseteq \{0, 1, \dots, n\}$ with $0$ counted in $|A|$), and let $n_2^\flat(k)$ denote the largest integer $n \ge 0$ admitting an additive $2$-basis supported on $[0, n]$ of cardinality at most $k$. Determining the extremal asymptotic constants $\lambda^* := \limsup_{k \to \infty} n_2^\flat(k)/k^2$ and $\gamma^* := \liminf_{n \to \infty} g(n)^2/n = 1/\lambda^*$ is Erdős Problem #791. Building upon and extending the Period-$6$ rational Laplace–Fourier dual architecture of Zaretsky (December 14, 2026) and the midpoint-convexity and leaf-paired finite-error analyses of the December 17, 2026 referee adjudications, we prove unconditionally in a single $39$-module Lean `4.37.0` formalization that

$$
\begin{aligned}
  n_2^\flat(k) &\le \frac{422777}{1000000}\,k^2 + \frac{489}{50}\,k = 0.422777\,k^2 + 9.78\,k &&\text{whenever } n_2^\flat(k) \ge 10{,}000{,}000, \\
  n_2^\flat(k) + 1 &< \frac{2241}{5000}\,k^2 + \frac{17}{10}\,k = 0.4482\,k^2 + 1.7\,k &&\text{for every integer } k \ge 1, \\
  n_2^\flat(k) &\le \frac{422777}{1000000}\,k^2 + 122\,k = 0.422777\,k^2 + 122\,k &&\text{for every integer } k \ge 1.
\end{aligned}
$$

Completing the squares yields integer-ceiling and strict shifted-root bounds on $g(n)$ both globally and for $n \ge 10^7$. In the latter range we also prove $100000\,n \le 43233\,g(n)^2$. A separate exact integer comparison on $[1,10^{13}]$ shows no loss against any tabulated closed-form bound. The improvement is strict from $862$ against the published or Lean-verified formulas and from $4{,}001{,}315$ against all tabulated formulas. The Lean development gives the asymptotic bounds

$$
\lambda^* \le \frac{422777}{1000000} = 0.422777, \qquad \gamma^* \ge \frac{1000000}{422777} > 2.36531315.
$$

The certificate uses the rational decay $\rho_n = (8n - 5)/(8n + 5)$ and phase cones at $27$ harmonics up to horizon $72$. Of the $748$ leaves, $171$ use positive-semidefinite (PSD) Gram bounds. Exact integer sums of squares certify all $12{,}312$ blocks, including $8{,}163$ with zero leading pivot. For the four-segment construction of period $t(t - 1)$, we give a counterexample to the relaxed union premise, prove mixed-pair coverage and exhibit finite Chinese remainder obstructions. Theorem 11 gives a uniform placement proof on paper. Lean verifies the concrete placements and proves that $(5,17)$ uniquely maximizes the discrete ratio at $85/294$ within this family. All $39$ project modules compile in Lean `4.37.0` with zero warnings, zero user-authored `sorry`/`admit`/`native_decide`/`unsafe`, zero orphan files, and exclusively standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

## 1. Introduction, Historical Bounds, and Main Theorem

### 1.1. Terminology, Conventions, and Extremal Functions

For a nonnegative integer $n$, a finite subset $A \subseteq \{0, 1, \dots, n\}$ is called an *additive $2$-basis supported on $[0, n]$* if its pairwise sumset $A + A := \{a + b : a, b \in A\}$ (with repetition $a = b$ permitted) contains every integer in $\{0, 1, \dots, n\}$. Notice that covering $0$ forces $0 \in A$, while excess sums $a + b > n$ in $\{n + 1, \dots, 2n\}$ are unrestricted. Following Rohrbach [Rohrbach1937], Kohonen [Kohonen2017], and Nathanson [Nathanson2026] (and matching the formulation of Erdős Problem #791), we study the dual extremal functions

$$
\begin{aligned}
  g(n) &:= \min\bigl\{|A| : A \subseteq \{0, 1, \dots, n\},\; \{0, 1, \dots, n\} \subseteq A + A\bigr\} &&(n \ge 0), \\
  n_2^\flat(k) &:= \sup\bigl\{n \in \mathbb{N} : \exists\, A \subseteq \{0, 1, \dots, n\} \text{ with } |A| \le k \text{ and } \{0, 1, \dots, n\} \subseteq A + A\bigr\} &&(k \ge 1),
\end{aligned} \tag{1}
$$

with $n_2^\flat(0) := 0$ by the empty-set supremum convention in $\mathbb{N}$ (`Erdos791.n2Flat_zero_eq_zero`). At the base cases, $A = \{0\}$ witnesses $g(0) = 1$ (`Erdos791.g_zero_eq_one`) and $n_2^\flat(1) = 0$ (`Erdos791.n2Flat_one_eq_zero`). Counting unordered pairs with diagonal elements gives $n + 1 \le \binom{k + 1}{2} = k(k + 1)/2$ whenever $|A| = k$, ensuring that the feasible set in $(1)$ is finite and nonempty for every $k \ge 1$. Conversely, if an arbitrary finite set $B \subseteq \mathbb{N}$ satisfies $\{0, 1, \dots, n\} \subseteq B + B$, then any witnesses $a, b \in B$ with $a + b = x \le n$ satisfy $a, b \le n$; intersecting $B$ with $\{0, 1, \dots, n\}$ preserves coverage of $\{0, 1, \dots, n\}$ without increasing cardinality. Hence omitting the support restriction $A \subseteq \{0, 1, \dots, n\}$ defines the exact same extremal functions $g(n)$ and $n_2^\flat(k)$.

**Disambiguation from half-range bases and positive postage-stamp indexing.** Two distinct conventions in the additive number theory literature must be separated carefully:

1. *Support on $[0, n]$ versus the half-range sumset-inclusion problem:* Several authors, notably Moser, Pounder, and Riddell [MoserPounderRiddell1969] and Yu [Yu2009], reserve the phrase "restricted $2$-basis" for sets $A \subseteq [0, \lfloor n/2 \rfloor]$ satisfying $A + A = \{0, 1, \dots, n\}$ with *no excess sums* above $n$. That half-range problem is infeasible for every odd $n$ (since $\max(A + A) = 2 \max(A)$ is always even) and already diverges from $(1)$ at $n = 1$, where $\{0, 1\}$ is an additive $2$-basis supported on $[0, 1]$ whereas no subset of $\{0\}$ covers $1$. Consequently, Yu's half-range constant $0.419822$ [Yu2009] (improving $0.424346$ in [MoserPounderRiddell1969]) applies to a strictly more restrictive problem; for our problem $(1)$, Yu's $2009$ bound is $0.46972$, later improved to $0.4585$ in [Yu2015]. Throughout this paper we therefore use *additive $2$-basis supported on $[0, n]$* exclusively.
2. *Counting $0 \in A$ versus positive postage-stamp denominations:* In the classical global postage-stamp problem (OEIS `A001212` [OEISA001212]; Challis and Robinson [ChallisRobinson2010, ChallisRobinson2013]; Kohonen and Corander [KohonenCorander2014]), one chooses $k_{\mathrm{pos}}$ positive stamp denominations $A^+ \subseteq \{1, 2, \dots\}$ and forms sums of *at most two* stamps to cover $\{1, \dots, n\}$, defining the maximal range $n_2^{\mathrm{pos}}(k_{\mathrm{pos}})$. Set $A = (A^+ \cap [1, n]) \cup \{0\}$. Then $|A| \le k_{\mathrm{pos}} + 1$ and $A+A$ covers $[0,n]$, since one-stamp representations can be padded with zero. Conversely, removing $0$ from an additive $2$-basis $A \subseteq [0, n]$ of size at most $k \ge 1$ yields at most $k - 1$ positive stamps covering $[1, n]$. Thus $n_2^\flat(k) = n_2^{\mathrm{pos}}(k - 1)$ for every $k \ge 1$. Table 4 of Kohonen and Corander [KohonenCorander2014] lists $24$ positive denominations at range $212$, in agreement with `A001212`. Counting zero gives $n_2^\flat(25) = 212$ as on p. $1$ of Kohonen [Kohonen2017]. The inverse $g(n)$ agrees with OEIS `A066063` [OEISA066063] on its tabulated domain. The shift $k - 1$ leaves both asymptotic extremal constants

$$
\lambda^* := \limsup_{k \to \infty} \frac{n_2^\flat(k)}{k^2}, \qquad \gamma^* := \liminf_{n \to \infty} \frac{g(n)^2}{n} \tag{2}
$$

completely invariant. We emphasize that while recent unrefereed preprints have explored subadditivity arguments for the existence of $\lim_{k \to \infty} n_2^\flat(k)/k^2$ and candidate multi-segment templates, the existence of $\lim_{k \to \infty} n_2^\flat(k)/k^2$ and $\lim_{n \to \infty} g(n)^2/n$, as well as the exact value of $\lambda^*$, remain open problems in the peer-reviewed and machine-verified literature.

### 1.2. Historical Progression and December 2026 State of the Art

Table 1 summarizes nine decades of upper and lower bounds on $\lambda^*$ and $\gamma^*$, explicitly separating peer-reviewed journal publications, academic theses, unformalized working papers or external proof banks, and self-contained Lean 4 kernel proofs.

**Table 1.** *Historical progression and December 2026 state of the art for additive $2$-bases supported on $[0, n]$ ($\lambda^* = \limsup_{k \to \infty} n_2^\flat(k)/k^2$, $\gamma^* = \liminf_{n \to \infty} g(n)^2/n = 1/\lambda^*$), separated by evidentiary category and explicit finite validity domain.*

| Category | Reference | Dir. | Bound on $\lambda^*$ | Implied $\gamma^*$ | Explicit Finite Validity Domain |
| :--- | :--- | :--- | :--- | :--- | :--- |
| Journal / Classical | Elementary pair counting | Upper | $\le 1/2 = 0.5$ | $\ge 2$ | $2(n + 1) \le k(k + 1) \;\forall\, k \ge 1$ |
| Journal | Rohrbach (1937) [Rohrbach1937] | Upper | $\le 0.4992$ | $> 2.003205$ | Asymptotic |
| Journal | Moser (1960) [Moser1960] | Upper | $\le 0.4903$ | $> 2.039567$ | Asymptotic |
| Journal | Moser–Pounder–Riddell (1969) [MoserPounderRiddell1969] | Upper | $\le 0.4847$ | $> 2.063131$ | Asymptotic |
| Journal | Klotz (1969b, vol. 238) [Klotz1969b] | Upper | $\le 0.4802$ | $> 2.082465$ | Asymptotic |
| Journal | Güntürk–Nathanson (2006, p. 241) [GunturkNathanson2006] | Upper | $\le 24/49 < 0.489796$ | $\ge 49/24 > 2.041666$ | $n + 1 \le \frac{24}{49}k^2 + k \;\forall\, n \ge 2$ |
| Journal | Güntürk–Nathanson (2006) [GunturkNathanson2006] | Upper | $\le 0.4789$ | $> 2.088118$ | Asymptotic |
| Journal | Horváth (2007) [Horvath2007] | Upper | $\le 0.4778$ | $> 2.092925$ | Asymptotic |
| Journal | Yu (2009) [Yu2009] | Upper | $\le 0.46972$ | $> 2.128927$ | Asymptotic (general support) |
| Journal | Habsieger (2014) [Habsieger2014] | Upper | $\le 0.46906$ | $> 2.131923$ | Asymptotic |
| Journal | Yu (2015) [Yu2015] | Upper | $\le 0.4585$ | $> 2.181025$ | Asymptotic |
| M.S. Thesis | Alzahrani (2016) [Alzahrani2016] | Upper | $\approx 0.4550452314$ | $\approx 2.197584$ | Maple output and reciprocal |
| Working Paper | Eriksson (Dec 9, 2026) [Eriksson2026Dec09] | Upper | $\le 1121/2500 = 0.4484$ | $\ge 2500/1121 > 2.230151$ | $n \ge 7.89 \times 10^{10} \text{ (unscreened)}$ |
| External Script | Referee App. A (Dec 17, 2026) [RefereeAdjudication2026Dec17] | Upper | $\le 1121/2500 = 0.4484$ | $\ge 2500/1121 > 2.230151$ | $n + 1 < 0.4484\,k^2 + 2k \;\forall\, k \ge 1$ |
| Working Paper | Eriksson (Dec 10, 2026) [Eriksson2026Dec10] | Upper | $< 179/400 = 0.4475$ | $> 400/179 > 2.234636$ | Continuous measure only |
| External Bank | Li (Dec 9, 2026) [Li2026Dec09] | Upper | $\le 89/200 = 0.4450$ | $\ge 200/89 > 2.247191$ | $0.445 + 1/e \text{ for } k \ge W N_0 + 1 \text{ (19.4 GB)}$ |
| External Script | Moenius (Dec 16, 2026) [Moenius2026Dec16] | Upper | $< 8299/20000 = 0.41495$ | $> 20000/8299 > 2.409928$ | Continuous measure only (unscreened) |
| Lean 4.37.0 | Initial 590-leaf version (Dec 2026) | Upper | $\le 56/125 = 0.448$ | $\ge 125/56 > 2.232142$ | $n_2^\flat(k) \le 0.448\,k^2 + 2520k \;\forall\, k \ge 1$ |
| Lean 4.24.0 | Zaretsky (Dec 14, 2026) [Zaretsky2026] | Upper | $\le 43234/100000 = 0.43234$ | $\ge 100000/43234 > 2.312994$ | $10^5 n \le 43234\,k^2 \text{ for } n \ge 3 \times 10^{12}$ |
| Lean 4.37.0 | Referee Extensions (Dec 17, 2026) [RefereeAdjudication2026Dec17] | Upper | $\le 432333/1000000 = 0.432333$ | $\ge 10^6/432333 > 2.313031$ | $+958k \;\forall k \ge 1;\; +6.2k \text{ for } n \ge 10^8$ |
| **Lean 4.37.0** | **This work (Intermediate Bridge)** | **Upper** | **$\le 2241/5000 = 0.4482$** | **$\ge 5000/2241 > 2.231146$** | **$n + 1 < 0.4482\,k^2 + 1.7k \;\forall\, k \ge 1$** |
| **Lean 4.37.0** | **This work (Pure-Quad Corollary)** | **Upper** | **$\le 43233/100000 = 0.43233$** | **$\ge 10^5/43233 > 2.313047$** | **$10^5 n \le 43233\,k^2 \text{ for } n \ge 10^7$** |
| **Lean 4.37.0** | **This work (Theorem 1)** | **Upper** | **$\le 422777/1000000 = 0.422777$** | **$\ge 10^6/422777 > 2.365313$** | **$+122k \;\forall k \ge 1;\; +9.78k \text{ for } n \ge 10^7$** |
| Classical | Two-segment construction $A_t$ | Lower | $\ge 1/4 = 0.25$ | $\le 4$ | $n_2^\flat(2t) \ge t^2 + t \;\forall\, t \ge 1$ |
| Journal | Mrose (1979) [Mrose1979] | Lower | $\ge 2/7 > 0.285714$ | $\le 7/2 = 3.5$ | Parametric multi-segment family |
| Journal / Lean | Kohonen (2017) [Kohonen2017] (ratio), Section 5.1 (finite bound) | Lower | $\ge 85/294 > 0.289115$ | $\le 294/85 < 3.458824$ | $n_2^\flat(42t + 8) \ge 510t(t - 1) - 1 \;\text{even } t \ge 4$ |

Several bibliographic and quantifier distinctions in Table 1 merit explicit record:

- **Classical journal milestones:** Following Rohrbach's $0.4992$ [Rohrbach1937] and Moser's $0.4903$ Fourier exponential-sum argument [Moser1960], Moser, Pounder, and Riddell [MoserPounderRiddell1969] obtained $0.4847$. In $1969$, Klotz published two distinct articles in *Journal für die reine und angewandte Mathematik*: Volume $237$ (pp. $194$–$220$) [Klotz1969a] studied structural properties of extremal bases with fixed element count, whereas Volume $238$ (pp. $161$–$168$) [Klotz1969b] proved the $0.4802$ upper bound on second-order extremal range. Subsequent harmonic-analytic refinements by Güntürk and Nathanson [GunturkNathanson2006] ($0.4789$, together with an effective Moser-type inequality $n + 1 \le \frac{24}{49}k^2 + k$ on p. $241$), Horváth [Horvath2007] ($0.4778$), Yu [Yu2009] ($0.46972$), Habsieger [Habsieger2014] ($0.46906$), and Yu [Yu2015] ($0.4585$) established the peer-reviewed journal benchmark prior to $2026$. Recent preprints by Nathanson [Nathanson2026] and Weltge and Zyhalko [WeltgeZyhalko2026] investigate structural inverse problems and the enumeration of finite additive $2$-bases, respectively.
- **Alzahrani's 2016 M.S. thesis:** Theorem 1.1 of Alzahrani [Alzahrani2016] prints $0.45504$. The Maple computation on printed p. $21$ (PDF p. $24$) returns $0.4550452314$. Table 1 reports this numerical output and its approximate reciprocal. Neither decimal is used here as a directed bound.
- **December 2026 external certificates and proof banks:** On December 9, 2026, Chengxi Li [Li2026Dec09] released a $10$-part, $19{,}438{,}796{,}800$-byte ($579$-shard, $M = 48$) archive claiming $\lambda^* \le 89/200 = 0.4450$. In Li's accompanying Lean reduction (`UpperBoundV2.lean`), conditional on external acceptance of the $579$-shard bank, the finite theorem proves $n \le (0.445 + 1/e) k^2$ for each positive integer $e \ge 1$ only above the tower threshold $W = 399600 e$, $N_0 = 96^W \max(96000, (48e)^2)$, and $k \ge K = W N_0 + 1$ (so even at $e = 1$, $0.445 + 1 = 1.445$ exceeds $1/2$, and reaching $0.446$ requires $e = 1000$, $W = 399{,}600{,}000$, and $k > 96^{399600000}$). Independently on December 9 and 10, 2026, Lluis Eriksson posted two unscreened working papers: [Eriksson2026Dec09] claiming $k^2 > \frac{2500}{1121}(n + 1)$ ($0.4484$) for $n \ge 7.89 \times 10^{10}$, and [Eriksson2026Dec10] certifying infeasibility of the continuous probability-measure equation $\mu * \mu = \frac{179}{200} U + \nu$ ($\lambda^* < 179/400 = 0.4475$) via a $209$-leaf external Python integer checker. On December 16, 2026, M. Moenius [Moenius2026Dec16] released an external Python/C++ continuous autoconvolution certificate repository claiming $\beta < 0.8299$ ($\lambda^* < 8299/20000 = 0.41495$, $\gamma^* > 20000/8299 > 2.409928$) via an external numerical/rational checker, without an explicit finite-$n$ bound or a theorem-prover kernel proof.
- **Zaretsky's December 14, 2026 Lean 4 proof and December 17 referee extensions:** On December 14, 2026, Micael Zaretsky [Zaretsky2026] published a self-contained Lean `4.24.0` Core proof (MIT License) introducing a $64$-leaf Period-$6$, Horizon-$36$, rational Padé Laplace-tilted ($\rho_n = (4n - 1)/(4n + 1)$, $\lambda = 1/2$) dual-cone certificate proving $\exists\, N_0,\; \forall\, n \ge N_0,\; 100000\,n \le 43234\,k^2$ with internal witness $N_0 = 3 \times 10^{12}$. On December 17, 2026, an independent referee adjudication [RefereeAdjudication2026Dec17] ported Zaretsky's proof to Lean `4.37.0` and observed that retaining the unabsorbed linear error term in Zaretsky's $64$ leaves already yields $10^6 n \le 432333\,k^2 + 6200000\,k$ for $n \ge 10^8$ (`ZExtended.lean`), $100000\,n \le 43234\,k^2$ for $n \ge 339{,}166{,}099{,}553$ (`ZThreshold.lean`), and $n_2^\flat(k) \le 0.432333\,k^2 + 958\,k$ for all $k \ge 1$ (`RefereeBridge.lean`), together with an external Python midpoint-convexity check (`verify_eriksson.py`, Appendix A of [RefereeAdjudication2026Dec17]) yielding $n + 1 < 0.4484\,k^2 + 2\,k$ and suggesting $+242\,k$ as a candidate for formalization.

The Lean-certified asymptotic upper bound decreases from $0.432333$ to $0.422777$, a certified-to-certified change of $-0.009556$. Relative to the unrounded predecessor estimate $0.432332159219$, the change is approximately $-0.009555159$. Section 4 compares the resulting finite bounds with the tabulated closed-form formulas. We lower the large-$n$ analytic cutoff tenfold from $10^8$ to $N_0 = 10^7$ with leaf-paired linear term $d_{\mathrm{large}} = 489/50 = 9.78 < 10$, formalize a sharpened $20$-frequency midpoint-convexity bridge $n + 1 < 0.4482\,k^2 + 1.7\,k$ directly in the Lean kernel to cut the unconditional all-$k$ linear coefficient to $d_{\mathrm{unif}} = 122 \le 242 < 958$, and prove pure-quadratic dominance $100000\,n \le 43233\,k^2$ already for all $n \ge 10^7$.

### 1.3. Statement of Main Theorems

**Theorem 1 (Unconditional Explicit, Effective-Threshold, and Asymptotic Bounds).** Set $c_{\mathrm{new}} := \frac{422777}{1000000} = 0.422777$, $d_{\mathrm{large}} := \frac{489}{50} = 9.78$, $d_{\mathrm{unif}} := 122$, $N_0 := 10{,}000{,}000$, $b_{\mathrm{unif}} := \frac{d_{\mathrm{unif}}}{2 c_{\mathrm{new}}} = \frac{61000000}{422777}$, and $b_{\mathrm{large}} := \frac{d_{\mathrm{large}}}{2 c_{\mathrm{new}}} = \frac{4890000}{422777}$. Every statement below is machine-verified in `Erdos791/MainTheorem.lean` over standard Lean `4.37.0` axioms `[propext, Classical.choice, Quot.sound]`:

1. **Large-$n$ quadratic upper bound (`Erdos791.basis_upper_large_n`, `Erdos791.basis_upper_large_n_real`, `Erdos791.n2Flat_upper_large_n`, `Erdos791.n2Flat_upper_large_n_real`):** For every integer $n \ge 10{,}000{,}000$ and every additive $2$-basis $A \subseteq \{0, \dots, n\}$ supported on $[0, n]$ of cardinality $k = |A|$, $1000000\,n \le 422777\,k^2 + 9780000\,k$ (equivalently $n \le 0.422777\,k^2 + 9.78\,k$); and whenever $n_2^\flat(k) \ge 10{,}000{,}000$, $1000000\,n_2^\flat(k) \le 422777\,k^2 + 9780000\,k$.
2. **Intermediate all-$k$ Fourier bridge (`Erdos791.basis_upper_intermediate`, `Erdos791.basis_upper_intermediate_real`, `Erdos791.n2Flat_upper_intermediate`, `Erdos791.n2Flat_upper_intermediate_real`):** For every $n \ge 0$, every additive $2$-basis $A$ supported on $[0, n]$, and every integer $k \ge 1$, $5000\,(n + 1) < 2241\,|A|^2 + 8500\,|A|$ and $5000\,(n_2^\flat(k) + 1) < 2241\,k^2 + 8500\,k$ (equivalently $n_2^\flat(k) + 1 < 0.4482\,k^2 + 1.7\,k$).
3. **Unconditional uniform all-$k$ bound (`Erdos791.basis_upper_uniform`, `Erdos791.basis_card_upper_all_k`, `Erdos791.n2Flat_upper_all_k`, `Erdos791.n2Flat_upper_real`):** For every $n \ge 0$ and every additive $2$-basis $A$ supported on $[0, n]$, $1000000\,n \le 422777\,|A|^2 + 122000000\,|A|$; hence for every integer $k \ge 1$, $1000000\,n_2^\flat(k) \le 422777\,k^2 + 122000000\,k$ (equivalently $n_2^\flat(k) \le 0.422777\,k^2 + 122\,k$).
4. **Exact completed-square integer quadratic inverses and strict shifted-root lower bounds on $g(n)$ (`Erdos791.g_lower_quadratic_all_n`, `Erdos791.g_lower_completed_square_all_n`, `Erdos791.g_lower_ceil_exact_all_n`, `Erdos791.g_lower_strict_root_all_n`, `Erdos791.g_lower_decimal_all_n`, `Erdos791.g_lower_quadratic_large_n`, `Erdos791.g_lower_completed_square_large_n`, `Erdos791.g_lower_ceil_exact_large_n`, `Erdos791.g_lower_strict_root_large_n`, `Erdos791.g_lower_decimal_large_n`):** For every integer $n \ge 0$,

$$
g(n) \ge \left\lceil \sqrt{\frac{n}{c_{\mathrm{new}}} + b_{\mathrm{unif}}^2} - b_{\mathrm{unif}} \right\rceil = \left\lceil \sqrt{\frac{1000000}{422777}\,n + \left(\frac{61000000}{422777}\right)^2} - \frac{61000000}{422777} \right\rceil, \tag{3}
$$

$$
g(n) > \sqrt{\frac{n}{c_{\mathrm{new}}}} - b_{\mathrm{unif}} = \sqrt{\frac{1000000}{422777}\,n} - \frac{61000000}{422777} > 1.53795746\sqrt{n} - 144.284103; \tag{4}
$$

and for every integer $n \ge 10{,}000{,}000$,

$$
g(n) \ge \left\lceil \sqrt{\frac{n}{c_{\mathrm{new}}} + b_{\mathrm{large}}^2} - b_{\mathrm{large}} \right\rceil = \left\lceil \sqrt{\frac{1000000}{422777}\,n + \left(\frac{4890000}{422777}\right)^2} - \frac{4890000}{422777} \right\rceil, \tag{5}
$$

$$
g(n) > \sqrt{\frac{n}{c_{\mathrm{new}}}} - b_{\mathrm{large}} = \sqrt{\frac{1000000}{422777}\,n} - \frac{4890000}{422777} > 1.53795746\sqrt{n} - 11.566382. \tag{6}
$$

5. **Pure-quadratic $0.43233$ dominance above $10{,}000{,}000$ (`Erdos791.basis_pure_043233_above_threshold`, `Erdos791.n2Flat_pure_043233_above_threshold`, `Erdos791.g_pure_043233_above_threshold`):** For every integer $n \ge 10{,}000{,}000$ and every additive $2$-basis $A$ supported on $[0, n]$, $100000\,n \le 43233\,|A|^2$ and $100000\,n \le 43233\,g(n)^2$ (with zero linear error term, strictly sharpening $0.43234$ and $0.432333$ while reducing the pure-quadratic threshold from $3 \times 10^{12}$ to $10^7$).
6. **Effective $(\varepsilon, K_0(\varepsilon), N_0(\varepsilon))$ thresholds (`Erdos791.n2Flat_explicit_threshold`, `Erdos791.n2Flat_div_explicit_threshold`, `Erdos791.g_sq_div_explicit_threshold`, `Erdos791.g_explicit_threshold`):** Define $K_0(\varepsilon) := \lceil 122/\varepsilon \rceil$ for $\varepsilon > 0$ and $N_0(\varepsilon) := \bigl\lceil \bigl(K_0(c_{\mathrm{new}}^2 \varepsilon) + 1\bigr)^2 / 2 \bigr\rceil$ for $0 < \varepsilon < 1/c_{\mathrm{new}}$. Then $n_2^\flat(k)/k^2 \le c_{\mathrm{new}} + \varepsilon$ for all $k \ge K_0(\varepsilon)$, and $g(n) \ge \sqrt{(1/c_{\mathrm{new}} - \varepsilon)\,n}$ for all $n \ge N_0(\varepsilon)$.
7. **Asymptotic extremal bounds (`Erdos791.limsup_n2Flat_div_k_sq_le`, `Erdos791.lambdaStar_le`, `Erdos791.liminf_g_sq_div_n_ge`, `Erdos791.gammaStar_ge`, `Erdos791.gammaStar_gt_decimal`):**

$$
\lambda^* = \limsup_{k \to \infty} \frac{n_2^\flat(k)}{k^2} \le \frac{422777}{1000000} = 0.422777, \qquad \gamma^* = \liminf_{n \to \infty} \frac{g(n)^2}{n} \ge \frac{1000000}{422777} > 2.36531315. \tag{7}
$$

Note carefully the relationship between the exact completed-square integer inverse $(3)$, $(5)$ and the strict shifted-root corollary $(4)$, $(6)$: completing the square in $n \le c_{\mathrm{new}} g(n)^2 + d g(n)$ gives $n/c_{\mathrm{new}} + b^2 \le (g(n) + b)^2$ where $b = d/(2 c_{\mathrm{new}}) > 0$. Retaining $+b^2$ under the radical yields the exact integer ceiling $g(n) \ge \lceil \sqrt{n/c_{\mathrm{new}} + b^2} - b \rceil$, which should always be used for finite-size numerical evaluations, whereas dropping the strictly positive term $b^2 > 0$ yields the strict root inequality $g(n) > \sqrt{n/c_{\mathrm{new}}} - b$ even if the quadratic inequality were tight.

## 2. Specification, Extremal Duality, and Repaired Continuous Autoconvolution Dictionary

### 2.1. Formal Specification, Truncation Monotonicity, and Extremal Duality

In `Erdos791/Basic.lean` (SHA-256 digest `b0f0bdc2...39be589`, Table 7), the core predicate and extremal quantities are defined directly over Mathlib types without auxiliary wrappers:

- `isAdd2Basis (A : Finset Nat) (n : Nat) : Prop` requires $A \subseteq \operatorname{Finset.range}(n + 1)$ and $\forall x \le n,\; \exists a \in A,\; \exists b \in A,\; a + b = x$. Because `Finset Nat` stores duplicate-free nonnegative integers and `range (n + 1)` is $\{0, 1, \dots, n\}$, both endpoints $0$ and $n$ are covered and $0$ is counted in `A.card`.
- `g (n : Nat) : Nat` selects the minimum witness cardinality via `Nat.find` applied to the non-emptiness certificate $A = \{0, 1, \dots, n\}$ ($0 + x = x$), yielding `g_spec` and `g_le_of_isAdd2Basis`.
- `n2Flat (k : Nat) : Nat` is $\operatorname{sSup}\{n \in \mathbb{N} : \exists A,\; \operatorname{isAdd2Basis} A\, n \land |A| \le k\}$. Elementary pair counting $2(n + 1) \le |A|(|A| + 1)$ (`two_mul_succ_le_card_mul_succ`) proves `BddAbove`, while $\{0\}$ proves non-emptiness for $k \ge 1$, so `Nat.sSup_mem` yields attainment (`n2Flat_spec`).
- `lambdaStar : Real` and `gammaStar : Real` are defined as `limsup (fun k : Nat => (n2Flat k : Real) / (k : Real) ^ 2) atTop` and `liminf (fun n : Nat => (g n : Real) ^ 2 / (n : Real)) atTop`, casting to $\mathbb{R}$ prior to division so that the single $k = 0$ or $n = 0$ term has zero effect on the `atTop` filter.

**Lemma 2 (Extremal Galois Equivalence and Reciprocal Duality).** For every $k \ge 1$ and $n \ge 0$, $g(n) \le k \iff n \le n_2^\flat(k)$ (`Erdos791.g_le_iff_le_n2Flat`). Moreover, in Lean's conditionally complete real lattice $\mathbb{R}$, the sequences $n_2^\flat(k)/k^2$ and $g(n)^2/n$ are bounded and opposite-side cobounded along `Filter.atTop`, satisfying $1/4 \le \lambda^* \le 1/2$, $2 \le \gamma^* \le 4$, and

$$
\gamma^* \cdot \lambda^* = 1, \qquad \gamma^* = \frac{1}{\lambda^*}, \tag{8}
$$

verified in `Erdos791/Basic.lean` as `Erdos791.gammaStar_mul_lambdaStar_eq_one` and `Erdos791.gammaStar_eq_inv_lambdaStar` without assuming existence of $\lim_{k \to \infty} n_2^\flat(k)/k^2$ or $\lim_{n \to \infty} g(n)^2/n$.

*Proof sketch of Lemma 2.* If $g(n) \le k$, a minimal basis $A$ for $n$ satisfies $|A| = g(n) \le k$, so $n \le n_2^\flat(k)$. Conversely, if $k \ge 1$ and $n \le n_2^\flat(k)$, let $B$ attain $n_2^\flat(k)$ with $|B| \le k$; then $B \cap \{0, \dots, n\}$ is an additive $2$-basis supported on $[0, n]$ of cardinality at most $|B| \le k$, giving $g(n) \le k$ without requiring $n_2^\flat(g(n)) = n$ on flat stretches of $g$. The classical two-segment basis $A_t = \{0, \dots, t\} \cup \{2t, 3t, \dots, t^2\}$ of size $2t$ covering $[0, t^2 + t]$ (`twoSegBasis`) together with pair counting restricts $n_2^\flat(k)/k^2$ eventually to $[0, 1]$ and $g(n)^2/n$ eventually to $[1, 5]$, discharging all conditional-completeness boundedness and coboundedness side conditions in Mathlib. Along any subsequence $k_j \to \infty$ approaching $\lambda^*$, $n_j := n_2^\flat(k_j) \to \infty$ satisfies $g(n_j) \le k_j$, whence $\gamma^* \le \liminf (k_j^2 / n_j) = 1/\lambda^*$; along any subsequence $m_j \to \infty$ approaching $\gamma^*$, pair counting forces $g(m_j) \to \infty$ and $n_2^\flat(g(m_j)) \ge m_j$, whence $\lambda^* \ge \limsup (m_j / g(m_j)^2) = 1/\gamma^*$.

### 2.2. Repaired Continuous Autoconvolution Dictionary and Endpoint Patch

Although our formal Lean proof operates directly on finite sets $A \subseteq \{0, \dots, n\}$ without invoking weak-$*$ compactness, placing Erdős Problem #791 accurately within continuous harmonic analysis requires a rigorous dictionary between discrete additive $2$-bases and continuous nonnegative autoconvolutions, incorporating the endpoint mollification repair noted in Section 4.1 of [RefereeAdjudication2026Dec17].

**Proposition 3 (Unit-Interval Continuous Autoconvolution Dictionary with Endpoint Arcsine Patch).** Let $U$ denote Lebesgue measure on $[0, 1]$, and define the unit-interval nonnegative autoconvolution constant

$$
C := \inf\Bigl\{\|f\|_{L^1([0,1])}^2 : f \in L^1([0,1]),\; f \ge 0,\; (f * f)(t) \ge 1 \text{ for a.e. } t \in [0, 1]\Bigr\}. \tag{9}
$$

Then every weak-$*$ limit $\mu$ of normalized empirical basis measures $\mu_{k_j} = \frac{1}{k_j}\sum_{a \in A_{k_j}} \delta_{a / n_2^\flat(k_j)}$ along a subsequence $k_j \to \infty$ of exact-cardinality padded extremizers $|A_{k_j}| = k_j$ achieving $n_2^\flat(k_j)/k_j^2 \to \lambda^*$ satisfies $\mu * \mu \ge 2\lambda^* U$ on $[0, 1]$, and consequently

$$
C \le \frac{1}{2\lambda^*}, \qquad \lambda^* \le \frac{1}{2C}, \qquad \gamma^* \ge 2C. \tag{10}
$$

*Proof of Proposition 3.* For $k \ge 4$, $n_2^\flat(k) \ge \lfloor k/2 \rfloor^2 + \lfloor k/2 \rfloor \ge k$, so any maximizing basis of size $\le k$ can be padded within $\{0, \dots, n_2^\flat(k)\}$ to exact cardinality $k$. Choose $k_j \to \infty$ with $n_j / k_j^2 \to \lambda^*$ ($n_j = n_2^\flat(k_j)$). For every nonnegative continuous test function $\varphi \in C([0, 2])$, each integer $s \in \{0, \dots, n_j\}$ has at least two ordered representations $(a, b) \in A_{k_j}^2$ except possibly when $s = 2a$ is a singleton diagonal representation, of which there are at most $k_j$. Hence $(\mu_{k_j} * \mu_{k_j})(\varphi) \ge \frac{2}{k_j^2}\sum_{s=0}^{n_j}\varphi(s/n_j) - \frac{\|\varphi\|_\infty}{k_j}$. By weak-$*$ compactness of probability measures on $[0, 1]$, passing to a convergent subsequence $\mu_{k_j} \rightharpoonup \mu$ yields $\mu * \mu \ge 2\lambda^* U$ on $[0, 1]$.

To pass from the possibly singular measure $\nu := \mu / \sqrt{2\lambda^*}$ (of total mass $1/\sqrt{2\lambda^*}$ and $\nu * \nu \ge U$ on $[0, 1]$) to an $L^1([0, 1])$ density without losing coverage near $t = 0$, let $\eta_\varepsilon \ge 0$ be a smooth probability density supported on $[0, \varepsilon]$ ($0 < \varepsilon < 1/2$) and define $h_\varepsilon := (\nu * \eta_\varepsilon)\mathbf{1}_{[0, 1]}$. Because both $\nu$ and $\eta_\varepsilon$ are supported in $[0, \infty)$, truncating $\nu * \eta_\varepsilon$ above $1$ does not alter its self-convolution at any $t \le 1$; therefore $(h_\varepsilon * h_\varepsilon)(t) = (\nu * \nu * \eta_\varepsilon * \eta_\varepsilon)(t) \ge (U * \eta_\varepsilon * \eta_\varepsilon)(t) = 1$ for all $t \in [2\varepsilon, 1]$, while $\|h_\varepsilon\|_{L^1([0,1])} \le \|\nu\| = 1/\sqrt{2\lambda^*}$. Ordinary smoothing alone can fail on $(0, 2\varepsilon)$; to repair the left endpoint, add the arcsine kernel patch

$$
b_\varepsilon(x) := \frac{\mathbf{1}_{(0, 2\varepsilon]}(x)}{\sqrt{\pi x}}. \tag{11}
$$

For every $t \in (0, 2\varepsilon]$, Euler's beta integral $\int_0^t x^{-1/2}(t - x)^{-1/2}\,dx = B(1/2, 1/2) = \pi$ gives $(b_\varepsilon * b_\varepsilon)(t) = 1$ identically, while $\|b_\varepsilon\|_{L^1([0,1])} = 2\sqrt{2\varepsilon / \pi} \to 0$ as $\varepsilon \downarrow 0$. Since $h_\varepsilon, b_\varepsilon \ge 0$, the cross term $2(h_\varepsilon * b_\varepsilon)$ is nonnegative everywhere, so $f_\varepsilon := h_\varepsilon + b_\varepsilon \in L^1([0, 1])$ satisfies $(f_\varepsilon * f_\varepsilon)(t) \ge 1$ for all $t \in (0, 1]$ and $\|f_\varepsilon\|_1^2 \le \bigl(1/\sqrt{2\lambda^*} + 2\sqrt{2\varepsilon/\pi}\bigr)^2 \to 1/(2\lambda^*)$. Taking $\varepsilon \downarrow 0$ proves $C \le 1/(2\lambda^*)$, and Lemma 2 gives $\gamma^* = 1/\lambda^* \ge 2C$.

Observe that Proposition 3 is strictly one-directional: the feasible continuous example $f(x) = 1/\sqrt{\pi x}$ on $(0, 1]$ achieves $(f * f)(t) = 1$ on $(0, 1]$ with $\|f\|_1^2 = 4/\pi \approx 1.2732395$, showing $C \le 4/\pi$ (so no pure positive-definite continuous autoconvolution argument can push $1/(2C)$ below $\pi/8 \approx 0.3926991$), yet $1/\sqrt{\pi x}$ does not by itself discretize into a finite additive $2$-basis achieving $\lambda^* \ge \pi/8$.

### 2.3. Affine Support Scaling, Difference-Sum Non-Transfer, and Continuous Certificates

We record four structural clarifications connecting Proposition 3 to the continuous convolution literature:

1. **Exact affine support-and-target transformation on $[a, a + L]$:** Suppose $g \in L^1(\mathbb{R})$ is nonnegative and satisfies $(g * g)(u) \ge 1$ for a.e. $u \in [a, a + L]$ ($L > 0$). The rescaling $f(x) := \sqrt{L}\,g(Lx + a/2)$ gives $f * f$ dominating $1$ almost everywhere on $[0, 1]$. Indeed, $(f * f)(t) = L \int_{\mathbb{R}} g(Lx + a/2)\,g(L(t - x) + a/2)\,dx = (g * g)(Lt + a) \ge 1$ for almost every $t \in [0, 1]$ and $\|f\|_1^2 = \|g\|_1^2 / L$. Crucially, $\operatorname{supp}(f) \subseteq [0, 1]$ holds if and only if $\operatorname{supp}(g) \subseteq [a/2,\, a/2 + L]$: for the symmetric target $[-1, 1]$ ($a = -1, L = 2$), the shift is $a/2 = -1/2$, giving $f(x) = \sqrt{2}\,g(2x - 1/2)$ and requiring $\operatorname{supp}(g) \subseteq [-1/2, 3/2]$ (whereas a symmetric support constraint $\operatorname{supp}(g) \subseteq [-1/2, 1/2]$ restricts $g * g$ to $[-1, 1]$ without excess tail). In the unit-interval normalization $(9)$, proving $C \ge 125/112 \approx 1.116071$ (or $C \ge 500000/422777 \approx 1.182657$) is sufficient via $(10)$ to imply $\lambda^* \le 0.448$ (or $\lambda^* \le 0.422777$, i.e., $2\lambda^* \le 0.845554$), without asserting converse equivalence between $(9)$ and $\lambda^*$.
2. **Full-line signed vs. nonnegative infima and Barnard–Steinerberger (2020):** For real-valued $g \in L^1(\mathbb{R})$ without support restriction, $(|g| * |g|)(u) \ge |(g * g)(u)|$ pointwise a.e., so the signed and nonnegative full-line $L^1$ infima for $(g * g)(u) \ge 1$ on $[a, a + L]$ coincide; moreover, Young's inequality $\|g\|_1^2 \ge \|g * g\|_1 \ge L$ rules out any $L^1$ norm strictly below $\sqrt{2}$ on $[-1, 1]$. Theorems 1 and 2 of Barnard and Steinerberger [BarnardSteinerberger2020] treat integrated and minimum *autocorrelation* (difference convolution $\int_{\mathbb{R}} f(x)f(x + t)\,dx$), and de Dios Pont and Madrid [deDiosPontMadrid2021] analyze existence of weighted autocorrelation extremizers (Theorem 1) together with autoconvolution constants (Theorem 5.1); difference-basis autocorrelation constants do not transfer to the one-sided sumset problem $(9)$.
3. **Fourier transform asymmetry and Sidon peak bounds:** Difference sets govern $|\widehat{\mu}(\xi)|^2 \ge 0$, whereas sumsets govern the complex square $\widehat{\mu}(\xi)^2 \in \mathbb{C}$; asymmetry of $\mu$ on $[0, 1]$ does not by itself force $\operatorname{Re}(\widehat{\mu}(\xi)^2) < 0$ at a chosen frequency. Similarly, Sidon-type $L^\infty$ autoconvolution inequalities control upper peaks $\sup_t (f * f)(t)$ rather than uniform lower coverage $(f * f)(t) \ge 1$ on $[0, 1]$.
4. **December 2026 continuous measure certificates:** Unlike difference-basis inequalities, Eriksson's December 10, 2026 working paper [Eriksson2026Dec10] directly tests infeasibility of the continuous probability-measure decomposition $\mu * \mu = \frac{179}{200} U + \nu$ ($\nu \ge 0$) on $[0, 1]$ (Corollary 5.4, $\lambda^* < 179/400 = 0.4475$, backed by an external Python integer checker across $208$ splits and $209$ leaves with minimum reported margin $5.662378621292 \times 10^{-6}$), and Moenius's December 16, 2026 external Python/C++ repository [Moenius2026Dec16] tests continuous autoconvolution infeasibility at $\beta = 0.8299$ ($\lambda^* < 0.41495$). Neither continuous computation supplies an effective finite-$n$ bound or a theorem-prover kernel proof; our discrete Lean `4.37.0` theorem $\lambda^* \le 0.422777$ improves upon $0.4475$ by $-0.024723$ while certifying explicit finite-$n$ and all-$k$ bounds inside the Lean kernel.

## 3. Next-Generation Laplace-Fourier-SDP Certificate and Zero-Pivot-Safe Integer Congruence SOS

### 3.1. Rational Padé Laplace Tilt, Stereographic Rotation, and Sum-Difference Separation

Let $A \subseteq \{0, 1, \dots, n\}$ be an additive $2$-basis supported on $[0, n]$ of cardinality $k = |A|$ with $n \ge N_0 = 10{,}000{,}000$. For each $m \in \{0, 1, \dots, 2n\}$, let $r_m := \#\{(a, b) \in A^2 : a + b = m\}$ be the ordered representation count, and let $d_m := \#\{a \in A : 2a = m\} \in \{0, 1\}$ be the diagonal indicator (satisfying $\sum_{m=0}^n d_m \le k$). Because $A$ is duplicate-free and covers $\{0, \dots, n\}$, every $m \le n$ admits either an off-diagonal pair $a \ne b$ (contributing $r_m \ge 2$) or a diagonal witness $2a = m$ (contributing $r_m \ge 1$ and $d_m = 1$). Consequently, the diagonal-corrected representation surplus

$$
\nu_m := r_m + d_m \mathbf{1}_{m \le n} - 2 \mathbf{1}_{m \le n} \ge 0 \qquad (0 \le m \le 2n) \tag{12}
$$

is nonnegative at every integer $m$ (`count_flatMap_add_ge_two` in `Erdos791/LaplaceSdpCore.lean`) and is shared identically across all frequencies and decay weights.

To work entirely over exact rationals $\mathbb{Q}$ and Gaussian rationals $\mathbb{Q}(i)$ (`Qi`) without irrational square roots or transcendental axioms in the large-$n$ verifier, we pair a period-$P = 6$ rational stereographic unit rotation $\zeta_n \in S^1(\mathbb{Q}(i))$ with a rational Padé $(1, 1)$ Laplace decay $\rho_n \in (0, 1) \cap \mathbb{Q}$ corresponding to tilt $\lambda = 5/4 = 1.25$ ($M_{\mathrm{tilt}} = 8, p_{\mathrm{tilt}} = 5$):

$$
\rho_n := \frac{8n - 5}{8n + 5}, \qquad \zeta_n := \frac{1 - \tau_n^2 + 2 i \tau_n}{1 + \tau_n^2} \in S^1(\mathbb{Q}(i)), \qquad \tau_n := \frac{\alpha_{\mathrm{rat}}}{2n}, \qquad \alpha_{\mathrm{rat}} := \frac{10471974}{10000000} < \frac{\pi}{3}. \tag{13}
$$

By construction, $|\zeta_n|^2 = \operatorname{Re}(\zeta_n)^2 + \operatorname{Im}(\zeta_n)^2 = 1$ holds as an exact algebraic identity over $\mathbb{Q}$, while $\zeta_n^n$ is *not* an exact sixth root of unity. Instead, we anchor $\zeta_n^n$ and $\rho_n^{n+1}$ to the rational unit approximation to the sixth turn $w_6 := \frac{236052993 + 408855776 i}{472105985} \in S^1(\mathbb{Q}(i))$ ($236052993^2 + 408855776^2 = 472105985^2$ and $2\operatorname{Re}(w_6) - 1 = 1/472105985$) and the rational exponential anchor $e_{\mathrm{base}} := \frac{286504797}{10^9} \approx e^{-5/4}$ via exact truncated factorial Taylor polynomials (`polyC_int` of degree $12$ and `polyS_int` of degree $13$ scaled by $D_{\mathrm{tay}} = 13!$; `polyE_int` of degree $14$ scaled by $D_{\mathrm{etay}} = 14!$). The bivariate Padé one-step remainder polynomials vanish identically at $h = 0$ and certify step errors $\varepsilon_{\mathrm{tay\_step}} = 2 \times 10^{-9}$ and $\varepsilon_{\mathrm{exp\_step}} = 10^{-9}$ across all $n \ge N_0 = 10^7$. Combined with the $R = 72$ Laplace integral table $I_r \approx \int_0^1 e^{(-\lambda + i r \alpha_{\mathrm{rat}})x}\,dx$ quantized at scale $D_I = 10^8$ ($I_{0,\mathrm{ub}} / D_I = 57079617 / 10^8 \ge (1 - e_{\mathrm{base}})/\lambda$), this yields certified finite-$N_0$ normalized geometric-sum approximations for $\frac{1}{n}\sum_{m=0}^n (\rho_n \zeta_n^r)^m$ with exact error allowances $\varepsilon_{S_0} = 2 \times 10^{-7}$ at $r = 0$ and $\varepsilon_{S_n} = 10^{-6}$ for $1 \le r \le 72$ (hence $n\varepsilon_{S_0}$ and $n\varepsilon_{S_n}$ on the unnormalized sums).

For each harmonic $r \in \{0, 1, \dots, R\}$ ($R = 72$), define the Laplace-tilted exponential sum $L_r := \sum_{a \in A} (\rho_n \zeta_n^r)^a \in \mathbb{Q}(i)$ (so $L_0 = \sum_{a \in A} \rho_n^a \in \mathbb{Q}_{>0}$). A central algebraic discipline of the proof is maintaining a strict separation between the Hermitian modulus square $|L_r|^2 = L_r \overline{L_r}$ and the complex convolution square $L_r^2$:

$$
|L_r|^2 = \sum_{a, b \in A} \rho_n^{a+b} \zeta_n^{r(a-b)}, \qquad L_r^2 = 2 \sum_{m=0}^n (\rho_n \zeta_n^r)^m + \sum_{m=0}^{2n} \nu_m (\rho_n \zeta_n^r)^m - \sum_{m=0}^n d_m (\rho_n \zeta_n^r)^m. \tag{14}
$$

Because $\rho_n^{a+b} > 0$ for every pair $(a, b) \in A^2$ and $|a - b| \le n$ places $\zeta_n^{|a-b|}$ inside the rational difference-arc chord $2\operatorname{Re}(z) - 1 \ge 0$ (with certified endpoint margin $+2.577349 \times 10^{-7} > 0$ at $\alpha_{\mathrm{rat}}$), any real cosine polynomial $K(\theta) = w_0 + 2\sum_{r=1}^R (w_r^+ - w_r^-)\cos(r\theta) \ge 0$ on $[0, \alpha_{\mathrm{rat}}]$ certified via Fejér–Riesz–Lukács arc sum-of-squares (`checkTrigArcReal`) yields $0 \le \sum_{a,b \in A}\rho_n^{a+b} K(\theta_{|a-b|}) = w_0 L_0^2 + 2\sum_{r=1}^R (w_r^+ - w_r^-)|L_r|^2$. Crucially, $|L_r|^2 = |L_r^2|$ connects the difference-arc modulus $|L_r|^2$ to the sumset vector $L_r^2 \in \mathbb{Q}(i)$ only through phase-cone linearizations (for $+2 w_r^+ |L_r|^2$) and $2 \times 2$ disk or $3 \times 3$ PSD Gram inequalities (for $-2 w_r^- |L_r|^2$).

### 3.2. Sideband Phase-Cone Unlocking and Degree-12 Discrete-Derivative SOS Envelope

**The 64-leaf baseline and unconstrained frequencies.** Diagnosing the $64$-leaf baseline certificate ($P = 6, R = 36, \lambda = 1/2$, cones restricted exclusively to $r \in \{6, 12, 18, 24\}$) reveals that the unrounded estimate of $0.432332159219$ came from leaving $32$ of $36$ harmonics unconstrained in the Laplace–Fourier method. Whenever an active positive kernel weight $w_r^+ > 0$ sits on an unconed harmonic $r \notin \mathcal{C}$, bounding $2 w_r^+ |L_r^2|$ by the triangle inequality incurs a phase-destroying penalty $2 w_r^+\bigl(2|I_r(\lambda)|n + \sum_{m=0}^{2n} \nu_m \rho_n^m\bigr)$. On Zaretsky's bottleneck leaf $57$, unconed positive weights inflated the sum-arc baseline by $+22.68$%. Worse yet, increasing $\lambda$ above $1/2$ without sideband cones degraded the $1$-leaf bound (from $0.450195$ at $\lambda = 0.70$ to $0.462689$ at $\lambda = 1.25$) because strong exponential damping amplifies $|I_5(\lambda)|$ and shifts optimal dual weight onto non-multiple sidebands $r \equiv \pm 1 \pmod{6}$.

The production tree allows phase-cone splits at any harmonic $1 \le r \le 72$. At the root, an axis-aligned `split4` on harmonic $5$ gives four subtrees with $702, 44, 1, 1$ leaves, respectively. The first two begin with bisections and the other two quadrants are immediate leaves. A rotated split `split4Rot` uses the four ray numerators $(21, 20)$, $(-20, 21)$, $(-21, -20)$ and $(20, -21)$, each over $29$. The identity $21^2 + 20^2 = 29^2$ gives unit length, and successive rays differ by a quarter turn. Harmonic $5$ is coned on every leaf. Some higher sidebands $r \equiv \pm 1 \pmod{6}$ retain unconed positive weights, charged through $s_{w,i}$. The $27$ harmonics with active cones across the $748$ leaves are

$$
\begin{aligned}
\mathcal{H}_{\mathrm{coned}} = \{&5, 12, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 29,\\
&30, 31, 32, 33, 34, 35, 36, 37, 40, 42, 43, 46, 47, 53\}.
\end{aligned} \tag{15}
$$

The production certificate uses the rational Laplace tilt $\lambda = 5/4 = 1.25$ ($\rho_n = (8n - 5)/(8n + 5)$), where $e^{-5t/4}$ strongly suppresses excess sumset mass on $t = m/n \in (1, 2]$. In our tested multi-tilt ablation experiments at $600$–$748$ leaves, single-tilt $\lambda = 5/4$ with selective $3 \times 3$ PSD Gram blocks outperformed our tested two-tilt $(\lambda_1, \lambda_2)$ configurations by more than $0.0031$. Distinct decay rates can produce non-collinear phases $\arg L_r(\rho_{n,1})^2 \ne \arg L_r(\rho_{n,2})^2$ that dilute the phase-cone branching budget across twice as many complex coordinates while introducing an $\ell_1$-amplified polynomial product error.

To dominate the sumset surplus $\sum_{m=0}^{2n} \nu_m (\rho_n \zeta_n^r)^m$ cleanly up to $\lambda = 5/4$ (where a degree-$4$ trigonometric approximation to $e^{5t/4}$ on $t \in [0, 2]$ would lose more than $4 \times 10^{-3}$), we replace low-degree $L^\infty$ polynomial fitting by a degree-$12$ discrete-derivative Fejér–Riesz–Lukács envelope:

**Lemma 4 (Degree-12 Discrete-Derivative SOS Trigonometric Lower Envelope).** Let $\operatorname{funcE}(z) := \frac{e_0}{D_E} + \sum_{j=1}^{12}\frac{a_{E,j}\operatorname{Re}(z^j) + b_{E,j}\operatorname{Im}(z^j)}{D_E}$ ($D_E = 10^5$) be the degree-$12$ trigonometric polynomial stored in `Erdos791/LaplaceSdpCore.lean`. Combining its complex Fejér–Riesz–Lukács discrete-derivative arc SOS certificate ($B_{\mathrm{up}}/D_{wm} = 295/10^6$ on rational chord $8\operatorname{Re}(z) + 14\operatorname{Im}(z) - 8 \ge 0$) with $K_{\mathrm{grid}} = 32$ outward-rounded integer interval-box anchors at scale $D_{\mathrm{box}} = 10^8$ (`env_grid_thresh` $= 99{,}995{,}489 \le 10^8 - 4500$) proves that for every $n \ge 10{,}000{,}000$ and every integer $0 \le m \le 2n$,

$$
\rho_n^m \, \operatorname{funcE}(\zeta_n^m) \le 1 \tag{16}
$$

(`Erdos791.LaplaceSdp.rho_mul_funcE_le_one`, with Lean threshold slack $5 \times 10^{-6}$ and exact discrete-to-anchor slack $> +6.700195 \times 10^{-6}$ below $1$).

On each leaf, with $M_{\mathrm{base}} = M_{\mathrm{base,num}} / 10^5$ and $\delta_M = \delta_{M,\mathrm{num}} / 10^6$ (so $M_{\mathrm{fin}} := M_{\mathrm{base}} + \delta_M = (10 M_{\mathrm{base,num}} + \delta_{M,\mathrm{num}}) / 10^6$), the sum-arc inequality (`checkTrigArcGLaplace`, verified on rational chord $8\operatorname{Re}(z) + 14\operatorname{Im}(z) - 8 \ge 0$ covering $\theta \in [0, 2\alpha_{\mathrm{rat}}]$ with certified endpoint margin $> +0.12435436 > 0$) certifies $w_{0,\mathrm{eff}} + 2 s_w - \sum_{r=1}^{72}(u_{\mathrm{eff},r}\operatorname{Re} z^r + v_{\mathrm{eff},r}\operatorname{Im} z^r) \le M_{\mathrm{base}}\operatorname{funcE}(z) + \delta_M$ for $z = \zeta_n^m$ ($0 \le m \le 2n$). Multiplying by $\nu_m \rho_n^m \ge 0$ and applying Lemma 4 bounds the weighted surplus by $(M_{\mathrm{base}} + \delta_M)\sum_{m=0}^{2n}\nu_m \le M_{\mathrm{fin}}(k^2 + k - 2n)$ (since $\sum_{m=0}^{2n}\nu_m = k^2 + \sum_{m=0}^n d_m - 2(n + 1) \le k^2 + k - 2n - 2 < k^2 + k - 2n$) without ever needing an upper bound on $\sum_{m=0}^{2n}\nu_m \rho_n^m$ separately.

### 3.3. Universal Zero-Pivot-Safe Exact Integer Congruence PSD Certification

In the unlifted second-order cone relaxation (plain leaves), negative difference-kernel terms $-2 w_r^- |L_r|^2$ are bounded via $u_r^2 + v_r^2 \le (2 w_r^-)^2$, discarding positive-definite slack whenever $(u_r, v_r)$ lies strictly inside the disk of radius $2 w_r^-$. Lifting to the $3 \times 3$ outer-moment matrix on $[L_0, \operatorname{Re} L_r, \operatorname{Im} L_r]^{\mathsf{T}}$ couples $\operatorname{Re} L_r$ and $\operatorname{Im} L_r$ linearly against $L_0$. Because $\theta_a = 2a\arctan(\alpha_{\mathrm{rat}}/(2n)) \le \alpha_{\mathrm{rat}} a/n \in [0, \alpha_{\mathrm{rat}}]$ spans less than one-sixth of the unit circle, the bound $\sum_{a \in A}\rho_n^a \sum_{r=1}^{72}(p_r \operatorname{Re}\zeta_n^{ra} + q_r \operatorname{Im}\zeta_n^{ra}) \le W_{\max} L_0$ follows from `checkTrigArcGen` on the rational chord $24\operatorname{Re}(z) + 14\operatorname{Im}(z) - 24 \ge 0$ with endpoint margin $> +0.12435765$. Of the $171$ PSD leaves, $168$ have $W_{\max} < 0$. The positive values on leaves $63$, $311$ and $609$ are $62$, $64{,}681$ and $75$ millionths, respectively. Thus the observed maximum is $W_{\max} = 0.064681$ on leaf $311$. Including the diagonal terms, $w_{0,\mathrm{eff}} = w_0 + W_{\max} + \sum_{r=1}^{72} s_r$ exceeds $w_0$ on $6$ leaves and falls below it on the other $165$. In single-leaf continuous tests, $4 \times 4$ blocks on $[k, L_0, \operatorname{Re} L_r, \operatorname{Im} L_r]^{\mathsf{T}}$ yielded the same asymptotic value as $3 \times 3$ blocks to solver precision.

A critical pitfall in formalizing $3 \times 3$ PSD dual certificates is relying on leading Sylvester minor determinants ($\Delta_1 \ge 0, \Delta_2 \ge 0, \Delta_3 \ge 0$). As noted in Section 5.2 of [RefereeAdjudication2026Dec17], leading minors fail to characterize positive semidefiniteness whenever a leading pivot vanishes (for instance, $\operatorname{diag}(0, -1, -1)$ has all three leading minors equal to $0$ yet is negative semidefinite). In our $748$-leaf production certificate, $171$ bottleneck leaves activate $3 \times 3$ PSD lifting across all $72$ harmonics ($171 \times 72 = 12{,}312$ harmonic $3 \times 3$ blocks), and **$8{,}163$ of those $12{,}312$ blocks have zero leading entry $2 s_r = 0$** ($7{,}378$ identically zero $3 \times 3$ blocks with $s_r = p_r = q_r = w_r^- = u_r = v_r = 0$, plus $785$ nonzero blocks with $s_r = p_r = q_r = 0$ whose active constraint sits entirely in the trailing $2 \times 2$ submatrix; overall $7{,}378$ rank-$0$, $109$ rank-$1$, $676$ rank-$2$, and $4{,}149$ rank-$3$ blocks). Rather than branching over all $2^3 - 1 = 7$ principal minors, we certify every PSD block via full-diagonal-pivoted exact rational $L D L^{\mathsf{T}}$ factorization cleared to an exact integer sum-of-squares congruence identity:

**Theorem 5 (Universal Zero-Pivot-Safe Exact Integer SOS Congruence and $3 \times 3$ Harmonic Gram Bound).** Let $Q \in \mathbb{Z}^{d \times d}$ be a symmetric integer matrix, $D_Q \in \mathbb{Z}_{>0}$ a positive integer scale, and $\{(d_j, v_j)\}_{j=1}^m$ a finite list of integer weights $d_j \in \mathbb{Z}_{\ge 0}$ and integer vectors $v_j \in \mathbb{Z}^d$. If the exact integer matrix identity

$$
D_Q \, Q = \sum_{j=1}^{m} d_j \, v_j v_j^{\mathsf{T}} \tag{17}
$$

holds (`checkPsdCongruence D_Q Q factors = true`), then $x^{\mathsf{T}} Q x = \frac{1}{D_Q}\sum_{j=1}^m d_j (v_j^{\mathsf{T}} x)^2 \ge 0$ for every rational vector $x \in \mathbb{Q}^d$ (`Erdos791.LaplaceSdp.psd_congruence_quadForm_nonneg`). Specializing $d = 3$ to the harmonic block

$$
Q_r = \begin{pmatrix} 2 s_r & p_r & q_r \\ p_r & 4 w_r^- - 2 u_r & -2 v_r \\ q_r & -2 v_r & 4 w_r^- + 2 u_r \end{pmatrix} \tag{18}
$$

evaluated at $x = [L_0,\, \operatorname{Re} L_r,\, \operatorname{Im} L_r]^{\mathsf{T}} \in \mathbb{Q}^3$ ($D_{\mathrm{coeff}} = 10^6$) yields (`Erdos791.LaplaceSdp.psd3_wm_bound_congruence`):

$$
-\frac{2 w_r^-}{D_{\mathrm{coeff}}}\,|L_r|^2 \le \frac{s_r}{D_{\mathrm{coeff}}}\,L_0^2 + L_0\left(\frac{p_r}{D_{\mathrm{coeff}}}\operatorname{Re} L_r + \frac{q_r}{D_{\mathrm{coeff}}}\operatorname{Im} L_r\right) - \left\langle \left(\frac{u_r}{D_{\mathrm{coeff}}}, \frac{v_r}{D_{\mathrm{coeff}}}\right),\, L_r^2 \right\rangle. \tag{19}
$$

Notice that $(19)$ evaluates $w \cdot w = L_r^2 = (\operatorname{Re} L_r)^2 - (\operatorname{Im} L_r)^2 + 2 i (\operatorname{Re} L_r)(\operatorname{Im} L_r)$ against $(u_r, v_r)$ while charging $w.\mathrm{normSq} = |L_r|^2 = (\operatorname{Re} L_r)^2 + (\operatorname{Im} L_r)^2$ against $-2 w_r^-$, preserving the exact algebraic distinction between $L_r^2$ and $|L_r|^2$ and verifying all $12{,}312$ blocks (including all $8{,}163$ zero-leading-pivot blocks) by pure integer arithmetic without division.

### 3.4. Adaptive 748-Leaf Pythagorean Phase-Cone Tree and Numerical vs. Formal Margins

At each harmonic $r \in \{1, \dots, 72\}$, a phase cone $\mathcal{C}_r = [(x_1, y_1, d_1), (x_2, y_2, d_2)]$ on $L_r^2 \in \mathbb{Q}(i)$ is specified solely by integer Pythagorean triples $x_1^2 + y_1^2 = d_1^2$, $x_2^2 + y_2^2 = d_2^2$ with $d_1, d_2 > 0$ and strict convexity $x_1 y_2 - y_1 x_2 > 0$. Whenever $L_r^2$ lies in $\mathcal{C}_r$ ($x_1 \operatorname{Im}(L_r^2) - y_1 \operatorname{Re}(L_r^2) \ge 0$ and $y_2 \operatorname{Re}(L_r^2) - x_2 \operatorname{Im}(L_r^2) \ge 0$), any dual vector $(a_r, b_r) \in \mathbb{Z}^2$ satisfying the two linear integer inequalities $2 w_r^+ d_1 \le a_r x_1 + b_r y_1$ and $2 w_r^+ d_2 \le a_r x_2 + b_r y_2$ certifies $2 w_r^+ |L_r|^2 = 2 w_r^+ |L_r^2| \le a_r \operatorname{Re}(L_r^2) + b_r \operatorname{Im}(L_r^2)$ without square roots. Starting from the unconstrained root, our adaptive closed-cone cover tree (adjacent closed cones share boundary rays) applies $81$ axis-aligned four-quadrant splits (`split4`), $78$ $\arctan(20/21) \approx 43.60^\circ$-rotated four-quadrant splits (`split4Rot`), and $270$ binary Pythagorean ray bisections (`bisect`, drawn from a low-height primitive Pythagorean dictionary with $d_{\max} = 733$), yielding $1 + 3(81 + 78) + 270 = 748$ leaves partitioned across $30$ Lean modules `Erdos791/CertLeaves/Chunk00.lean` through `Chunk29.lean`.

**Theorem 6 (Period-6, Horizon-72 Laplace–Fourier–SDP Large-$n$ Bound).** The inductive Pythagorean phase-cone cover tree `Erdos791.LaplaceSdp.masterTree` ($748$ leaves, $81$ `split4` nodes, $78$ `split4Rot` nodes, $270$ `bisect` nodes, maximum depth $20$, maximum Pythagorean hypotenuse $d_{\max} = 733$) covers $(\mathbb{Q}(i))^{72}$ completely from the unconstrained root `List.replicate 72 none` (`Erdos791.LaplaceSdp.coneTree_covers`, `Erdos791.LaplaceSdp.masterTree_shape`) and satisfies every leaf certificate check (`Erdos791.LaplaceSdp.masterTree_valid`). Consequently (`Erdos791.LaplaceSdp.erdos791_laplace_sdp_list`, `Erdos791.LaplaceSdp.basis_laplace_sdp_large_n`, re-exported as `Erdos791.basis_laplace_sdp_large_n`), for every integer $n \ge 10{,}000{,}000$ and every $A : \operatorname{Finset}\mathbb{N}$ satisfying `isAdd2Basis A n`,

$$
1000000 \, n \le 422777 \, |A|^2 + 9780000 \, |A|. \tag{20}
$$

Following Section 2.4 of [RefereeAdjudication2026Dec17], Table 2 separates numerical diagnostics from exact rational margins. The $K$, $G_{\mathrm{lap}}$ and $W$ grid values, including the top-$25$ figures, are approximate minima computed in binary64 arithmetic at $16{,}385$ nodes per arc. The exact SOS slacks in the formal column certify the inequalities throughout the arcs. In the $n \to \infty$ continuous comparison model with exact $\alpha_6 = \pi/3$ Laplace integrals, leaf `296` evaluates to $0.4227690345666491$ (and at the rational angle $\alpha_{\mathrm{rat}} = 10471974/10^7$ to $0.4227690425910673$), whereas after charging all finite-$N_0$ ($N_0 = 10^7$) geometric-sum allowances ($\varepsilon_{S_0} = 2 \times 10^{-7}$, $\varepsilon_{S_n} = 10^{-6}$), $D_I = 10^8$ table rounding, and $\ell_1$ SOS remainders in `checkRatioPairedInt`, the exact formal rational upper bound on leaf `296` is $43040550000000 / 101804618904827 \approx 0.4227760043013064$, still strictly below $c_{\mathrm{new}} = 422777 / 1000000 = 0.422777$ by the exact positive rational margin $101366726044579 / 101804618904827000000$. Similarly, $50$-digit numerical eigenvalue decomposition of boundary-rank $3 \times 3$ PSD blocks shows numerical rounding noise down to $-4.0784 \times 10^{-56}$ at zero eigenvalues, whereas the exact integer congruence $(17)$ certifies nonnegativity over $\mathbb{Q}$ with zero rounding error.

**Table 2.** *Production certificate diagnostics (`certificate_lab/production_cert/nextgen_certificate.json`, $748$ leaves, $171$ PSD leaves, $P = 6, R = 72, \lambda = 5/4, N_0 = 10^7$), separating $50$-digit numerical checks and approximate binary64 grid minima (`verify_nextgen_cert_mpmath50.py`) from exact formal Lean rational margins (`verify_nextgen_cert_exact.py` and `Erdos791/LaplaceSdpTree.lean`).*

| Diagnostic Quantity | Numerical Audit | Exact Formal Lean Rational Value / Margin | Notes / Bottleneck Witness |
| :--- | :--- | :--- | :--- |
| Certified constant $c_{\mathrm{new}}$ | $0.4227770000000000$ | $422777 / 1000000$ | Target asymptotic upper bound |
| Worst leaf quadratic ratio | $0.4227690345666491$ ($\pi/3$ cont. $n\to\infty$) | $\frac{43040550000000}{101804618904827} \approx 0.4227760043013064$ | Leaf `296` ($\alpha_{\mathrm{rat}}$ cont.: $0.4227690426$) |
| Quadratic slack $c_{\mathrm{new}} - A_i/B_i$ | $7.9654333509 \times 10^{-6}$ (vs. $\pi/3$ cont.) | $\frac{101366726044579}{101804618904827000000} \approx 9.9569869359 \times 10^{-7}$ | +0.9957 ppm formal slack at $N_0 = 10^7$ |
| Large-$n$ linear bound $d_{\mathrm{large}}$ | $9.779492983368725$ (max req.) | $\frac{489}{50} = 9.78 \;\Bigl(\text{slack } \frac{922378571156811}{1819227445922125000}\Bigr)$ | Formal slack $+5.070166 \times 10^{-4}$ at $K_{\min}=4472$ |
| Envelope $\rho_n^m \operatorname{funcE}(\zeta_n^m) \le 1$ | $\sup_{[0,2]} e^{-\lambda t}\operatorname{funcE} \le 0.9999834458$ | $1 - \text{UB}_{\mathrm{anchor}} > +6.700195 \times 10^{-6}$ | Lean threshold slack $5 \times 10^{-6}$; $32$ anchors |
| Envelope derivative SOS slack | $\max \mathcal{D} \le 1.865421 \times 10^{-4} < 2.95 \times 10^{-4}$ | $\frac{6236974219}{10^{16}} = 6.236974219 \times 10^{-7}$ | Certified $B_{\mathrm{up}}/D_{wm} = 295/10^6$ |
| Difference-arc $K \ge 0$ min slack | $\approx 1.413013 \times 10^{-5}$ (binary64, 748 leaves) | $\frac{93277091}{10^{16}} = 9.3277091 \times 10^{-9}$ | Top-25 grid: $\approx 2.392601 \times 10^{-5}$ |
| Sum-arc $G_{\mathrm{lap}}$ min slack | $\approx 1.438453 \times 10^{-5}$ (binary64, 748 leaves) | $\frac{3912231}{2.5 \times 10^{15}} = 1.5648924 \times 10^{-9}$ | Uses $M_{\mathrm{base}} E + \delta_M$; top-25: $\approx 4.277243 \times 10^{-5}$ |
| PSD linear $W \le W_{\max}$ min slack | $\approx 2.790641 \times 10^{-5}$ (binary64, 171 leaves) | $\frac{38427943}{10^{16}} = 3.8427943 \times 10^{-9}$ | Top-25 PSD grid: $\approx 6.725795 \times 10^{-5}$ |
| Harmonic $3 \times 3$ PSD blocks | $\lambda_{\min} \ge -4.0784 \times 10^{-56}$ (50d eig.) | $D_Q Q = \sum_j d_j v_j v_j^{\mathsf{T}} \;\text{(exact } \mathbb{Z}\text{ equality, } 0\text{ slack loss)}$ | $12{,}312$ blocks ($8{,}163$ zero-pivot, $7{,}378$ zero) |
| Rational chord endpoint margins | Strict interior arc inclusion | $K: > +2.5773 \times 10^{-7};\; W: > +0.12435765;\; G: > +0.12435436$ | Outward-rounded lower margins for $n \ge 10^7$ |

## 4. Finite Bounds and Comparisons with Tabulated Closed-Form Bounds

### 4.1. Leaf-Paired Finite-Error Retention and Pure-Quadratic 0.43233 Dominance from 10,000,000

On each leaf $i \in \{0, \dots, 747\}$, assembling the difference-arc inequality, the $2 \times 2$ SOCP or $3 \times 3$ congruence Gram bounds, the Pythagorean dual-cone inequalities, the sum-arc envelope inequality, and the finite-$N_0$ geometric-sum bounds at common integer scale $10^{14}$ (`assemble_laplace_ineq` and `scale_1e14_laplace_alg` in `Erdos791/LaplaceSdpCore.lean`) produces explicit integers $A_{14,i}, B_{14,i}, C_{14,i} \in \mathbb{Z}$ such that $B_{14,i} > 0$ and

$$
B_{14,i}\, n \le A_{14,i}\, k^2 + C_{14,i}\, k \qquad (n \ge N_0 = 10{,}000{,}000). \tag{21}
$$

In the numerator notation of Section 3.2, $m_{\mathrm{Fin},i} = 10 M_{\mathrm{base,num},i} + \delta_{M,\mathrm{num},i} = 10^6 M_{\mathrm{fin},i}$. Writing $s_{w,i} = \sum_{r \notin \mathcal{C}_i} w_{r,i}^+$, $s_{wI,i} = \sum_{r \notin \mathcal{C}_i} w_{r,i}^+ I_{\mathrm{abs},r}$, $s_{u,i} = \sum_{r=1}^{72}(|u_{\mathrm{eff},r,i}| + |v_{\mathrm{eff},r,i}|)$, and $\mathrm{bi}_i = \sum_{r=1}^{72}(u_{\mathrm{eff},r,i} I_{\mathrm{re},r} + v_{\mathrm{eff},r,i} I_{\mathrm{im},r})$, the exact scaled coefficients are $A_{14,i} = 10^8 m_{\mathrm{Fin},i}$, $C_{14,i} = 10^8(m_{\mathrm{Fin},i} + 2 s_{w,i} + s_{u,i})$, and $B_{14,i} = 2(10^8 m_{\mathrm{Fin},i} - w_{0,\mathrm{eff},i} I_{0,\mathrm{ub}} - 2 s_{wI,i} + \mathrm{bi}_i) - 40 w_{0,\mathrm{eff},i} - 400 s_{w,i} - 200 s_{u,i}$.

As highlighted in both Round 1 referee adjudications ([RefereeAdjudication2026Dec17], Section 5.2), bounding $\max_i (A_{14,i}/B_{14,i})$ and $\max_i (C_{14,i}/B_{14,i})$ independently can artificially inflate the linear coefficient when a deep non-bottleneck leaf with very small quadratic ratio $A_{14,i}/B_{14,i} \ll c_{\mathrm{new}}$ carries larger dual weights. Instead, we keep each leaf's linear error *paired* with its own quadratic slack: for $n \ge N_0 = 10{,}000{,}000$, elementary pair counting $k(k + 1) \ge 2(n + 1) \ge 20{,}000{,}002$ forces $k \ge K_{\min} := 4472$ (since $4471 \times 4472 = 19{,}994{,}312 < 20{,}000{,}002 \le 20{,}003{,}256 = 4472 \times 4473$). On every leaf $i$, `checkRatioPairedInt` verifies the three exact integer inequalities

$$
\begin{aligned}
&B_{14,i} > 0, \qquad 10^6 A_{14,i} \le 422777\, B_{14,i},\\
&(10^6 A_{14,i} - 422777\, B_{14,i}) \cdot 4472 + 10^6 C_{14,i} \le 9780000\, B_{14,i}.
\end{aligned} \tag{22}
$$

Because $10^6 A_{14,i} - 422777 B_{14,i} \le 0$ and $k \ge 4472$, monotonicity (`paired_finite_int_close`) gives $(10^6 A_{14,i} - 422777 B_{14,i}) k + 10^6 C_{14,i} \le 9780000 B_{14,i}$, and multiplying $(21)$ by $10^6$ and canceling $B_{14,i} > 0$ yields $10^6 n \le 422777 k^2 + 9780000 k$ ($d_{\mathrm{large}} = 9.78 < 10$). Furthermore, because $k \ge 4472 > 1024$ and $9553 \times 1024 = 9{,}782{,}272 \ge 9{,}780{,}000$, we have $9780000 k \le 9553 k^2$, whence $10^6 n \le (422777 + 9553)k^2 = 432330 k^2$, i.e., $100000\,n \le 43233\,k^2$ for every $n \ge 10{,}000{,}000$ (`Erdos791.basis_pure_043233_above_threshold`).

### 4.2. Lean-Verified 20-Frequency Midpoint-Convexity Intermediate Fourier Bridge

If one bridges the finite regime $n < N_0 = 10^7$ solely by elementary pair counting $n < 0.5 k^2 + 0.5 k$, the gap $(0.5 - 0.422777)\sqrt{2 N_0} \approx 345.4$ requires a uniform linear penalty of nearly $346 k$ (specifically $1545909991543 / 4471000000 \approx 345.764 k$ at $k = 4471$). Following the midpoint-convexity method introduced in Appendix A of [RefereeAdjudication2026Dec17] (which checked $17$ frequencies from Table 3 of [Eriksson2026Dec09] in an external Python script to obtain $n + 1 < 0.4484 k^2 + 2 k$), we solved a column-generation second-order cone program over $728$ rational-$\pi$ frequencies $\{\pi p / q : q \in \{1, 2, 4, 6, 8, 10, 12, 20, 24, 40\},\; 0 < p/q \le 13\}$ (identifying the $1$-leaf unconed SOCP feasibility boundary at $c_{\mathrm{mid}} \approx 0.44810$), pruned the optimum to $20$ frequencies quantized in millionths ($8$ in $P$: $p/q \in \{17/10, 39/10, 71/12, 95/12, 10/1, 9/4, 487/40, 91/40\}$; $12$ in $D$: $p/q \in \{29/20, 61/20, 49/10, 167/24, 11/20, 9/1, 123/40, 83/12, 133/12, 361/40, 59/12, 517/40\}$), and formalized the entire analytic and interval proof in `Erdos791/IntermediateBridge.lean`:

**Theorem 7 (20-Frequency Midpoint-Convexity Intermediate Fourier Bridge and Uniform Stitching).** In `Erdos791/IntermediateBridge.lean`, let $a_0 = 100925 / 10^6$, $t = 2241 / 2500$, $\alpha_{\mathrm{slope}} = 7396 / 10000$, and let $\{(\theta_j, a_j, p_j)\}_{j=1}^{20}$ ($\theta_j = \pi p_j^{\mathrm{num}} / q_j^{\mathrm{den}}$, $8$ positive frequencies $j \in P$ and $12$ phase-directed negative frequencies $j \in D$ with $\|p_j\|_2 \le a_j$, $W_1 = \sum_{j=1}^{20} a_j = 1899075 / 10^6$, and $W_2 = \sum_{j=1}^{20} a_j \theta_j^2 < 229$) be the $20$-frequency rational-$\pi$ dual certificate `bridgeFreqs`. Then:

1. **Self-contained $\pi$ and chord bounds (`Erdos791.pi_S15_bounds`, `Erdos791.exp_chord_vecNorm_le`):** Cauchy Mean-Value Theorem Taylor enclosures prove $3141592653589793 < 10^{15}\pi < 3141592653589794$ and bound the unit-circle chord interpolation error over mesh $D_{\mathrm{mesh}} = 2048$ without external axioms.
2. **Kernel-verified functional inequalities (`Erdos791.F0_pos_on_Icc`, `Erdos791.Gt_neg_and_G1_bound`, `Erdos791.Gs_lt_slope`):** Adaptive dyadic chord-pruned interval evaluation at scale $S = 10^{15}$ via norm-contracting 2D disk rotations proves $F_0(u) := a_0 + \sum_{j \in P} a_j \cos(\theta_j u) - \sum_{j \in D} a_j \cos(\theta_j u) > 0$ on $[-1, 1]$ and $G_s(y) := a_0 + \Phi\bigl((s U_j + (1 - s)e^{i\theta_j y})_j\bigr) < -\frac{7396}{10000}(s - t)$ for all $y \in [0, 2]$ and $s \in [t, 1]$, where $U_j = \int_0^1 e^{i\theta_j x}\,dx$ and $\Phi(z) = \sum_{j \in P} a_j |z_j| - \sum_{j \in D} p_j \cdot (\operatorname{Re} z_j, \operatorname{Im} z_j)$.
3. **Telescoping midpoint discrepancy (`Erdos791.midpoint_uniform_vecNorm_le`):** For every $N \ge 1$, the discrete midpoint average $M_j := \frac{1}{N}\sum_{r=0}^{N-1} e^{i\theta_j(r + 1/2)/N}$ satisfies $\|M_j - U_j\|_2 \le \frac{\theta_j^2}{24 N^2}$.
4. **Unconditional intermediate bound and stitching combinators (`Erdos791.basis_intermediate_bound`, `Erdos791.basis_intermediate_bound_lt`, `Erdos791.basis_intermediate_bound_real`, `Erdos791.basis_intermediate_bound_eriksson`, `Erdos791.n2Flat_intermediate_bound`, `Erdos791.n2Flat_intermediate_bound_lt`, `Erdos791.n2Flat_intermediate_bound_real`, `Erdos791.basis_uniform_bridge_of_large_n`, `Erdos791.n2Flat_uniform_bridge_of_large_n`):** Every additive $2$-basis $A$ supported on $[0, n]$ satisfies $5000(n + 1) < 2241|A|^2 + 8500|A|$ (hence also $10000(n + 1) < 4484|A|^2 + 20000|A|$); moreover, for any parameters $0 \le c \le 0.4482$, $d \ge d_{\mathrm{large}} \ge 0$, and $K_{\mathrm{join}} \in \mathbb{N}$ satisfying $(0.4482 - c)K_{\mathrm{join}} + 1.7 \le d$ and $N_0 \le c(K_{\mathrm{join}} + 1)^2 + d(K_{\mathrm{join}} + 1)$, combining this intermediate bound below $N_0$ with $n \le c|A|^2 + d_{\mathrm{large}}|A|$ for $n \ge N_0$ yields the unconditional uniform bound $n \le c|A|^2 + d|A|$ for all $k \ge 1$.

*Proof mechanism of Theorem 7.* Set $N = n + 1$ and let $X, X'$ be independent uniform random variables on the quarter-shifted points $\{(a + 1/4)/N : a \in A\}$, with empirical Fourier moments $m_j = \mathbb{E}[e^{i\theta_j X}]$. Strict positivity $F_0 > 0$ on $[-1, 1]$ gives $0 < \mathbb{E}[F_0(X - X')] = a_0 + \sum_{j \in P} a_j |m_j|^2 - \sum_{j \in D} a_j |m_j|^2 \le a_0 + \Phi((m_j^2)_j)$ because $|m_j|^2 = |m_j^2|$ and $p_j \cdot (\operatorname{Re} m_j^2, \operatorname{Im} m_j^2) \le a_j |m_j^2|$. The shifted sum $(a + b + 1/2)/N$ is the midpoint of cell $a + b$ in $[0, 1]$ precisely when $a + b < N$. For $N \le a + b \le 2n = 2N - 2$ it lies in $(1, 2]$, with strict upper bound $2 - 1/N$.

Adjoining one extra copy of each diagonal pair to $A \times A$ gives at least two copies of every target midpoint. Let $Z_j$ be the mean of the phases $e^{i\theta_j(a+b+1/2)/N}$ over this augmented multiset and $D_j$ the mean over the added copies. Then $m_j^2 = \frac{k + 1}{k} Z_j - \frac{1}{k} D_j$ with $|D_j| \le 1$. Reserving two copies per target gives the vector $M$ weight $s = 2N/(k(k + 1))$ in $Z$. The remaining weight $1-s$ comes from excess sums in $[0, 2]$, which may include further copies of target midpoints.

For $u = \theta_j/(2N) > 0$, integrating the phase on each cell about its midpoint and summing gives $U_j = (\sin u/u) M_j$. Since $|M_j| \le 1$ and $|u - \sin u| \le u^3/6$, we obtain $\|M_j - U_j\|_2 \le u^2/6 = \theta_j^2/(24N^2)$ for every $N \ge 1$, without dividing by $\sin u$. If $5000 N \ge 2241 k^2 + 8500 k$, elementary pair counting $2N \le k(k + 1)$ already gives a contradiction for $1 \le k \le 23$. For $k \ge 24$, we have $N \ge 298$ and $(k + 1)(s - t) \ge \frac{17}{5} - t$; subadditivity and Lipschitz convexity of $\Phi$ (which avoids differentiating $|z_j|$ at $0$) yield

$$
\begin{aligned}
0 < k\,\mathbb{E}[F_0(X - X')]
&\le -\frac{7396}{10000}\left(\frac{17}{5} - \frac{2241}{2500}\right)
     + \frac{1899075 - 100925}{10^6}\\
&\quad + \frac{229}{12 \cdot 298 \cdot 24}\\
&< -0.050844 < 0,
\end{aligned} \tag{23}
$$

a contradiction.

### 4.3. Uniform Assembly for All Cardinalities and Classical Moser-Type Baseline

Instantiating `Erdos791.basis_uniform_bridge_of_large_n` in `Erdos791/MainTheorem.lean` at $N_0 = 10{,}000{,}000$, $K_{\mathrm{join}} = 4722$, $c_{\mathrm{new}} = 422777 / 1000000$, and $d_{\mathrm{unif}} = 122$ closes all sizes $k \ge 1$ in three exhaustive cases:

1. $n \ge 10{,}000{,}000$: Theorem 6 gives $n \le 0.422777 k^2 + 9.78 k \le 0.422777 k^2 + 122 k$.
2. $n < 10{,}000{,}000$ and $k \le 4722$: Theorem 7 gives $n < 0.4482 k^2 + 1.7 k$, and $(0.4482 - 0.422777) k + 1.7 \le 0.025423 \times 4722 + 1.7 = 121.747406 \le 122$, whence $n \le 0.422777 k^2 + 122 k$.
3. $n < 10{,}000{,}000$ and $k \ge 4723$: monotonicity gives $0.422777 k^2 + 122 k \ge 0.422777 \times 4723^2 + 122 \times 4723 = 10{,}006{,}977.966433 > 10{,}000{,}000 > n$.

**Classical Moser-type finite comparator.** Before comparing finite-regime bounds across $n \in [1, 10^{13}]$, we record the classical published Moser-type finite inequality of Güntürk and Nathanson ([GunturkNathanson2006], p. $241$; see Section 4.3 of [RefereeAdjudication2026Dec17]). For $N = n + 1 \ge 3$, let $H = \#\{a \in A : 2a \ge N\}$ and $S_j = \sum_{a \in A} e^{2\pi i j a / N}$ ($j \in \{1, 2\}$). The total surplus $R = k^2 + k - 2N$ satisfies $R \ge H^2$, $|S_j^2 + S_{2j}| \le R$, and $|S_j| \le \sqrt{R + k}$; testing against $\sin\theta + \frac{1}{2}\cos(2\theta)$ (which is $\ge 1/2$ on $[0, \pi)$ and $\ge -3/2$ on $[\pi, 2\pi)$) yields $k \le 4H + 3\sqrt{R + k} \le 7\sqrt{R + k}$, i.e., $n + 1 \le \frac{24}{49}k^2 + k$. In our earlier $590$-leaf version ($0.448 k^2 + 2520 k$), the un-paired $+2520 k$ linear term caused that earlier bound to fall below $\lceil\text{inv}((24/49)k^2 + k)\rceil$ at $n = 1.5 \times 10^9$ ($55{,}120$ vs. $55{,}339$). By contrast, our unified Lean `4.37.0` bounds surpass $\frac{24}{49}k^2 + k$ permanently for all $n \ge 785$ and require **$59{,}554$** elements at $n = 1.5 \times 10^9$.

### 4.4. Finite Comparisons from 1 to 10 Trillion and Permanent Integer Crossovers

Table 3 reports exact integer lower bounds on $g(n)$ across $21$ representative milestones spanning $n \in [1, 10^{13}]$ for the *tabulated closed-form analytical and machine-verified formula bounds* (in the **Gain** column, parenthesized starred figures `(+m*)` for $10^3 \le n < 10^8$ denote the gain over the strongest prior *published or Lean-verified closed-form* bound — including Güntürk–Nathanson's published $\frac{24}{49}k^2 + k$ — while the unstarred figure denotes the gain over *all* tabulated closed-form comparators including the unformalized December 17 Referee Appendix A inequalities $0.4484 k^2 + 2k$ and $0.432333 k^2 + 242k$). At small $n$, dedicated counting arguments and exhaustive searches can give larger values. Kohonen and Corander ([KohonenCorander2014], Table 4) report range $212$ for $24$ positive denominations. Including $0$ gives $n_2^\flat(25) = 212$, so $g(298) \ge 26 > 25$. Their ranges $92$ and $104$ for $15$ and $16$ positive denominations, respectively, give $g(100) = 17 > 14$. Elementary parity also gives $g(5) = 4 > 3$. For another finite comparison, see the discrete excess-counting optimization in [GunturkNathanson2006], pp. $238$–$240$. Note also that `NG Lean` takes the maximum of the four theorems proved inside our single Lean `4.37.0` repository: `Erdos791.g_sq_add_g_ge` (elementary pair counting), `Erdos791.g_lower_quadratic_intermediate_all_n` (intermediate bridge), `Erdos791.g_lower_ceil_exact_all_n` (uniform $+122k$), and `Erdos791.g_lower_ceil_exact_large_n` (large-$n$ $n \ge 10^7$).

**Table 3.** *Exact integer lower bounds on $g(n)$ across $n \in [1, 10^{13}]$ (`finite_bridge/finite_dominance_table.json`), comparing Elementary Counting, Güntürk–Nathanson $(24/49)k^2 + k$, Earlier v1 Full Quadratic, Eriksson Dec 9 ($\ge 7.89 \times 10^{10}$) / Referee App. A ($0.4484 k^2 + 2k$), Zaretsky Dec 14 ($\ge 3 \times 10^{12}$), Referee Dec 17 Best ($+958k$ / App. A $+242k$ / $+6.2k$ for $n \ge 10^8$), and our Lean-verified Next-Gen bounds (Intermediate Bridge, Uniform $+122k$, Large-$n$ $\ge 10^7$ $+9.78k$, and Best Next-Gen Lean).*

| $n$ | Count. | G-N | v1 Quad | Erik./App.A | Zaretsky | Ref. Best | NG Mid | NG Unif | **NG Lean** | **Gain** |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 2 | 2 | 1 | 1 |  —  | 1 | 1 | 1 | **2** | **+0** |
| 100 | 14 | 14 | 1 | 13 |  —  | 1 | 14 | 1 | **14** | **+0** |
| 300 | 25 | 24 | 1 | 24 |  —  | 2 | 25 | 3 | **25** | **+0** |
| 1,000 | 45 | 45 | 1 | 46 |  —  | 5 | 46 | 8 | **46** | **+0 (+1*)** |
| 10,000 | 141 | 142 | 4 | 148 |  —  | 39 | 148 | 67 | **148** | **+0 (+6*)** |
| 100,000 | 447 | 451 | 40 | 471 |  —  | 277 | 471 | 364 | **471** | **+0 (+20*)** |
| 1,000,000 | 1,414 | 1,428 | 373 | 1,492 |  —  | 1,267 | 1,492 | 1,401 | **1,492** | **+0 (+64*)** |
| 9,999,999 | 4,472 | 4,518 | 2,686 | 4,721 |  —  | 4,538 | 4,722 | 4,722 | **4,722** | **+1 (+204*)** |
| 10,000,000 | 4,472 | 4,518 | 2,686 | 4,721 |  —  | 4,538 | 4,722 | 4,722 | **4,852** | **+131 (+334*)** |
| 99,999,999 | 14,142 | 14,288 | 12,391 | 14,932 |  —  | 14,932 | 14,936 | 15,236 | **15,369** | **+437 (+1,081*)** |
| 100,000,000 | 14,142 | 14,288 | 12,391 | 14,932 |  —  | 15,202 | 14,936 | 15,236 | **15,369** | **+167** |
| 1,241,000,000 | 49,820 | 50,335 | 49,895 | 52,606 |  —  | 53,570 | 52,618 | 54,035 | **54,168** | **+598** |
| 1,500,000,000 | 54,772 | 55,339 | 55,120 | 57,836 |  —  | 58,896 | 57,849 | 59,421 | **59,554** | **+658** |
| 10,000,000,000 | 141,421 | 142,886 | 146,618 | 149,335 |  —  | 152,080 | 149,369 | 153,652 | **153,785** | **+1,705** |
| 78,900,000,000 | 397,240 | 401,357 | 416,859 | 419,475 |  —  | 427,191 | 419,567 | 431,855 | **431,988** | **+4,797** |
| 100,000,000,000 | 447,214 | 451,848 | 469,652 | 472,245 |  —  | 480,933 | 472,349 | 486,201 | **486,334** | **+5,401** |
| 339,166,099,553 | 823,609 | 832,144 | 867,289 | 869,708 |  —  | 885,715 | 869,901 | 895,531 | **895,664** | **+9,949** |
| 1,000,000,000,000 | 1,414,214 | 1,428,868 | 1,491,226 | 1,493,370 |  —  | 1,520,859 | 1,493,701 | 1,537,814 | **1,537,946** | **+17,087** |
| 2,999,999,999,999 | 2,449,490 | 2,474,873 | 2,584,935 | 2,586,592 |  —  | 2,634,210 | 2,587,167 | 2,663,677 | **2,663,809** | **+29,599** |
| 3,000,000,000,000 | 2,449,490 | 2,474,873 | 2,584,935 | 2,586,592 | 2,634,195 | 2,634,210 | 2,587,167 | 2,663,677 | **2,663,809** | **+29,599** |
| 10,000,000,000,000 | 4,472,136 | 4,518,480 | 4,721,745 | 4,722,449 | 4,809,361 | 4,809,392 | 4,723,500 | 4,863,305 | **4,863,437** | **+54,045** |

Because integer rounding creates alternating ties and strict improvements near a real crossover curve (as analyzed in Section 4.3 of [RefereeAdjudication2026Dec17], where v1's shifted-root bound first exceeded pair counting at $n = 1{,}241{,}040{,}666$ and permanently from $n = 1{,}241{,}889{,}668$, while v1's full completed-square quadratic crossed at $n = 1{,}173{,}822{,}185$ and permanently from $n = 1{,}174{,}695{,}073$), `finite_bridge/verify_finite_dominance.py` checks every $k$-block boundary below $10^7$. For $10^7 \le n \le 10^{13}$, put $S(k) = (422777 k^2 + 9780000 k)/10^6$ and let $k$ be the largest integer lower bound given by the active prior formulas. At $n = 10^7$ the prior value is $4721$ and the new bound is $4852$. As $n$ increases, the active prior bounds are nondecreasing and additional formulas may become available. Thus $k \ge 4721$.

For each prior rational cap $B$ before flooring, with strict inequalities already converted to integer form, set $D_B(k) = B(k - 1) - S(k)$. At $k = 4721$ the minima of $D_B$, $\Delta D_B$ and $\Delta^2 D_B$ over the ten caps are $162885.521543$, $79.658729$ and $0.019112$, respectively, where $\Delta f(k) = f(k + 1) - f(k)$. Each second difference is constant, so $B(k - 1) - S(k) > 0$ for every $k \ge 4721$. Choose an active $B$ whose inverse attains $k$. By minimality of that inverse, $S(k) < B(k - 1) < n$, forcing the new integer lower bound to be at least $k + 1$.

Table 4 restricts each comparison to its valid domain. In the last row the unrestricted first and permanent crossover values $63{,}571{,}845$ and $64{,}498{,}058$ both precede the $n \ge 10^8$ hypothesis of the $+6.2k$ bound. At $10^8$ the uniform bound gives $15{,}236$ against $15{,}202$. The same shifted comparison for these two caps, starting at $k = 15{,}202$, proves strict dominance throughout that domain.

**Table 4.** *Exact integer crossover milestones across $n \in [1, 10^{13}]$ (`finite_bridge/verify_finite_dominance.py`), distinguishing first strict integer win from last tie/loss and permanent strict integer dominance.*

| Pairwise Integer Lower-Bound Comparison | First Strict Win $n$ | Last Tie or Loss $n$ | Permanent Strict Win $n \ge$ |
| :--- | ---: | ---: | ---: |
| Next-Gen Intermediate Bridge vs. Güntürk–Nathanson $(24/49)k^2 + k$ | 175 | 784 | 785 |
| Next-Gen Intermediate Bridge vs. Elementary Pair Counting | 298 | 861 | 862 |
| **Next-Gen Lean Suite vs. All prior tabulated closed-form bounds (published or Lean-verified)** | **298** | **861** | **862** |
| Next-Gen Intermediate Bridge vs. Unformalized Referee App. A ($0.4484 k^2 + 2k$) | 9 | 4,001,314 | 4,001,315 |
| **Next-Gen Lean Suite vs. All prior tabulated closed-form bounds (including unformalized App. A)** | **298** | **4,001,314** | **4,001,315** |
| Next-Gen Uniform ($+122k$) vs. Unformalized Referee App. A ($+242k$) | 123 | 245 | 246 |
| Next-Gen Uniform ($+122k$) vs. Next-Gen Intermediate Bridge | 10,044,053 | 10,188,880 | 10,188,881 |
| Next-Gen Uniform ($+122k$) vs. Referee Large-$n$ ($n \ge 10^8,\; +6.2k$) on $n \ge 10^8$ | 100,000,000 |  —  | 100,000,000 |

Across the entire domain $n \in [1, 10^{13}]$, our unified Lean `4.37.0` repository suffers **zero losses** at any integer $n$ against any tabulated closed-form comparator, achieves its first strict closed-form integer win at $n = 298$ (raising the closed-form lower bound on $g(298)$ from $24$ to $25$, whereas exhaustive small-$k$ postage-stamp tables [KohonenCorander2014] give $g(298) \ge 26$), achieves **permanent strict integer dominance over all tabulated prior published and Lean-verified closed-form bounds for every $n \ge 862$**, and achieves **permanent strict integer dominance over all tabulated closed-form bounds (including unformalized Referee Appendix A) for every $n \ge 4{,}001{,}315$**, reaching $+131$ stamps at $n = 10^7$, $+167$ at $10^8$, $+658$ at $1.5 \times 10^9$, $+4{,}797$ at $7.89 \times 10^{10}$, $+9{,}949$ at $339{,}166{,}099{,}553$, $+29{,}599$ at $3 \times 10^{12}$, and $+54{,}045$ at $10^{13}$.

## 5. Four-Segment Constructions, Optimality, and Finite CRT Analysis

### 5.1. Exact Same-Pair Four-Segment Covering, Concrete Placements, and Small-Size Reproductions

Mrose's construction [Mrose1979] attains the asymptotic ratio $2/7$. Kohonen [Kohonen2017] attains $85/294$ using three segment types with period $t^2$. For every integer $t \ge 2$, his basis has $42t + 7$ elements and covers $[0, 510t^2]$. Our four-segment construction has period $U = t(t - 1)$. For even $t \ge 4$, it gives the same limiting ratio with at most $42t + 8$ elements and coverage through $510t(t - 1) - 1$. We formalize the truncation argument and both placements below in `Erdos791/StructuralTiling.lean`.

**Theorem 8 (Exact Same-Pair Four-Segment Basis Truncation and Concrete Placements $(26, 195)$ and $(42, 510)$).** For even $t \ge 4$, set $U := t(t - 1)$, $V := \{0, 1, \dots, t\}$, $H_0 := \{i t : 0 \le i < t\}$, $S_1 := \{i(t + 1) : 0 \le i < t\}$, $S_{-1} := \{i(t - 1) : 0 \le i < t\}$, and for finite block-index sets $I, J, K, L \subseteq \mathbb{N}$, define `fourSegBasis t I J K L` $:= (V + U \cdot I) \cup (H_0 + U \cdot J) \cup (S_1 + U \cdot K) \cup (S_{-1} + U \cdot L)$. Suppose $m \ge 1$ and $(I, J, K, L)$ satisfies the *exact same-pair covering predicate* `SamePairTileCover m I J K L`: for every integer $0 \le x < m$,

$$
x \in (I + J) \cup (I + K) \cup (I + L) \quad \text{or} \quad \Bigl(x \ge 1 \;\land\; \exists\, P \in \{J + K,\, J + L,\, K + L\},\; \{x - 1, x\} \subseteq P\Bigr). \tag{24}
$$

Then (`Erdos791.fourSegBasis_covers` in `Erdos791/Basic.lean` and `Erdos791.fourSegBasis_isAdd2Basis_trunc` in `Erdos791/StructuralTiling.lean`) `fourSegBasis t I J K L` covers $[0, mU - 1]$, and truncating it to $[0, mU - 1]$ produces an additive $2$-basis supported on $[0, mU - 1]$ of cardinality at most $(|I| + |J| + |K| + |L|)t + |I|$. In particular, pure kernel `decide` verification certifies two explicit placements for all even $t \ge 4$:

1. **Four-active-segment placement $(\ell = 26, m = 195)$ achieving ratio $195/26^2 = 15/52 \approx 0.288462$:** $I = \{0, 4, 58, 59, 60, 61, 62\}$, $J = \{0, 1, 2, 3\}$, $K = \{116, 120, 124, 128, 132\}$, $L = \{8, 13, 18, 23, 28, 33, 38, 43, 48, 53\}$ ($7 + 4 + 5 + 10 = 26$), yielding $195\,t(t - 1) - 1 \le n_2^\flat(26t + 7)$ (`Erdos791.placement26_195_params`, `Erdos791.placement26_195_samePairCover`, `Erdos791.placement26_195_isAdd2Basis_trunc`, `Erdos791.placement26_195_le_n2Flat`).
2. **Four-segment placement $(\ell = 42, m = 510)$ achieving ratio $510/42^2 = 85/294 \approx 0.289116$:** $I = \{0, 5, 112, 117, 122, 127, 132, 137\}$, $J = \{0, \dots, 4\} \cup \{367, \dots, 372\}$, $K = \{10 + 6j : 0 \le j < 17\}$, $L = \{224, \dots, 229\}$ ($8 + 11 + 17 + 6 = 42$), yielding $510\,t(t - 1) - 1 \le n_2^\flat(42t + 8)$ (`Erdos791.placement42_510_params`, `Erdos791.placement42_510_samePairCover`, `Erdos791.placement42_510_isAdd2Basis_trunc`, `Erdos791.placement42_510_le_n2Flat`).

Two remarks clarify the scope of finite search and near-miss experiments:

- **Block-index test failures versus actual missing target sums:** In constraint-programming searches above $85/294$, candidate near-placements such as $(\ell = 24, m = 169)$ and $(\ell = 42, m = 511)$ (archived verbatim in `structural_lab/structural_specs.json` and verified by `structural_lab/verify_structural_specs.py`) fail the sufficient block-index predicate $(24)$ at a single block index ($x = 96$ and $x = 458$, respectively). As rightly emphasized in Section 4.5 of [RefereeAdjudication2026Dec17], failing a sufficient block condition at one block index $x$ does not mean only one integer in $[0, mU - 1]$ is missed: at $t = 4, 6, 8, 10$, the actual counts of uncovered integers in $[0, mU - 1]$ are $(3, 17, 39, 69)$ for $(24, 169)$ and $(10, 28, 54, 88)$ for $(42, 511)$ (and for odd $t \in \{3, 5, 7, 9, 11\}$, even the valid $(26, 195)$ placement misses $(108, 365, 770, 1323, 2024)$ integers because $\gcd(t + 1, t - 1) = 2$ collapses parity in $S_1 + S_{-1}$). These finite examples illustrate why naive relaxation fails, without claiming a universal impossibility theorem beyond the four-segment parametric family of Section 5.4.
- **Small-$k$ values.** For $1 \le k \le 19$, the values of $n_2^\flat(k)$ are $0, 2, 4, 8, 12, 16, 20, 26, 32, 40, 46, 54, 64, 72, 80, 92, 104, 116, 128$. These ranges agree with the postage-stamp tables [ChallisRobinson2010, ChallisRobinson2013] and OEIS `A001212` [OEISA001212] at index $k - 1$. Table 4 of Kohonen and Corander [KohonenCorander2014] gives range $212$ for $24$ positive denominations. Counting zero gives $25$ elements, so $n_2^\flat(25) = 212$. Inverting the listed ranges determines $g(n)$ through $n = 128$. The data file for OEIS `A066063` [OEISA066063] gives inverse values through $n = 65$. Witness sumsets certify lower bounds for $n_2^\flat(k)$. The small-$k$ optimality searches and CP-SAT experiments are external computations.

### 5.2. Formal Counterexample to the Relaxed Cross-Pair Union Quantifier

In prose descriptions of four-segment tiling (including Section 6.2 of our initial draft), it is tempting to misstate the second clause of $(24)$ by replacing $\exists P \in \{J+K, J+L, K+L\},\; \{x-1, x\} \subseteq P$ with the weaker union inclusion $\{x-1, x\} \subseteq (J+K) \cup (J+L) \cup (K+L)$. Proposition 9 establishes formally in Lean that this quantifier swap makes the theorem false, because local covering of $xU + r$ splits offsets $0 \le r < U$ into two complementary subsets $r \in A_{\mathrm{seg}} + B_{\mathrm{seg}}$ (shifted by block $x$) and $U + r \in A_{\mathrm{seg}} + B_{\mathrm{seg}}$ (shifted by block $x - 1$) that match up only when *both* $x - 1$ and $x$ come from compatible segment pairs:

**Proposition 9 (Formal Counterexample to the Relaxed Cross-Pair Union Quantifier at $t = 4, m = 4$).** Adapted with attribution from the December 17, 2026 referee formal verification (`TileCheck.lean` in [RefereeAdjudication2026Dec17]) and proved in `Erdos791/StructuralTiling.lean` (`Erdos791.mem_sumset`, `Erdos791.union_premise_holds_t4_m4`, `Erdos791.same_pair_premise_fails_t4_m4`, `Erdos791.union_conclusion_fails_misses_40_43`, `Erdos791.union_counterexample_misses_40_and_43`): set $t = 4$, $m = 4$ ($U = 12, mU = 48$), and $I = J = \{0\}$, $K = \{1\}$, $L = \{2\}$. Then:

1. Every $0 \le x < 4$ satisfies the *relaxed cross-pair union condition* $x \in (I+J)\cup(I+K)\cup(I+L)$ or $\{x - 1, x\} \subseteq (J+K)\cup(J+L)\cup(K+L)$ (at $x = 3$, $2 \in J + L = \{2\}$ and $3 \in K + L = \{3\}$), while violating `SamePairTileCover 4 I J K L`.
2. The resulting set `fourSegBasis 4 {0} {0} {1} {2}` $= \{0, 1, 2, 3, 4, 8, 12, 17, 22, 24, 27, 30, 33\}$ fails to cover $[0, 47]$: its self-sumset misses *precisely* $\{40, 43\}$ in $\{0, 1, \dots, 47\}$.

### 5.3. Formal Mixed-Pair Covering Theorem and Strict Separation Witness

While arbitrary two-way cross-pair unions fail by Proposition 9, a genuine three-way cross-pair conjunction *does* guarantee complete local block coverage for every even $t \ge 4$:

**Theorem 10 (Mixed-Pair Four-Segment Covering Theorem and Strict Separation Witness).** Following and attributing the local parity-division proof of the December 17, 2026 referee formalization (`MixedTile.lean` in [RefereeAdjudication2026Dec17]), proved and lifted globally in `Erdos791/StructuralTiling.lean`:

1. **Local three-way mixed covering (`Erdos791.mixed_tile_local`):** For every even $t \ge 4$ and every offset $0 \le r < U = t(t - 1)$, either $r \in H_0 + S_1$, or $r \in H_0 + S_{-1}$, or $U + r \in S_1 + S_{-1}$.
2. **Global extended four-segment covering (`Erdos791.fourSegBasis_covers_extended`, `Erdos791.fourSegBasis_extended_isAdd2Basis_trunc`):** If $m \ge 1$ and every block $0 \le x < m$ satisfies $(24)$ *or* the three-way mixed conjunction $x \ge 1 \;\land\; x - 1 \in K + L \;\land\; x \in J + K \;\land\; x \in J + L$ (`ExtendedTileCover m I J K L`), then `fourSegBasis t I J K L` covers $[0, mU - 1]$ for every even $t \ge 4$, and its truncation to $[0, mU - 1]$ is an additive $2$-basis supported on $[0, mU - 1]$ of cardinality at most $(|I| + |J| + |K| + |L|)t + |I|$.
3. **Strict separation witness (`Erdos791.mixed_tile_strict_separation_witness`):** At $m = 4$, $I = \{0\}$, $J = \{0, 2\}$, $K = \{1\}$, $L = \{1\}$ violates `SamePairTileCover 4 I J K L` (at $x = 3$, $J + K = J + L = \{1, 3\}$ and $K + L = \{2\}$) yet satisfies `ExtendedTileCover 4 I J K L`, hence covers $[0, 4t(t - 1) - 1]$ for all even $t \ge 4$.

*Proof of `Erdos791.mixed_tile_local`.* Write $r = u t + v$ with $0 \le u \le t - 2$ and $0 \le v < t$. If $v \le u$, then $(u - v)t + v(t + 1) = r \in H_0 + S_1$. If $v > u$ and $u + v + 1 \ge t$, then $i = u + v + 1 - t \in [0, t - 1]$ and $j = t - v \in [1, t - 1]$ give $i t + j(t - 1) = r \in H_0 + S_{-1}$. In the remaining triangle $u < v$ and $u + v \le t - 2$, choose $a = (u + v)/2$, $b = t + a - v$ when $u + v$ is even, and $a = (t - 1 + u + v)/2$, $b = a - v$ when $u + v$ is odd (using evenness of $t$ so $t - 1 + u + v$ is even); in both parities $0 \le a, b < t$ and $a(t + 1) + b(t - 1) = t(t - 1) + u t + v = U + r \in S_1 + S_{-1}$.

### 5.4. Optimality Within the Four-Segment Family

Kohonen's three-segment construction [Kohonen2017] has period $t^2$, size $42t + 7$ and range at least $510t^2$. The family below uses four segment types with period $t(t - 1)$. Its member $(s, v) = (5, 17)$ gives the second placement of Theorem 8, with at most $42t + 8$ elements and range at least $510t(t - 1) - 1$ for even $t \ge 4$.

**Theorem 11 (Continuous optimum $(5, 33/2)$ at $24/83$ and discrete optimum $(5, 17)$ at $85/294$ with gap $1/24402$).** Define $\ell(s, v) := 4s + v + 5$ and $m(s, v) := 4v(s + 1) + 2s^2 + 10s + 2$. For positive integers $s, v \ge 1$, set $a = 2s + (s + 1)v$, $b = a + s(s + 1)$ and $d = 2a + b + 1$, so $m(s, v) = d + b + 1$. With inclusive integer intervals, take

- $I(s, v) = \{0, s\} \cup \{a + sj : 0 \le j \le s\}$,
- $J(s, v) = [0, s - 1] \cup [d, d + s]$,
- $K(s, v) = \{2s + (s + 1)i : 0 \le i < v\}$,
- $L(s, v) = [2a, 2a + s]$.

These sets satisfy the same-pair condition $(24)$ for $m(s, v)$ blocks and have total cardinality $\ell(s, v)$. The ratio $m(s, v)/\ell(s, v)^2$ has a unique maximum of $24/83$ at $(5, 33/2)$ over nonnegative reals and a unique maximum of $85/294$ at $(5, 17)$ over nonnegative integers. The gap is $24/83 - 85/294 = 1/24402$.

The uniform covering argument and the real optimization are given below. For natural parameters, `Erdos791/StructuralTiling.lean` proves positivity of $\ell$ (`Erdos791.kohonenL_pos`) and the following bounds.

1. **Envelope bound (`Erdos791.kohonen_envelope_bound`, `Erdos791.kohonen_envelope_bound_rat`):** For all $s, v \in \mathbb{N}$, $\frac{m(s, v)}{\ell(s, v)^2} \le E(s) := \frac{2(s + 1)^2}{7s^2 + 13s + 9}$, witnessed by the exact polynomial identity $2(s + 1)^2 \ell(s, v)^2 - (7s^2 + 13s + 9)m(s, v) = 2\bigl((s + 1)v - (3s^2 + 4s + 4)\bigr)^2 \ge 0$.
2. **Unique continuous envelope maximum at $s = 5$ (`Erdos791.kohonen_envelope_max_s5`, `Erdos791.kohonen_envelope_eq_iff_s5`, `Erdos791.kohonen_envelope_max_s5_rat`):** For all $s \in \mathbb{N}$, $E(s) \le \frac{24}{83}$ with equality if and only if $s = 5$, witnessed by $24(7s^2 + 13s + 9) - 83 \cdot 2(s + 1)^2 = 2(s - 5)^2 \ge 0$.
3. **Unique discrete global maximum at $(s, v) = (5, 17)$ (`Erdos791.kohonen_discrete_global_max`, `Erdos791.kohonen_discrete_eq_iff_s5_v17`, `Erdos791.kohonen_s5_v17_values`, `Erdos791.kohonen_discrete_global_max_rat`, `Erdos791.kohonen_discrete_global_max_real`):** Across all $(s, v) \in \mathbb{N}^2$,

$$
\frac{m(s, v)}{\ell(s, v)^2} \le \frac{85}{294}, \qquad \text{with equality if and only if } (s, v) = (5, 17) \;\; (\ell = 42,\; m = 510). \tag{25}
$$

*Proof of coverage.* Write $I = I_0 \cup H$ and $J = J_0 \cup G$, where $I_0 = \{0, s\}$, $H = a + s[0, s]$, $J_0 = [0, s - 1]$ and $G = [d, d + s]$. The four cardinalities are $s + 3$, $2s + 1$, $v$ and $s + 1$, with sum $\ell(s, v)$. We verify $(24)$ in three steps.

1. First, $I_0 + J_0 = [0, 2s - 1]$. For each $q \in K$, the endpoints of $[q, q + s]$ lie in $I_0 + K$. Each interior integer and its predecessor both lie in $J_0 + K$. The intervals start at $2s$, advance by $s + 1$ and cover through $a - 1$.
2. Next, $H + J_0 = [a, b - 1]$. For $b \le x < 2a$, let $y = x - a - 2s$. Since $s$ and $s + 1$ are coprime, choose $j \in [0, s]$ with $sj \equiv y \pmod{s + 1}$. Then $s(s - 1) \le y < (s + 1)v$, so $sj - y \le s$. This multiple of $s + 1$ is therefore nonpositive. Thus $i = (y - sj)/(s + 1)$ lies in $[0, v - 1]$ and $x = (a + sj) + (2s + (s + 1)i) \in H + K$. If $b \ge 2a$, the first interval already reaches $2a - 1$.
3. Finally take $B = [r, r + s]$ first for $r = 2a$ and then for $r = d$, giving $L$ and $G$ respectively. We have $I_0 + B = [r, r + 2s]$. The interval $K + B = [r + 2s, r + a - 1]$ supplies both $x - 1$ and $x$ for $r + 2s < x < r + a$ in the same pair sumset. Then $H + B = [r + a, r + b]$. The two applications reach $d - 1$ and $m(s, v) - 1$, respectively.

*Proof of continuous optimality.* Both polynomial identities in parts 1 and 2 hold over the reals, with positive denominators for $s, v \ge 0$. Equality in the second bound requires $s = 5$. At that value the square in the first bound vanishes exactly when $6v = 99$, so $v = 33/2$. This proves uniqueness and gives $24/83$.

*Proof of discrete uniqueness.* For $s \le 4$, $85(7s^2 + 13s + 9) - 294 \cdot 2(s + 1)^2 = (4 - s)(43 - 7s) + 5 \ge 5 > 0$. For $s \ge 6$, it equals $(s - 6)(7s - 29) + 3 \ge 3 > 0$, so $E(s) < 85/294$ strictly whenever $s \ne 5$. At $s = 5$, the continuous optimizer $v_* = (3s^2 + 4s + 4)/(s + 1) = 99/6 = 16.5$ is half-integral, and $85(v + 25)^2 - 294(24v + 102) = (v - 17)(85v - 1361)$, which is strictly positive for $v \le 16$ (where $85v - 1361 \le -1$, giving $486/1681 < 85/294$ at $v = 16$) and nonnegative for $v \ge 17$, vanishing uniquely at $v = 17$. This discrete optimality statement concerns only the four-segment family defined in Theorem 11.

### 5.5. Finite Multi-Segment CRT Sufficiency and Frobenius Overflow Counterexamples

In multi-segment Chinese Remainder Theorem (CRT) constructions with $r \ge 6$ stride classes, choosing residue classes for $t$ modulo $30$ (for $r \in \{6, 7\}$), $43{,}890$ (for $r = 8$), or $30{,}030$ (for $r = 9$) ensures pairwise coprimality $\gcd(p, q) = 1$ of all cross-pair strides. Over full integer lattices, $p\mathbb{Z} + q\mathbb{Z} = \mathbb{Z}$ has no gaps, and over infinite nonnegative cones $p\mathbb{Z}_{\ge 0} + q\mathbb{Z}_{\ge 0}$, Sylvester's theorem places the largest omitted integer at the Frobenius number $y = pq - p - q$. However, as discovered in Section 4.5 of [RefereeAdjudication2026Dec17], verifying coverage at two small representatives of $t$ does *not* extrapolate to all larger $t$ in the CRT congruence class when segment lengths are capped at $L_d = \max(d, \lfloor U/d \rfloor + 102) \approx t$: when $t$ grows sufficiently large inside the congruence class (whereas smaller representatives such as $t = 128$ for $r = 8$ and $t = 314$ for $r = 9$ still fit within $L_p, L_q$), $y < U$ is omitted from $p\mathbb{Z}_{\ge 0} + q\mathbb{Z}_{\ge 0}$ and every nonnegative representation of $y + U$ can overflow either $i < L_p$ or $j < L_q$, as proved for the shifted representatives in Table 5!

**Table 5.** *Finite-segment Frobenius overflow counterexamples for $r = 8$ and $r = 9$ (`Erdos791.frobenius_overflow_r8`, `Erdos791.frobenius_overflow_r9` in `Erdos791/StructuralTiling.lean`), refuting infinite CRT extrapolation under naive segment lengths $L_d = \max(d, \lfloor U/d \rfloor + 102)$.*

| Family $r$, $t$ | Strides $p, q$ | Lengths $L_p, L_q$ | $U = t(t-1)$ | $y = pq - p - q$ | All $(i, j) \in \mathbb{N}^2$ with $ip + jq = y + U$ |
| :--- | ---: | ---: | ---: | ---: | :--- |
| $r = 8,\; t = 44{,}018$ | 43,961; 43,963 | 44,176; 44,174 | 1,937,540,306 | 1,932,569,519 | $(42477, 45556)\;[j \ge L_q],\; (86440, 1595)\;[i \ge L_p]$ |
| $r = 9,\; t = 30{,}344$ | 30,279; 30,289 | 30,510; 30,500 | 920,727,992 | 917,060,063 | $(29991, 30694)\;[j \ge L_q],\; (60280, 415)\;[i \ge L_p]$ |

**Theorem 12 (Finite-Segment Frobenius Overflow Counterexamples ($r = 8, 9$) and Positive Bézout CRT Coverage).** For length-$L$ stride-$d$ segments $\operatorname{strideSeg}(L, d) := \{i d : 0 \le i < L\}$, the following complementary negative and positive results are proved in `Erdos791/StructuralTiling.lean`:

1. **Frobenius overflow at naive lengths $L_d \approx t$ (`Erdos791.frobenius_overflow_r8`, `Erdos791.frobenius_overflow_r9`):** For both parameter sets in Table 5 ($t = 128 + 43890 = 44018$ for $r = 8$ and $t = 314 + 30030 = 30344$ for $r = 9$), $\gcd(p, q) = 1$ and $y = pq - p - q < U = t(t - 1)$, yet *neither* $y$ *nor* $y + U$ admits a representation $i p + j q$ with $0 \le i < L_p$ and $0 \le j < L_q$.
2. **Positive finite-segment Bézout block coverage (`Erdos791.coprime_segments_cover_block`, `Erdos791.coprime_segments_cover_block_sumset`):** Conversely, for *arbitrary* coprime integers $p, q \ge 1$ and any block period $U \ge (p - 1)(q - 1)$, if the segment lengths satisfy

$$
L_p \ge q \qquad \text{and} \qquad L_q \ge p + \lfloor U / q \rfloor + 1, \tag{26}
$$

then every offset $0 \le r < U$ admits $0 \le i < L_p$ and $0 \le j < L_q$ such that $i p + j q \in \{r,\, U + r\}$, i.e., $U + r \in \{0, U\} + \bigl(\operatorname{strideSeg}(L_p, p) + \operatorname{strideSeg}(L_q, q)\bigr)$.

*Proof of Table 5 and Theorem 12.* The Bézout identities $43961 \cdot 21981 - 43963 \cdot 21980 = 1$ and $30279 \cdot 27260 - 30289 \cdot 27251 = 1$ let `bezout_param_sol` parameterize all integer solutions of $ip + jq = z$ as $(i_0 + qk, j_0 - pk)$ for $k \in \mathbb{Z}$. For $z = y$, the least nonnegative residue of $i$ is $q - 1$, for which $ip > y$. For $z = y + U$, imposing $i, j \ge 0$ gives exactly the solutions in Table 5, each exceeding an index bound.

For the positive result, assume $(26)$ and $U \ge (p - 1)(q - 1)$. Choose $0 \le i < q$ with $ip \equiv r \pmod q$. If $ip \le r$, then $j = (r - ip)/q$ satisfies $0 \le j \le \lfloor U/q \rfloor < L_q$. Otherwise $r < ip \le p(q - 1)$. Choose $0 \le i' < q$ with $i'p \equiv U + r \pmod q$. The numerator $U + r - i'p$ is a multiple of $q$ and is at least $(p - 1)(q - 1) - p(q - 1) = 1 - q > -q$. It is therefore nonnegative. Its quotient $j'$ satisfies $j' \le (U + r)/q < U/q + p$, so $j' \le p + \lfloor U/q \rfloor < L_q$. In both cases the first index is less than $q \le L_p$. For $p, q \approx t$ and $U = t(t - 1)$, the sufficient condition $(26)$ calls for a second segment of length about $2t$.

## 6. Single-Pipeline Lean 4.37.0 Architecture, Kernel Trust Boundary, and Reproducibility

### 6.1. Unified 39-Module Import Graph and Elimination of Multi-Pipeline Collisions

In our initial submission (Section 3.2 of [RefereeAdjudication2026Dec17]), shipping two separate evaluator closures alongside shared modules caused a top-level declaration collision on `piIV` when both closures were imported simultaneously, together with $33$ nonfatal linter/deprecation warnings. In the present repository, that dual-target packaging is retired completely in favor of a **single $39$-module transitive import graph** rooted at `lean/Erdos791/Erdos791.lean` ($45{,}947$ lines total, Table 6). Every `.lean` file in `lean/Erdos791` is transitively imported by `Erdos791.lean` ($0$ orphan `.lean` files; note that `IntermediateBridge.lean` imports $4$ foundational integer-interval helpers from `IntervalMath.lean`, while `PrimalBounds.lean` is retained in the root library target `Erdos791.lean` as a standalone formalization of the finite-$k$ discrete convolution discrepancy `abs_deltaSum_le` independent of the `MainTheorem.lean` proof chain), all internal certificate helpers of the Period-$6$ Laplace–Fourier–SDP engine are encapsulated inside `namespace Erdos791.LaplaceSdp`, and the entire $39$-file library compiles cleanly under `leanprover/lean4:v4.37.0` with **zero compiler or linter warnings**.

**Table 6.** *Complete single-pipeline Lean `4.37.0` module inventory (`lean/Erdos791`, $39$ reachable `.lean` files, $0$ orphan files, $45{,}947$ lines, $0$ warnings).*

| Relative Module Path | Namespace | Lines | Primary Role in Single-Pipeline Proof DAG |
| :--- | :--- | ---: | :--- |
| `lean/Erdos791/Erdos791.lean` | `Erdos791` | 8 | Single root module importing all 8 top-level pillars |
| `lean/Erdos791/Erdos791/Basic.lean` | `Erdos791` | 1,077 | Canonical `isAdd2Basis`, `g`, `n2Flat`, $\gamma^* = 1/\lambda^*$, `fourSegBasis_covers` |
| `lean/Erdos791/Erdos791/IntervalMath.lean` | `Erdos791` | 2,491 | Outward-rounded integer interval primitives (`4` used by `IntermediateBridge`) + 1D library |
| `lean/Erdos791/Erdos791/PrimalBounds.lean` | `Erdos791` | 1,329 | Standalone discrete sumset–convolution discrepancy `abs_deltaSum_le` (root library module) |
| `lean/Erdos791/Erdos791/StructuralTiling.lean` | `Erdos791` | 1,186 | Placements, $(4,4)$ union counterexample, `mixed_tile_local`, Discrete optimum $s=5$, CRT/Frobenius |
| `lean/Erdos791/Erdos791/IntermediateBridge.lean` | `Erdos791` | 3,866 | 20-frequency $S = 10^{15}$ rational-$\pi$ bridge $n + 1 < 0.4482 k^2 + 1.7k$ and stitchers |
| `lean/Erdos791/Erdos791/LaplaceSdpCore.lean` | `Erdos791.LaplaceSdp` | 6,511 | Zero-pivot SOS congruence, $\zeta_n, \rho_n$ Taylor/Padé, $R=72$ table, `funcE`, leaf soundness |
| `lean/Erdos791/Erdos791/CertLeaves/Chunk00..29.lean` | `Erdos791.LaplaceSdp` | 23,773 | 30 shard modules verifying all $748$ leaves ($171$ PSD leaves, $12{,}312$ blocks) via `decide` |
| `lean/Erdos791/Erdos791/LaplaceSdpTree.lean` | `Erdos791.LaplaceSdp` | 5,148 | 748-leaf `masterTree` coverage and `basis_laplace_sdp_large_n` ($n \ge 10^7$) |
| `lean/Erdos791/Erdos791/MainTheorem.lean` | `Erdos791` | 558 | Synthesis of all 46 headline explicit, quadratic-inverse, decimal, threshold, and asymptotic theorems |
| **Total (39 Modules)** |  —  | **45,947** | **0 orphan .lean files, 0 compiler/linter warnings, standard axioms only** |

### 6.2. Kernel Trust Boundary, Axiom Verification, and Resource Parameters

We delineate the formal trust boundary of our results transparently:

- **Inside the Trusted Computing Base (TCB):** (i) the Lean `4.37.0` kernel (`leanprover/lean4:v4.37.0`) and its three standard foundational axioms `propext`, `Classical.choice`, and `Quot.sound`; (ii) the pinned Mathlib dependency graph recorded in `lean/Erdos791/lake-manifest.json` (`mathlib` commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` and its eight transitive packages `plausible`, `LeanSearchClient`, `importGraph`, `proofwidgets`, `aesop`, `Qq`, `batteries`, `Cli`); and (iii) the human-auditable specification definitions `isAdd2Basis`, `g`, `n2Flat`, `lambdaStar`, and `gammaStar` in lines $25$–$305$ of `lean/Erdos791/Erdos791/Basic.lean`.
- **Outside the TCB (Zero Logical Trust):** All offline certificate-discovery software (`cvxpy`, `CLARABEL` interior-point conic SDP solver, `HiGHS` linear programming solver, $131{,}072$-point Kolmogorov–Szegő cepstral minimum-phase factorization, pivoted $L D L^{\mathsf{T}}$ congruence factorizer, and Lean code generator `certificate_lab/lean_codegen/generate_lean_cert.py`), the external JSON certificate `certificate_lab/production_cert/nextgen_certificate.json`, and the standalone Python verifiers play zero logical role in the Lean deduction: all certificate integers are embedded directly as literal Lean data and checked inside the Lean kernel via `decide`.
- **Automated forbidden-token and `#print axioms` audit:** The audit script `finite_bridge/lean_integration/verify_axioms.py` strips nested block comments, line comments, and string literals across all $39$ `.lean` files, confirming $0$ user-authored occurrences of `sorry`, `admit`, custom `axiom`, `sorryAx`, `native_decide`, `ofReduceBool`, `ofReduceNat`, `unsafe`, `implemented_by`, `extern`, or `csimp` (in the compiled `Lean.Environment`, the sole `unsafe` and `implemented_by` entries are Lean `4.37.0`'s $3$ compiler-synthesized `.ctorIdx` / `.ctorIdx._impl` constructor-tag helpers on the inductive types `TrigTree`, `Tree1D`, and `ConeTree`, none of which enter kernel proof terms). It then runs `lake env lean` with `#print axioms` across $182$ exported theorems and lemmas ($46$ in `MainTheorem`, $33$ in `StructuralTiling`, $89$ in `IntermediateBridge`, $3$ in `LaplaceSdpTree`, and $11$ foundational theorems across `Basic`, `IntervalMath`, `PrimalBounds`, and `LaplaceSdpCore`), recording in `finite_bridge/lean_integration/axiom_audit_report.json` that every single declaration depends exclusively on a subset of `{propext, Classical.choice, Quot.sound}`.
- **Default kernel resource limits (zero `set_option` overrides):** Evaluating degree-$72$ trigonometric Fejér–Riesz–Lukács polynomial squares performs $72 \times 73 / 2 = 2{,}628$ tail-recursive integer convolution steps per leaf. Because `by decide +kernel` delegates Boolean reduction directly to the compiled Lean `4.37.0` kernel rather than elaborator `whnf` unfolding, all $39$ modules compile under Lean `4.37.0`'s stock default `maxRecDepth` and `maxHeartbeats` limits, with $0$ `set_option` overrides anywhere in `lean/Erdos791` (or `lean/Erdos791/lakefile.toml`).

### 6.3. Reproducibility Commands, Build Timings, and Artifact Manifest

The reference run used an Apple M4 Pro with $14$ CPU cores and $48$ GB of unified memory on macOS arm64. Commands use paths relative to the package root except where a different directory is specified.

1. **Fresh project build.** From `lean/Erdos791`, obtain the pinned dependencies with `lake exe cache get`. From the package root, run `python3 finite_bridge/lean_integration/run_fresh_lake_build.py`. The runner removes project artifacts, including the root module, and retains the dependency cache. The reference build compiled all $39$ project modules in 259.274 s with zero errors and warnings. This measurement excludes compiler bootstrap and cold dependency compilation.
2. **Replay records.** Live logs and measurements go to `lean/Erdos791/.lake/verification`. Only an explicit `--update-reference` refreshes the archived build log and `finite_bridge/lean_integration/fresh_lake_build_report.json`. The reference time describes one run and may vary on replay.
3. **Modules and jobs.** In `lean/Erdos791`, run `lake env lean ../../internal_audit/ModuleCensus.lean`. Importing the project loads $3{,}609$ external modules, comprising $3{,}312$ Mathlib modules and $297$ modules from other packages. This excludes the project, Init, Lean, Std and Lake. The scheduler separately reports $7{,}321$ Lake build-graph jobs.
4. **Trust checks.** Run `python3 finite_bridge/lean_integration/verify_axioms.py` for the $182$-declaration audit. From `lean/Erdos791`, run `lake env lean ../../internal_audit/EnvironmentAudit.lean`. Its $207$ axiom queries resolve to $206$ distinct declarations because one theorem is also queried through an export. The Lean sources use the stated basis convention. The Python synchronizer intentionally retains the older terminology in a guard and its explanatory comment.
5. **Standalone checks.** From the package root run `python3 certificate_lab/production_cert/verify_nextgen_cert_exact.py` and `python3 certificate_lab/production_cert/verify_nextgen_cert_mpmath50.py`. The second uses mpmath at $50$ decimal digits and NumPy binary64 for the sampled grids. Run `python3 finite_bridge/exp1_bridge_and_tiling/verify_intermediate_bridge.py`, `python3 finite_bridge/verify_finite_dominance.py` and `python3 structural_lab/verify_structural_specs.py`. The dominance grid has $680 \times 21 = 14{,}280$ output slots, with $11{,}205$ numeric entries and $3{,}075$ inapplicable fields.
6. **Manuscript and archive.** Run `python3 paper/check_paper_sync.py` for ten checks of the LaTeX and Markdown sources. We compiled `paper/erdos791_nextgen_paper.tex` with Tectonic `0.17.0`. After building Lean, run `python3 internal_audit/cleanroom_audit.py` for the full audit. Use `shasum -a 256 -c SHA256SUMS` before and after replay to check every listed file.

**Table 7.** *Source-to-certificate reproducibility manifest with relative repository paths and SHA-256 digests.*

| Relative Repository Path | SHA-256 Digest |
| :--- | :--- |
| `certificate_lab/production_cert/nextgen_certificate.json` | `1e0a5a7be1558cc315789158cddbc364feb19a8c7c9fadb7eef720b8e79da1f0` |
| `certificate_lab/production_cert/verify_nextgen_cert_exact.py` | `5869b04c08f30234310ca3e1e8c0a075de2b70616735e3e78e3a07b8712eb5c3` |
| `certificate_lab/production_cert/verify_nextgen_cert_mpmath50.py` | `4f3e385870d80f59d85404d89dbaa3620fe6d9e06fc5f704b4369a398b97ac78` |
| `finite_bridge/finite_dominance_table.json` | `99ff2ab4b26f095ff294ee0ddef2a487cd932d9610052a1100e30a47a94171fc` |
| `finite_bridge/verify_finite_dominance.py` | `d7f91916744656169398c64a40a1c57ebb9490885ca2457a5d5a561c830d411f` |
| `lean/Erdos791/Erdos791.lean` | `e1004568721c20d70645f3a695f8d92d6f75b247ad57f39aed2f00091fa950b2` |
| `lean/Erdos791/Erdos791/Basic.lean` | `b0f0bdc2bee1a8351dd1c64bb7ec5e3cea8676769bd9c890866093add39be589` |
| `lean/Erdos791/Erdos791/IntermediateBridge.lean` | `de01042bff75b69ed3c17bd793179ecc3e5a1880423193ef6ffb5a26b1b213ce` |
| `lean/Erdos791/Erdos791/LaplaceSdpCore.lean` | `b543e4e5706c0ebf87c6eac97eed4f6691037d7eee854ee7d6abba2bebbcebb7` |
| `lean/Erdos791/Erdos791/LaplaceSdpTree.lean` | `f71957f0a96cddb1e0efc0368e4b52eeb684fca4d147852e6beefb006d01ba39` |
| `lean/Erdos791/Erdos791/MainTheorem.lean` | `9150a6a13a4a183f670df5db35ee63edfcde35cc0258d6b5d71d007dfa9076d0` |
| `lean/Erdos791/Erdos791/StructuralTiling.lean` | `0d910396afd2360557584ca59a40d6a874385105bc668aa88001da0650a6b106` |

### 6.4. Acknowledgments and Licensing

We gratefully acknowledge **Micael Zaretsky** [Zaretsky2026], whose open-source December 14, 2026 Lean 4 development (Zenodo concept DOI `10.5281/zenodo.25183645`, version DOI `10.5281/zenodo.25183646`, released under the MIT License) pioneered the exact Gaussian-rational stereographic Period-$6$ Laplace–Fourier dual-cone architecture for Erdős Problem #791; portions of the `Qi` algebra, polynomial interval-box evaluators, and $1$D Fejér–Riesz–Lukács arc sum-of-squares certificate schemas in `lean/Erdos791/Erdos791/LaplaceSdpCore.lean`, `lean/Erdos791/Erdos791/LaplaceSdpTree.lean`, and `lean/Erdos791/Erdos791/CertLeaves/Chunk00..29.lean` are adapted and generalized from Zaretsky's repository in full compliance with its MIT License notice reproduced verbatim in `Zaretsky-LICENSE` (and `lean/Erdos791/Zaretsky-LICENSE`) as well as in all $32$ adapted module headers.

We also express deep appreciation to the authors of the **December 17, 2026 independent referee adjudication reports** [RefereeAdjudication2026Dec17]. Their constructive technical critiques and formal replay kit identified the relaxed-union quantifier error in our earlier four-segment prose and supplied the $(t=4, m=4)$ counterexample (`TileCheck.lean`) as well as the local mixed-pair parity proof (`MixedTile.lean`), demonstrated finite-error retention on Zaretsky's $64$-leaf certificate (`ZExtended.lean`, `ZThreshold.lean`, `RefereeBridge.lean`) and leaf-paired linear error analysis, formulated the midpoint-convexity proof scheme in Appendix A from Lluis Eriksson's December 9 frequency table [Eriksson2026Dec09], pinpointed the $r \in \{8, 9\}$ finite-segment Frobenius overflow counterexamples, and repaired the arcsine endpoint patch in Proposition 3.

**AI disclosure.** The Lean `4.37.0` formalization, the certificates, and this manuscript were developed and cross-audited through an AI-assisted multi-model workflow (Gemini Carbon, GPT Astra, Claude). The formal results are verified inside the Lean `4.37.0` kernel, using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`, zero `native_decide`, and zero custom axioms. The author, Jamie Aten, takes full responsibility for the contents.

## References

- **[Alzahrani2016]** S. M. Alzahrani. *The Upper Bound of Finite Additive $2$-Bases*. M.S. thesis, Kent State University, OhioLINK Electronic Theses and Dissertations Center (<http://rave.ohiolink.edu/etdc/view?acc_num=kent1479595346428957>), 2016 (Theorem 1.1 prints $0.45504$. Maple gives the numerical output $0.4550452314$ on printed p. 21, PDF p. 24).
- **[BarnardSteinerberger2020]** R. C. Barnard and S. Steinerberger. Three convolution inequalities on the real line with connections to additive combinatorics. *J. Number Theory*, 207:42–55, 2020. `arXiv:1903.08731`, `doi:10.1016/j.jnt.2019.07.001`.
- **[ChallisRobinson2010]** M. F. Challis and J. P. Robinson. Some extremal postage stamp bases. *J. Integer Seq.*, 13:Article 10.2.3, 2010 (<https://cs.uwaterloo.ca/journals/JIS/VOL13/Challis/challis6.html>).
- **[ChallisRobinson2013]** M. F. Challis and J. P. Robinson. Addendum to "Some extremal postage stamp bases". *J. Integer Seq.*, 13:Article 10.2.3 (Addendum dated July 30, 2013), 2013.
- **[deDiosPontMadrid2021]** J. de Dios Pont and José Madrid. On classical inequalities for autocorrelations and autoconvolutions. Preprint, `arXiv:2106.13873`, 2021 (Theorem 1 weighted autocorrelation existence; Theorem 5.1 autoconvolution constants).
- **[Eriksson2026Dec09]** L. Eriksson. Breaking the 0.45 Barrier on Erdos Problem #791 via Joint-Jensen Fourier-Bochner Duality for Finite Additive h-Bases. Working paper `ARR-2026-57FV6BN1VB9PG8Q2` (<https://airr.science/papers/ARR-2026-57FV6BN1VB9PG8Q2/versions/v1/>), December 9, 2026 ($0.4484$ for $n \ge 7.89 \times 10^{10}$).
- **[Eriksson2026Dec10]** L. Eriksson. Coupled Complex Laplace-Fourier Taylor Duality for Finite Additive h-Bases: Improving the Yu-Alzahrani Bound on Erdos Problem #791, Exact Continuum Certification, and the Beta(1/h,1) Volterra Ceiling. Working paper `ARR-2026-3NG9R1R2B79Y7BN2` (<https://airr.science/papers/ARR-2026-3NG9R1R2B79Y7BN2/versions/v1/>) and repository commit `b614fc2b08c6dc0e7e8cabb653e9b91c6f87dd9c`, December 10, 2026 (Corollary 5.4 continuous measure bound $< 179/400 = 0.4475$, $208$ splits, $209$ leaves).
- **[GunturkNathanson2006]** C. S. Güntürk and M. B. Nathanson. A new upper bound for finite additive bases. *Acta Arith.*, 124(3):235–255, 2006. `doi:10.4064/aa124-3-3`.
- **[Habsieger2014]** L. Habsieger. On finite additive $2$-bases. *Trans. Amer. Math. Soc.*, 366(12):6629–6646, 2014. `doi:10.1090/S0002-9947-2014-06357-5`.
- **[Horvath2007]** G. Horváth. An improvement of an estimate for finite additive bases. *Acta Arith.*, 130(4):369–380, 2007. `doi:10.4064/aa130-4-6`.
- **[Klotz1969a]** W. Klotz. Extremalbasen mit fester Elementeanzahl. *J. Reine Angew. Math.*, 237:194–220, 1969.
- **[Klotz1969b]** W. Klotz. Eine obere Schranke für die Reichweite einer Extremalbasis zweiter Ordnung. *J. Reine Angew. Math.*, 238:161–168, 1969.
- **[Kohonen2017]** J. Kohonen. An improved lower bound for finite additive $2$-bases. *J. Number Theory*, 174:518–524, 2017. `arXiv:1606.04770`, `doi:10.1016/j.jnt.2016.11.011` ($85/294$; cites $n(25) = 212$ from Table 4 of [KohonenCorander2014]).
- **[KohonenCorander2014]** J. Kohonen and J. Corander. Addition chains meet postage stamps: Reducing the number of multiplications. *J. Integer Seq.*, 17:Article 14.3.4, 2014. `arXiv:1310.7090` (Table 4 gives range $212$ with $24$ positive denominations).
- **[Li2026Dec09]** C. Li. Certified Finite-Bin Upper Bounds via Prefix Descent and Integer-Square Cuts for Unrestricted Additive Two-Bases (Erdős Problem #791). GitHub release `v2.0-0.4450` (<https://github.com/Baigker/erdos-791-additive-2-bases/releases/tag/v2.0-0.4450>), December 9, 2026 (`UpperBoundV2.lean`: $0.445 + 1/e$ for $W = 399600 e$, $N_0 = 96^W \max(96000, (48e)^2)$, $K = W N_0 + 1$).
- **[Moenius2026Dec16]** M. Moenius. Bounds for Erdős Problem #791 via a convolution-square constant. GitHub repository commit `f7804398dc6cea3d546606fc0556192863b0ccbf` (<https://github.com/doubleMcyber/erdos-791/tree/f7804398dc6cea3d546606fc0556192863b0ccbf>), December 16, 2026.
- **[Moser1960]** L. Moser. On the representation of $1, 2, \ldots, n$ by sums. *Acta Arith.*, 6:11–13, 1960.
- **[MoserPounderRiddell1969]** L. Moser, J. R. Pounder, and J. Riddell. On the cardinality of $h$-bases for $n$. *J. London Math. Soc.*, 44:397–407, 1969. `doi:10.1112/jlms/s1-44.1.397`.
- **[Mrose1979]** A. Mrose. Untere Schranken für die Reichweiten von Extremalbasen fester Ordnung. *Abh. Math. Semin. Univ. Hambg.*, 48:118–124, 1979.
- **[Nathanson2026]** M. B. Nathanson. Problems in additive number theory, VII: The structure of additive $h$-bases for $n$. Preprint, `arXiv:2605.26425`, 2026.
- **[OEISA001212]** OEIS Foundation Inc. Sequence `A001212`: Solution to the postage stamp problem with $n$ denominations and $2$ stamps. *The On-Line Encyclopedia of Integer Sequences*, <https://oeis.org/A001212>.
- **[OEISA066063]** OEIS Foundation Inc. Sequence `A066063`: Minimal size of a subset $S \subseteq \{0, 1, \dots, n\}$ with $\{0, 1, \dots, n\} \subseteq S + S$. *The On-Line Encyclopedia of Integer Sequences*, <https://oeis.org/A066063>.
- **[RefereeAdjudication2026Dec17]** Independent Third-Party Referee Adjudication Reports. Formal adjudication, Lean 4.37.0 replay kit, and leaf-pairing diagnostics for Erdős Problem 791. The Markdown report is included here as `audit_history/Round1_Referee_Adjudication_2026_12_17.md`. The six replay kit files reside in the separate Round-1 archive (`ZExtended.lean`, `ZThreshold.lean`, `RefereeBridge.lean`, `TileCheck.lean`, `MixedTile.lean`, `verify_eriksson.py`). The report gives $0.432333 k^2 + 958k$ for $k \ge 1$, $+6.2k$ for $n \ge 10^8$, Appendix A $n + 1 < 0.4484 k^2 + 2k$ and $+242k$, December 17, 2026.
- **[Rohrbach1937]** H. Rohrbach. Ein Beitrag zur additiven Zahlentheorie. *Math. Z.*, 42:1–30, 1937.
- **[WeltgeZyhalko2026]** S. Weltge and K. Zyhalko. On the number of finite additive $2$-bases. Preprint, `arXiv:2605.19449`, 2026. `doi:10.48550/arXiv.2605.19449`.
- **[Yu2009]** G. Yu. Upper bounds for finite additive $2$-bases. *Proc. Amer. Math. Soc.*, 137(1):11–18, 2009 (published online 2008). `doi:10.1090/S0002-9939-08-09430-6`.
- **[Yu2015]** G. Yu. A new upper bound for finite additive $h$-bases. *J. Number Theory*, 156:95–104, 2015. `doi:10.1016/j.jnt.2015.04.007`.
- **[Zaretsky2026]** M. Zaretsky. A machine-checked lower bound $g(n)^2 / n \ge 50000 / 21617 > 2.31299$ for finite additive $2$-bases (Erdős Problem #791). Zenodo concept `doi:10.5281/zenodo.25183645`, version `doi:10.5281/zenodo.25183646`, and GitHub tag `v1.0.0` (<https://github.com/MicaelZaretsky/erdos791-lean4-2313/tree/v1.0.0>, MIT License), December 14, 2026.

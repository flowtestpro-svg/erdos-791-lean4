# Plain-English Executive Summary

**Decision — major revision.** The main theorem is sound for the stated problem. The manuscript needs substantive mathematical corrections before publication. The earlier Gemini Carbon review was reliable on the main Lean proof and on the numerical certificate. It missed a false statement in Section 6.2, a relevant continuous result, and stronger finite inequalities. Its recommendation of minor revisions is too favorable.

The underlying question asks how few numbers one can choose so that every whole number from zero through a chosen endpoint is a sum of two chosen numbers. A number may be used twice. The paper proves a genuine restriction on how efficient this can be. I rebuilt the main proof from the submitted Lean sources and checked its theorem statements and axiom dependencies. It proves the claimed inequalities for every allowed size, their explicit thresholds and their limiting consequences. It leaves the optimal constant open.

**The proposed record over the entire finite interval fails.** For an endpoint of 1.5 billion, the paper's displayed formula requires at least **55,052** numbers. Its stronger quadratic inequality requires **55,120**. A classical argument already requires **55,339**. A separate Lean proof developed during this review requires **58,896**.

That last improvement uses Micael Zaretsky's public certificate. Keeping a term that his final argument absorbs into the leading constant gives a better inequality much earlier. Combining it with the submitted definitions and elementary counting, I checked in Lean that a basis of size $k$ can cover at most

$$
n\le 0.432333\,k^2+958k \qquad\text{for every size},
$$

with $958$ replaceable by $6.2$ when $n\ge100{,}000{,}000$. The limiting coefficient is therefore at most **0.432333**, below 0.43234. This is a **referee extension** of existing work. The two original manuscripts do not state this conclusion. I make no priority claim. The replay kit includes the derivative proof, the upstream source and license, and the separate checks.

One additional statement needs immediate correction. Section 6.2 allows a combination of building blocks that the actual Lean theorem excludes. In a small example the paper predicts complete coverage from 0 to 47, yet **40 and 43 are missing**. Lean confirms the counterexample. The valid, more restrictive theorem remains useful, and both highlighted successful placements satisfy it.

The strongest publication case is a reusable formal method, a transparent account of what the computation proves, and improved explicit bounds with proper attribution. Claims of a first, a comprehensive literature search, or a fully error-free manuscript are unwarranted.

# Detailed Referee Adjudication

*Scope as of 17 December 2026 · Erdős Problem #791 · independent review of the submitted ZIP and prior referee dossier*

I read the two requested guides, then examined the primary manuscript, theory, certificate and Lean sources before consulting the chair's report. I used an extracted working copy. The review separates source inspection, independent arithmetic, execution of supplied code, fresh Lean elaboration and external literature. A source scan alone would not certify a proof. A correct formal proof does not certify every sentence in the paper.

| Question | Finding | Effect on the earlier verdict |
|---|---|---|
| 1. Specification | Correct conventions, extrema, real limits and duality | Agree, with a terminology correction |
| 2. Mathematics | Theorem 1 checks out. Several explanations need repair | Agree on the theorem. Separate the numerical and formal margins |
| 3. Lean | Pipeline A closes the complete main result. The two environments collide | Agree on A. Limit the claimed identity of A and B |
| 4. Prior art and structure | Finite record disproved. Relevant continuous certificate located. Two structural extrapolations fail | Substantial disagreement |
| 5. Publication | Revise the mathematics and contribution before resubmission | Major revision |

## 1. Specification fidelity

The reference problem is [Erdős #791](https://www.erdosproblems.com/791). File and line references below are to the supplied archive. Lean module names are relative to the library source directory. In formulas write $F(k)=n_2^\flat(k)$, $c=56/125$, $d=2520$.

### 1.1 What the definitions say

| Source | Line-by-line reading and check |
|---|---|
| `Basic.lean` 27–28 | `Finset ℕ` makes elements distinct and nonnegative. `range (n+1)` includes $n$. Both witnesses lie in $A$, with no inequality between them. At $x=0$, $a+b=0$ forces $a=b=0$. Zero is counted. The predicate only requires inclusion of the target in the sumset. |
| 30–44 | If $a+b=x\le n$, each summand is at most $n$. Intersecting an unrestricted nonnegative basis with the target preserves coverage and cannot increase cardinality. The same argument restricts from a larger endpoint to a smaller one. |
| 46–71 | The whole target works via $0+x$. This supplies the existence proof for `Nat.find`. `g_spec` realizes the minimum and `g_le_of_isAdd2Basis` proves minimality. Classical decidability selects a minimum of a genuine set of witnesses. In particular $g(0)=1$. |
| 75–150 | Counting unordered pairs with the diagonal gives $2(n+1)\le k(k+1)$. Thus $g(n)\ge1$. The $+1$ on the left counts zero. |
| 164–202 | `sSup` ranges over endpoints feasible with **at most** $k$ elements. Counting bounds this set above. For $k\ge1$, the singleton $\{0\}$ witnesses endpoint zero. `Nat.sSup_mem` proves attainment. $F(1)=0$. At $k=0$ the set is empty, and no theorem uses a maximizing basis there. |
| 204–296 | The two-segment construction provides growth in both parameters, including $F(k)\ge\lfloor k/2\rfloor^2$ for $k\ge2$ and $g(n)\le2\lceil\sqrt n\rceil$ for $n\ge1$. |
| 300–304 | `lambdaStar` is the real limsup of $F(k)/k^2$ and `gammaStar` the real liminf of $g(n)^2/n$, both along natural indices at `atTop`. The casts precede division. An initial zero denominator has no effect on either tail. |

The positive-denomination convention has $F(k)=n_2^{\rm pos}(k-1)$ for $k\ge1$ when use of **at most two** stamps with repetition is allowed. Add zero to pad one-stamp representations and remove it in the reverse direction. Positive denominations beyond the target may be discarded. This explains the table offset in [Kohonen's formulation](https://arxiv.org/pdf/1606.04770#page=1). “Restricted basis” commonly means $A\subseteq[0,n/2]$ with no excess sums. This is a different problem, impossible for odd $n$ and strictly more restrictive in general. Prefer “basis supported on $[0,n]$” in the paper. At $n=1$, $\{0,1\}$ already distinguishes the definitions.

**Subtraction and division.** In `PrimalBounds.lean` 24–53 the cardinality difference used to pad a maximizing basis is justified by the at-most condition. For $k\ge4$, the two-segment construction gives enough room in $[0,F(k)]$ to reach exactly $k$. The small branch never pads. At lines 75–80, `wSigma` branches on multiplicity before subtracting two in **real** arithmetic. Block predecessors in the four-segment premise require $1\le x$ and $t-1$ occurs with $t\ge4$. The positive-stamp shift is a statement for $k\ge1$. None of these arguments depends on a negative natural difference. Signed interval division is checked separately in §2.3.

### 1.2 Non-vacuous real limits and inverse functions

For $k\ge1$, the two extremal specifications give

$$
g(n)\le k\quad\Longleftrightarrow\quad n\le F(k).
$$

The reverse implication uses intersection with $[0,n]$. It does not require $F(g(n))=n$. Flat stretches are allowed. In `Basic.lean` 306–499, counting and the two-segment construction give eventual upper and lower bounds. For example, the first ratio is eventually in $[0,1]$, the second in $[1,5]$. The natural-number tail filter is nontrivial. Thus the boundedness and opposite-side coboundedness needed for conditionally complete $\mathbb R$ hold. The formal results include $1/4\le\lambda^*\le1/2$ and $2\le\gamma^*\le4$.

For an independent proof of 500–662, take $k_j\to\infty$ realizing the limsup. Then $F(k_j)\to\infty$ and $g(F(k_j))\le k_j$, giving $\gamma^*\le1/\lambda^*$. Along $n_j$ realizing the liminf, counting gives $g(n_j)\to\infty$ and $F(g(n_j))\ge n_j$, hence $\lambda^*\ge1/\gamma^*$. Positivity gives equality. Neither ordinary limit is assumed.

### 1.3 Main theorem assembly

- `MainTheorem.lean` 28–64 combines the small branch with the formal large-basis certificate. The at-most version follows by maximality. The exact natural inequality is $125F(k)\le56k^2+315000k$.
- Lines 66–83 substitute $k=g(n)$. With $b=d/(2c)=5625/2$, completing the square gives $n/c+b^2\le(g(n)+b)^2$. Dropping the positive $b^2$ gives the **strict** displayed root bound, even if the quadratic is tight. The real decimal 2812.5 is exact. For computation retain $\lceil\sqrt{n/c+b^2}-b\rceil$.
- Lines 89–173 give $K_0(\varepsilon)=\lceil2520/\varepsilon\rceil$ for $\varepsilon>0$ and $N_0(\varepsilon)=\lceil(K_0(c^2\varepsilon)+1)^2/2\rceil$ for the inverse bound with $0<\varepsilon<1/c$. Counting forces $g(n)\ge K_0(c^2\varepsilon)$ at this threshold. The key product is $(1/c-\varepsilon)(c+c^2\varepsilon)=1-c^2\varepsilon^2\le1$.
- Lines 179–209 use nonnegativity for the limsup cobound and the eventual upper bound on $g(n)^2/n$ for the liminf cobound. Taking $\min(\varepsilon,1)$ ensures an admissible positive error. Both headline limit theorems are proved directly. The stronger equality between the two limit constants is already in `Basic`.

**Finding.** These are precisely bounds for the standard nonnegative finite additive basis problem. They do not determine its optimal asymptotic constant or prove existence of a limit.

## 2. First-principles mathematics and certificate

### 2.1 The exact finite error

Let $k=|A|$, $n\ge1$, $\lambda=n/k^2$, $r_s=\#\{(a,b)\in A^2:a+b=s\}$, $S_1=\{s\le n:r_s=1\}$ and $\mu=k^{-1}\sum_{a\in A}\delta_{a/n}$. The surplus $\sigma$ has mass $(r_s-2)_+/k^2$ at $s/n$ for $s\le n$ and $r_s/k^2$ above $n$. A singleton representation must be diagonal, so $|S_1|\le k$. The exact identity in `PrimalBounds.lean` 62–100, 195–251 is

$$
(\mu*\mu-\sigma)(f)
=\frac{2}{k^2}\sum_{s=0}^{n}f(s/n)-\frac{1}{k^2}\sum_{s\in S_1}f(s/n).
$$

Consequently $0\le\sigma(1)\le1$. If $|f|\le M_0$ and $f$ is $M_1$-Lipschitz on $[0,1]$, comparison of $f(s/n)$ with $n$ times the integral over its cell costs at most $M_1/(2n)$. There are $n$ cells and one additional right endpoint. Thus `abs_deltaSum_le` (345 onward) has the correct normalization

$$
\left|(\mu*\mu-\sigma)(f)-2\lambda\int_0^1 f\right|
\le \frac{M_0}{k}+\frac{M_1+2M_0}{k^2}.
$$

Only the unit interval is needed for these constants because the tail cancels exactly. The constant and linear tests give $1/k+2/k^2$ and $1/k+3/k^2$. The sine, cosine and unit-phase tests cost $1/k+(|w|+2)/k^2$. The real and imaginary parts of a **square** give $c_w^2-s_w^2$ and $2c_ws_w$. Projecting onto a unit direction costs one such error. Bounding the surplus by its mass adds the mass error in the magnitude upper bound. The second-harmonic inequality follows from nonnegative variance of a rotated cosine. These steps account for the errors in lines 710–779 and 1040–1273.

The tangent $2lv-l^2\le v^2$ is exact. Using $v=\mu(e^{\alpha x})$ and replacing its square by the Laplace expression costs $M/k+(|\alpha|+2)M/k^2$ for $M=\max(1,e^\alpha)$. This is charged in `exp_tan_bound` at 1274 onward and in the TeX at 235–238. Correct Markdown line 93, which groups the Laplace constraint with zero-error constraints. The purely algebraic square tangents, secants and four McCormick inequalities are exact on the checked boxes.

### 2.2 The prefix argument and the discontinuous tests

**No circular reasoning.** If $\lambda<c$, the target already holds. In the other branch the assumption is $\lambda\ge c$. For $0<x\le1$ let $b=|A\cap[0,\lfloor xn\rfloor]|$ and $u=\sqrt{2cx}$. The prefix is itself a basis for its endpoint. Consequently

$$
(b+1/2)^2>b(b+1)\ge2(\lfloor xn\rfloor+1)>2xn\ge(uk)^2.
$$

Hence $b/k>u-1/(2k)\ge u-1/(uk)$ since $0<u\le2$. This is the route in `boot_bound`, lines 790–849. It works for every positive $k$ in that branch. The cutoff 20,000 pays for the accumulated dual errors. The square-root explanation at TeX 221 omits the case where its radicand would be nonpositive. There the desired lower bound is already nonpositive. The prefix proof avoids the issue entirely.

For $z=2x$, a pair in the lower sum range has at least one member $\le x$ in scaled coordinates. A pair in the upper range has at least one member $\ge x$. With the corresponding one-coordinate mass $p$, the union has probability $2p-p^2\le2(1-c_0)p+c_0^2$. For $z>1$ the tail surplus is bounded by the full pair mass with no loss. For $z\le1$, the closed prefix contributes $2(\lfloor zn\rfloor+1)/k^2\ge2z\lambda$, with at most $1/k$ lost to singleton representations. Equality $z=1$ uses the head rule. See 907–1038. This proof handles atoms on the cut and requires no smooth approximation to an indicator.

### 2.3 Arithmetic, Taylor bounds and the dual inequalities

`IntervalMath.lean` 30–86 encloses $Sx$ with integer endpoints, $S=2^{50}=1125899906842624$. For a **positive** denominator $d$, `Int.ediv` rounds toward negative infinity. Thus $\lfloor p/d\rfloor$ and $\lfloor(p+d-1)/d\rfloor$ bracket $p/d$ also for negative $p$. For example $-7/3$ gives $[-3,-2]$. Sign reversal swaps endpoints, and multiplication bounds all corners before rescaling. Positive denominators and valid indices are obligations in the soundness proofs. The auxiliary $2^{64}$ trigonometric and $2^{100}$ exponential enclosures in `TranscendentalBounds` are projected outward. The two formal table-validity results connect the literal data to the real functions.

In `cubic_taylor_remainder` (401–474), fix $x$, differentiate $F(x)-T_3(t;x)$ in the expansion center $t$, and compare with $(x-t)^4$. The derivatives are $-F^{(4)}(t)(x-t)^3/6$ and $-4(x-t)^3$. One Cauchy mean value argument in each possible ordering, with $x=t$ separate, gives $D_4|x-t|^4/24$. Correct the prose describing four applications. In `checkQuadCubic` (517–550) the implementation recenters on the piece, maps it to $[-1,1]$, charges the absolute cubic coefficient, then either bounds the quadratic by $a_{0,\rm lo}+\min(0,a_{2,\rm lo})-|a_1|_{\rm hi}$ or completes the square with positive curvature. The latter branch tests the discriminant inequality without division. Lines 624–736 and `verifyTree1D_sound` (2032 onward) account separately for each closed breakpoint and the open pieces in between. Subdivision and remainder estimates cover the real intervals, including narrow intervals adjacent to jumps.

`DualCert.lean` 815–853 checks descriptor validity, coefficient signs, nonpositive floors, both functional lower bounds, and the scalar tests. The equality coefficients may have either sign, so their discrepancy contribution uses absolute values. Inequality multipliers must be nonnegative. Removing a residual variable in $[0,1]$ costs $\max(0,-w_{\rm lo})$, and one in $[-1,1]$ costs an absolute upper bound. Nonpositive functional floors work since the masses are one and at most one. The resulting additions to the upper side are **nonnegative**, contrary to TeX 270.

In common integer units, put $K=20000$, $L=w_{\lambda,\rm lo}$ and $T=\mathrm{Tot}_{\rm hi}$. With $C_1,C_2\ge0$ the actual accepted tests are

$$
\begin{aligned}
\mathrm{UB}:\quad& L>0,\quad125T\le56L,\quad125(KC_1+C_2)\le315000KL,\\
\mathrm{FK}:\quad& T+\left\lceil\frac{KC_1+C_2}{K^2}\right\rceil
 < \min\!\left(\left\lfloor\frac{56L}{125}\right\rfloor,L\right).
\end{aligned}
$$

The minimum covers both signs of $L$ on $c\le\lambda\le1$. The strict inequality excludes feasibility. Nonnegativity makes the error bounds monotone for $k\ge K$. Print $K^2=400000000$ as the entire denominator at TeX 274, specify scaled units and show the floor. The proof at 2737–2967 and 2987–3046 implements the safe interpretation.

### 2.4 What the replays establish

**Independent checks.** I decoded the 16-dimensional boxes in units of $1/64$. The first two sine coordinates are nonnegative because their angles lie in $[0,\pi]$. The remaining 14 coordinates have width two. All 9,440 interval pairs are nondegenerate and inside the root. Total volume is exactly $2^{14}=16384$. All 173,755 pairs of boxes have disjoint interiors. I also traversed all 589 strict binary cuts in `Cert/BspTree.lean`, reconstructing the two children and every one of the 590 JSON boxes exactly once. Maximum depth was 86. This verifies coverage including shared faces. In Lean the covering-tree argument suffices without any appeal to volume.

I enumerated all 2,158 covering sets for $1\le n\le12$, testing the surplus decomposition, both closed cutoff inequalities and the prefix estimate on the half-step grid where applicable. These finite tests detect convention and endpoint mistakes. The universal argument is the one above and in Lean. I also checked all 19,999 small $k$ and all 17 supplied finite construction witnesses.

**Supplied programs.** I inspected and ran `cleanroom_verifier.py` and `chief_cross_verify.py`. The former passed its 50-digit interval replay, including 22,690 empirical constraint checks. Its 4,201-point mesh aligns step breakpoints and uses a second-derivative interpolation allowance $D_2h^2/8$ on the smooth pieces. The latter checks selected metadata, constants and sample inversions. Its literature conclusions are outside the scope of those computations. I also ran `theory/verify_cert_independent.py` with a read-only numerical trace of its leaf results.

| Diagnostic, zero-based leaf number | JSON 50-digit replay | Pipeline A formal data readout |
|---|---:|---:|
| Number of upper / infeasible leaves | 415 / 175 | 415 / 175 |
| Largest upper intercept, 491 | 0.44798194234231975 | 0.4479981684125948 |
| Largest effective linear coefficient at 20,000, 185 | 2510.984998839743 | 2510.984998842165 |
| Smallest positive infeasibility margin after finite errors, 442 | $7.80335924506\cdot10^{-5}$ | $7.80335924543\cdot10^{-6}$ |

The table gives approximations. The replay kit contains exact ratios for the formal data before the last ceiling and checks the integer ceiling itself on every leaf. The independent JSON maximum infeasibility residual before errors was $-9.39629416694\cdot10^{-5}$ on 442. The largest individual error was $6.98097651289\cdot10^{-5}$ on 7. The reported 50-digit upper endpoint for $\max|w_\lambda-1|$ is $2.42201819731\cdot10^{-14}$. Use $2.422019\cdot10^{-14}$ for an outward upper summary at TeX 254. The checked formal thresholds have ample room for this correction.

The JSON integration and the formal functional floors give **different margins**. Do not cite the tighter JSON value as the formal intercept. Also, an intercept below 0.448 is insufficient to lower the final asymptotic constant on its own. The bootstrap and infeasibility checks use the starting assumption $\lambda\ge0.448$.

### 2.5 Small sizes

For $1\le k<20000$, $F(k)\le k(k+1)/2-1$ reduces the desired claim to $13k^2\le629875k+250$. Even $13k<260000$ suffices. The smallest integer slack $56k^2+315000k-125(k(k+1)/2-1)$ is 315,056, at $k=1$. The large branch includes $k=20000$. I found no mathematical gap in Theorem 1.

## 3. Lean 4 kernel trust boundary

### 3.1 What was rebuilt

I used Lean **4.37.0**, the submitted toolchain, and matched all nine local dependency checkout revisions against `lake-manifest.json`, including Mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. I compiled the submitted modules from source with `lean -j2 -o` in fresh output directories, using the available compiled dependency libraries. I did not use previously built submission objects. This tests the submission against its pinned library environment. It does not independently bootstrap the Lean compiler, recompile all of Mathlib or validate the advertised warm-cache timing.

The root `Erdos791.lean` imports `Basic` and `MainTheorem`. Its transitive closure has **32** local files including the root. The alternate `Shards.AllShards` closure has **55** including its root. They share exactly `Basic`, `PrimalBounds` and `IntervalMath`. The union has **84**. Independent source scans covered this entire set.

**Pipeline A alone proves all headline theorems.** The dependency chain is the real inequalities and transcendental table correctness, `verifyTree1D_sound`, `verifyLeaf_ub` and `verifyLeaf_farkas`, then `verifyBsp_sound`, 20 certificate chunks, `certLeaves_ok`, `certBsp_boxes_ok` and `Cert.cert_all_k_ge_20000`. The elementary branch, padding, inversion and limiting arguments are in §1.3. The input to the kernel is literal Lean data plus proofs. The LP solver, JSON parser, Python interval libraries and the other pipeline have no logical role in this chain.

My fresh `CheckA.lean` run printed all five definitions and checked all 17 named theorem/lemma declarations in `MainTheorem`, along with the reciprocal, tiling, discrepancy, one-dimensional, tree and concrete certificate results. Every printed dependency list contains only `propext`, `Classical.choice` and `Quot.sound`. The outputs are in `logs/checkA.log`. No numerical acceptance premise remains in the headlines.

### 3.2 The alternate pipeline

The 84 sources contain no use of `sorry`, `admit`, custom axioms, `sorryAx`, `native_decide`, `ofReduceBool`, `ofReduceNat`, `unsafe`, `implemented_by`, `extern`, `csimp` or a suspicious opaque proof declaration. Pipeline B does use `kernel_rfl`. Its elaborator in `KernelRefl.lean` extracts the equality type and assigns `@Eq.refl α rhs` to the goal. For that term to have the required type, the kernel must check definitional equality of the two sides. This bypasses redundant elaborator work. It cannot make a false equality true. Heartbeat and recursion-depth settings affect resources.

The submitted B root exports `allLeaves_ok` and `bspReachable_eq_allLeaves`. Its semantic proof `checkLeaf_sound` has the right weak premise $c\le\lambda$, even though introductory prose uses a strict one. B ships no parallel `MainTheorem` combining every result. The kit supplies `CheckB.lean` to make the large-$k$ deduction explicit from the alternate tree and leaf proofs. The submitted A result stands independently.

I reproduced the import failure with two lines, importing `Erdos791.TranscendentalBounds` followed by `Erdos791.TrigCert`. The environment already contains `Erdos791.piIV`. Use separate CI targets and distinct internal namespaces or factor out common definitions. This is a packaging defect. It has no effect on a theorem whose import closure is A alone.

**What is identical?** The earlier chair's three-way check covers endpoints and leaf kinds. I also matched ordered nonzero multiplier sequences to the binary64 JSON values after their respective quantization. A uses $2^{50}$ and B uses $2^{36}$ for these weights. There are 5,203 versus 5,199 nonzero equalities, and 19,961 inequalities in each. All 590 pairs of stored $\mu$ floors differ, as do the 590 pairs of $\sigma$ floors. The provenance comparison does not establish a descriptor-by-descriptor semantic isomorphism. Each checker has its own soundness proof. Describe them as two implementations using related data and shared mathematical foundations.

## 4. Prior art, the continuum question and the claimed finite record

### 4.1 Repairing the continuous dictionary

Let $U$ be Lebesgue measure on $[0,1]$. Along an extremal subsequence take a weak limit $\mu$ of the empirical probabilities. Compact support gives subsequential compactness and weak convergence of the convolution squares. The diagonal costs at most $1/k$ in total after normalization. Testing nonnegative continuous functions and passing to the Riemann limit gives $\mu*\mu\ge2\lambda^* U$. One may take exact-cardinality extremizers for all sufficiently large $k$ by padding.

Let $C$ be the infimum of $\|f\|_1^2$ over nonnegative integrable $f$ supported in $[0,1]$ with $f*f\ge1$ almost everywhere there. The chair's conclusion

$$
\lambda^*\le \frac1{2C},\qquad \gamma^*\ge 2C
$$

is correct. The passage from a measure to a density in the earlier proof needs an endpoint repair. Put $\nu=\mu/\sqrt{2\lambda^*}$. Convolve with a probability density on $[0,\varepsilon]$ and truncate to $[0,1]$. The resulting $h$ has mass at most $\|\nu\|$ and $h*h\ge1$ on $[2\varepsilon,1]$ almost everywhere. Both factors have nonnegative support, so cutting off above 1 cannot change this convolution below 1. Add

$$
b_\varepsilon(x)=\frac{\mathbf1_{(0,2\varepsilon]}(x)}{\sqrt{\pi x}}.
$$

For $0<t\le2\varepsilon$, the beta integral gives $(b_\varepsilon*b_\varepsilon)(t)=1$. Its mass is $2\sqrt{2\varepsilon/\pi}\to0$. All cross terms are nonnegative. Letting $\varepsilon\downarrow0$ proves $C\le1/(2\lambda^*)$. Ordinary smoothing alone can lose the required inequality at endpoints. A converse construction of discrete bases does not follow from this argument.

Three further corrections to Gemini §3.1 matter.

1. For a target $[a,a+L]$, use $f(x)=\sqrt L\,g(Lx+a/2)$. Then $(f*f)(t)=(g*g)(Lt+a)$ and $\|f\|_1^2=\|g\|_1^2/L$. For $[-1,1]$ the shift in $g(2x-1/2)$ is half the one used by the chair. Support must transform with the input. A centered support constraint cannot simply be moved with the target. For the proper unit-interval problem one needs $C\ge125/112$ to recover 0.448.
2. With the chair's real signed full-line formulation, $|g|*|g|\ge|g*g|$ pointwise almost everywhere. The two full-line infima therefore coincide. Also $\|g\|_1^2\ge\|g*g\|_1\ge L$. A norm strictly below $\sqrt2$ for domination on $[-1,1]$ is impossible. [Barnard–Steinerberger, Theorems 1–2](https://arxiv.org/pdf/1903.08731#page=2) concern integrated and minimum autocorrelation. The chair's attribution of 1.0446 to this sum problem, and its reading of [de Dios Pont–Madrid](https://arxiv.org/abs/2106.13873), do not establish the claimed comparison.
3. The transform for differences is $|\widehat\mu|^2$, while the one for sums is $\widehat\mu^2$, generally complex. Asymmetry does not by itself imply a negative real value at some frequency. A [Sidon supremum inequality](https://arxiv.org/abs/1403.7988) controls a peak, whereas the needed condition is a lower floor on an interval. I found no direct deduction from those autocorrelation or supremum constants. The density $1/\sqrt{\pi x}$ on $(0,1]$ shows $C\le4/\pi$. This is a feasible continuous example. It supplies no discrete lower construction by itself.

**A direct continuous result does exist.** [Lluis Eriksson's December 10 working paper](https://airr.science/papers/ARR-2026-3NG9R1R2B79Y7BN2/versions/v1/) tests precisely the probability-measure feasibility problem $\mu*\mu=(179/200)U+\nu$, $\nu\ge0$. The factor $179/200$ corresponds to $2\lambda$, hence $\lambda=179/400=0.4475$. Any higher domination level supplies a witness at this level by absorbing the difference into $\nu$. Compactness makes the limiting supremum attainable. Consequently exclusion of this level yields a strict upper bound below 0.4475.

I replayed the $h=2$ part of the [pinned integer checker](https://github.com/lluiseriksson/additive-bases-laplace-fourier/tree/b614fc2b08c6dc0e7e8cabb653e9b91c6f87dd9c). It passed 114 tightening certificates, 417 tree nodes and 209 leaves, with minimum reported lower margin $5.662378621292\cdot10^{-6}$. This is substantial external computational evidence for a directly relevant continuous result. The deposit is an unscreened working paper. The replay does not supply a kernel proof of its entire verifier or certify the paper's other claims. The chair's categorical “zero” conclusion should be withdrawn.

### 4.2 Which comparators actually say what?

| Source | Relevant statement | Referee assessment |
|---|---|---|
| [Gang Yu, JNT 2015](https://doi.org/10.1016/j.jnt.2015.04.007), also [Kohonen](https://arxiv.org/pdf/1606.04770#page=1) | General-basis upper benchmark 0.4585 | The submitted 0.448 improves this by 0.0105. The older 0.419822 half-range figure is a different problem. |
| [Alzahrani, 2016 thesis, conclusion](https://etd.ohiolink.edu/acprod/odb_etd/ws/send_file/send?accession=kent1479595346428957&disposition=inline#page=24) | Often cited as 0.45504. The concluding computation gives 0.4550452314 | Treat 0.45504 as historical shorthand. A decimal upper bound cannot be rounded down without extra proof. This is a thesis with a computational component. |
| [Chengxi Li, December 9 release](https://github.com/Baigker/erdos-791-additive-2-bases/releases/tag/v2.0-0.4450) | $89/200=0.4450$ asymptotically, $M=48$ | The ten 0.4450 archive parts total 19,438,796,800 bytes. The release reports two exact external replays of 579 shards. I inspected the release and Lean reduction but did **not** replay that archive. |
| [Eriksson, December 9 working paper](https://airr.science/papers/ARR-2026-57FV6BN1VB9PG8Q2/versions/v1/) | $k^2>(2500/1121)(n+1)$ above a stated threshold at most $7.89\cdot10^{10}$ | An earlier explicit comparator inside the proposed record interval. See also the independent finite deduction in Appendix A. |
| [Eriksson, December 10 working paper](https://airr.science/papers/ARR-2026-3NG9R1R2B79Y7BN2/versions/v1/) | $<0.4475$ via continuous infeasibility | I reproduced its external $h=2$ check. See §4.1. |
| [Micael Zaretsky, December 14 version DOI](https://doi.org/10.5281/zenodo.25183646) and [tagged Lean proof](https://github.com/MicaelZaretsky/erdos791-lean4-2313/blob/v1.0.0/Erdos791_UpperBound_043234.lean#L8595-L8628) | $100000n\le43234k^2$, witness $N_0=3\cdot10^{12}$ | A standalone Lean Core development. I checked the tagged proof on 4.37 after the compatibility edits below. The concept DOI is [25183645](https://doi.org/10.5281/zenodo.25183645). |

**Li's quantifiers.** The [descent proof](https://github.com/Baigker/erdos-791-additive-2-bases/blob/main/lean/UpperBoundV2.lean#L482-L562) and [acceptance theorem](https://github.com/Baigker/erdos-791-additive-2-bases/blob/main/lean/UpperBoundV2.lean#L1472-L1478) give, for a positive integer $e$, a threshold for $0.445+1/e$. Substitution gives $W=399600e$, $N_0=96^W\max(96000,(48e)^2)$ and $K=WN_0+1$. Quoting a pure 0.445 bound for $k>96^{399600}$ drops both the error quantifier and threshold factors. Proving that acceptance is sound and establishing acceptance of this specific large bank are distinct obligations.

**Zaretsky's quantifiers and version.** The public theorem quantifies existentially over $N_0$. The proof supplies the stated value, so the explicit inequality can be re-exported by exposing that witness. Its duplicate-free natural list may include elements larger than $n$. Truncation preserves every representation and decreases length. The tagged source targets Lean 4.24.0. On 4.37.0 I reproduced ten “no goals” errors and three no-progress simplifications. Removing exactly ten trailing `grind` calls and three empty `dsimp only` steps sufficed. I did not run Lean 4.24.0. The patched original theorem passes with standard axioms, without any modification of its statement or certificate data. The earlier review's unqualified direct replay claim needs a version and patch record.

### 4.3 A classical counterexample to the finite-record claim

The comparison must use effective inequalities in the **same convention**. A published Moser-type estimate appears in [Güntürk–Nathanson, p. 241](https://www.impan.pl/shop/en/publication/transaction/download/product/83886#page=7). Here is an independent derivation to fix all indexing.

Let $N=n+1\ge3$, $H=\#\{a\in A:2a\ge N\}$ and $d_s=\#\{a:2a=s\}$. The nonnegative excess $r_s+d_s-2\mathbf1_{0\le s<N}$ sums to $R=k^2+k-2N\ge H^2$. For $S_j=\sum_a e^{2\pi i ja/N}$ and $j=1,2$, the target's complete root sum vanishes. Thus $|S_j^2+S_{2j}|\le R$ and $|S_j|\le\sqrt{R+k}$. The test $\sin\theta+\frac12\cos2\theta$ is at least $1/2$ on the first half and at least $-3/2$ elsewhere. Summing gives $k\le4H+3\sqrt{R+k}\le7\sqrt{R+k}$. Rearrangement yields

$$
n+1\le\frac{24}{49}k^2+k.
$$

One interior comparison now disproves the claim even without relying on any December release. The table uses the least integer satisfying each inequality. The final column uses the separate large-$n$ extension in §4.4.

| $n$ | Counting | Submitted shifted root | Submitted full quadratic | Classical estimate | Referee extension |
|---:|---:|---:|---:|---:|---:|
| 1,241,000,000 | 49,820 | 49,820 | 49,895 | 50,335 | 53,570 |
| 1,500,000,000 | 54,772 | 55,052 | 55,120 | 55,339 | 58,896 |
| 10,000,000,000 | 141,421 | 146,592 | 146,618 | 142,886 | 152,080 |
| 100,000,000,000 | 447,214 | 469,644 | 469,652 | 451,848 | 480,933 |
| 1,000,000,000,000 | 1,414,214 | 1,491,224 | 1,491,226 | 1,428,868 | 1,520,859 |
| 2,999,999,999,999 | 2,449,490 | 2,584,934 | 2,584,935 | 2,474,873 | 2,634,210 |

**Where the counting comparison changes.** The first $k$ where the submitted polynomial improves counting is 48,452. For the displayed shifted root the first real-bound comparison at an integer endpoint is $n=1,241,032,803$. The first improvement after integer rounding is $1,241,040,666$. Ties recur through $1,241,889,667$. Permanent strict integer improvement starts at **1,241,889,668**. To see this, write $T(k)=k(k+1)/2-1$. On $T(k-1)<n\le T(k)$ the counting lower bound is $k$. The strict shifted formula beats it exactly when

$$
n\ge\left\lceil\frac{56(2k+5625)^2}{500}\right\rceil.
$$

I compared these integer block endpoints and checked eventual monotonicity of their quadratic difference. The chair's program finds the first hit. That does not establish permanent dominance. Similarly, $c+2520/k$ equals 0.4585 at $k=240000$ and first falls below the shorthand 0.45504 at $k=357955$. These are coefficient comparisons, not finite-size results inferred from asymptotic theorems.

### 4.4 Referee extension proved in Lean

**Provenance.** This part reuses Zaretsky's public 64-leaf cone argument under its MIT license and the submitted `Basic` definitions. It is independent of the 590-leaf certificate. The improvement comes from reading off the finite inequality before absorption. It requires no new numerical search.

In the [tagged source at lines 6987–7004](https://github.com/MicaelZaretsky/erdos791-lean4-2313/blob/v1.0.0/Erdos791_UpperBound_043234.lean#L6987-L7004), `hmain_ineq` has the form

$$
B_i n\le A_i k^2+C_i k,
\quad A_i=M_i,\quad C_i=M_i+2s_{w,i}+s_{u,i}.
$$

The next step in the upstream proof spends $10^6k\le n$ to absorb $C_i k$. The analytic estimates up to this point work for $n\ge10^8$. The new proof removes that extra hypothesis, proves $B_i>0$ and checks the following rational ratios on every leaf. An independent integer extraction gives

$$
\max_i A_i/B_i=\frac{4324100000000}{10001800485563}
\approx0.432332159219\ \ (i=57),\qquad
\max_i C_i/B_i=\frac{12417110000000}{2004799878963}
\approx6.193690518\ \ (i=58).
$$

`ZExtended.lean` rechecks the rounded comparisons with `decide +kernel` and reuses the complete coverage proof. In the easy branch $3n\le k^2$ the result is immediate. Otherwise the argument filters the list, counts excess, applies the selected leaf and uses monotonicity in cardinality. No premise about $10^6k\le n$ remains. The result is

$$
\boxed{10^6 n\le432333 k^2+6200000k\quad(n\ge10^8).}
$$

For $n<10^8$ and $k\le14141$, counting gives $(n-0.432333k^2)/k\le0.067667k+1/2-1/k<958$. For $k\ge14142$, the proposed uniform right side at 14142 is $100012977.570612>10^8$ and increases. This proves the uniform result. A further consequence is $n\le0.43234k^2$ already for $n\ge339166099553$. Indeed the finite estimate rules out $k\le885714$ at that endpoint, and $7k\ge6200000$ then absorbs the remaining linear term in millionths. See `ZThreshold.lean`.

`RefereeBridge.lean` uses `Finset.toList`, its length and no-duplicates lemmas, `g_spec`, `n2Flat_spec`, counting and the submitted reciprocal theorem. It gives actual Mathlib statements

$$
\boxed{\begin{aligned}
F(k)&\le0.432333 k^2+958k &&(k\ge1),\\
g(n)&>\sqrt{\tfrac{1000000}{432333}n}-\tfrac{479000000}{432333} &&(n\ge0),\\
g(n)&>\sqrt{\tfrac{1000000}{432333}n}-\tfrac{3100000}{432333} &&(n\ge10^8),\\
\lambda^*&\le0.432333,\qquad
\gamma^*\ge \tfrac{1000000}{432333}\approx2.313031853.
\end{aligned}}
$$

The two shifts are approximately 1107.9423 and 7.1704. For integer comparisons I inverted the stronger quadratics. Both coefficients of the uniform polynomial are strictly smaller than the submitted ones. The sharper large-$n$ branch covers the entire disputed window. Thus there is no basis for a present finite-record claim, quite apart from any question of historical priority. The checked theorem statements and axioms are in `logs/zextended.log`, `logs/zthreshold.log` and `logs/bridge.log`.

### 4.5 Section 6.2 — a false statement, a valid theorem and a repair

Put $U=t(t-1)$ and write $JK=J+K$, etc. In `Basic.lean` 668–694 and 1008–1017, for even $t\ge4$, each $0\le x<m$ must satisfy

$$
x\in IJ\cup IK\cup IL
\quad\text{or}\quad
\left(x\ge1\ \text{and}\ \exists P\in\{JK,JL,KL\},\ \{x-1,x\}\subseteq P\right).
$$

The **same** $P$ must contain both consecutive indices. This suffices to cover all integers below $mU$ by sums. The conclusion is a coverage statement. If the constructed basis extends beyond the target, intersect it with the target to invoke `isAdd2Basis`. The cardinality bound is $(|I|+|J|+|K|+|L|)t+|I|$.

**The printed version at TeX 371 is false.** It allows the two indices in the union of three pair sets. Take $t=4$, $m=4$, $I=J=\{0\}$, $K=\{1\}$, $L=\{2\}$. The direct indices are $0,1,2$. For $x=3$, the preceding index belongs to $JL$ and the current index to $KL$. The union test passes. The actual set is

$$
\{0,1,2,3,4,8,12,17,22,24,27,30,33\}.
$$

Its sumset misses exactly $\{40,43\}$ in $[0,47]$. The kit's `TileCheck.lean` proves both the premise of the printed example and this exact set difference by kernel reduction. The chair did not catch the quantifier change.

**A useful third rule.** The search in `exp2_cpsat.py` 67–74 optionally requires $x-1\in KL$ **and** $x\in JK$ **and** $x\in JL$. This is distinct from both statements. I proved the local covering identity it needs in `MixedTile.lean`. For $0\le r<U$, either $r\in H_0+S_1$, or $r\in H_0+S_{-1}$, or $U+r\in S_1+S_{-1}$. Translating these by the indicated blocks gives coverage at $xU+r$.

For a check by hand write $r=ut+v$ with $u\le t-2$ and $0\le v<t$. Use coefficients $(u-v,v)$ for $H_0+S_1$ if $v\le u$. If $u+v+1\ge t$ and $v>u$, use $(u+v+1-t,t-v)$ for $H_0+S_{-1}$. In the gap $u<v$ and $u+v\le t-2$, choose $a=(u+v)/2$, $b=t+a-v$ for even $u+v$. For odd $u+v$ take $a=(t-1+u+v)/2$, $b=a-v$. Since $t$ is even, these are integer indices in $[0,t-1]$ with $a(t+1)+b(t-1)=U+r$. This repair is additional to the submitted theorem.

**Witnesses and holes.** I checked the 26/195 placement from `witness_exp1.json` and 42/510 split placement from `exp2_cpsat.py` 931–936 against the stronger original Lean premise. Both pass. The respective limiting ratios are $15/52$ and $85/294$. The near placements 24/169 and 42/511 each fail one block-index test at 96 and 458 respectively. At $t=4,6,8,10$ the actual numbers of uncovered target integers are $(3,17,39,69)$ and $(10,28,54,88)$. A missing sufficient condition is not a count of missing integers. These examples prove no universal obstruction.

**The claimed infinite CRT extrapolation needs a new proof.** In TeX 373, $p\mathbb Z+q\mathbb Z=\gcd(p,q)\mathbb Z$ has no Frobenius gap for coprime $p,q$. Nonnegative coefficients give the largest omitted integer $pq-p-q$. Finite segments require additional upper bounds on both coefficients. The following tests use exactly `exp3_multiseg.py` 84–132 and 318–342, where $L_d=\max(d,\lfloor U/d\rfloor+102)$ for the strides in these two families.

| $r$, permitted $t$ | $p,q$ | $L_p,L_q$ | $y=pq-p-q$ | All nonnegative solutions of $ip+jq=y+U$ |
|---|---|---|---:|---|
| 8, $128+43890=44018$ | 43961, 43963 | 44176, 44174 | 1932569519 | $(42477,45556)$, $(86440,1595)$ |
| 9, $314+30030=30344$ | 30279, 30289 | 30510, 30500 | 917060063 | $(29991,30694)$, $(60280,415)$ |

All strides in each test remain pairwise coprime. Here $0\le y<U$, $y$ itself is impossible, and each solution for $y+U$ exceeds at least one permitted index bound. Thus $y+U$ is missed by the two required translates for that pair. These examples refute the extrapolation at the implemented lengths. They do not rule out modified lengths or a different construction. Retain the tested instances and combinatorial ceilings with their hypotheses. Remove any claim that checking two small representatives proves all larger CRT lifts.

**The parametric optimum survives.** For the stated Kohonen family, differentiation in the real variable $v$ gives $v_*=3s+1+3/(s+1)$ and envelope $E(s)=2(s+1)^2/(7s^2+13s+9)$. Its derivative has the sign of $5-s$ for $s\ge0$. Both $E(4)=50/173$ and $E(6)=98/339$ are below $85/294$. At $s=5$ the real optimizer is $16.5$ and $E(5)=24/83$. Comparing 16 and 17 gives $486/1681<510/1764=85/294$. This proves optimality within that family alone.

### 4.6 Historical positioning and search claims

The small table through $k=19$ is a reproduction. [OEIS A001212](https://oeis.org/A001212) uses a shifted index, and [Kohonen's paper](https://arxiv.org/pdf/1606.04770#page=1) already reports $n(25)=212$ with zero counted. Cite the original search literature and distinguish witnesses from optimality certificates. I verified the listed finite constructions by forming their sumsets. I did not repeat the multibillion-node exhaustive search or certify all CP-SAT optimality claims.

The historical table should include Moser–Pounder–Riddell and distinguish the Klotz upper-bound paper in volume 238, pp. 161–168, from the extremal-basis article in volume 237. Use [Güntürk–Nathanson's bibliography and discussion](https://www.impan.pl/shop/en/publication/transaction/download/product/83886) to reconcile the entries. Treat $85/294$ as a published constructive benchmark. Recent public [Davis notes](https://itsdavis.com/solved-conjectures/results/rohrbach-finite-bases/) and a [Discovery Lab manuscript](https://github.com/yukari-C-byte/restricted-additive-2-bases) claim further progress in the reverse direction. I did not validate those constructions or the claimed continuum converse. They do not enter this decision.

## 5. Publication verdict and next steps

### 5.1 Editorial recommendation

**Major revision, or reject with an invitation to resubmit if the venue requires a binary decision.** I would not endorse acceptance after bibliography changes alone. The proof of Theorem 1 is a substantial achievement. The paper currently sells the wrong numerical advantage and contains a false structural proposition. The following changes are material.

1. Replace the abstract's record framing with an exact description of the formal contribution. Separate journal benchmarks, thesis computations, public external certificates, and fully instantiated kernel proofs. Give versioned citations, dates and a table of effective finite hypotheses. Credit Zaretsky and any adopted referee extensions explicitly. Establish priority separately if a priority claim is retained.
2. Correct the structural theorem, add the small counterexample as a regression test, and either prove revised CRT claims for all parameters or label the data experimental. Separate the optional mixed rule and block counts from actual missing sums.
3. Synchronize TeX and Markdown on errors, endpoints and outward rounding. Report both numerical and formal margins. Publish the exact quadratic inverse. Distinguish which search claims have formal proofs.
4. Supply clean, version-pinned build instructions, a source-to-certificate manifest, independent A/B build targets and automatic axiom checks. Remove local absolute paths. A fresh build took minutes here. The reported 3.8 seconds needs a cache declaration, hardware and command. Clean up the 33 nonfatal linter/deprecation warnings I observed in `DualCert` and `LeafAudit`.

For **Experimental Mathematics**, emphasize reproducible certificate discovery, margin loss and comparative experiments. For **Journal of Number Theory**, establish a substantial new estimate or structural result beyond the contemporaneous literature and explain the mathematical mechanism independently of code. For **ITP or CPP**, the best route is a reusable verified dual-certificate library, an explicit trust model, proof-size and cold-build measurements, and a comparison of the two evaluators. No claim of being the first Mathlib implementation is needed to make that contribution worthwhile.

### 5.2 A concrete research program

**First use the already checked gain.** Section 4.4 crosses 0.43234 while reducing the uniform coefficient from 2520 to 958. It combines the submitted extremal theory with a different certificate. The limiting bottleneck of those 64 leaves is approximately 0.432332159219. Tighter rational rounding alone can remove a little of the remaining decimal slack. Improving the underlying maximum requires better inequalities or a better certificate.

**Keep errors attached to their leaves.** For each accepted upper leaf write $\lambda\le U_i+a_i/k+b_i/k^2$. If $U_i\le c$ and $b_i\ge0$, then for $k\ge K$,

$$
k(\lambda-c)\le K(U_i-c)+a_i+b_i/K.
$$

Check all infeasibility margins at the same $K$. Optimize the maximum of the *paired* expressions and the small-size counting budget $(1/2-c)(K-1)+1/2$. My trace of the external JSON verifier gives a largest budget 536.908427 or less at $K=10320$, and 17.689119 or less at $K=20000$. The corresponding infeasibility residuals are negative. Thus the external data support $+538k$ uniformly by counting and $+18k$ above 20,000. These are diagnostic improvements for the JSON path. The looser formal floors do not certify those two values. Rebuild the one-dimensional trees and change the formal acceptance tests before claiming them as Lean results.

**Exploit joint Laplace–Fourier weighting.** For a duplicate-free basis let $d_s$ be the diagonal count and $\nu_s=r_s+d_s-2\mathbf1_{[0,n]}(s)\ge0$. Put $z_r=\rho_n\zeta_n^r$ with $0<\rho_n\le1$ and $|\zeta_n|=1$. The multiplicative identity gives

$$
L_r=\sum_{a\in A} z_r^a,\qquad
L_r^2=2\sum_{s=0}^n z_r^s+\sum_{s=0}^{2n}(\nu_s-d_s)z_r^s.
$$

The diagonal costs at most $k$ before normalization. The same nonnegative excess is seen by every frequency. Damping suppresses large sums, and the exact geometric target retains phase information. Start with [Zaretsky's rational tilt](https://github.com/MicaelZaretsky/erdos791-lean4-2313/blob/v1.0.0/Erdos791_UpperBound_043234.lean#L3482-L3500), $\rho_n=(4n-1)/(4n+1)$, 36 frequencies and the existing 64 cones. Certify the phase and target estimates for the actual rational unit used. Unit modulus alone does not imply an exact root-of-unity identity. Keep $L_r^2$ distinct from $|L_r|^2$ and do not silently substitute the submitted $\sigma$ for this diagonal-corrected excess.

**Lift only where it helps.** Build a Gram matrix from three functions of the same variable, for example $1,\Re z_r^a,\Im z_r^a$, integrated against a positive measure. Its quadratic forms are nonnegative. Combine it with a rational positive-semidefinite dual matrix $Q$ via $\mathrm{tr}(QM)\ge0$. Charge all new constant, first, second-harmonic and squared-decay terms to the correct functions. Check all seven nonempty principal minors of a real symmetric $3\times3$ matrix, or certify a rational factorization with nonnegative diagonal and explicit zero-pivot handling. Leading minors alone are insufficient for semidefiniteness. The upstream hybrid already uses selective PSD machinery on two leaves. Compare successive refinements on leaves 57 and 58, which control different objectives.

**Reduce the uniform penalty.** Search jointly for rational bounds $A_i\le c'B_i$, $C_i\le d'B_i$, $B_i>0$, and the smallest proven threshold. Reducing the $10^8$ analytic cutoff can matter more than a tiny change in $c'$. A finite bound for intermediate sizes is another route. Appendix A supplies a concrete candidate with **242** in place of 958. Port its 17-frequency inequalities into the existing interval machinery, then combine with the formal large-$n$ theorem. This last improvement still needs formal verification.

## Appendix A. An independently checked intermediate-size bound

This appendix is a **mathematical derivation with external integer checks**. It is additional to the Lean results. It uses the 17 coefficients from [Eriksson's December 9 Table 3](https://airr.science/papers/ARR-2026-57FV6BN1VB9PG8Q2/ARR-2026-57FV6BN1VB9PG8Q2-v1.pdf), reproduced as integer data in `verify_eriksson.py`. I obtain

$$
n+1<0.4484k^2+2k \quad(k\ge1).
$$

Here are the details needed to audit the deduction. Let $P$ and $D$ index the positive and negative frequency terms, $\theta_j$ be their listed rational multiples of $\pi$, $a_j>0$ their weights, and $p_j$ the two-component phases for $j\in D$, with $|p_j|\le a_j$. All weights and phase components in the script are in millionths. Put $a_0=0.132659$, $W_1=\sum a_j=1.867448$, $W_2=\sum a_j\theta_j^2<200$, and $t=1121/1250$. With $U_j=\int_0^1e^{i\theta_j x}dx$, set

$$
\begin{aligned}
F_0(u)&=a_0+\sum_P a_j\cos(\theta_j u)-\sum_D a_j\cos(\theta_j u),\\
\Phi(z)&=\sum_P a_j|z_j|-\sum_D p_j\cdot(\Re z_j,\Im z_j),\\
G_s(y)&=a_0+\Phi\big((sU_j+(1-s)e^{i\theta_j y})_j\big).
\end{aligned}
$$

The independent integer script bounds $F_0>0.00006$ on $[-1,1]$ by evenness, $G_t<-0.00006$ on $[0,2]$, and $G_1<-0.068<-0.65(1-t)$. It encloses $\pi$ by Machin's formula, bounds reduced trigonometric arguments by a Taylor recurrence with explicit error, and uses mesh $1/2048$. The complex chord error is at most $\theta_j^2/(8\cdot2048^2)$ by projection onto unit directions. Convexity of $\Phi$ and componentwise Lipschitz constants $a_j$ extend the endpoint estimates to every cell. This avoids differentiating an absolute value at a possible zero.

Write $N=n+1$ and let $X$ be uniform on $(a+1/4)/N$ for $a\in A$. Use an independent copy $X'$ and write $m_j=\mathbb E e^{i\theta_jX}$. Then

$$
0<\mathbb E F_0(X-X')
=a_0+\sum_Pa_j|m_j|^2-\sum_Da_j|m_j|^2
\le a_0+\Phi((m_j^2)_j).
$$

Indeed $|m_j^2|=|m_j|^2$ and the phase stays in its disk. The quarter shift puts each pair sum at a target cell midpoint. Add one extra diagonal copy per basis element to the ordered pairs and normalize by $k(k+1)$. Its Fourier vector $Z$ is the mixture with weight $s=2N/(k(k+1))$ of the $N$ target midpoints and a positive surplus probability in $[0,2]$ with weight $1-s$. When $s=1$ choose the unused surplus arbitrarily. Thus $m_j^2=(1+1/k)Z_j-D_j/k$ with $|D_j|\le1$ for the diagonal average.

Suppose $N\ge tk^2/2+2k$. Then $s-t\ge(4-t)/(k+1)$. By convexity in $s$, $G_s(y)\le-0.65(s-t)$. The midpoint error from replacing the target by $U_j$ is at most $\theta_j^2/(24N^2)$. Applying convexity also to the surplus mixture gives

$$
0<k\,\mathbb E F_0(X-X')
\le -0.65(4-t)+W_1-a_0+\frac{W_2}{12Nk}.
$$

For $k\ge30$ the assumed lower bound on $N$ forces $N>400$. The right side is then strictly negative, a contradiction. For $1\le k<30$, counting suffices. This proves the stated finite corollary.

**Combining estimates.** For $k\le14931$ the excess over $0.432333k^2$, divided by $k$, is below $0.016067k+2\le241.896377$. For $k\ge14932$ the polynomial $0.432333k^2+242k$ already exceeds $10^8$. Use the large-$n$ Lean theorem if $n\ge10^8$ and the endpoint comparison otherwise. This yields the further candidate for formalization

$$
F(k)\le0.432333k^2+242k\quad(k\ge1).
$$

The remaining formalization work lies in the analytic test and the independent integer enclosures above. The **958** version can already be checked solely in Lean.

## Appendix B. Reproducibility and limits of the review

- Submitted ZIP SHA-256 was `9869e2fd2a96ba670eb418ff2c7befb8c4efef77b236dd51befd7548d7f00f1e`. Certificate SHA-256 was `9ae46ee975c0741db1493489a2b497a9f2088da0ec6fb1cc579d9f976eb61a39`.
- **All 84 submitted modules compiled successfully** across the two separate runs. `logs/modules.txt` records source hashes, graph membership, exit status and times. The two prior Python result files matched the saved results apart from elapsed-time fields. No submitted source was patched.
- The separate B wrapper `Erdos791.Referee.via_shards` passed. The tree-to-list equality printed no axioms, and the wrapper and other checked B results used only the three standard axioms. The mixed-rule lemma and the two finite counterexample checks passed with the same standard dependencies.
- The original public Zaretsky source SHA-256 was `5a696ed5c18e8e278ea18d2234e2f2790f18016190c3bc9233db723b44500254`. `logs/zbase.log` records the failed original 4.37 run. Error recovery in that failed run has no evidentiary value. The successful compatible and extended runs are recorded separately. No external replay is required by these Lean proofs.
- The kit includes a README, source and checker files, hashes and text logs. Its two deliberately failing probes are clearly identified. Li's full large-bank acceptance, all literature priority questions, external working papers beyond the indicated checks, and exhaustive optimization of search templates remain outside the verified scope.

**Bottom line.** Accept the mathematical validity of Theorem 1. Require replacement of the false structural and finite-record claims before publication. The strongest immediately reusable results from this review are the finite-error extraction and the Mathlib bridge, with the proof of the improved intermediate-size estimate as a separate follow-up.


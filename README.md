# erdos-791-lean4 — Machine-Verified Bounds for Finite Additive 2-Bases (Erdős Problem #791), v1.0.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25406402.svg)](https://doi.org/10.5281/zenodo.25406402)

**Author:** Jamie Aten · **Contact:** flowtestpro@gmail.com · **Release:** v1.0.0 (December 18, 2026) · **Repository:** https://github.com/flowtestpro-svg/erdos-791-lean4

This repository contains the Lean 4.37.0 formalization, exact certificates, replay scripts and manuscript for explicit and asymptotic bounds on finite additive 2-bases supported on $[0, n]$. The body of this README, starting at "Main results and scope" below, is the Round 4 package documentation and is unchanged.

**AI disclosure.** The Lean 4.37.0 formalization, the certificates, and the manuscript were developed and cross-audited through an AI-assisted multi-model workflow (Gemini Carbon, GPT Astra, Claude) and verified inside the Lean 4.37.0 kernel, using only the standard axioms [propext, Classical.choice, Quot.sound], with 0 sorry, 0 native_decide and 0 custom axioms.

## Release summary

Let $g(n)$ be the minimum size $|A|$ of $A \subseteq \{0, \dots, n\}$ with $A + A \supseteq \{0, \dots, n\}$ ($0$ counted in $|A|$), let $n_2^\flat(k)$ be the dual maximum range, $\lambda^* = \limsup_{k\to\infty} n_2^\flat(k)/k^2$, and $\gamma^* = \liminf_{n\to\infty} g(n)^2/n = 1/\lambda^*$. The following are proved unconditionally in Lean 4.37.0 (\`lean/Erdos791/Erdos791/MainTheorem.lean\`):

| Result | Statement |
|---|---|
| Uniform bound, all $k \ge 1$ | $n_2^\flat(k) \le 0.422777\,k^2 + 122\,k$, hence $g(n) > 1.53795746\sqrt{n} - 144.284103$ for all $n \ge 0$ |
| Large-$n$ bound, $n \ge 10^7$ | $n \le 0.422777\,k^2 + 9.78\,k \le 0.43233\,k^2$, hence $g(n) > 1.53795746\sqrt{n} - 11.566382$ |
| Asymptotic constants | $\lambda^* \le 422777/1000000 = 0.422777$ and $\gamma^* \ge 1000000/422777 > 2.36531315$ |

**Scope.** These are bounds on the extremal constants; the exact constant in Erdős Problem #791 remains open, and this release does not claim to solve the problem.

**Literature positioning.** The bound $0.422777$ improves the strongest published journal bound (Yu 2015, $0.4585$) and the strongest prior Lean-verified bound (Zaretsky, Lean 4, December 14, 2026, $0.43234$). It strictly improves every tabulated prior published and Lean-verified closed-form lower bound on $g(n)$ for all integers $n \ge 862$. Prior December 2026 work credited here includes Zaretsky ($0.43234$, Lean 4, December 14, 2026; Zenodo concept DOI [10.5281/zenodo.25183645](https://doi.org/10.5281/zenodo.25183645), version DOI [10.5281/zenodo.25183646](https://doi.org/10.5281/zenodo.25183646)), Eriksson ($0.4484$ and $< 0.4475$, December 9–10, 2026) and Li ($0.4450$, December 9, 2026). Moenius (December 16, 2026) reports a stronger external continuous numerical certificate, $\lambda^* < 0.41495$, which is not formalized in Lean.

## Release contents added in v1.0.0

| File | Purpose |
|---|---|
| \`LICENSE\` | MIT License for the code (with licensing notes) |
| \`paper/LICENSE-PAPER.txt\` | CC-BY-4.0 license for the manuscript |
| \`Zaretsky-LICENSE\`, \`lean/Erdos791/Zaretsky-LICENSE\` | Micael Zaretsky's MIT License for adapted Period-6 primitives (unchanged) |
| \`CITATION.cff\` | Citation metadata |
| \`.zenodo.json\` | Metadata for the GitHub–Zenodo archive |

Compared with the Round 4 package, the manuscript's author line now reads "Jamie Aten" (contact email in a footnote), and Section 6.4 contains an AI-disclosure paragraph. No theorem, proof, equation, certificate, Lean file or bibliography entry was changed. Because \`paper/\` changed, the corresponding \`SHA256SUMS\` entries were regenerated.

## License

- **Code:** MIT License, Copyright (c) 2026 Jamie Aten — see [\`LICENSE\`](LICENSE).
- **Manuscript (\`paper/\`):** Creative Commons Attribution 4.0 International (CC-BY-4.0), Copyright (c) 2026 Jamie Aten — see [\`paper/LICENSE-PAPER.txt\`](paper/LICENSE-PAPER.txt).
- **Adapted Period-6 Gaussian-rational and SOS primitives:** MIT License, Copyright (c) 2026 Micael Zaretsky — see [\`Zaretsky-LICENSE\`](Zaretsky-LICENSE).

## How to cite

See [\`CITATION.cff\`](CITATION.cff). Suggested citation:

> J. Aten, *Machine-Verified Explicit and Asymptotic Bounds for Finite Additive 2-Bases Supported on [0, n] (Erdős Problem #791)*, version 1.0.0, December 18, 2026, Zenodo, https://doi.org/10.5281/zenodo.25406402 . Repository: https://github.com/flowtestpro-svg/erdos-791-lean4 .

The DOI [10.5281/zenodo.25406402](https://doi.org/10.5281/zenodo.25406402) identifies the archived v1.0.0 release. The concept DOI [10.5281/zenodo.25406401](https://doi.org/10.5281/zenodo.25406401) represents all versions and always resolves to the latest one.

---

# Machine-Verified Explicit and Asymptotic Bounds for Finite Additive $2$-Bases Supported on $[0, n]$ (Erdős Problem #791) — Round 4

The [paper](paper/erdos791_nextgen_paper.pdf), [TeX](paper/erdos791_nextgen_paper.tex), [Markdown](paper/erdos791_nextgen_paper.md) and [revision notes](00_ROUND4_VERIFICATION.md) accompany the Lean project, integer certificates and replay scripts. The results bound the extremal constants. Their sharp values remain open.

## 1. Main results and scope (`lean/Erdos791/Erdos791/MainTheorem.lean`)

For a nonnegative integer $n$, a finite set $A \subseteq \{0, 1, \dots, n\}$ is an *additive $2$-basis supported on $[0, n]$* (`Erdos791.isAdd2Basis A n`) if $\{0, 1, \dots, n\} \subseteq A + A$ (with $0 \in A$ counted in $|A|$). Writing $g(n)$ (`Erdos791.g`) for the minimum cardinality of such a basis, $n_2^\flat(k)$ (`Erdos791.n2Flat`) for the maximum integer $n \ge 0$ admitting an additive $2$-basis supported on $[0, n]$ of cardinality at most $k$, $\lambda^* := \limsup_{k \to \infty} n_2^\flat(k)/k^2$ (`Erdos791.lambdaStar`), and $\gamma^* := \liminf_{n \to \infty} g(n)^2/n = 1/\lambda^*$ (`Erdos791.gammaStar`), we prove unconditionally in Lean `4.37.0`:

- **Large-$n$ Laplace–Fourier–SDP bound (`Erdos791.basis_upper_large_n`, `Erdos791.n2Flat_upper_large_n`):**
  $$1000000\,n \le 422777\,|A|^2 + 9780000\,|A| \qquad \forall\, n \ge 10{,}000{,}000 \quad \bigl(n \le 0.422777\,k^2 + 9.78\,k\bigr).$$
- **20-frequency midpoint-convexity intermediate Fourier bridge (`Erdos791.basis_upper_intermediate`, `Erdos791.n2Flat_upper_intermediate`):**
  $$5000\,\bigl(n_2^\flat(k) + 1\bigr) < 2241\,k^2 + 8500\,k \qquad \forall\, k \ge 1 \quad \bigl(n_2^\flat(k) + 1 < 0.4482\,k^2 + 1.7\,k\bigr).$$
- **Unconditional uniform all-$k$ bound (`Erdos791.basis_upper_uniform`, `Erdos791.n2Flat_upper_all_k`):**
  $$1000000\,n_2^\flat(k) \le 422777\,k^2 + 122000000\,k \qquad \forall\, k \ge 1 \quad \bigl(n_2^\flat(k) \le 0.422777\,k^2 + 122\,k\bigr).$$
- **Pure-quadratic $0.43233$ dominance (`Erdos791.basis_pure_043233_above_threshold`, `Erdos791.g_pure_043233_above_threshold`):**
  $$100000\,n \le 43233\,g(n)^2 \qquad \forall\, n \ge 10{,}000{,}000 \quad (\text{zero linear error term}).$$
- **Exact completed-square integer-ceiling inverses, strict shifted-root bounds, and literal decimal corollaries (`Erdos791.g_lower_ceil_exact_all_n`, `Erdos791.g_lower_ceil_exact_large_n`, `Erdos791.g_lower_strict_root_all_n`, `Erdos791.g_lower_strict_root_large_n`, `Erdos791.g_lower_decimal_all_n`, `Erdos791.g_lower_decimal_large_n`):**
  With $c_{\mathrm{new}} = \frac{422777}{1000000}$, $b_{\mathrm{unif}} = \frac{61000000}{422777}$, and $b_{\mathrm{large}} = \frac{4890000}{422777}$,
  $$g(n) \ge \left\lceil\sqrt{\frac{n}{c_{\mathrm{new}}} + b_{\mathrm{unif}}^2} - b_{\mathrm{unif}}\right\rceil \;\text{and}\; g(n) > \sqrt{\frac{n}{c_{\mathrm{new}}}} - b_{\mathrm{unif}} > 1.53795746\sqrt{n} - 144.284103 \quad (\forall\, n \ge 0),$$
  $$g(n) \ge \left\lceil\sqrt{\frac{n}{c_{\mathrm{new}}} + b_{\mathrm{large}}^2} - b_{\mathrm{large}}\right\rceil \;\text{and}\; g(n) > \sqrt{\frac{n}{c_{\mathrm{new}}}} - b_{\mathrm{large}} > 1.53795746\sqrt{n} - 11.566382 \quad (\forall\, n \ge 10{,}000{,}000).$$
- **Asymptotic extremal constants (`Erdos791.lambdaStar_le`, `Erdos791.gammaStar_ge`, `Erdos791.gammaStar_gt_decimal`):**
  $$\lambda^* \le \frac{422777}{1000000} = 0.422777, \qquad \gamma^* \ge \frac{1000000}{422777} > 2.36531315.$$
- **Closed-form finite-regime dominance across $n \in [1, 10^{13}]$ (`finite_bridge/verify_finite_dominance.py`):**
  Zero losses at any integer $n \in [1, 10^{13}]$ across all tabulated closed-form analytical and formal bounds; first strict closed-form integer win at $n = 298$; permanent strict integer dominance over all tabulated prior published and Lean-verified closed-form bounds (including Güntürk–Nathanson $\frac{24}{49}k^2 + k$) for $n \ge 862$ (and over all tabulated bounds including unformalized December 17 Referee Appendix A for $n \ge 4{,}001{,}315$).
- **Repaired and expanded structural tiling & CRT theory (`lean/Erdos791/Erdos791/StructuralTiling.lean`):**
  Exact same-pair truncated placements $(\ell=26, m=195)$ ($15/52$) and $(\ell=42, m=510)$ ($85/294$); formal $(t=4, m=4)$ relaxed-union counterexample missing $\{40, 43\}$; mixed-pair local and global covering (`mixed_tile_local`, `fourSegBasis_extended_isAdd2Basis_trunc`) and strict separation witness; unique global discrete optimality of $(s, v) = (5, 17) \mapsto 85/294$ in the four-segment family of Theorem 11; and Bézout-certified $r \in \{8, 9\}$ Frobenius overflow counterexamples alongside positive finite-segment CRT block coverage (`coprime_segments_cover_block`).

---

## 2. Contents and verification scope

The complete file inventory is `SHA256SUMS`, with one record per file other than the manifest. The archive excludes dependency caches and generated Lean objects.

| Directory | Contents |
|---|---|
| `paper` | Both manuscript sources, the compiled PDF and the ten-suite synchronizer |
| `lean/Erdos791` | Pinned Lake project with 39 reachable modules and 45,947 lines |
| `certificate_lab` | Production certificate, discovery code, exact proofs of feasibility by integer checks, numerical diagnostics and Lean code generator |
| `finite_bridge` | Twenty-frequency certificate, bridge and crossover checks, JSON and CSV grids, Lean integration tools and reference records |
| `structural_lab` | Placements, near misses, CRT examples and the regression that reads both printed formulas |
| `internal_audit` | Full audit, compiler environment driver, module census, build logs and recorded checks |
| `audit_history` | December 17 Markdown report. Its six replay kit files are in the separate Round-1 archive. |

Theorem 11 proves coverage on paper for all positive integer pairs using $a=2s+(s+1)v$. The 800 checks are regression tests. Lean proves the stated concrete placements and the discrete optimization. The continuous optimum $(5,33/2)$ gives $24/83$, while the integer optimum $(5,17)$ gives $85/294$. The gap is $1/24402$. The historical comparison and sampled numerical diagnostics are external computations.

## 3. Reproduction

### 3.1. Pinned Lean `4.37.0` + Mathlib Environment

- **Lean Toolchain (`lean/Erdos791/lean-toolchain`):** `leanprover/lean4:v4.37.0` (via [`elan`](https://github.com/leanprover/elan)).
- **Pinned Dependency Graph (`lean/Erdos791/lake-manifest.json`):**
  - `mathlib`: `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` (`v4.37.0`)
  - `plausible`: `a8bf4891aaf66ddc65658bd750547a9bf92d24e9`
  - `LeanSearchClient`: `bb1df0f7eae8bd95584b37b5f6bd33c6440d2e3c`
  - `importGraph`: `f0ec96a5dd1e6b3bc30b24b8d4a8654f44400fb4`
  - `proofwidgets`: `b73b2425e20b658d63cd5ae2ed30be6348834470`
  - `aesop`: `ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2`
  - `Qq`: `18f91fdfbd847b5caa9f53cab0431d61a070bb7e`
  - `batteries`: `18769424d1fbdc9c879be31a1c59d2f3aa5622b1`
  - `Cli`: `34f029c3662d55f9d83b8231c636030769aaa555`

Use a separate working copy with Lean and Lake on the executable search path. Run the following from the package root with Python assertions enabled. The reference environment used Python 3.14.3, NumPy 2.5.5 and mpmath 1.4.1 on macOS arm64. Install those packages in a virtual environment outside the archive. Low binary64 digits may depend on the numerical libraries.

```sh
shasum -a 256 -c SHA256SUMS
python3 certificate_lab/production_cert/generate_nextgen_cert.py --check-metadata
python3 certificate_lab/production_cert/verify_nextgen_cert_exact.py
python3 certificate_lab/production_cert/verify_nextgen_cert_mpmath50.py
python3 finite_bridge/exp1_bridge_and_tiling/verify_intermediate_bridge.py
python3 finite_bridge/verify_finite_dominance.py
python3 structural_lab/verify_structural_specs.py
python3 paper/check_paper_sync.py
shasum -a 256 -c SHA256SUMS
```

### 3.2. Fresh project build and compiled audits

```sh
(cd lean/Erdos791 && lake exe cache get)
python3 finite_bridge/lean_integration/run_fresh_lake_build.py
python3 finite_bridge/lean_integration/verify_axioms.py
(cd lean/Erdos791 && lake env lean ../../internal_audit/EnvironmentAudit.lean)
(cd lean/Erdos791 && lake env lean ../../internal_audit/ModuleCensus.lean)
python3 internal_audit/cleanroom_audit.py
shasum -a 256 -c SHA256SUMS
```

The reference build took 259.274 s with a populated dependency cache on an Apple M4 Pro. Lake completed 7,321 jobs. The import census counts 3,609 external modules, comprising 3,312 Mathlib modules and 297 from other packages. The axiom verifier checks 182 declarations. The environment driver separately makes 207 queries resolving to 206 distinct declarations.

The fresh runner removes project artifacts including the root while preserving dependencies. The live build and full audit write their measurements to `lean/Erdos791/.lake/verification`. The full audit requires the compiled project and repeats the compiled drivers. Only maintainers refreshing reference records should pass `--update-reference` to the build or clean-room script. A reference change requires corresponding documentation and manifest updates. The packaged Python reports are regenerated deterministically on the reference setup.

### 3.3. Typesetting

With Tectonic 0.17.0, build in an empty output directory outside the extraction. The distributed PDF is checksum-tracked. A new PDF can carry a different creation timestamp. Compare the rendered content separately.

```sh
mkdir -p ../round4-typeset
tectonic --keep-logs --outdir ../round4-typeset paper/erdos791_nextgen_paper.tex
```

## 4. Source-to-Certificate Provenance Map & Trusted Computing Base

- **Inside the Formal Trusted Computing Base (TCB):**
  1. The Lean `4.37.0` kernel (`leanprover/lean4:v4.37.0`) and standard axioms `propext`, `Classical.choice`, `Quot.sound`.
  2. Pinned Mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` (`lean/Erdos791/lake-manifest.json`).
  3. Human-auditable problem definitions `isAdd2Basis`, `g`, `n2Flat`, `lambdaStar`, and `gammaStar` in lines `25`–`305` of `lean/Erdos791/Erdos791/Basic.lean`.
- **Outside the TCB (Zero Logical Trust Required):**
  Offline conic optimization (`generate_nextgen_cert.py`, `pinpoint_exact_socp_and_verify.py` via `cvxpy`/`CLARABEL`/`HiGHS`), full-diagonal-pivoted rational $L D L^{\mathsf{T}}$ factorization (`exact_psd_factorizer.py`), code generation (`generate_lean_cert.py`), JSON certificates (`nextgen_certificate.json`, `optimized_fourier_bridge_cert.json`), and standalone Python verifiers. The proof witnesses are embedded as literal Lean data in `Chunk00..29.lean`, `LaplaceSdpCore.lean`, `LaplaceSdpTree.lean`, `IntermediateBridge.lean`, and `StructuralTiling.lean` and checked inside the Lean `4.37.0` kernel.

| Relative Repository Path (Table 7 Invariant Artifacts) | SHA-256 Digest |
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

---

## 5. Attribution & Licensing

- **Adapted Period-6 Algebraic & Fejér–Riesz–Lukács SOS Primitives (`Zaretsky-LICENSE`):** Portions of the Gaussian-rational (`Qi`) arithmetic, polynomial interval-box evaluators, and 1D Fejér–Riesz–Lukács arc sum-of-squares schemas in `lean/Erdos791/Erdos791/LaplaceSdpCore.lean`, `lean/Erdos791/Erdos791/LaplaceSdpTree.lean`, and `lean/Erdos791/Erdos791/CertLeaves/Chunk00..29.lean` are adapted and generalized from Micael Zaretsky's December 14, 2026 open-source Lean 4 development (`doi:10.5281/zenodo.25183645` / `doi:10.5281/zenodo.25183646`) under the MIT License reproduced verbatim in [`Zaretsky-LICENSE`](Zaretsky-LICENSE), `lean/Erdos791/Zaretsky-LICENSE`, and all `32` adapted module headers.
- **December 17, 2026 Referee Adjudication Acknowledgments:** Section 6.4 and individual theorem headers explicitly credit the December 17, 2026 independent referee reports for identifying the $(t=4, m=4)$ relaxed-union counterexample (`TileCheck.lean`), the local mixed-pair parity proof (`MixedTile.lean`), finite-error retention and leaf-pairing diagnostics (`ZExtended.lean`, `RefereeBridge.lean`, `ub_leaf_pairs.csv`), the Appendix A midpoint-convexity scheme, the $r \in \{8, 9\}$ Frobenius overflow counterexamples, and the arcsine endpoint patch in Proposition 3.

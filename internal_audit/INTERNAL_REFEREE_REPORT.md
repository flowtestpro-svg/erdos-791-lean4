# Round-4 verification record

This internal report records the release checks for the revised manuscript, proof sources and certificates. The original independent referee decision concerned Round 3. The checks below concern the corrected package.

| Check | Evidence | Result |
|---|---|---|
| Project rebuild | `fresh_lake_build.log` and the integration directory's build JSON | Lean 4.37.0, 39 compiled modules, 45,947 lines, 0 orphans, 0 warnings, 0 errors. The reference run took 259.274 s with cached dependencies. |
| Import census | `ModuleCensus.lean` and `module_census.log` | 3,312 Mathlib and 297 other external modules. Lake reported 7,321 jobs. |
| Axioms | `environment_audit.log` and the integration directory's axiom JSON | 182 targeted checks and 207 environment queries resolving to 206 names. Every dependency lies in the standard set of propext, Classical.choice and Quot.sound. |
| Environment | `EnvironmentAudit.lean` | 7,796 project constants, including 5,070 theorems. No custom axiom, opaque declaration or forbidden reference. Only three compiler-generated constructor tags account for the unsafe implementations and implementation mappings. |
| Production certificate | Exact and numerical reports in `certificate_lab/production_cert` | All 748 leaves match the embedded Lean integers. The 12,312 PSD blocks include 8,163 with zero leading entry, of which 7,378 are zero matrices. The observed maximum of W is 0.064681 on leaf 311. |
| Bridge and dominance | `finite_bridge` | All 680 rows checked. Of 14,280 output slots, 11,205 are numeric. The shifted cap comparison holds from index 4,721. The first strict gain over all tabulated closed forms occurs at 298 and is permanent from 4,001,315. |
| Structural regressions | `structural_lab` | Both manuscripts give the corrected shift. Each passed 800 parameter pairs. Both near-miss records, the relaxed-union counterexample, the separation witness and both finite CRT alternatives were checked. |
| Paper | `typesetting_report.json` | 10/10 synchronization suites. Tectonic 0.17.0 produced 24 pages with no errors, warnings or overfull boxes. |
| Complete audit | `cleanroom_audit_results.json` | 20/20 checks passed. The replay step hashes all package files before and after the six standalone checks, the generator metadata check and the axiom verifier. |

## Interpretation

The general construction in Theorem 11 is proved in Section 5.4. Its finite regression checks would detect a return to the previous shift. The Lean sources give the concrete coverage results and the discrete ratio optimization. The continuous argument, historical comparisons and bibliography are outside that kernel proof. The numerical grids are binary64 diagnostics. Exact sums of squares supply the continuous certificate guarantees.

The reference build uses the projects pinned by the Lake manifest. Reproduction does not require rerunning solver discovery, rebuilding the Lean compiler, or replaying unrelated external proof banks. See the root README for the commands and timing scope. Live checks retain the reference build and audit reports unless a maintainer requests a refresh.

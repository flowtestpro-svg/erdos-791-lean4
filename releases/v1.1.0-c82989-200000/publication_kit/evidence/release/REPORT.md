# Erdős 791 — finite obstruction and Lean replay

The accepted canonical result is
\[
\lambda_*\le c=\frac{82989}{200000}=0.414945<0.41495,
\]
on the unchanged `Erdos791.Basic` definitions. For every `isAdd2Basis A n`, write `k=A.card`. The finite and uniform theorems are
\[
n+1\le c(k+10^9)^2,\qquad
n\le ck^2+\frac{4661185557845430000}{5591630587}k.
\]
The combined theorem bounds `n` by the minimum of the new uniform expression and all three earlier expressions:

| Bound | Quadratic coefficient | Linear coefficient | Constant |
| --- | --- | --- | --- |
| V4 | `2241/5000` | `17/10` | `-1` |
| Earlier bound | `422777/1000000` | `574648445543/4721000000` | `0` |
| Earlier bound | `422399/1000000` | `583073249441/4721000000` | `0` |

`source/ScopeTopology/Final.lean` exports, in namespace `Erdos791.Astra`, `shifted_basis_upper_82989`, `basis_upper_82989`, `basis_upper_82989_combined`, `lambdaStar_le_82989` and `lambdaStar_lt_41495`. All five were accepted and occur in the complete closure. Their statements have no certificate or obstruction premise. The concrete obstruction is `AstraKernel.ScopeTopology.finite_model_false`; strong induction converts a failed shifted estimate into a finite countermodel and the checked obstruction rules it out. The exact uniform join uses threshold `111832611740`.

The certificate uses homogeneous scale `B=1000000000`, `P=829890000` and `h=1000000000`, with `c=P/(2B)`. Its 702,781 source goal records partition into 696,625 ordinary records, 5,486 records skipped after their scope closed, 335 split-start records and 335 discharge records. The exported 696,627 ordinary derivations include two additional repair re-derivations of existing goals; that count is not another disjoint source-record category.

Fixed repair weightings are supplied for goals 654156 and 735350. The first uses 65 original rows, including two original staircase rows. The second uses one mean row, three original window rows and 119 unit harmonic-coordinate rows from a bank of 528 appended unit rows. No synthetic Jensen or staircase row is active. Exact integer checkers and checked packed source data replay the certificate; proposal-generating numerical software supplies no trusted fact.

All finite transfer charges are paid in the Lean model. Common-range cancellation gives the required mean and hinge/window estimates `3/h` and `2/h` (`finite_mean_error` and `finite_window_error` in `source/Erdos791/AstraFiniteWindow.lean`). The Fourier residual is at most `3/h` (`finite_fourier_error` in `AstraFiniteFourier.lean`); the directional Jensen and harmonic charges are `6(a²+b²)/h` and `3(|g|+|d|)/h` (`jensen_finite` and `harmonic_finite` in `FiniteCharges.lean`). Polygon intersections and edge maxima use unbounded integers; harmonic bounds include degenerate segments and points. Quantile weights use the hat cumulative-integral running-minimum argument and Abel summation. The atomic convolution identity uses interval length, including the atom at zero.

The locked `source/Erdos791/Basic.lean` remains byte-identical, SHA-256:

`b0f0bdc2bee1a8351dd1c64bb7ec5e3cea8676769bd9c890866093add39be589`

Lean is pinned to 4.37.0, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`; Mathlib is pinned to `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. Dependency source inventories are included. The canonical run began from a fresh source snapshot. After a power-related graceful pause, unchanged-source resume revalidated all 87,308 saved receipts with zero invalidations; no failed predecessor build supplied acceptance.

The completed canonical proof report records:

| Quantity | Accepted count or result |
| --- | --- |
| Complete source import graph | 184,866 modules |
| Project source modules | 181,243 |
| Project constants | 8,950,948 |
| Project theorems | 5,097,234 |
| Actual transitive closure | 8,993,242 declarations visited |
| Sealed uniform / combined / asymptotic target checks | All three passed |
| Final exported theorem coverage | All five present |
| Axioms | Exactly `propext`, `Classical.choice`, `Quot.sound` |
| Forbidden constants / custom axioms / unsafe metadata | `0 / 0 / 0` |

These are different counting categories, not a partition; project theorems are included among project constants. The closure walk examines declaration types and actual bodies, including opaque proofs, inductive constructors and recursor rules. The audited closure includes two safe opaque declarations and 60 declarations with extern metadata; their actual bodies were traversed. Extern runtime implementations supply no additional logical axiom. It excludes `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler` and custom or unsafe proof dependencies. Numeric certification uses ordinary kernel checking, with no `native_decide` or unchecked external proof facts.

The complete canonical report SHA-256 is

`3a1d33d20d46d64867f74bdbe002339c76821de4d56b0a84403e1ac453578006`

Its recorded size is 705,549,611 bytes. Compact final provenance in `EVIDENCE.json` binds this report and the successful production evidence. The complete build logs and objects stay outside the source-only archive; the supplied verifier independently regenerates the proof evidence.

| Production evidence | Result | SHA-256 |
| --- | --- | --- |
| Independent complete-closure review | Passed | `0e0108f9215bb64cd5e0f4829335cf62e76f15b02983436078dab18ce6a37e16` |
| Initial artifact guard and fresh sealed targets | Passed | `e60b8ff3b285310f1ff95e1a08c01891db122f47b6890380b35b6c923a6af6e6` |
| 46 semantic mutations, 7 positive controls, 14 closure and 17 hygiene controls | Passed | `0fa5443454c56c78eb8191137bf8922a86406be5a830e5c073e2c2426ed5238a` |
| Five-module numeric reproduction | All emitted bytes identical | `b3aeb8cd8645f5073c67c52e074b4722bfbfc75458b0fdda01c9aeafc206a4f9` |
| Final artifact guard and baseline binding | 199,359 artifacts unchanged | `bea7ff7006435f226d60c7b183c5dc9039df28da84da8d94e2a8aed40a58f449` |
| Complete release-readiness result | Passed; canonical JSON digest | `82157718e164eb63912fe896c5d6f8d0220064eed140bb81a990ebc267e752f5` |

The readiness digest hashes canonical JSON (sorted keys, compact separators), matching `EVIDENCE.json`; other entries hash the exact report files. The external assembly receipt and ZIP checksum identify the final manifest and archive, avoiding a circular digest inside this report. The assembler rehashes both original inputs read-only before and after assembly, verifies every source and ZIP member, and requires two byte-identical ZIP creations before publishing the bundle.

Component and fixture tests validate tools only. The table above records the actual complete production runs; failed preliminary mutation runs were not accepted as prefixes of the successful run. The initial guard independently recompiles the sealed target source. Mandatory numeric reproduction covers exactly `ScanShard000000`, `FixedPolygon000000`, `BaseShard000000`, `PackedBanks.MuValues.D000` and `Erdos791.ScalarData.muCol133.B000`. Each legacy module has one `.olean`; module-format sources have all five `.olean`, `.olean.private`, `.olean.server`, `.ir` and `.ir.sig` companions. All five representative modules used the legacy format in this run, and every emitted byte matched. The verifier also enforces all five companions whenever a module uses module format; no metadata waiver is allowed.

Input identities verified before extraction are:

| Input archive | SHA-256 |
| --- | --- |
| `Erdos791_Astra_Referee_Package.zip` | `7c886f48168a852b821bbdcf7d82b355ac80dc521b5a24766d748e6c948c3209` |
| `Erdos791_Astra_Research_State.zip` | `b84b212b19f351c9b8749062c8aaf960c9507651a27b830ffe32f6656c397e0e` |

The assembly procedure preserves the accepted source and resource bytes and retains `SOURCE_INVENTORY.json` byte-for-byte. It rejects caches, compiled artifacts, symlinks and host-local paths. The original input identities and final document hashes are recorded in `PROVENANCE.json`; the external assembly receipt records the completed packaging checks.

For independent verification, use the fresh-only entry point documented in `README.md`:

```sh
python3 verify.py --toolchain ../lean-4.37.0 --work ../fresh-replay --workers 18
```

The work directory must be new and outside both archive and toolchain. Full replay is a multi-day computation, configured for 18 cores and 128 GB RAM, with large isolated checks capped at 96 GiB. Successful campaign certification is distinct from a new independent referee run.

A bounded secondary experiment obtained a complete native-runtime candidate at `c = 829889/2000000 = 0.4149445`, with `P = 829889000`, `B = h = 1000000000` and `G = 32768`. It replayed all 702,781 source records and 335 discharges using three single-leaf repairs, without adding new branch nodes. Depth-four splitting at `c = 0.41494` left two leaves open after one checkpoint continuation. Their empty incumbents and time-limited floating results do not prove infeasibility. No new Lean certificate was generated or checked: the unconditional coefficient in this release remains `0.414945`. No result below `0.4145` or optimality is claimed.

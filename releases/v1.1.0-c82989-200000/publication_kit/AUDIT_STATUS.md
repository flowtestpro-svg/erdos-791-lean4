# Verification and revision status

The complete canonical build and the independent referee audit are distinct bodies of evidence.

| Evidence | Scope and result |
| --- | --- |
| Canonical source replay | All 184,866 modules compiled from source, with an unchanged-source resume after a graceful pause. All five final declarations and three sealed target checks passed. The actual-body dependency audit visited 8,993,242 declarations and allowed exactly the three stated axioms. |
| Independent referee audit | Full source/table/certificate replay, source-template and module-DAG checks, plus reported 10,263 cold Lean module compilation receipts across waves and a 750,816-node kernel walk. This was not a second complete cold compilation of all 184,866 modules. |
| Referee adjudication | RETURN FOR REVISION, for missing root-level Marlon Moenius attribution and complete notices. The report recorded zero mathematical or formal/kernel defects. |
| Attribution revision 1 | Added LICENSE, NOTICE and PACKAGING_REVISION.json; regenerated SHA256SUMS. All 191,674 predecessor manifest-listed files, including all 181,243 project Lean files, remain byte-identical. No theorem change or recompilation was needed for this revision. |
| Revision packaging checks | 17 hygiene controls passed, every ZIP member was checked, two generated ZIPs were byte-identical, and the predecessor archive/source tree were preserved. |
| Renewed external adjudication | Not supplied as of preparation of this kit. Do not label the revised archive finally accepted by the independent referee. |

The independent referee report supplied to the campaign has SHA-256 `ca8dc6a3defb1c6297d0da44ed5cf8da7ec07b67d448a55dbd4aa79554fbc6e5`. It and its external audit logs are not bundled here. This is a concise status summary, not a substitute for those logs or a claim that they are publicly hosted. The copied canonical REPORT.md and EVIDENCE.json identify the complete canonical evidence; the separate revision assembly receipt binds the corrected archive.

The independent referee's final-check harness used an explicit obstruction hypothesis. The unconditional exported declarations in the complete canonical build are in `evidence/release/source/ScopeTopology/Final.lean`, where that hypothesis is discharged by `AstraKernel.ScopeTopology.finite_model_false`.

The complete canonical closure contained two safe opaque declarations and 60 declarations with extern metadata; their actual bodies were traversed. The claim is zero extra logical axioms and zero forbidden proof dependencies, not zero extern metadata.

The release certifies c = 0.414945. Exploratory native-runtime candidates at smaller coefficients are not part of the announced Lean result.

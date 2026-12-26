# Erdős #791: an unconditional Lean 4.37.0 bound of 0.414945

We release a source-only Lean 4.37.0 proof of

\[
\lambda^* \le \frac{82989}{200000} = 0.414945 < 0.41495.
\]

For `k >= 1`, `n2Flat(k)` is the greatest span `n` covered by sums of two elements of an additive basis with at most `k` elements, supported on `{0,...,n}`, and `lambdaStar = limsup n2Flat(k)/k²`. The definition takes `n2Flat(0) = 0`. Repeated summands are allowed, and `k` counts every basis element, including zero. These are the unchanged `Erdos791.Basic` definitions.

For every such basis `A` with `k = |A|`, the release also proves

\[
n+1 \le \frac{82989}{200000}(k+10^9)^2,
\qquad
n \le \frac{82989}{200000}k^2+
\frac{4661185557845430000}{5591630587}k.
\]

A combined theorem takes the minimum with the inherited V4, `0.422777` and `0.422399` finite bounds. All finite-transfer error terms are proved in Lean. The final declarations have no remaining certificate or obstruction assumption.

The complete canonical source replay compiled 184,866 modules. Its actual-body transitive dependency audit visited 8,993,242 declarations and found exactly `propext`, `Classical.choice` and `Quot.sound`, with no custom axioms, `sorryAx`, `native_decide` or `Lean.ofReduceBool` proof dependencies. The certificate has 702,781 source records. Fresh-build, mutation and reproducibility verification tools are included.

The subsequent independent referee reported no mathematical or formal defects and returned the predecessor package for missing license attribution. This revision adds the complete Marlon Moenius and Micael Zaretsky MIT notices, a notice file and revision metadata, and regenerates the source manifest. Every pre-existing manifest-listed file, including all Lean sources, is unchanged. Renewed final referee adjudication has not yet been supplied. See `AUDIT_STATUS.md` for the precise scope of the independent checks.

This AI-assisted work builds on incorporated contributions by Marlon Moenius and Micael Zaretsky and the pinned Lean/Mathlib dependency sources. Existing creator metadata and earlier release history are to be retained in the public deposition, with the upstream credit and licenses preserved.

This is a quantitative bound for Erdős #791. The release does not establish the exact asymptotic constant, global priority, or a complete solution of the problem.

Full proof archive: `Erdos791_c82989_200000_Lean4_37_0_Referee_Source.zip` (license attribution revision 1; 3,479,132,554 bytes).

SHA-256: `4c169e1c331b3b5e7ac1b54fe14053b9e91ede666e5c8f93773541a14a8079d2`.

The posting agent should append the verified public GitHub release URL, Zenodo version DOI and AIRR record URL after those destinations have been resolved or updated.

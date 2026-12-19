# Round 4 · Verification guide for Erdős Problem #791

The [paper](paper/erdos791_nextgen_paper.pdf) gives explicit and asymptotic bounds for finite additive 2-bases supported on $[0,n]$. It counts zero, permits repeated summands and allows excess sums. [README](README.md) contains the commands and dependency revisions. The [internal report](internal_audit/INTERNAL_REFEREE_REPORT.md) records the release checks.

## Changes since the Round-3 adjudication

| Report section | Resolution and evidence |
|---|---|
| 1. Kernel and replay | The 39 project modules are unchanged. The environment audit now inspects theorem bodies. A separate Lean import census counts 3,609 external modules. Default build and audit logs go to the disposable Lake directory. |
| 2. Construction | Section 5.4 uses $a=2s+(s+1)v$ and the three interval arguments for all $s,v\ge1$. The real and integer optimizers are separated. Both printed constructions are tested on 800 pairs. Section 5.5 and the structural JSON use the same two-case CRT proof. |
| 3. Certificate | Section 3 corrects the root quadrants, rotated rays, unit approximation, observed maximum and signs. Table 2 identifies binary64 samples and exact SOS guarantees. Integer floor division gives 2.36531315. The generator and exact verifier test both predecessor deltas. |
| 4. Bridge | Section 4 specifies the scaled numerators, midpoint domains and shifted comparison at $k=4721$. Table 4 identifies its tabulated closed-form comparators. The endpoint test also rules out all smaller integer join penalties under the stated sufficient conditions. |
| 5. Continuous argument and sources | Section 2.3 states the almost-everywhere convolution condition. The text distinguishes three and four segments and the two stamp counts. The bibliography includes both full Eriksson titles, the requested software titles, the thesis numerics and the location of the Round-1 kit. |
| 6. Typesetting | The math underscore is preserved. Displays (15), (22) and (23) are aligned in both sources. Tables use wrapping columns for legibility. The synchronizer compares the ordered harmonic list, all cells, all displays and all 28 references. |
| 7. Reproducibility | The exact, numerical, bridge, dominance, structural and manuscript checks run alongside the generator regression. The full clean-room audit also replays the compiled environment, module census and axiom checks. Compare `SHA256SUMS` before and after replay. |

The uniform placement proof is a mathematical proof in the manuscript. Lean establishes the concrete placements and the discrete optimum. Discovery solvers, historical proof banks and numerical grids are outside the formal proof. The archived Round-1 report remains historical evidence.

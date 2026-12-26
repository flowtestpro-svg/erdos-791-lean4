# Erdős 791 — Lean 4.37.0 referee replay

The completed canonical source replay proves
\[
\lambda_*\le\frac{82989}{200000}=0.414945<0.41495
\]
on the unchanged `Erdos791.Basic` definitions. It also proves explicit finite bounds and a minimum combining the new bound with V4, `0.422777` and `0.422399`. Exact statements, finite charges, certificate scope and evidence identities appear in `REPORT.md`. No stronger Lean-certified coefficient or optimality is claimed.

The canonical run compiled all 184,866 modules in its complete import graph, including 181,243 project modules. Its actual-body closure visited 8,993,242 declarations and found exactly `propext`, `Classical.choice` and `Quot.sound`, with zero forbidden constants, custom axioms or unsafe metadata. All three independently sealed uniform, combined and asymptotic target checks passed; all five final theorem declarations occur in the closure. The complete production mutation suite, five-module numeric reproduction and both artifact guards also passed; the release-readiness check accepted all evidence together.

The archive contains proof and certificate sources, pinned dependency sources and resources, provenance metadata and verification tools. It contains no compiled Lean objects or dependency build caches. `SOURCE_INVENTORY.json` retains source-export provenance and repair metadata byte-for-byte; its historical staging status is separate from the final acceptance evidence in `REPORT.md` and `EVIDENCE.json`. The locked Basic definitions are unchanged. `vendor/DEPENDENCIES.json` pins dependency revisions and files; `TARGETS.json` names all five final declarations; the final proof source is `source/ScopeTopology/Final.lean`.

Use Python 3.11 or newer on a POSIX system and an official Lean 4.37.0 toolchain, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`. All dependency sources and required resources are included. Verification needs no network access, Mathlib cache download, package installation or UI build. Check the separately published archive SHA-256 before extraction.

From the extracted archive directory, choose a new work directory outside both the archive and the toolchain:

```sh
python3 verify.py --toolchain ../lean-4.37.0 --work ../referee-replay --workers 18
```

The reference machine has 18 cores and 128 GB RAM. The ordinary compiler limit is 18,000 MiB; the ten designated large scan shards, final aggregates and closure audit run alone with a 98,304 MiB limit. Scheduling reservations estimate 8 GiB per general foundation job and 16 GiB per packed-table/column check; these estimates are not a total RSS hard limit. Full source replay takes multiple days. `python3 verify.py --help` lists resource options. On macOS, the optional prefix `caffeinate -i` prevents idle sleep without changing the portable verifier.

The verifier performs these checks in order:

1. Verify the exact `SHA256SUMS` inventory and reject symlinks, caches, compiled artifacts and host-local paths.
2. Compile the complete source import graph into a new external work directory, importing no project or dependency build caches. Complete formal imports, the first semantic certificate block and the representative empty-fact block must pass before broad dispatch.
3. Compare the uniform, combined and asymptotic theorem types with propositions sealed in the unchanged Basic context. Audit actual declaration types and bodies, including opaque proofs, constructors and recursor rules; allow only the three axioms above.
4. Check the complete artifact inventory and independently reproduce the sealed target compilation. Legacy sources emit one `.olean`; module-format sources emit `.olean`, `.olean.private`, `.olean.server`, `.ir` and `.ir.sig`.
5. Run all 46 semantic mutations, including seven clean positive contract controls, plus 14 closure/type controls and 17 archive-hygiene controls. Import, setup, resource, fatal-signal or truncated-diagnostic failures do not count as successful semantic rejection.
6. Recompile five representative numeric modules and require byte-identical output for every companion. Verify final artifact inventories against the initial guard and recheck the unchanged archive.

Only complete success writes `verification.json` in the external work directory. The delivered verifier requires a fresh replay; earlier receipts, component fixtures and campaign acceptance do not substitute for that independent run. All build products and mutation fixtures stay outside the archive.

The release bundle supplies the ZIP checksum and external assembly receipt. That receipt records the exact source manifest, complete ZIP member verification, repeated byte-identical ZIP creation and preservation of the two original input archives. These packaging checks supplement the fresh proof replay described above.

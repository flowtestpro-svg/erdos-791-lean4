# Erdős #791 — publication kit for c = 0.414945

Use `GROK_PROMPT.md` as the instruction for the posting agent. It targets the existing GitHub, Zenodo, AIRR and Erdős moderator records reported by the depositor. It does not require an X account.

Provide the posting agent with this kit **and the separate full proof archive** `Erdos791_c82989_200000_Lean4_37_0_Referee_Source.zip` (3,479,132,554 bytes). This small kit contains selected evidence, announcement text and submission drafts; it cannot replay the proof by itself.

The full proof archive SHA-256 is:

`4c169e1c331b3b5e7ac1b54fe14053b9e91ede666e5c8f93773541a14a8079d2`

The intended claim is the unconditional bound `lambdaStar <= 82989/200000 = 0.414945 < 0.41495` on the locked definitions, with explicit finite bounds. The materials do not claim the exact asymptotic value, a complete solution of Erdős #791, or established priority over every other result.

`ANNOUNCEMENT.md` is the common release description. `MODERATOR_MESSAGE.md` and `AIRR_SUBMISSION.md` adapt it to the previous submission channels. The posting agent must obtain the actual existing author metadata and destination identifiers from prior records, then add the resulting public links. No names, handles, DOIs, recipients or posting receipts have been invented.

`AUDIT_STATUS.md` distinguishes the complete canonical source build, the later independent referee checks, and the attribution-only revision. `evidence/release/` contains byte-for-byte copies of selected files from the corrected archive, including the five final theorem declarations and the original definitions. Those Lean excerpts require the full archive for compilation. The full MIT notices for incorporated material are in `evidence/release/LICENSE` and `NOTICE`; existing dependency licenses remain in the full archive.

Check this kit with `shasum -a 256 -c SHA256SUMS` from its extracted directory. These hashes detect changed files; the separate ZIP digest identifies the frozen kit. Read `PUBLICATION_RECORDS.md` for what was recovered about prior destinations. `PUBLICATION_RECEIPTS_TEMPLATE.json` is an unfilled record for the posting agent, not evidence that submission has happened.

For a fresh independent proof replay, extract the full proof archive, obtain the official Lean 4.37.0 toolchain, and follow its README. The command is:

```sh
python3 verify.py --toolchain ../lean-4.37.0 --work ../fresh-replay --workers 18
```

Use a new external work directory. Full replay is a multi-day computation on the reference 18-core, 128 GB machine. All proof and dependency sources are included in the full archive; no project or dependency build caches are imported.

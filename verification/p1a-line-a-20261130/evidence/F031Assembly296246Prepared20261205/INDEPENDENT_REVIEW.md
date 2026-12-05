# Independent read-only review: Assembly296246 continuation

Status: STATIC_SCOPE_REVIEW_ONLY. The P4 script has not been executed. New accepted numerical batches, integral leaves, and formula closures are all zero.

The review confirmed:

- The only mathematical target is original root08 Assembly296246. The existing frozen-input preparation must derive the path before the script accepts RLRRLLRRL, leaves 153847–162947, 9,101 leaves, 90 complete parts and the exact numerator 766818465515865848242.
- Bundle248 is reused only after its existing receipt hashes are checked. New numeric work is restricted to bundles249–262 with two workers. The boundary count is 384 + 8828 - 111 = 9101.
- The existing terminal helper's numeric dependencies must already have accepted receipts before it runs, so its internal four-worker setting cannot introduce additional pending numerical work.
- The bounded archiver transformation has the correct ranges, old/new totals, prior validation filename, path and upper numerator. Replacing 250337 → 259438 before 244563 → 250337 prevents accidental cascading of totals.
- The first six numeric pairs are archived after acceptance. The 261–262 archive is generated after the assembly, actual integral and dependency audit, so it can include those accepted objects.
- The planned verification set is 17 target modules plus reused Bundle248, yielding 18 entries in the validation report. The 97 direct dependency edges consist of 90 part checks and 7 required consumer links.
- The five pinned existing replay/preparation scripts and previous archiver hash match the accepted source checkpoint. No new Lean theorem, checker or assumption is introduced.
- Compatible recovery and durable Release upload remain separate gates. Historical cache evidence does not establish today's P4 availability.

The accepted mathematical ledger remains 249/1270 numeric batches, 250337/2000021 unique integral leaves and 19/21 complete roots. F031, F032-S1 and F037-S1 remain OPEN.

No remote task was called by the reviewer and no project file was modified by the reviewer.

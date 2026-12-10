# F043 — actual physical off-diagonal pair bound acceptance

Baseline branch codex/line-b-m001-actual-s1-20261201 at 965e941de9a81d8b83365d95729087d35856d8ba; S1 b=3/4 hUpper, frozen F041/F043 and S2 unchanged. Source-level exact local consumer is MIDDLE_FREQUENCY_MODULUS_RECIPROCITY_PAYMENT_20261210.md, sections 1–3: fixed original .12 occupied row, .32 long-variable scale, .56 third interval, .5977–.5978 modulus band and K between N^.030 and N^.073. This does not establish the whole F043 prime-product estimate or all modulus families.

New declaration: ImbalancedChen.Part3.norm_reciprocalPhysicalPair_Ioc_le in ReciprocalPhysicalPairBound.lean. The summand is the actual double-coprimality-masked additive character of N*k times inverse(d*n)-inverse(d*n'), zero-extended at q=0 (q=0 is excluded by Ioc l u). For d,n,n'>0 and n!=n', the proof derives L=lcm(d*n,d*n')>=2 and C=N*k*(n'/gcd(n,n')-n/gcd(n,n')), then applies the previously accepted actual masked phase identity pointwise and the previously accepted weighted reciprocal Ioc bound. Neither L nor C nor the mask is a free parameter. This is a necessary source instantiation of the actual non-diagonal pair; it does not yet sum over n,n' or prove the original uniform A>0 error.

Source commit 1c0f933e6025fd1b467b8747bee55db12ff847b4, blob cd76410dc684728321dc81fade728ab9544857dc. Exact source readback matched. Pinned compiler Lean 4.33.0-rc1, command:
lean -DElab.async=false -DwarningAsError=true -o ReciprocalPhysicalPairBound.olean -i ReciprocalPhysicalPairBound.ilean ReciprocalPhysicalPairBound.lean
then leanchecker ReciprocalPhysicalPairBound; then ImportCheck.lean importing the target and running #check/#print axioms.

Task 5b4ec522e4e0499baa232ee9cb602c93 succeeded, exit 0. Strict compile 2.83s, maximum RSS 3,688,520 KiB. Independent leanchecker 5.65s, exit 0. Re-import 45s limit passed, exit 0. Exact object SHA-256:
- source 3fd1025f3558467243cb0f71d083aedcd2f1f44eda8877eeaef367a9bb1d1738
- .olean 2d0e33b41ec6ff8220aba816a2535d0f8c53058ffacfce74cdb0d9362ce4c53a
- .ilean af9f404a255636856e205eff82b86a667d17579a86d449c98acb181780d30af6
Axiom audit: [propext, Classical.choice, Quot.sound], matching the project's accepted foundational baseline. No new external assumptions, sorry, admit, native_decide or unsafe introduced. No full formula closure.

Existing accepted providers reused unchanged: norm_weighted_reciprocal_Ioc_le (WeightedReciprocalPrefixCandidate), reciprocal_actual_pair_masked_phase (ReciprocalActualMaskedPairPhase), reciprocal_actual_pair_phase and reciprocalPhase chain. Their accepted objects were SHA-256 checked before this compile; no dependency was rebuilt.

Next indispensable mathematical gap is the sum over the actual retained n,n' pairs. The source-level bound uses uniform L<=N^(.76+o(1)), tau(L)=N^o(1), phase variation V=N^(.0353+o(1)), and the already accepted signed zero-GCD log budget. Do not add a generic finite group-sum lemma: reciprocal_actual_signed_zero_gcd_sum_log_le already handles the exact signed numerator and its accepted domain. The outstanding part is the uniform divisor-function subpower bound for the actual L range and the matching actual row bounds; search/reuse an existing pinned supplier before writing one. Then sum the actual off-diagonal terms and attach the original diagonal QX. No row-family expansion, no A/C/G19 edits.

Terminal delta: S1 hUpper/F043 | actual .12-row middle-band physical pair | original full weighted prime-product consumer | before actual pair summand was not formally connected | reused accepted actual masked phase and weighted reciprocal bound | exact physical pair interval estimate compiled, kernel-replayed and re-imported | new certified finite coverage 0; newly closed active S1 terminal formulas 0; newly closed frozen formulas 0 | after: actual n,n' aggregate, uniform divisor subpower estimate, exact row/owner summation, all other original rows/families and final F043 consumer remain open | root closed? NO | next: locate pinned divisor-function subpower supplier and prove the actual aggregate without duplicating accepted zero-frequency work.

Archive status: object hashes and source are committed; a binary Release asset/clean restore has not yet been verified. Preserve the local build directory and all previously accepted dependency archives.


## Binary object archive

The accepted source, `.olean`, `.ilean`, and manifest were packaged in a 50,631-byte ZIP, SHA-256 `ea0d8774d6aaac7a347daf730496b8f4d3ce4c845da6539d2ab6ae93011a80e5`. GitHub fallback archive is committed as Base64 at `ReciprocalPhysicalPairBound-accepted.zip.b64` in commit `6c5146f31677115dc5fc9b6be0814f94cadb3141`; 67,508 Base64 characters were read back and matched exactly. This is a repository-stored archive, not a GitHub Release Asset. A clean independent restore has not yet been run.

# F031 reciprocal primitive: actual soundness and first 32 grid cells

Phase I, b=3/4; unchanged original compact domain, normalized Suzuki lower factor, Q80, 16384 mesh, both original upper allowances. No new numerical upper target, no change of original formula statements, no return to the old forest.

Five original source modules are byte-identical to their branch blobs at 1715ca56ffe5f0da3cf8a959dc01b33a8b68dc26; they passed strict Lean and independent leanchecker. The original P2ContinuousSieveRational was recompiled after four purely syntactic strict-lint corrections (see local RATIONAL_LINT.diff). Two new source modules implement the necessary primitive enclosure and actual first 32 cells. All eight target modules passed strict compilation and independent kernel replay. Twelve axiom reports contain only propext, Classical.choice, Quot.sound.

Actual fbar concavity on Ici 2, zero extension, continuity, actual coupled recurrence and original compact domain identity are reused. Pairing t with a+b-t proves the actual trapezoid lower/midpoint upper; the floor/ceiling step, prefix induction and actual tail rule are proved. No concavity across the zero-extension knot is claimed.

The pilot uses the original 33 Q80 endpoint lower values and 32 midpoint upper values, and proves them from the actual initial log formula using four rational Taylor terms. All comparisons and the exact prefix sum are checked with decide +kernel (not native_decide). Exact accepted result:
1151421403739467942/2^80 <= P(1025/512) <= 1151422502358636495/2^80.
The five-root declaration graph contains 144 project declarations; the pilot proof-value graph reaches 85, including the actual concavity, initial-log, rounded-step and prefix suppliers. No project axioms occur.

The first 32 of 163840 primitive grid intervals are certified. These are not new outer integral boxes. The remaining original delayed point-table semantics and efficient reader, full primitive queries, actual compact domain/Fubini/symmetry and complete outer aggregation are open. The old table's existing import closure has 33 uncached modules, including unrelated historical C dependencies; no blanket rebuild was initiated. F031 OPEN, newly closed original/S1 formulas 0/0.

Archive prepared and hash-verified by local extraction: /workspace/f031-primitive-2d-soundness-20261206/F031-primitive-2d-soundness-and-prefix32.tar.gz (1499472 bytes), SHA-256 afeadf6b0ac7f1f9a83201655aae273c02b9acd118a6b83e71c0d45f15c8d11f. Contains all eight actual .olean objects, exact sources, DAG and logs (49 payload members). PUBLICATION.json records all four part identities; GitHub Release write unavailable. The four actual binary parts are archived in this branch. Reassemble with `cat archive-part-000.bin archive-part-001.bin archive-part-002.bin archive-part-003.bin > F031-primitive-2d-soundness-and-prefix32.tar.gz`, check the above SHA-256, and extract into an isolated compatible environment. No standalone restore claimed.

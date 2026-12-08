# C mainline: actual donor source / length-helper correspondence

Date: 2026-12-08 (Asia/Shanghai)

Status: **SOURCE_CORRESPONDENCE_PASS**. This review is read-only for Lean proofs. It does not run Lean, replace the root agent's compilation/kernel gates, or claim a new acceptance result.

## Source identity checked

The following local files were hashed directly and match the source hashes in `work10/actual-donors/inventory.json` and the root agent's specified actual donor identities:

| Actual donor source | SHA256 |
| --- | --- |
| `work10/actual-donors/Part3ActualWResidualCompletion.lean` | `c788dec7025b3d5a3d45a1a9f5ff80af8423ddfa8d1978dcd53bd6d30196eca8` |
| `work10/actual-donors/Part3ActualWThreeCapacityRun.lean` | `bf04ebca20b7e8769d0e1765b37ea996df4d464f7f23f92823827f88b7930469` |

The inventory records both originals under `/workspace/line-b-w627-20261206/src/ImbalancedChen/`. The review uses these `actual-donors` bytes as authoritative. The source/object provenance is the existing inventory supplied by the root agent; this review independently verifies source-byte identity and definition correspondence, without rebuilding an old object.

The scalar module snapshot read during this review was:

- File: `work10/src/ImbalancedChen/P5OriginalWScalarNorm.lean`.
- Whole-file SHA256: `8e3349d9e6ddd5d0cfeac4ee495465b36fa38b74ed5ab4a34711c06334229434`.
- Length-helper fragment SHA256: `eb2eee17e7d0937bb453edc94584d61165fa5983c7cf0f3c6723a7406a7525b2`.
- Fragment begins at `private theorem W_finish_occurrence_length` and ends immediately before `private theorem groupBlocks_factorial_le`, including intervening whitespace.

## Full-source differences do not change the programs used here

The actual donor files are not byte-identical to the earlier files in `work10/old-sources/`. Their differences include escaped `«prefix»` binders and changed proof steps in `shifted_cons`, `stopping_square`, the overflow arithmetic/correctness callers and the initialization/capacity proofs.

The nine declaration blocks used to identify the length computation were compared directly, and each is byte-identical between the actual donor and earlier working source: `Bins`, `wp`, `putLeft`, `putMiddle`, `putRight`, `Outcome`, `run`, `finish`, and `complete`.

The new length helpers do not invoke the changed old specification/correctness proofs. In particular they do not invoke `run_spec`, `finish_correct`, `complete_correct`, `actual_overflow_completion`, or any shifted-square/physical-support theorem.

## Branch correspondence

Write `size(g) = g.left.length + g.middle.length + g.right.length` for explanation only; the new module introduces no such definition.

| New private helper | Actual donor behavior used | Checked correspondence |
| --- | --- | --- |
| `W_finish_occurrence_length` | `finish w A g [] = g`; on `p :: xs`, recurse after `putLeft g p` if the left test holds, otherwise after `putRight g p`. | The proof has exactly the nil and the two cons branches. Each `put` appends one original occurrence, giving `size(finish w A g xs) = size(g) + xs.length`. |
| `W_complete_occurrence_length` | `complete` matches the actual `run`; `run` tries left, then middle, then right, and otherwise returns `.overflow g p xs` without consuming `p`. | The proof inducts on the unread input and treats exactly these four branches. The first three apply induction after the appropriate one-slot `put`. The overflow branch invokes the finish lemma at `putMiddle g p` with unread suffix `xs`, thus counting the stopped slot once. |
| `actual_W_group_lengths_le` | Original W `groups` calls `complete` with its original `weight`, middle/right capacities, `initial` and `input`. | `initial` has exactly two occurrences in either branch; `input r` has two `Sum.inl` occurrences followed by `r` `Sum.inr` occurrences. The preserved total is `2 + (r + 2) = r + 4`; nonnegativity of list lengths gives each group's length bound. |

For the third row, the wrapper definitions were also read in `work10/old-sources/P5OriginalWWholeAtomGroups.lean`: `groups` calls this same complete program, and its initial/input definitions have the stated lengths. No alternative allocator or slot enumeration is substituted.

## Scope and assumptions

- All three new helpers are private and specialize the slot type to `Fin 4 ⊕ Fin r`.
- The parameters `w`, `A`, `B`, `C`, the current bins and unread list are arbitrary. Their generality supports structural induction and introduces no caller obligation.
- The length statements require no capacity bound, positivity, `Trace`, Dwell, physical support, mesh-budget assumption, analytic bound or new policy coverage.
- The local name `hinit` in `actual_W_group_lengths_le` denotes a proved equality saying the initial total length is two; it is not an assumed `Bounded` hypothesis.
- This fragment contains no `sorry`, `admit`, `axiom`, or `unsafe` declaration.
- No old source, new Lean proof, compilation setting, Git state, object or release was changed by this review. Only this review record was written.

Conclusion: the integrated length helpers describe the exact actual donor programs, including the unconsumed overflow slot and suffix. The complete-source differences from the earlier working copies do not invalidate this structural length argument. Final elaboration, dependency resolution and kernel acceptance remain the root agent's existing checks.

# F043 V4 — physical role singleton bridge (2026-12-14)

Status: source candidate committed; Strict replay queued, no theorem credit yet.

## Core prerequisite replay

Task `2fafc3c07ce940ea8706d13f2e4e7ddd`, `task_tag=F043`, passed all three modules under Lean 4.33.0-rc1 with `warningAsError=true`:
- `F043V4Roles`
- `F043V4WholeMeshOrder`
- `F043V4WholeOrderCore`

Full hashes and imported-object fingerprints are in `ROUND_20261214_CORE_STRICT_REPLAY_PASS.md`.

## New source candidate

`candidates/F043V4PhysicalRoleSingleton.lean` now contains:

1. `actualPrimeSlotBox_getElem_mem`: derives coordinatewise membership of the i-th prime in the i-th original fine-label set from literal membership in the original Cartesian slot box. This is stronger than membership in the union of all labels.
2. `physicalOrders_singleton_of_disjoint_labels`: if each original occurrence is bound to its own fine-label interval, the intervals are injectively labelled and strictly separated, and the frozen precedence is consistent with their order, every admissible physical permutation is the identity.
3. `physicalOrders_singleton_of_slotBox`: packages the preceding theorem with the literal original slot-box source, leaving only injectivity of the original label word and its precedence order as caller obligations.

The separation is the original half-open interval theorem `actualPrimeFineLabelFinset_prime_lt`; no free marked factorial or universal residual factorial division is introduced. This does not contradict the q=35 counterexample: it applies only when the actual original source binds each occurrence to a distinct, disjoint fine-label interval.

## Caller binding for a certified WholeCell

The intended caller uses the literal full word `fullWord a j` from the frozen ALL16 source. `WholeCell` supplies the marked/residual endpoint separation; `F043V4WholeMeshOrder.nativeWholeNumericWord_strict` supplies strict order and distinctness of its numeric labels. The original slot-box membership supplies coordinatewise fine-label membership. Once this caller is replayed, the physical order sum on that certified cell collapses to the identity term. The residual sign remains `(-1)^r) from the original row coefficient and is not replaced by a full-word Mobius sign.

## Strict replay queue

- Task: `e966f400fd8641d48972b9a23e251e9f`
- `task_tag=F043`
- 2 CPUs / 4096 MiB, parallel-safe isolated `/job`
- Latest status: QUEUED; no compile result yet.

This candidate does not claim that every actual PairMark is a WholeCell. The arithmetic complement/wall remains explicit and unpaid; no PP estimate or global F043 acceptance is claimed.

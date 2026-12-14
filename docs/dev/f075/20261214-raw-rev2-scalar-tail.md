# F075 V4 — raw.rev2 scalar logarithmic tail

Date: 2026-12-14

Branch: `codex/f075-v4-each-20261214`

## New source

- `ImbalancedChen/F075V4RawLogTailScalar.lean`
- `ImbalancedChen/F075V4RawCommonHistory.lean` now imports the scalar-tail result and exposes it as an explicit raw.rev2 dependency.

## Result

The already established primitive endpoint limit
`epsilon * P_5(log(h)-log(epsilon)) -> 0`
is rewritten using
`log(h/epsilon)=log(h)-log(epsilon)`
to obtain

`12*C*f075LogTailMass(5,h,epsilon) -> 0`

for each fixed `h>0` and real `C`.

Using the existing rank-3/4/5 polynomial majorant, and `C≥0`, the complete 3+1 six-integral scalar tail is squeezed by this rank-five mass and therefore also tends to zero.

## Ordered-integral bridge

The follow-up source now consumes the existing exact improper-integral identity `f075_orderedTailIntegral_exact`, which identifies each ordered one-coordinate tail integral with its logarithmic mass. The six-slot 3+1 weighted ordered-tail sum is therefore proved to tend to zero by the same rank-five majorant.

The remaining raw.rev2 gap is no longer this one-coordinate integral identity. It is the comparison of the ordered tail with the six full ideal domains, the prefix-consistent hat limit, and the proof that the ordinary four/five contributions are disjoint from the restoration four-domain. F075 remains partial.

## Validation

The new source is committed. Strict Lean compilation and independent replay remain pending; the available compile task queue has not yet started the queued inspection/build jobs. No formula is marked ACCEPTED by this commit.


Latest source commits: `028a89dbfd3dd5f53a71971759b213a1add19a3f` (ordered-tail limit) and `18036a89e88a6382fb63833544c08e1664b802b9` (raw common-history consumer).
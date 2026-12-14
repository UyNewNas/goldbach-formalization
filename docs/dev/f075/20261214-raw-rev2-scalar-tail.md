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

## Important remaining gap

This closes only the scalar polynomial majorant. It does **not** yet prove that the ordered-domain small-last-coordinate integral is bounded by, or equal to, `f075LogTailMass`. The measure-theoretic Fubini / improper-endpoint bridge is still open, so the raw.rev2 node and F075 remain partial.

## Validation

The new source is committed. Strict Lean compilation and independent replay remain pending; the available compile task queue has not yet started the queued inspection/build jobs. No formula is marked ACCEPTED by this commit.

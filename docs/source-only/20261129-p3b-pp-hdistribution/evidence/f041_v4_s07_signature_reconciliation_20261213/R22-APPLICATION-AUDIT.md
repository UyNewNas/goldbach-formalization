# F041.S07 / I41-R22 — external application boundary

Status: SOURCE_CONDITIONS_RECHECKED / ACTUAL_LEAN_INSTANTIATION_OPEN.
This audit is not a new theorem, not a formal discharge of any of the 81
bindings, and not an acceptance receipt.

- Frozen manuscript: UyNewNas/chen-imbalanced-semiprimes
  b09e5791235ea2249ebc100db9d728251b276efa,
  paper/release-20261106/en/analytic-appendix.tex, app:classical,
  ana:regular-norm and ana:exceptional-average.
- V4 Analysis.md section 2 and preserved V3 F041-inputs.json:
  I41-R22 = _hExceptionalAverage, owner A31, REVIEW_REQUIRED.
  B-EXT-S07 = ClassicalInputs.exceptionalAverage.
  I41-P58 remains the seven-constant parameter block; do not mark
  its entirety discharged on the basis of CJ alone.
- External statement: https://arxiv.org/html/2404.04239v3#S3,
  Theorem J (3.34)-(3.35), 3.15 and 3.17, 15 January 2026.

## Exact application checks

The printed estimate is on the full exceptional part of an orthonormal
Maass cusp basis of Gamma_0(q) at trivial character, the infinity cusp
with identity scaling, one real phase modulo one, standard dyadic
integer windows with real N,Q >= 1/2 and positive X in the allowed
threshold range. Choose X=max(N,Q^2/N) and the external epsilon=delta/2.
The eigenvalue exponent is 2 sqrt(1/4-lambda), equal to the Lean tau
on exceptional labels. The frozen manuscript expressly identifies
R^M with Pascadi's DI-normalized Fourier coefficient; no frequency factor
may be inserted twice. The application constant is uniform over levels,
frequencies and phase after delta is fixed.

The already checked V4 local adapters handle:
(1) full standard window restriction by positivity;
(2) arbitrary common physical intervals by one DFT and one phase shift
across all levels, including the endpoint scale 1/2;
(3) the half-exponent loss and uniform enlargement of CJ;
(4) actual Poisson prefix and the conditional paid Medium root.
Receipts: c8b28ee48b2c801fcbbe8b1254cca70c6ddbb07e,
4f0f54f280004a5c0f170c4b4b007c3e6c5bdd06,
0020554471b7050d351adac59409b0f554f3eba6.

## Remaining actual binding

The conditional same-family candidate still takes the quotient
eigenfamily, completeness, orthonormality, representatives, PDE and
classical estimates as explicit data. Establish that its selected
infinity row RE z false v is the DI row of that very actual basis
(with its actual normalization and scaling); identify the complete
exceptional label set and its finiteness; then apply the registered
external J input with the common phase and fixed uniform constant.
A scalar identity or arbitrary array satisfying the bound is not an
actual-family instantiation. The external theorem body stays outside
the formalization scope. No extra external theorem is introduced.

New final same-family candidate 7aa6c32bd3bf6211c652aa1607e6c60b5f7228ea
and its adapter c0b17d7a4d99874e06be6ec73860ce68b9c66d80 remain
uncompiled at this audit; compile queue is full. Source ID mapping
09e469b183a7383274c90c008704aa498eccb7ba is lexical only.
Formal bindings accepted: 0/81. No F041 closure claimed.

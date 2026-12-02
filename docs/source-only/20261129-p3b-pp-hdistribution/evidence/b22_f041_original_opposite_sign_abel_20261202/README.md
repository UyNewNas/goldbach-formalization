# F041 exact Abel inverse for the original opposite-sign test

The B15 geometric row uses `spectralTest ell Y` at
$q=4\pi\sqrt{m|h|}/(c\sqrt z)$ with the original signed mark $h$.
The archived opposite-sign normalization takes
$p=(q/(4\pi))^2$, $F(p)=\Phi(4\pi\sqrt p)/\sqrt p$, and the
causal kernel $K(u)=\mathbf{1}_{u>0}\exp(-u)/\sqrt u$.

The ported `OriginalAbelKernel.invert` proves the causal inverse.
`OriginalPrescribedAbelProfile.inverse_exact` applies it to the actual
B15 test for every positive physical scale and gives $K*f=F$.
The same profile vanishes below its exact lower cutoff and its derivatives
have the decay used by the archived two-height expansion.
Lean 4.33 API repairs preserve the archived statement and test.
[Archived two-height consumer](https://github.com/UyNewNas/goldbach-formalization/blob/4b9d2e95b777634723f400450ac4fdd4e7c37509/docs/source-only/20261112-resume/t03/abel-lift-next/Part3OriginalPrescribedAbelOrbit.lean)

Both exact source modules compile and independently replay in the fixed
native B environment. Four roots report only `propext`,
`Classical.choice` and `Quot.sound`. The audit records the declaring
modules and separate type and proof-value edges.

The next opposite-sign consumer is the scaled two-height orbit integral
on the actual cusp-one geometry. The positive and negative signed
spectral trace, the coefficient and measure normalization, and the final
spectral estimate remain open. No new frozen F formula, S1 variant,
or numerical certificate ID is accepted in this packet.

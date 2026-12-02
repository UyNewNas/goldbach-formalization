# F041 all-denominator mixed strip pairing

The original parabolic Poincaré series sums the compact seed over
`GammaInfinityCosets N`. Every coset belongs to exactly one fiber, indexed
by the absolute lower-right entry of an integral representative. The central
negative handles negative entries. The zero denominator occurs only at level
one, with one Weyl coset. Absolute convergence follows from the verified
fixed-denominator result and the compact support cutoff.
[All-denominator assembly](../../ImbalancedChen/Part3InfinityZeroActualAllDenominatorAssembly.lean)

The paired strip integral retains the original (y^{-2}) density and signed
modes (m,n). Its diagonal occurs when (N=1) and (m=n). The positive
fibers use (S_d(-mN^{-1},-n)) and the original (Nd^2) kernel. A fixed-cutoff
form uses any common integer (C>1/(ab)) for actual positive support
floors (a,b). The original existential cutoff theorem follows from it.
[Finite geometric pairing](../../ImbalancedChen/Part3InfinityZeroActualFiniteGeometricAssembly.lean)

The B15 audit instantiates the original level (q.2) and signed mark (h).
For (m>0>h) the diagonal vanishes, and each positive-denominator term
uses the original inverse cusp phase times the actual cusp-one matrix sum.
The compiler and independent replays cover both new modules and the B15
instance, with five roots using only the standard Lean axioms.
[B15 audit source](compiler/AuditAllDenominator.lean)

The next consumer is the canonical quotient (L^2) pairing. Transport to that
pairing, reconstruction of the original test (Phi), and the signed spectral
estimates remain open. Newly closed frozen F formulas, S1 variants and
numerical certificate IDs are all zero.

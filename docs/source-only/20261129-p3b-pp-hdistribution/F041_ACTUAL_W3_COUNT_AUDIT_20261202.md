# F041 actual W3 count and first Cauchy on a fixed block

Base commit: 543a7322e0abcd20c6673d16bcd3ac4ca2fe9f84.
Frozen manuscript: UyNewNas/chen-imbalanced-semiprimes@a988cba584d803ae2856a0de50efb582f4f3dd6a, paper/release-20261106/en/analytic-appendix.tex, ana:first-Cauchy, ana:W3-definition. Locked F041 remains OPEN.

The new module counts actual congruent n-pairs by Nat.count_modEq_card, sums over positive f magnitude with harmonic bounds, and retains the independent sign, rough dyadic coordinates, and reciprocal coprimality. With M=floor(2U), F=floor(2U/(Qcell*d)), the finite bound is 2(M+1)((M+1)(1+log(F+1))+F)R^2S. MediumAdmissible gives M+1<=3U, F<=4U (including the Q1/2 cell), U<=x, log x>=1. The actual resulting bound is 132 U^2 R^2 S log x.

The fixed-block W2 sum uses the actual previous f041W2Coeff, keeping the physical factor supports, original prefix rectangle, original outer gate, the second product cut and the specified outer class. The inner sum uses the actual f041W2InnerTerm, with the original first rough support restricted to Ico S (2S) and both signed-frequency gates inside the square. The enlarged W3 carrier retains the d*|f| congruence and reciprocal coprimality, with no restriction to the outer class. The actual outer coefficient norm budget and complex_finset_cauchy_norm_sq give
||W2_fixed||^2 <= (132 U^2 log x/(Q^2 R^2 S^3)) W3_fixed
for positive d,Q,R,S and Q<=the original cell lower endpoint. These are the fixed-block first-Cauchy premises. No new analytic hypothesis.

Scope: this is a proof for the fixed-block actual masked sum, not yet a proof of the global sum reindexing/partition into those blocks. The exact signed-label bijection, rough dyadic and class partition costs, independent-factor and polarization assembly, W3->W4 multiplicity and spectral saving remain to be established. Do not mark F041 or full ana:first-Cauchy global consumer closed.

Final strict compile, independent target leanchecker replay and strict Lake environment check passed in job 551e73ae24a841ab865b9f6fcff05230, exit 0, runtime 41.14127779006958s, peak RSS 7102664704 bytes. Four public declarations depend only on propext, Classical.choice, Quot.sound. 62 reused project module source/object fingerprints matched prior receipt. Forbidden-token screen passed. Local-change warning from shared external goldbach dependency retained; no claim of full repository-wide or external rebuild/replay.

Source SHA256 4e969c3b0b69d57115ed3b60554de60813df1be7e084852063581fa615ff14ec; object SHA256 17806368e4fbaae673800610fc1bcf24954b1bcbea6d0fc5aad3287244afa404; source Git blob db165a19ef87448869f0e4eb73d1fcfa52aa8742.

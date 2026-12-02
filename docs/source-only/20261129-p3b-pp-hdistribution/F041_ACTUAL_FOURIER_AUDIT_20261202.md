# F041 actual common Fourier separation audit

Base commit: b0d0d0b63e3e23ae11c1a124a16a47e771e98f5f.
Frozen source: UyNewNas/chen-imbalanced-semiprimes@a988cba584d803ae2856a0de50efb582f4f3dd6a, paper/release-20261106/en/analytic-appendix.tex, ana:W2-definition (lines 490–530); original F038–F041 gates in short/docs/FORMULA_LOCK_1106.md.

## Actual mathematical step

The first upper cutoff in the already verified actual signed-spacing prefix is separated exactly using a common cyclic Fourier period N=floor(2*Q2)+2. Every first rough-factor representative is below N and every second rough factor is positive by its actual support. For an upper endpoint b and row factor r, the indicator s*r<=b is the existing prefix mask at hi=min(b/r+1,N), evaluated at s. Including zero in the cyclic mask does not change the positive physical summands. This finite Fourier quadrature replaces the manuscript's integral for precisely the finite cutoff, not the arithmetic sum or the desired spectral estimate.

The common positive envelope is 1 at zero frequency and 1/(2*min(t.val,N-t.val)) elsewhere. Its sum is at most 2+log N, independently of b and r. The row coefficient is divided by this common envelope, and has norm <=1. For fixed smooth pair p and frequency t the first actual weight is the product of the original physical gamma2(u*s) mask times a character in the first rough variable, and the original gamma3(v*t) mask times the normalized row coefficient in the second rough variable, with the fixed-d factorization gate preserved. The second cutoff, independent factorization of d, q recovery, signed h,f, alpha factors and all arithmetic gates in f041Core remain unchanged.

actualSquareE3_upperPrefix_eq_Fourier gives the exact finite equality for the actual upper prefix, not an arbitrary test sum. actualSquareE3_upperPrefix_norm_le_log_FourierMax bounds its norm by 6*log(x) times the finite maximum of those actual fixed-frequency prefixes, with x=a.scale. The factor follows from the original MediumAdmissible gates U,Q2,Q3>=1, U^2*Q2*Q3^2<x^(1-8*sigma), sigma>0, x>exp(exp 1). These imply Q2<=x and N<=4*x. No new scale hypothesis is introduced.

## Verification

Lean 4.33.0-rc1 (62eed1db4d67327ec8120be05f1a1b0847d74561); pinned Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1. Existing provider ImbalancedChen/Part3CommonIntervalFourier.lean is reused with exact base-branch Git blob eedf4c993484b2907b05e92267330e2d66f0db29; no modification. Both provider and new target strictly compiled, independently replayed using leanchecker --verbose, and the target checked with lake env under the explicit isolated LEAN_PATH. Final audit task exit 0, runtime 32.940135s. All seven audited new public theorems depend only on propext, Classical.choice, Quot.sound. 58 previously verified project dependency source/object fingerprints match; forbidden-token screen passed for both checked source modules. The shared external goldbach checkout emits a local-change warning; neither a full external dependency rebuild nor full repository kernel replay is claimed. See exact commands and outputs in task-history.json.

New source SHA256 5fe26eac80d6eb6ad8ba3d890d78451f4248b526e75c717a4ffb57847c7c9a12; Git blob b54d5b57f9766d66f32eab5dd105d0d76a9299e7; target object SHA256 0bc19b7a0616178621f2f4d1a85b902c7ae83f1ffa3f870195192f48c98f32b2.

## Remaining gap

F041 remains OPEN. No new entire locked F formula is closed. This is a finite separation and uniform common logarithmic cost, not the full W2 definition or its first Cauchy bound. The cross-coprime partition with the manuscript's stated count, independent smooth-factor sum cost, rough dyadic blocks, polarization, s1 denominator normalization S/s1, reordered signed h/n2/f sums and W2/W3/W4 positive-square chain with uniform spectral saving still need actual assembly and verification. The existing Fouvry partition cardinality (C log T)^(omega^2) is not automatically the exact Maynard bound exp(O((loglog x)^4)) recorded by the manuscript; no equivalence or new external mathematical assumption is asserted. The root hUpper and F043/F050 remain open.

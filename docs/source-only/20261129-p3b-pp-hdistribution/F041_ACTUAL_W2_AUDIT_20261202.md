# F041 actual W2 assembly audit

Base commit: 4f1770191366919e90e4e41fedb7bebe33469d7b.
Frozen source: UyNewNas/chen-imbalanced-semiprimes@a988cba584d803ae2856a0de50efb582f4f3dd6a, paper/release-20261106/en/analytic-appendix.tex, ana:W2-definition (lines 490–528). Locked formulas F038–F041 remain unchanged.

## Result

The actual previously verified f041FourierPrefix is exactly f041W2Actual for every positive natural S, with the same a,d,k,sep,H,i,y,b1,b2,t. The first rough physical gamma2 coefficient times its fixed Fourier character is multiplied by S/s1. The norm of this normalized coefficient is at most one under the original MediumAdmissible gate and S<=s1. The original signed h gates and s1 coprimality are inside f041W2Inner; qf recovery and divisibility, outer clean conditions, n1 support and the first smooth pair factorization are in f041W2Coeff. The second actual product upper cutoff and both independent smooth factorizations are retained. No class, coefficient, phase, or sum is replaced by an unrelated object. The finite exchanges reuse f041_sum_rectangle_coord and Finset.sum_comm, plus the verified actualE3_cleanGate_factor_s1 and f041FourierWeight. The finite algebra uses no new nonzero assumptions except S>0 (s1 positivity follows from its actual support).

This is an exact pre-dyadic, pre-cross-coprime W2 assembly. It is not yet the manuscript's fixed dyadic class first-Cauchy inequality. The actual tuple cardinality, dyadic decomposition with correct factorization weights, cross-coprime class count and polarization, W3/W4 and spectral estimate remain open. F041 newly closed = 0.

## Verification

Pinned Lean 4.33.0-rc1 (62eed1db4d67327ec8120be05f1a1b0847d74561), Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1. Final strict compile job ff184dbcd7b84ff8936c7b8926cd4a00 exit 0, 7.906010866s. Final audit job 090475edd27b40d695ccf5893cd4f52d exit 0, 22.125844s, peak RSS 7068069888 bytes. Both public theorems have only propext, Classical.choice, Quot.sound in their transitive axiom list. New target module independently replayed by leanchecker; Lake environment strict source check passed. All 60 preceding project dependency source/object fingerprints match; forbidden-token screen passed on the new target. A shared external goldbach local-change warning remains; this is not a claim of full external rebuild or repository-wide replay.

Source SHA256 5654b374849cfd41387b66aef40c42605fbfb0b4f9d6db10041623d776fbcfa8; Git blob 4056cceade8b29da2d2500687cf8d3894ca809d4; target object SHA256 b0133cce84b7f8e6ad02716e501fcb5be82c46a560b69370499f7c43e615a443. Exact final assembly commands and diagnostic attempts archived.

F041, F043, F050, hUpper remain open.

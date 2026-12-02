# F041 actual W2 outer support and coefficient budget audit

Base commit: 3b23835efcfb24f3cf75ecc2b3e72264f7d8f3db.
Frozen source: UyNewNas/chen-imbalanced-semiprimes@a988cba584d803ae2856a0de50efb582f4f3dd6a, paper/release-20261106/en/analytic-appendix.tex, ana:first-Cauchy and ana:W3-definition. Locked F041 remains open.

Three actual providers:
- f041W2Gate_modEq: the actual recovered signed q_f identity implies n1 congruent to n2 modulo d*|f|.
- f041W2Gate_coprime: actual clean gate implies gcd(n2*r1,n1*(s2*r2))=1 for the original arithmetic row. This is not the cardinality estimate of the manuscript's cross-coprime partition, and does not replace that partition.
- f041W2Coeff_norm_le: under original MediumAdmissible, actual n2 support and positive lower endpoints Q,R,S, with Q <= original q-prefix lower endpoint, R<=r1,r2 and S<=s2, the actual W2 coefficient from the verified W2 equality satisfies norm <= 1/(S*Q*R*(S*R)). Numerator bound is supplied by physical gamma masks, common Fourier row bound, second actual product upper cutoff and actual alpha coefficients. No extra weight assumption.

These lemmas supply the first-Cauchy prerequisites on the actual rows. The global dyadic restriction and cross-coprime class partition, their costs, outer tuple count O(U^2 R^2 S log x), and the resulting W2->W3 inequality are not claimed proved. No new full F formula is closed.

Pinned Lean 4.33.0-rc1 (62eed1db4d67327ec8120be05f1a1b0847d74561), Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1. Strict compile job d23e614d437849f8a150c11e353820bd exit 0, 9.638858795s. Audit job 46e889758a534d6ba03d68eb65128fb7 exit 0, 24.417585611s, peak RSS 7079452672 bytes. All three transitive axiom checks only propext, Classical.choice, Quot.sound; target kernel replay and strict Lake environment check passed. 61 existing project module source/object fingerprint checks passed, target forbidden-token screen passed. Shared external goldbach checkout emits local-change warning; no full external rebuild or repository-wide replay claimed.

Source SHA256 2479f739d95b6831db61d96347305d83c6cbc939385465d6e5f2a9ad5f39f05a; Git blob 2fa6099221415c928e04e4c8216301df07d0df8f; target object SHA256 fe79ad5108b6bcdcfff3916d351fb7e0ae78f7513e98a655edf9a0c8a9aec4cf.

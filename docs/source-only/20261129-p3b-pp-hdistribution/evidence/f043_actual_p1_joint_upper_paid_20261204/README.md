# F043: original P1-masked joint upper source, AP and centre paid

Baseline: `67c048e917d348b4eb74679af3107a3a75dc7ce2`.
Frozen 1106: eq:current-PP, coef:prime-product-insertion,
lem:current-sharp-prime, joint U10/U11 ordinary and switched count.
This is a direct consumer integration, not a new analytic estimate.

Root:
`ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_p1_original_joint_upper_paid`.

Reuse the accepted full-modulus P1-masked smooth singleton PP
`eventually_actual_p1_signed_smooth_singleton_PP` at log order 3.
Use the same original `jointPresievedSigma` and `jointSupport`
in `eventually_joint_highAP_sub_smoothSingleton_logAccuracy`
at cutoff zero. The actual coefficient vanishes on nonpositive
moduli by `actual_joint_arithmetic_support`; hence filtering
by positivity changes neither the sharp AP sum nor the smooth
discrepancy. The original jointAP is bounded by (C+D)N/log^3 N.
Use the existing `p5z_eventually_logCube_le_singularNormalization`
to pay half the arbitrary reserve. The existing
`eventually_original_joint_upper_centre_paid` pays the other
half. The literal ALL16 presieved density and switched fallback
remain on the RHS, with no residual signed AP term.

This avoids identifying independently existential BV cutoffs.
No modification to the coefficient, original P1 mask, fallback,
sieve density, phase targets, or other branches. The root retains
the existing ClassicalInputs and all actual parameter restrictions.
It supplies this exact P1-masked joint count, not the complete
general F043, the general unpaired U10/U11 family, the F084/F086
same-Q moving-cutoff lower coefficient, or hLower. No claim of
terminal F086 closure. The non-Brun-eligible Medium complement of
Full87 still requires real mathematics. Zero new frozen formula
closures; zero new numerical certificates.

Verification (Lean 4.33.0-rc1, Mathlib
e4c91783ca8e6a7c693ae624ade32fd22d4e43c1):
- P2 task 9bdab0fd0f634cc7a5cbd9c1342b60f6 exit 0,
  23.349935817997903 seconds, peak RSS 7151357952 bytes.
- strict lean -j1 -DwarningAsError=true -o
  lib/ImbalancedChen/P3BActualP1JointUpperPaid.olean
  ImbalancedChen/P3BActualP1JointUpperPaid.lean
- strict named axiom audit; independent
  leanchecker --verbose ImbalancedChen.P3BActualP1JointUpperPaid.
- root axioms: propext, Classical.choice, Quot.sound.
- SHA256 source:
  8f27307a91751b2716292523493c7e4a03f3db0d556ed326aab9cda75ef23de6
- SHA256 olean:
  bdd4fe81bde4e07e83294206b95dfbb2c17b63416c2a4e967c35ee3867658078
- first attempt cf8ff6f4698f406e9418056cf683a115 failed on triangle
  inequality tactic; corrected with unchanged mathematical statement.
- no full CI or final declaration DAG audit. No large cache archive
  produced this round; new object 270 KiB retained in the isolated
  overlay. GitHub Release worker authentication unavailable, free
  disk about 387 MiB. No existing cached object deleted.

# F086: exact common-carrier log-gate disintegration of the retained moving AP

B baseline: `c95200dc01ac1b1d06b59f834a221a4f024008a2`; C remote inspected:
`de0092f8bf690f86bb6cd4a1bf38bda960ae6845`.
Phase I shared F043/F086 supplier; original moving cutoff, sign-sensitive
common-beta attachment and original retained Gamma7/Gamma8 masks.
No edits to A or C or changes to numerical/formula policy.

Roots:
- ImbalancedChen.P5Z.U1011OriginalSameQSeed.retained_moving_roughWeight_logGate
- ImbalancedChen.P5Z.U1011OriginalSameQSeed.seedRetainedMovingPresievedAPPart_common_log_carrier

For the actual m=b*r1*r2 and R=Q/m, move the rough part onto
roughSupport N N w N, independent of the marked tuple. The original
rough cutoff z=min(r1,sqrt R) is exactly log p<log r1 and
2 log p<log Q-log m for each prime factor p of a common-carrier
divisor. The original strict total-product test and every odd-prefix
upper Rosser cubic test are exactly the corresponding log inequalities.
No full-square condition is substituted for the upper Rosser coefficient
gate. The common rough carrier is squarefree and retains the actual
prime exclusion and presieve lower cutoff. The coefficient is exactly
the rank sign times its original beta choice when the gates hold,
and zero otherwise.

Reuse ordinary_rough_coefficient, ordinary_rough_support_subset,
sum_actualSmallRoughRho_mul_eq_on_common_carrier, sum_smallRoughRho_mul
and actualSmallRosserSupport_smallPrimeSupportedAt / roughSupport_rough.
The exact actual APPart sum is thereby disintegrated into independent
small/rough carriers and a rank-dependent signAttachedCoefficient,
with the literal retained-pair complement, strict log gates and keep
predicate on the full physical modulus m*(e*d). Includes the long
part by specializing keep to the existing BV cutoff. No replacement
of the actual feedback mask, no assertion of arbitrary-mask tensor
constancy or signed distribution bound. No omitted zero rows.

Remaining: specialize the actual geometric parent deletion mask,
separate retained moving-pair membership and rough log gates on fine
boxes, handle crossing walls with a paid bound, bound uniform ranks
and complete the fixed-group F041 tensor application. P2 previously
accepted numeric grouping roots and the P3 actual moving consumer
have not yet been imported together; no full tensor closure claimed.
F043 balanced complement and F086 terminal signed AP remain OPEN.
No complete formula/Phase I root closure or numerical coverage.

Verification: P3 isolated overlay
/workspace/scratch/line-b-f086-common-log-carrier-20261204-UVxueF
with prior actual moving fine endpoint overlay; Lean 4.33.0-rc1,
Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1.
Task 9497d5ebf99c464592a7dbd120619198, exit 0, runtime 40.225s.
Strict targeted lean -j1 -DwarningAsError=true -o
lib/ImbalancedChen/P3BActualRetainedMovingLogCarrier.olean
ImbalancedChen/P3BActualRetainedMovingLogCarrier.lean
followed by strict named axiom audit and independent
leanchecker --verbose ImbalancedChen.P3BActualRetainedMovingLogCarrier.
Both audited roots depend only on propext, Classical.choice, Quot.sound.
Source SHA256 5163993548af0ebb4178d1b1cd73f1955fe7ab96995c82214c7b9786b552cef6
Object SHA256 d493d2ccfc39e1cf11414d8afbc0e4c92eba95d61f140e72e56995e1d1fb474a
Earlier diagnostics: tight comparison notation, namespace lookup,
dependent if rewrite and exact prefix sum normalization. Repaired without
changing the target estimate or underlying coefficient. No full CI or
terminal DAG audit. New object about 380 KiB retained in local overlay.
Release authentication unavailable; no durable remote cache claim.

# F041: retain the height-dependent subpower of the cited regular large sieve

Baseline: `93df2ef12d0b1f915f403baaa25abefed48b9640`. Branch: `codex/line-b-m001-actual-s1-20261201`.

The frozen manuscript's ana:regular-large-sieve has a factor
(z L T)^delta. The previously verified regular height-summation
specialization assumed a bound uniform in T apart from T^2+u.
That statement is retained unchanged, but cannot consume the cited
input without treating T^delta on the infinite tail.

The new general theorem regular_R1_integrable_subpower takes
0 <= delta <= 1/4. The fourfold shells charge the upper endpoint
((4^(j+1))*K)^delta. Since 4^delta <= 3/2, their tail ratios are
bounded by 3/4 and 3/8. The original low region and positive-measure
exhaustion remain in use. The resulting absolute integral bound has
constant 1540 and a factor K^delta, K=max(1,2Y0), multiplying the
original log/scale and two quadratic masses.

The actual continuous packet theorem
f041ActualCoprimePacket_regular_continuous_subpower consumes this
general theorem with the original printed R rows, common m interval,
signed packet coefficient, physical Y0 and dt/pi. Both (z L V)^delta
and (z P V)^delta are explicit; the actual coefficient norm identity
and common-block cardinality bound are reused. No new arithmetic
coefficient, spectral measure or external spectral theorem is introduced.

Verification: Lean 4.33.0-rc1, Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1.
Strict warningAsError compilation of the height module:
task 11d56b2b4a164a0e95d4e2e306b485a1, exit 0, 11.164386831 s.
Strict compilation of the actual module and named root axiom audits:
task 98a5ff25947c4c2eb9a44bec0c9eee26, both PASS. The combined job
then failed at the first kernel invocation because it was run from the
wrong source working directory. Independent target replays in the
respective source working directories: task 494b4d07f26c411c90d13168d173b802,
exit 0, 29.578345091 s. Both modules PASS.
Both named roots depend only on propext, Classical.choice, Quot.sound.
The final actual compile/audit job peak RSS was 6723817472 bytes;
the successful replay job peak RSS was 6090211328 bytes.

Source identities:
- Part3RegularSubpowerHeightSum.lean
  Git blob 04876138d52077160f28e0057f5b041cbc2deef9
  SHA256 f7228552470636b0b363fd2ae1599322810d0d51ca711cdbe55e40611e3d51e4
  object SHA256 7eb5b1e37816f2a141c7b4c9ecdc205100f10333e1bb7b59d15c77abf03e14f3
- P3BM001ActualSquareE2W4RegularContinuousSubpower.lean
  Git blob b5e3ab333d359d8d296e4a13716e3b627870ec42
  SHA256 23a08bcf72c95972accf459790f183f11e0863f5189a069e14ac33b59102e3f4
  object SHA256 45aafc9b64ff50d5c1f77614f2755abc0c64ec62594054133398d1c578208eec

Pinned compiled imports reused; no fresh whole-DAG rebuild. Initial
elaboration errors and the kernel invocation path issue were corrected.
The existing source statements and objects remain unchanged.
The classical cumulative bounds, local L2/measurability and Bessel
bounds remain explicit premises. Uniform absorption of the resulting
finite-scale losses, external applicability including integer support
endpoints, identification with the full geometric return, remaining
regular and exceptional components, and (24) assembly remain open.
No F041, F043 or hUpper closure is claimed.

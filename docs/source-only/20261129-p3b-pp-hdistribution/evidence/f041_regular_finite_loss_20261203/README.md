# F041: finite-scale loss payment on the actual rectangular W4 carrier

Baseline: `eb52e4b606dd5b4ba0cf2c10ea4d3073c843ad2a`. Branch: `codex/line-b-m001-actual-s1-20261201`.

This step consumes the finite-scale loss that remains after
regular_R1_integrable_subpower and the continuous actual packet subpower
estimate. It does not change the frozen spectral formula. For fixed
kappa >= 0 and epsilon > 0 set M=kappa+120 and
delta=min(1/4,epsilon/(44*M)). The choice is independent of the atom,
the occupied rectangular W4 block, the frequency block and the level.

The root f041ActualRegularFiniteLoss_rectangular proves, on the actual
admissible atom, rectangular occupied W4 owner, nonempty common Poisson
block with 0<=eta<=1, and nonzero beta witness q in the actual signed
dyadic carrier, that

K0^(2*delta) * (z*L)^delta * (z*P)^delta *
  (1+abs(log Y0))^2 <= (1+28*M/epsilon)^2 * x^epsilon,

where x=a.scale, z=q.2, L=Y/nu, K0=max(1,2*Y0), and Y0 is
the original spectralScale. The proof uses the actual rectangular
image scale cap, the spacing/height cutoff, the occupied Poisson
frequency scale and source_output_bounds for a nonzero coefficient.
The logarithmic bound is two-sided; the possible small Y0 is covered
as well as large Y0. No nonzero-coefficient premise is imposed on
zero rows. The scalar result is private and local to the actual root.

This is an arithmetic/analytic cost payment, not a proof of the
classical spectral input, full regular spectral return, or F041.
Connecting the paid loss to the complete component estimates,
verifying applicability of their external inputs, summing levels and
packets, and completing the exceptional contribution and (24) remain
open. F043 and hUpper remain open. No existing accepted declaration is
changed, and no new axiom or placeholder is used.

Lean 4.33.0-rc1; pinned Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1.
Isolated worker /workspace/line-b-f041-finite-loss-20261203-8fxArw.
Strict compile:
```sh
lean -j1 -DwarningAsError=true -o lib/ImbalancedChen/P3BM001ActualSquareE2W4RegularFiniteLoss.olean ImbalancedChen/P3BM001ActualSquareE2W4RegularFiniteLoss.lean
```
Task 622efe489ce1481fa7a342afe89c9210, exit 0, 34.420952173 s,
peak RSS 6794526720 bytes. Initial attempt had elaboration errors in
real-power, positivity, and arithmetic steps; these were corrected.
Named root axiom audit and independent
`leanchecker --verbose ImbalancedChen.P3BM001ActualSquareE2W4RegularFiniteLoss`:
task 4b56ab317b0b4f05aa7cb55fa81516e3, exit 0, 38.203875576 s.
Root axioms: propext, Classical.choice, Quot.sound.
Source SHA256: f2dffd827c3ece9ee35958873316ed81951240f128cfe4d575687debc62a690d.
Object SHA256: e0e1181634ad1fdb2007c59792990d8a4e76b4d541a206d6c3dabc6608abb42c.
Source Git blob: a3dfcd505aad315dd426a5493aec3fe5253d0bb9.
Reused pinned compiled imports; no fresh full transitive rebuild.

# F041: regular continuous level return on the actual coprime packet

Baseline: `06dff5389bfb05f7d484384b9d1c6621d94f65ff`. Branch: `codex/line-b-m001-actual-s1-20261201`.
Frozen manuscript: ana:spectral-polynomial, first regular term of (24).

The theorem f041ActualRegularContinuous_level_return directly consumes
f041ActualCoprimePacket_regular_continuous_subpower and
f041ActualRegularFiniteLoss_rectangular. For each fixed positive nu,
the level carrier is the actual image of the signed beta carrier.
The original printed Eisenstein rows, common signed phase, physical
Bessel transform, and counting measure times dt/pi are unchanged.
For each level the two cited cumulative inequalities, local L2,
measurability and Bessel bounds are explicit inputs; the previously
proved fixed-level estimate is invoked, not assumed. The actual
nonzero beta witness pays the finite-scale loss; zero-mass levels
give zero by the same proved estimate.

The level mass partition is exact and the level count is <=2Z.
The level Cauchy inequality followed by the original physical
C*sqrt Z normalization gives the squared regular continuous reduced
packet bound

(C*sqrt Z * sum_z integral_abs_z)^2 <=
  2*256^2*1540^2*Ctest^2*KN*KM*(1+28*M/epsilon)^2*x^epsilon
  * P0 * (L+Z+T0)*(P+Z+T0)*Bnu^2,

where M=kappa+120, delta=min(1/4,epsilon/(44*M)), L=Y/nu,
T0=A*P*Y/C^2, P0=P*C^4*Z/(A*P*Y+C^2*Z).
All levels in the actual carrier, including zero mass, are covered.
The scalar physical scale comparison is private to this module.

This is not the complete regular spectrum or the full geometric
return. The actual ABL packet transfer (including its multiplier),
the applicability of the external cumulative/transform inputs,
the Maass and holomorphic components, the exceptional contribution,
the packet and Fourier summations, and complete (24) remain open.
No F041, F043, hUpper or main theorem closure is claimed. No existing
accepted declaration changed. No new axioms or placeholders.

Lean 4.33.0-rc1; Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1.
Strict compilation, named root axiom audit and independent target
leanchecker: task 44bfcd74406c4c8d907594f5647e1b44, exit 0,
75.10887815 s, peak RSS 6837542912 bytes.
Commands:
```sh
lean -j1 -DwarningAsError=true -o lib/ImbalancedChen/P3BM001ActualSquareE2W4RegularLevelReturn.olean ImbalancedChen/P3BM001ActualSquareE2W4RegularLevelReturn.lean
leanchecker --verbose ImbalancedChen.P3BM001ActualSquareE2W4RegularLevelReturn
```
Root axioms: propext, Classical.choice, Quot.sound.
Source SHA256 74e9801bd4deee0ac8dcb7b9018a11dcec19c6129d92d44bd342f70a1b39c8de.
Object SHA256 07149c80017fe9a66a80dc584b8756a9b3e5c54a2df083266e2da6015a00319f.
Source Git blob 7bc8d7f6454140f4929ef372f56322d44da0ec85.
Initial attempt hit a deterministic elaboration timeout at gcongr;
explicit multiplication monotonicity fixed it. Finset coercion and
unused local-name lint were repaired. Pinned compiled imports reused;
no fresh full transitive rebuild.

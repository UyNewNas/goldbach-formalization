# F041: exceptional packet return to the two terms of (24)

Baseline: `b80bc85791fa9903b8b6ea321d5460ebc1a86af2`. Branch: `codex/line-b-m001-actual-s1-20261201`.
Frozen manuscript: ana:spectral-polynomial and ana:exceptional-fixed,
ana:exceptional-average. The target is the shared original F041,
including Phase I b=3/4.

Root: `ImbalancedChen.Part3.M001.f041ActualExceptional_packet_return`.
It uses the original actual signed beta fibre, the original signed mark,
the period-64 phases and common Poisson block, the fixed-level weighted
A bound after ABL transfer and the common full-block J bound on both
classical level windows. A finite spectral family, its Fourier arrays
and its Bessel multipliers remain explicit input data. It does not
construct or certify the classical spectral family. In particular,
the combined fixed-level A/ABL estimate of the unreduced marked row
remains an unresolved applicability obligation; it is not asserted
as a theorem or replaced with a common oldform eigenvalue.

Directly reused: commonBlock_plateau_tauEnergy_le,
weight_ratio_le, inverse_scale_ratio_divisor, packet_power_cancellation,
spectralScale_sq, and the original ordinary24 polynomial. The
n-side weight X0^tau is retained, the m-side weight is
(1+X/sqrt X0)^(2*tau), with X0=1+Z/L and X=1/Y0.
Cauchy and the actual beta level fibres pay the two weighted norms.
The exceptional improvement cancels the A*nu power only in the
improved term. The final bound is
256*Ctest^2*KN*KM*(1+abs(log Y0))^2*(2+log(period j))^2
*P0*(ordinary24 + (C^2*Z)^theta*(Y+Z)^(1-theta)*(P+Z)^(1-2*theta))
*Bnu^2, theta=7/32, for the supplied finite exceptional family.
The ordinary term is retained; no extra exponent improvement claimed.

Remaining: actual spectral-family and transform instantiation, the
combined A/ABL input and applicability of J, geometric trace identity,
uniform loss and packet-count absorption and summation over nu and
Fourier modes, regular discrete components, and complete (24).
F041, F043 and hUpper remain OPEN. No full transitive rebuild.

Pinned Lean 4.33.0-rc1 / Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1.
Strict recompile of existing unchanged suppliers
Part3ExceptionalWeightExtension and Part3ExceptionalWeightGeometry:
task 2c785f6f01e1447ab511eb65f036a7da, exit 0, 48.471708657 s.
Their Git blobs match 3d187ff52e47eafebe9d74302a01f67948232c5c
and ffe0b0e4b2d1bb50b81cfaa64464e8a8f44d9dd0 respectively.
Strict compile of new target: task 85e48d9a4ec84baaa3131a13cf62a987,
exit 0, 26.397785059 s, peak RSS 6732742656 bytes.
Command:
```sh
lean -j1 -DwarningAsError=true -o lib/ImbalancedChen/P3BM001ActualSquareE2W4ExceptionalReturn.olean ImbalancedChen/P3BM001ActualSquareE2W4ExceptionalReturn.lean
```
Named root axiom audit and independent leanchecker replay of all three
modules: task 523960e958d745048464c1bac8886a4e, exit 0,
96.263970206 s. Root axioms: propext, Classical.choice, Quot.sound.
Initial elaboration and lint issues were corrected without changing
the target scope. Reused pinned compiled dependencies.
New source Git blob 5ba958d9206ffd4f5a961902879cb042e125597f.
Source SHA256 6a8b714839d2cae835d45ab5d07054f2e73ec79d893eb5f77f82de3bc867fbcb.
Object SHA256 623e137fa12fe88f1805dc3137d5f67b7422655fc830b3c7e810f83322bc0ac7.

# F041: original marked regular fixed-level estimate from ABL and the large sieve

Baseline: `c3eca4431655dbecb2b9705529b54daac510cee6`. Branch: `codex/line-b-m001-actual-s1-20261201`.
Phase I shared F041; frozen 1106 analytic appendix,
ana:packet-coefficient, ana:regular-norm, ana:regular-large-sieve,
ana:spectral-polynomial.

Root: `ImbalancedChen.Part3.M001.f041ActualMarkedRegular_fixed_level_of_ABL_LS`.

This applies the manuscript's separate classical regular-spectrum inputs
to the literal marked signed beta row. The two cusps, the common
frequency interval, the signed phase and the exact original coefficients
remain unchanged. The injective quotient-index transport is justified
by f041ActualBeta_signedPacketNormalization and retains the coefficient
mass. The reduced n interval is placed in (Lc,2Lc], Lc=ceil(L)-1/2,
and the m interval in (Pc,2Pc], Pc=P-1/2, so the endpoints n=1 or m=1
are allowed. For a nonempty fibre, Lc<=2L; the finite factor 4 pays
the endpoint shift in the cumulative sieve. Empty fibres have zero
row. The original marked row is bounded via the same positive regular
spectral measure using ABL comparison at the physical mark
sgn*|a|*nu*n and separate regular large sieves for the two cusps.
The already verified regular_R1_integrable_subpower then yields the
fixed-level absolute spectral integral bound, retaining the squared
packet loss (|a|*nu)^(7/32), height loss, actual mass, and test cost.
No new external theorem or independent spectral framework is asserted.

The supplied measure and rows must be those of the compatible full
regular spectrum (Maass, holomorphic and continuous, with the original
component measures); the theorem does not identify an arbitrary measure
as that spectrum. ABL 3.1/3.2/(3.3), Drappeau Prop 4.7 / Pascadi Lemma H,
Bessel test estimates and the local integrability premises are explicit.
The geometric Kuznetsov identity, complete spectral measure applicability,
uniform constants and actual level aggregation are still required.
This is a necessary conditional estimate, not closure of F041/F043/hUpper.
No full CI or final DAG audit was run.

Verification: Lean 4.33.0-rc1 / Mathlib
e4c91783ca8e6a7c693ae624ade32fd22d4e43c1.
P2 task 6a0615f29a2f430bbfc36f3391e744aa exit 0,
99.76102164199983 s, peak RSS 6787117056 bytes.
Strict build, named axiom audit and independent leanchecker replay:
```sh
lean -j1 -DwarningAsError=true -o lib/ImbalancedChen/P3BM001ActualSquareE2W4MarkedRegular.olean ImbalancedChen/P3BM001ActualSquareE2W4MarkedRegular.lean
lean -j1 -DwarningAsError=true Audit.lean
leanchecker --verbose ImbalancedChen.P3BM001ActualSquareE2W4MarkedRegular
```
Root axioms: propext, Classical.choice, Quot.sound.
Source SHA-256:
`e97f35302b0e22c9c3a85759d2e145c362799e65ac30a3e36eb6719909237bbb`.
First two attempts failed on the endpoint inequality tactic syntax,
coercions and addition ordering; fixed without changing the statement.

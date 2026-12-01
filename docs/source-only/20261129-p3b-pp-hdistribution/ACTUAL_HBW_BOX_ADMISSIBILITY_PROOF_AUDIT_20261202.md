# Actual HB–W row-4 half-open modulus box licence

`actualHBRow4_halfOpen_admissible_or_zero` applies the established occupied row-4 W licence to the actual first-medium Heath–Brown row. Its modulus fields are the three original W coefficients, including the rank-dependent Rosser attachment in group three, and the original half-open modulus owner. The selected signed alpha, real cutoff, complementary owner, convolution scale and signed residue come from the exact `Row.atom`.

The actual HB nonmodulus theorem supplies the source interval and coefficient bounds with divisor order 11. Its displayed moving-residue estimate implies `x ≤ (2048 * exp width) * N`. The half-open owner supplies each `1 ≤ Qᵢ`. The original row-4 witness then licenses the unmasked active box, and its original owner masks produce `d.signedError = 0 ∨ MediumAdmissible 11 (zeta/2000) kap c0 d`.

After taking the larger target threshold, the same resulting box is in scope of `actualHBRow_uniformAuxiliarySW_on_boxes` with divisor order one. Its application and the physical licence use the same three W coefficient functions. The scope is the actual extended third compact W row-4 branch under its listed witness and mesh gates.

[Lean source](ImbalancedChen/P3BM001ActualHBWBoxAdmissibility.lean)

## Verification

P1 job `job_6e4409d703804c58a4f56b1fa162351b` exited 0 in 597.529 seconds on pinned Lean `4.33.0-rc1`. It rebuilt 92 required HB dependencies in isolated tmpfs. The originally published W-local and W-admissibility providers were rebuilt first from SHA-guarded source, since an earlier archived W object lacked the current active-box declaration.

The final target passed `lean -j2 -M16000 -DwarningAsError=true`, `#print axioms`, independent `leanchecker` replay, and a focused `lake env` invocation. Its only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The old provider modules emitted their existing linter warnings.

- Source SHA-256 `e919c21991824a3155b4a3e74500630957c9f97d93808181b85dfdbd4289f149`
- Object SHA-256 `4a73e828d644f411ec78b0f8fd1345cf4ad3623a80eec50ed9b1dd9348f15f2c`
- W-local provider source SHA-256 `c199090ffb4a0417138bf5cf5fd71c6878e999bb8511e1ce3899f1c547e08bca`
- W admissibility provider source SHA-256 `a19f93ba1937bd80ec55eddaefc0a1fcda6eacfaa1c46418cae07e8e18fe47c5`

The optional provider archive measured 13,095,985 bytes and exceeded its 12 MiB cap. The job left the proof objects in task-local scratch.

# F041 prescribed spatial probe budget

The original scaled `pattern` and `rightPattern` are supported in the unit-width compact rectangle with heights `[T⁻¹,T]` and `T = probeHeightConstant m * exp |i|`. The determinant-one Möbius height formula and the two row bounds place the four integral entries of each compact transporter in the box `[-⌈4T³⌉,⌈4T³⌉]⁴`. The actual effective quotient transporter theorem gives a uniform count of at most `(2⌈4T³⌉+1)⁴`.

The original half-open strip trace has a pointwise bound of `11⁴ (probeHeightConstant m)¹² / √|m| * exp(12|i|)`. The already verified cusp-one Fricke identity preserves this bound on the same measured quotient, including the unit-norm Fourier phase. Taking the spatial L² norm gives the same exponential rate for the original probes at infinity and cusp one. The original `absolute_centers` theorem allows the weight exponent 12 used for the finite packet argument.

The two modules compiled with Lean `v4.33.0-rc1` and the pinned Mathlib commit. Both independently passed `leanchecker`. The ten audited theorem roots use only `propext`, `Classical.choice`, and `Quot.sound`. The type and proof-value graph covers 361 project declarations in 44 modules.

This package proves the spatial probe budget used by `marked_trace_class`. The F041 spectral estimate and its regular and exceptional loss bounds remain open.

# F043: pay Brun-eligible actual block pairs before the Medium remainder

Baseline `0e654779cc649fde030645dd8756864faf1e73ed`; phase I shared original F043, manuscript
`coef:core-summed`, `coef:two-rough-error`, `eq:current-PP`.
The original no-medium branch was sufficient but not necessary for
the already accepted two-integer Brun estimate.

`P3BActualBrunEligibleRetainedModes.brunEligible` requires an actual
non-unit one/logarithm role in each of the two original HB block
lists, and the product of the remaining lower endpoints at most
N^(1/25). This is a sufficient local test, not a global new
assumption. The original coefficient and complete modulus carrier
are preserved. The accepted short-mass bound costs 9(1+log N)^10;
the fixed N^(1/100) reserve pays it and reaches the existing
N^(1/20) budget. Reuse the actual two-long convolution identity,
joint mass bound, roughness budget and
`eventually_twoLongJointSignedError_logAccuracy`.
The result is the original retained-mode logarithmic saving for
moduli up to N^(3/5), without requiring firstMedium=none.

The actual `P3BActualTaggedSmoothRemainder` consumer now tests this
case before the previous Medium/no-Medium split. The new
`eventually_tagged_smooth_error_le_brun_remainder` requires a
bound on the unchanged `modeRemainder` only for rows failing
`brunEligible`; it returns the original smooth estimate
D N/(log N)^P + C (log N)^14 R. The old public
`eventually_tagged_smooth_error_le_remainder` statement and all
existing coefficient, density and modeRemainder definitions are
preserved; its proof invokes the weaker-premise theorem.
The direct existing dependent P3BActualTaggedRemainderCeiling
was rebuilt from the exact unchanged source.

This discharges the indicated rows by an original manuscript
estimate, not by a new external theorem. It does not assert
all actual Medium rows pass the test, or give a numerical
count of additional covered rows. Non-Brun-eligible Medium
rows and their non-paid tagged complement remain open, in
particular the high-modulus Full87 obstruction; complete
F043/F084/F086/hUpper are not closed. No coefficient or
cross-line policy change. No new finite numeric certificates.
No full project CI or final terminal DAG validation.

Verification: Lean 4.33.0-rc1, Mathlib
e4c91783ca8e6a7c693ae624ade32fd22d4e43c1.
P2 targeted strict compilation and independent leanchecker
replay:
- BrunEligibleRetainedModes: task 6d2ec009cf884e859cd7056214a1e0aa,
  exit 0, 27.170882706006523 seconds, peak 6931042304 bytes.
  SHA256 source f0cf7e411aec744c293e2f097298100dbdaddbec18f4b0af302afe0bf9136111,
  object 990454ab3370f1d0e05b4ce56fdc86bbebb0521155b35240f0a8dacb927d004a.
- TaggedSmoothRemainder: task ac015d81eebc47d98f8912165bb613e1,
  exit 0, 43.965111886005616 seconds, peak 7263055872 bytes.
  SHA256 source 3b8553c435ab3221f86af7d89c68bb2b082b85f6f9a933cc348b929217e9c968,
  object a8fb7e13f0c103cb2e01b1fbb7b286d83b4e0ece07968ca2fef12b61edc5f786.
- Unchanged TaggedRemainderCeiling: task 55513f9c0dc9446393db619fe302ef50,
  exit 0, 22.369293458992615 seconds, peak 7184834560 bytes.
  Original source Git blob c00372054f4026b162db402433278b71b6bff2d5.
- Commands: lean -j1 -DwarningAsError=true -o lib/ImbalancedChen/<module>.olean
  ImbalancedChen/<module>.lean; strict named axiom audit for edited roots;
  leanchecker --verbose ImbalancedChen.<module>.
- Named roots depend only on propext, Classical.choice, Quot.sound.
  First candidate failed due to ambiguity of an existing scalar lemma
  and natural/real power cast; fixed with unchanged statement.
- Source and objects retained in local overlays. GitHub Release
  archival unavailable: worker gh auth status is unavailable, and
  connected GitHub actions expose no release upload. No large
  cache copy or restoration claimed.

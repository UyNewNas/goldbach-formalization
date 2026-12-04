# F043: original one-long Brun estimate on occupied paired block rows

Baseline `c0cd0861cc90ae3dbdc4e28c8e58621d9047e3d0`; phase I shared F043, frozen 1106
`coef:one-core`, `coef:one-rough-error`, `eq:current-PP`.

The new oneBrunEligible test selects an actual one/logarithm role
in either original HB group. The product of all other lower
endpoints is at most N^(1/3). This is only a sufficient local
criterion for the existing one-long estimate. No change to the
physical coefficient, original moduli, cutoff or sieve density.
The other selected slot is compressed together with the actual
complementary coefficient by finiteProductMass; equal products
are added, not discarded. The original two Mellin phases and exact
coprime mean remain in the identity.

Reuse the verified actual two-slot rectangular representation,
selected_shortPair_mass_le, occupied_shortPair_joint_mass_le,
the original chart roughness budget, and the existing
eventually_modulated_oneLong. The short mass is paid by
N^(1/3+1/60)=N^(7/20), the modulus mass by N^(3/5),
and their product is at most N^(19/20). The exact weighted
totient mean costs only a fixed logarithmic power. The one-long
estimate applies in both group directions. The original role
normalization and phase losses are restored.

Root:
P3BActualOneBrunRetainedModes.eventually_occupied_oneBrunEligible_retainedMode_logAccuracy_of_modulus_support.

The actual smooth consumer now uses
P3BActualTaggedSmoothRemainder.eventually_tagged_smooth_error_le_one_or_two_brun_remainder.
Only rows failing BOTH the existing two-Brun and the new one-Brun
test require a bound on the unchanged modeRemainder. Both previous
public remainder interfaces are retained as direct consequences;
the final signed PP estimate and log^14 remainder payment are
unchanged. The direct unchanged dependent TaggedRemainderCeiling
was rebuilt and independently replayed.

This is a necessary consumer integration using an existing
manuscript branch, not a new distribution theorem or a proof
that every occupied row satisfies either test. New numerical
coverage is not claimed. The non-Brun-eligible Medium remainder,
the Full87 long-modulus obstruction, F084/F086 interfaces, full
F043 and hUpper remain open. No phase II or coefficient changes.

Verification (Lean 4.33.0-rc1, Mathlib
e4c91783ca8e6a7c693ae624ade32fd22d4e43c1):
- OneBrunRetainedModes: task 8e20f63e357143388c5c7d58c90af8fa,
  exit 0, 46.15261761500733 seconds, peak 7037579264 bytes.
  Source SHA256 e38c3865b802515e027040f1cf6a80620994059bbebcbc738a2e74a57e5e82c4;
  object SHA256 abf230560a26fbab91cf854742b6e33ff5b2e26d8678cf9b99a9dee5a1ad6a69.
- TaggedSmoothRemainder: task 4e9c1f19c1c44af884936d7ce4bf8d7d,
  exit 0, 46.47364254697459 seconds, peak 7278452736 bytes.
  Source SHA256 fd074190d92a8b32d6912f1ab708af9c15f94094b3c8f74d195dfa71a6d35841;
  object SHA256 514be4d777ab981164db4b3b493a55a6d8de70dc4736f39713e8ae47e4eec68e.
- Unchanged TaggedRemainderCeiling: task 3f82e3f00a9a4d59aad8102c527a19f5,
  exit 0, 20.762551146995975 seconds, peak 7182356480 bytes.
  Exact source Git blob c00372054f4026b162db402433278b71b6bff2d5.
- Strict targeted lean -j1 -DwarningAsError=true -o and independent
  leanchecker --verbose for all three modules. Named edited roots
  depend only on propext, Classical.choice, Quot.sound.
  Initial two compile attempts corrected sum reordering,
  dyadic dependent cases, notation, redundant tactic and argument
  name, with no mathematical statement change.
- No whole-project build or final declaration DAG audit. No large
  compilation cache archived: worker gh release authentication
  unavailable; accepted objects remain locally in isolated overlays.
  Workspace free space approximately 390 MiB.

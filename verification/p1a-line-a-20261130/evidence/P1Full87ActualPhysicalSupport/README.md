# Actual Full87 support: verification scope

Base: `46e1b27eb7f9c3803a1af57ff28054364425c8b5`.
Source: `verification/p1a-line-a-20261130/sources/ImbalancedChen/P1Full87ActualPhysicalSupport.lean`.

The new supplier bounds the actual saved-sixth / finite-eighth policy used by
`P1Full87ActualPhysicalGain.exists_positive_presieve_source_gain`. It preserves
`actualSaved`, the original eleven and nineteen sixth actions, the original
source-owner read, and either above-mu fallback flag.

For `0 <= d.e` and `2 <= N`, every retained rough modulus is strictly below
`N^(299/500)`. If the same sign-sensitive small/rough coefficient is nonzero
and `L <= N^epsilon`, its modulus is strictly below `N^(299/500 + epsilon)`.
The manuscript's `N^(599/1000)` ceiling follows when `epsilon <= 1/1000`.
Keeping epsilon explicit exposes the remaining support reserve for later
endpoint enlargement.

## Source derivation

Frozen manuscript: `UyNewNas/chen-imbalanced-semiprimes` at
`b09e5791235ea2249ebc100db9d728251b276efa`.

- `paper/release-20261106/en/coefficient-appendix.tex`: complete carrier
  Theta=299/500, high-rank cap=153/256; parameter order and theta-star=599/1000.
- `paper/release-20261106/en/sieve-appendix.tex`, `sv:finite-realization`:
  sign-sensitive beta attachment and unique small/rough product; support
  inflation reserve.

The proof bounds the actual fifth seed, literal saved sixth endpoint, eleven
licensed endpoints, and chronological nineteen later endpoints. Actual eighth
reads have a genuine original source owner, giving the finite cap ceiling.
It then transfers the exact retained-selection representation to ordinary
Rosser support and uses `actualSmallRoughRho_ne_zero_factors`.

## Deliberate acceptance boundary

This is a support supplier for the coefficient already appearing in the
physical-gain comparison. It does not identify it with the final tagged
box-compiled coefficient, establish selected-complement factorization or
signed prime-product distribution, or supply G19's numerical floor.
The ideal/finite fallback flag does not mean all sixth levels have already
been compiled into one finite alphabet.

New locked manuscript formulas closed by this supplier: **0**.
F032/G19, the final boxed-coefficient obligations, and F037/All22 remain
separate obligations.

Compilation, independent replay, axiom audit, input object hashes, and the
precise accepted source hash are recorded in `VALIDATION_RESULTS.json`.
No fresh whole-branch build is claimed.

## Accepted verification

The three modules listed in the receipt were freshly compiled with the pinned
Lean 4.33.0-rc1 toolchain and independently replayed with `leanchecker`:
`P5ActualCommonRefinedRange`, `P1Full87ActualFiniteEighth`, and this new module.
The four new public declarations and all twenty existing declarations in the
repaired P5 dependency passed transitive axiom audit using only `propext`,
`Classical.choice`, and `Quot.sound`. Full module replay also covers the two
private helper proofs. The P5 theorem statements were not changed; its
elaboration fixes are dependency repair and are not twenty new results.

Other imports were reused from the pinned project object context. The receipt
records the effective direct import hashes, including the freshly rebuilt
objects. `RUN_CONTEXT.json` records the accepted job and unsuccessful setup
attempts. `OwnedAudit.lean` reproduces the declaration audit.

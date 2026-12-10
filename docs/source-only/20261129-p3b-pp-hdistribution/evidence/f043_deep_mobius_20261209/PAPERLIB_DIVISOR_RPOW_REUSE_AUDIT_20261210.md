# F043 — PaperLib divisor-function supplier reuse audit (source-only)

Active target: S1 b=3/4 hUpper, original frozen F043 remains unchanged. Actual local consumer: MIDDLE_FREQUENCY_MODULUS_RECIPROCITY_PAYMENT_20261210.md, sections 2–4, fixed original .12 occupied row and .5977–.5978 modulus band. The pair estimate contains the factor `(L.divisors.card : ℝ)^2` with the actual `L = lcm(d*n,d*n')`; the source derivation requires `τ(L)=N^{o(1)}` uniformly over the physical pair family. This is not optional: the elementary `τ(L)≤L` bound loses the power margin.

## Exact upstream candidate

Google DeepMind Formal Papers, pinned commit `4573418837ba257bb7b870b5536c64527b803642`, Apache-2.0:
`PaperLib/NumberTheory/Divisor/WigertBound.lean`, blob `52fe235fbc987f38c446c04c528790e21b35465e`.

Exact declaration:
`PaperLib.Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow`

Statement:
`∀ {ε : ℝ}, 0 < ε → ∀ x : ℕ, (x.divisors.card : ℝ) ≤ divisorRpowBoundConst ε * (x : ℝ)^ε`,
where the upstream `divisorRpowBoundConst` is an explicit positive constant. The declaration has a complete proof body from prime-factor multiplicativity and Bernoulli's inequality. Source scan of the complete upstream module found no `@[megatheorem]`, `axiom`, `sorry`, `admit`, `native_decide`, or `unsafe`. This is a proof-bearing supplier, not a statement-only result. Its transitive axiom status still requires local `#print axioms` after adaptation.

## Compatibility gate and minimal adaptation

Upstream `lean-toolchain` is Lean 4.36.0 and its manifest pins Mathlib v4.36. The authorized Goldbach branch pins Lean 4.33.0-rc1 and Mathlib commit `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`. Do not upgrade the project, change the manifest, or import the upstream module as if it were compatible.

A minimal 8,790-byte backport candidate was created at `PaperLibDivisorRpowBoundBackport.lean`, preserving the exact declaration namespace/name and proof body through the multiplicative bound only. Compatibility-only edits remove the newer `module`/public-import/public-section syntax and use ordinary imports. The later explicit Wigert threshold/global results are not copied because the local consumer only needs the fixed-ε multiplicative bound. The backport is source-only and has not yet been compiled in the pinned environment.

Source commit: `27b43c872e0cde9070e9704f144bf4be43b7a158`; backport blob `e8b7a01be52f6f649f0d197c4b8e709dab0d5de2`. Upstream provenance and license are recorded in the source header.

## Why this removes a real F043 premise

For a fixed ε=1/100, the supplier gives
[
	au(L)^2 le C_{1/100}^2 L^{1/50}.
]
On the actual retained row, the source derivation has physical multiplier (d=c,m), (m=N^{.12+o(1)}), (n,n'le N^{.32+o(1)}), and hence
[
L=operatorname{lcm}(dn,dn')le d,n n'=N^{.76+o(1)}.
]
Thus (	au(L)^2le C^2 N^{.0152+o(1)}). This fixed small loss fits inside the existing local exponent margin; the remaining ((1+log L)) factor is logarithmic. This is a precise, bounded use of the supplier, not a new analytic route. The actual variation factor still uses the original lower scale (d n,d n'ge m X_0), the (q)-band lower endpoint, and (Kle N^{.073+o(1)}); those physical bounds must be derived from the original retained row before the aggregate is accepted.

## Reuse-first cost comparison

- Re-prove from scratch: a standard divisor-function (O_ε(L^ε)) lemma and its finite-prime-factor argument would be new mathematics in this project.
- Reuse/backport: the exact PaperLib proof body, one pinned source adaptation, local compile/kernel/axiom audit, then one actual consumer instantiation. Mathematical proof work is already supplied upstream; remaining cost is compatibility and verification. Exact compile cost is currently unknown because the backport has not run.
- Do not import the 19 KB entire Wigert module, its (e^{e^{400}}) threshold theorem, the unrelated `DivisorAsymptotics` module, or TauCeti's wider dependency graph. The multiplicative theorem alone is sufficient.
- Do not duplicate the accepted zero-frequency work: `reciprocal_actual_signed_zero_gcd_sum_log_le` is already accepted and directly supplies the actual signed gcd payment.

Terminal delta: S1 hUpper/F043 | uniform τ(L) subpower for the actual physical pair | actual .12-row middle-band modulus second moment | before: pairwise completion bound still contains τ(L)^2 and the source-level N^o(1) factor lacks a pinned Lean supplier | reuse: exact PaperLib divisorRpowBoundConst proof candidate; accepted zero-GCD log budget unchanged | verified progress: exact upstream declaration/path/commit/proof body found; compatibility mismatch established; minimal backport source committed | new certified finite coverage 0 | after: local backport strict compile/kernel/axiom audit, physical (L≤N^{.76+o(1)}) instantiation, uniform row variation, actual pair aggregation and second-moment expansion remain open | root closed? NO | next: compile the 8.79 KB backport in Lean 4.33.0-rc1 without rebuilding accepted dependencies, then instantiate ε=1/100.

No F043 closure, no F041 closure, no new assumptions. No A/C/G19 edits.

## Pinned-build attempts (2026-12-10)

- Initial backport commit `27b43c872e0cde9070e9704f144bf4be43b7a158` placed a provenance doc-comment before imports; Lean rejected the later import command. This was a source-order issue only. Fixed in `48a14145026c3cad7b13c112359c1fc8a366329d` by placing provenance after imports.
- First strict attempt on that fixed source timed out at the 90s inner limit before producing a proof diagnostic: user CPU 0.68s, system CPU 86.66s, peak RSS 303,368 KiB. This is an import/I/O bottleneck, not a failed theorem proof. The unused `Mathlib.Analysis.Complex.ExponentialBounds` import was removed in `524a50c74c2d96ed7cd120f85f2ebcf936ff77b8`; unused `Mathlib.Tactic.FieldSimp` was then removed in `2542003fe4676ae092a152eca8e5c6f0a016b64d`.
- Current minimal-import strict/kernel/import task: `8126800d1dc146028b36d3e295dbe0d6`, queued in the shared Slava compiler at this checkpoint. It uses the exact committed blob `f32d167910d6028f7d21d422e48c398cf64230b1`, strict 180s, kernel 90s, reimport 60s. Do not count the source candidate as accepted until this exact task completes successfully.
- No third mathematical proof candidate has been tried. If the 180s strict build still times out, stop repeating the whole backport unchanged; isolate the smallest imported supplier needed by the actual declaration and reduce the import closure. Do not upgrade Lean/Mathlib or rebuild accepted F043 objects.


## Superseded by an already-pinned Goldbach supplier

Before accepting the PaperLib backport, a more direct existing supplier was found in the repository's already-pinned `goldbach-lean` package at commit `09b97db5764ade1246bfb77206baa1b124760958`:

- `MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean.fouvryTau_two`: `fouvryTau 2 n = n.divisors.card`.
- `MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean.fouvryTau_sq_le`: `fouvryTau 2 n ^ 2 ≤ fouvryTau 4 n`.
- `MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryTauPointwise.fouvryTau_le_const_rpow`: for every fixed order (k≥1) and ε>0, there is (C>0) with `fouvryTau k n ≤ C*n^ε` for every positive (n).

Together these give the exact required stronger adapter in one step:
[
(L.divisors.card)^2 = (fouvryTau\ 2\ L)^2
\le fouvryTau\ 4\ L
\le C_{4,\varepsilon} L^{\varepsilon}.
]
For ε=1/100 and the actual (L≤N^{.76+o(1)}), this costs only (N^{.0076+o(1)}) in the pair bound, rather than squaring a k=2 bound. The proof-bearing supplier is already part of the pinned project dependency, and avoids importing or backporting PaperLib 4.36 into the Lean 4.33 project.

The three upstream Fouvry modules were source-audited at the exact pinned commit; none contains `axiom`, `sorry`, `admit`, `native_decide`, `unsafe`, or `@[megatheorem]`. Local transitive `#print axioms` and independent kernel replay remain required and are being run in the target compiler.

The earlier PaperLib backport candidate is therefore superseded and must not be imported or counted as accepted. Its source file is removed from the active branch; this audit note preserves the investigation and upstream provenance. The new exact adapter candidate is `ReciprocalDivisorSquareSubpower.lean`, commit `1c0d0afb3158542e6f152d79a919c4f61e51790f`, currently source-only pending strict build/kernel/axiom audit (task `503bf3c3da104d5891badbc216e2b23d`).

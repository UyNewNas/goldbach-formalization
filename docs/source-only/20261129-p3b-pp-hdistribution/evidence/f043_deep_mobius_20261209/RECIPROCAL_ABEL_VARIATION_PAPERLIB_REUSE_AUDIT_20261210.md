# F043 — literal Abel variation and PaperLib reuse audit
Baseline e6cd260ce36fb129124e3f60ba71d28a1d39cfa1. S1 hUpper b=3/4; frozen S2/F041/F043 unchanged. User supplied PaperLib investigation. Read actual files at google-deepmind/formal-papers commit 4573418837ba257bb7b870b5536c64527b803642. Kloosterman.lean blob 1396c32791f98ff3bf74f8eb38ddcf9f9d514ea3, ramanujanSum_eq_sum_divisors_filter line51, ramanujanSum_prime_pow_eq line59, norm_untwistedKloostermanSum_le_card_units line152, norm_kloostermanSum_le_totient line917, norm_kloostermanSum_le line924. These are finite identities and trivial bounds, not the sharp Weil completion needed here. Existing pinned original completeKloosterman_weil and _zmod have actual cached import/axiom PASS17.21s, no reason to replace. CompositeConductorBV.lean blob c63f859f93d28a6ef4bac709ca61da1e0d946d25 lines221–234 compositeModulus_globalBilinear_le: primitive Dirichlet character absolute hyperbolic bilinear sums weighted by 1/phi(d), L2/support hypotheses, bound log factors times sqrt(Ba Bb)*(N/P0+2 sqrt(N M_star)+Q0 sqrt N). Not signed three-factor non-diagonal spectral estimate; for physical Q0=N^.5978, Q0 sqrt N exceeds N before logs if other factors O(1). Not a proof of non-applicability to every smaller conductor component; reserve for actual low-conductor obligations only after matching. FullBombieriVinogradov.lean blob 390ecfbec731c4756e2af82f78043370e5d2acb5 line931 exists_bombieri_vinogradov_psiIntMod requires Q<=sqrt x/log^B x. LargeSieve/Inequality.lean blob 875e9204c175afaaf95dfcf0b45ce4775e032931 lines377/388 classical multiplicative/bilinear large sieve. BilinearLargeSieve.lean blob 6c2a505d6a3fc66799dded2606afec5f8bd3d262 line475 hyperbolicBilinear_largeSieve_le, classical D2^2 cost, not spectral same-family non-diagonal. lean-toolchain blob 00f848359b1cdaf7c12cd6b7acc5b4364752e154 is v4.36.0 versus project 4.33.0-rc1. No external proof imported, no Google transitive axiom audit performed, no cross-version cache compatible claim, no branch/lockfile changes. Must audit megatheorem/private axioms and exact arithmetic consumer before migration. These exact source-level candidates do not eliminate current F041/F043 gaps. Do not expand scope to A/C.

Actual Abel variation theorem reciprocal_phase_Ioc_variation_le at source 16fee8d92b4979b6b9332c89ba1c6dfd9d4b0264 blob 1c9f44f30d36b4c3ba461b3e773fbba8b4a4d25c. Reuses existing Mathlib Real.norm_exp_I_mul_ofReal_sub_one_le and finite sum_Ico_sub, actual reciprocal phase factor exp(2*pi*I*C/(Lq)). For L>0,l<u, endpoint norm plus sum over Ioc l (u-1) of consecutive phase differences <= 1+2*pi*abs(C)/(L*(l+1)). Exact expression of existing intervalVariation, without full Mellin import. For each q>0 factor by unit norm f(q), bound difference using exp difference, telescope reciprocal differences. Initial source 1a9adcc3d7643443d6e47cd15bff8508dc63a828 parser failure |*; fixed 9618c54c2b827e25018662553f8a6bb1bbeb8bdd. Second compiler confirms actual pointwise and telescope contexts, but abs denominator type inference and add_le_add_left failed; explicitly specify real cast of L and use add_le_add le_refl. Final task strict180s/kernel120s/reimport60s, total375s, 2cpu6000MiB. No new analytic input, no unbounded retry. No acceptance before successful final receipt.

Task 09a7faa8ea524aae84d445280636b92d: {"task_id":"09a7faa8ea524aae84d445280636b92d","state":"failed","cwd":"/workspace","timeout_seconds":375,"cpus":2,"memory_mib":6000,"created":1796885346.073811,"started":1796885346.080939,"ended":1796885349.6584716,"exit_code":1,"cancel":0,"truncated":0}
```
WORK=/workspace/b-f043-phase-variation-20261210.4rm5at
/workspace/b-f043-reciprocal-phase-r4-20261210.Asd7ac/ReciprocalPairPhase.olean: OK
PHASE_STRICT
ReciprocalPhaseVariation.lean:31:24: error: unexpected token '|*'; expected '|' or '|ₘ'
ReciprocalPhaseVariation.lean:30:7: error: Missing cases:
ReciprocalPhaseVariation.lean:18:55: error: unsolved goals
L l u : ℕ
C : ℤ
hL : 0 < L
hlu : l < u
T : ℝ := 2 * Real.pi * ↑C / ↑L
f : ℕ → ℂ := fun q => Complex.exp (2 * ↑Real.pi * Complex.I * ↑C / (↑L * ↑q))
hf : ∀ (q : ℕ), f q = Complex.exp (Complex.I * ↑(T / ↑q))
hn : ∀ (q : ℕ), ‖f q‖ = 1
hstep : ∀ (q : ℕ), 0 < q → ‖f (q + 1) - f q‖ ≤ |T|
⊢ let f := fun q => Complex.exp (2 * ↑Real.pi * Complex.I * ↑C / (↑L * ↑q));
  ‖f u‖ + ∑ q ∈ Ioc l (u - 1), ‖f (q + 1) - f q‖ ≤ 1 + 2 * Real.pi * |↑C| / ↑L / ↑(l + 1)
'ImbalancedChen.Part3.reciprocal_phase_Ioc_variation_le' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
Command exited with non-zero status 1
	Command being timed: "timeout 180s lean -DElab.async=false -DwarningAsError=true -o ReciprocalPhaseVariation.olean -i ReciprocalPhaseVariation.ilean ReciprocalPhaseVariation.lean"
	User time (seconds): 1.94
	System time (seconds): 1.07
	Percent of CPU this job got: 85%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:03.52
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3480028
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 1097
	Minor (reclaiming a frame) page faults: 83743
	Voluntary context switches: 3229
	Involuntary context switches: 22
	Swaps: 0
	File system inputs: 257000
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 1

```

Task 3f29f34730b241fea17b815cac53e3ff: {"task_id":"3f29f34730b241fea17b815cac53e3ff","state":"failed","cwd":"/workspace","timeout_seconds":375,"cpus":2,"memory_mib":6000,"created":1796885393.4339218,"started":1796885393.4446256,"ended":1796885396.3233583,"exit_code":1,"cancel":0,"truncated":0}
```
WORK=/workspace/b-f043-phase-variation-r2-20261210.XPEbf2
/workspace/b-f043-reciprocal-phase-r4-20261210.Asd7ac/ReciprocalPairPhase.olean: OK
PHASE_STRICT
ReciprocalPhaseVariation.lean:71:20: error: Application type mismatch: The argument
  LT.lt.le (Nat.cast_pos.mpr hL)
has type
  0 ≤ ↑L
but is expected to have type
  0 ≤ ↑C
in the application
  abs_of_nonneg (LT.lt.le (Nat.cast_pos.mpr hL))
ReciprocalPhaseVariation.lean:74:2: error: Tactic `apply` failed: could not unify the conclusion of `@add_le_add_left`
  ?b + ?a ≤ ?c + ?a
with the goal
  1 + ∑ q ∈ Ico (l + 1) u, ‖f (q + 1) - f q‖ ≤ 1 + 2 * Real.pi * |↑C| / ↑L / ↑(l + 1)

Note: The full type of `@add_le_add_left` is
  ∀ {α : Type ?u.503} [inst : Add α] [inst_1 : LE α] [i : AddRightMono α] {b c : α}, b ≤ c → ∀ (a : α), b + a ≤ c + a

L l u : ℕ
C : ℤ
hL : 0 < L
hlu : l < u
T : ℝ := 2 * Real.pi * ↑C / ↑L
f : ℕ → ℂ := fun q => Complex.exp (2 * ↑Real.pi * Complex.I * ↑C / (↑L * ↑q))
hf : ∀ (q : ℕ), f q = Complex.exp (Complex.I * ↑(T / ↑q))
hn : ∀ (q : ℕ), ‖f q‖ = 1
hstep : ∀ (q : ℕ), 0 < q → ‖f (q + 1) - f q‖ ≤ |T| * (1 / ↑q - 1 / ↑(q + 1))
hI : Ioc l (u - 1) = Ico (l + 1) u
htel : ∑ q ∈ Ico (l + 1) u, (1 / ↑q - 1 / ↑(q + 1)) = 1 / ↑(l + 1) - 1 / ↑u
hT : |T| = 2 * Real.pi * |↑C| / ↑L
⊢ 1 + ∑ q ∈ Ico (l + 1) u, ‖f (q + 1) - f q‖ ≤ 1 + 2 * Real.pi * |↑C| / ↑L / ↑(l + 1)
'ImbalancedChen.Part3.reciprocal_phase_Ioc_variation_le' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
Command exited with non-zero status 1
	Command being timed: "timeout 180s lean -DElab.async=false -DwarningAsError=true -o ReciprocalPhaseVariation.olean -i ReciprocalPhaseVariation.ilean ReciprocalPhaseVariation.lean"
	User time (seconds): 1.96
	System time (seconds): 0.87
	Percent of CPU this job got: 100%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:02.83
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3486856
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 3
	Minor (reclaiming a frame) page faults: 84568
	Voluntary context switches: 280
	Involuntary context switches: 16
	Swaps: 0
	File system inputs: 320
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 1

```

Task 5eb701e3906d4b9fa47ab49e60e571c1: {"task_id":"5eb701e3906d4b9fa47ab49e60e571c1","state":"queued","cwd":"/workspace","timeout_seconds":375,"cpus":2,"memory_mib":6000,"created":1796885438.3452902,"started":null,"ended":null,"exit_code":null,"cancel":0,"truncated":0}
```
(no output yet)
```

Terminal delta: S1 F043 | reciprocal Abel variation and sharp prefix | original modulus second moment | before variation unimplemented, sharp import blocked | reuse pinned Mathlib and audited original Weil | after variation necessary source and exact diagnostic repairs, Google source applicability audit | certified finite coverage 0 | remaining final variation receipt, sharp prefix dependency recovery, weighted reciprocal estimate, second moment and owner consumer | S1/frozen closures 0. No scope expansion, no A/C/G19 edits. Main and reuse skills read.
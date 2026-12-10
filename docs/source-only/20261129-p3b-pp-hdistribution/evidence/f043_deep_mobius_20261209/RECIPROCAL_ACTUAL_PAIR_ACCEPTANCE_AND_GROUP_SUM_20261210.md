# F043 — actual reduced pair acceptance and finite gcd-group sum
Baseline 3dcaf4070ebd2bb5a1b38a9796c423269b9b273d. S1 hUpper b=3/4, frozen S2/F041/F043 unchanged. Local necessary arithmetic ancestor, not formula closure.
Accepted reciprocal_actual_pair_zero_gcd, source 17d8dd3098e93acd1e4be9727a96136de3059c79 blob da1410ae1dda8328b68984e9f05d0cf316b26562, task 091684f1877b41a484443280db5f7a23: {"task_id":"091684f1877b41a484443280db5f7a23","state":"succeeded","cwd":"/workspace","timeout_seconds":50,"cpus":1,"memory_mib":1500,"created":1796881141.0049021,"started":1796881252.2765136,"ended":1796881253.1175568,"exit_code":0,"cancel":0,"truncated":0}.
```
WORK=/workspace/b-f043-actual-zero-gcd-20261210.3Cl0TX
/workspace/b-f043-zero-gcd-20261210.W3p2Zy/ReciprocalPairZeroGcd.olean: OK
PHASE_STRICT
'ImbalancedChen.Part3.reciprocal_actual_pair_zero_gcd' depends on axioms: [propext, Quot.sound]
	Command being timed: "timeout 20s lean -DElab.async=false -DwarningAsError=true -o ReciprocalActualPairZeroGcd.olean -i ReciprocalActualPairZeroGcd.ilean ReciprocalActualPairZeroGcd.lean"
	User time (seconds): 0.19
	System time (seconds): 0.07
	Percent of CPU this job got: 92%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:00.29
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 482620
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 22
	Minor (reclaiming a frame) page faults: 12077
	Voluntary context switches: 109
	Involuntary context switches: 5
	Swaps: 0
	File system inputs: 9032
	File system outputs: 64
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
e4da01fae0d2ece98a3d221ac40994824303427b76f662761ddf858612e2062b  ReciprocalActualPairZeroGcd.lean
3916ef8b344c038689cdbaa846a24b5d103f9d1ad6574f178e551d4d695d725c  ReciprocalActualPairZeroGcd.olean
4ee0640793296b32c15114c4f6c0d783ec18c571f2fd02a39878fc9a2d140dfd  ReciprocalActualPairZeroGcd.ilean
STRICT_PASS
ImbalancedChen.Part3.reciprocal_actual_pair_zero_gcd (d n n' A : Nat) (hn : 0 < n) (hnn : n ≤ n') :
  have g := n.gcd n';
  have a := n / g;
  have b := n' / g;
  have L := (d * n).lcm (d * n');
  g * a = n ∧ g * b = n' ∧ a.gcd b = 1 ∧ L = d * g * (a * b) ∧ L.gcd (A * (b - a)) ∣ d * g * (a.gcd A * b.gcd A)
'ImbalancedChen.Part3.reciprocal_actual_pair_zero_gcd' depends on axioms: [propext, Quot.sound]
KERNEL_IMPORT_PASS

```
Strict exit0 0.29s, independent kernel/import exit0, foundational propext/Quot.sound only. Incremental archive task 048b1352784041ba993b03c70e3225f6 exit0, ZIP 11945 bytes SHA256 fb4201d4e9be2a628506036f6a00fa0fd14b8bf5a0f068e9f6e183ad4f55f34b, repository Base64 fallback commit 936577168edef798d2fd007568a01a0c6ebd4cc0 blob 6085ee7fe2326718af9d62e5701e61b8928948f3, exact 15929-char readback. Not a Release asset; no new independent restore. Requires preceding Init zero gcd archive d1de891ed9187d704acf4946ff43021380788b9b. Preserve local work /workspace/b-f043-actual-zero-gcd-20261210.3Cl0TX and original supplier /workspace/b-f043-zero-gcd-20261210.W3p2Zy.

Next actual finite pair majorant: for U the positive integer upper endpoint of original n interval, f(a)=gcd(a,A)/a, map positive pairs (n,n') in [1,U]^2 into (g,a,b)=(gcd(n,n'),n/g,n'/g). Recovery g*a=n,g*b=n' makes it injective. Each of g,a,b is positive and <=U by pinned Init gcd/div bounds. Enlarge only the NONNEGATIVE upper majorant to [1,U]^3; do not change physical interval or signs. Thus sum over all original pairs f(n/g)f(n'/g) <= U*(sum_{a=1}^U f(a))^2. This avoids the need to prove a full gcd-dependent fibre bijection. Including diagonal only in nonnegative majorant is harmless. Actual normalized pointwise zero gcd ratio inequality (with swapped ordering for n>n') still needs real division application of accepted reciprocal_actual_pair_zero_gcd. Existing harmonic bound needs U<A and remains blocked by import; original A=|Nk|>=N, U<=2X<N for sufficiently large locked row. This majorant keeps exactly the previously derived Q X tau(A)^2 log^2 A budget, no additional row.
New source reciprocal_pair_gcd_group_sum_le, ReciprocalPairGcdGroupSum.lean at e3055d38f828f5b9f3268c715de454a62314d42d, blob 3ffcf8f3f8e31669d9f1727c9524004ffe060e21. SOURCE ONLY until compile. Reuse pinned Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1: Algebra/BigOperators/Group/Finset/Basic.lean blob b7faa997208659115d93cbefa5faca923d861a09 sum_image (Set.InjOn); Group/Finset/Sigma.lean blob 6ff55ea7c0fcfb22636bfc67882d5500f788ab0d sum_product; Algebra/Order/BigOperators/Group/Finset.lean blob 3745e5cb7ff4b16ad6532357837698f4bf54c4a8 sum_le_sum_of_subset_of_nonneg; Algebra/BigOperators/Ring/Finset.lean blob cdd6f7f559520a37ac4bb25734ca70c2a8bddf8c sum_mul_sum. No new general math supplier; only actual finite sum. Minimal Real.Basic and finite-sum modules, not whole Fourier/Mathlib. Task ba4cdfbcb79a43ffb1fd215a2b3a5662 status {"task_id":"ba4cdfbcb79a43ffb1fd215a2b3a5662","state":"failed","cwd":"/workspace","timeout_seconds":115,"cpus":2,"memory_mib":5000,"created":1796881445.1102703,"started":1796881445.1165588,"ended":1796881449.4172683,"exit_code":1,"cancel":0,"truncated":0}.
```
WORK=/workspace/b-f043-gcd-group-sum-20261210.NM39Zy
/workspace/b-f043-actual-zero-gcd-20261210.3Cl0TX/ReciprocalActualPairZeroGcd.olean: OK
PHASE_DEPS
/opt/lean/lib/lean/Init.olean
/opt/lean/lib/lean/Init.olean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean/Mathlib/Algebra/Order/BigOperators/Group/Finset.olean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean/Mathlib/Algebra/BigOperators/Ring/Finset.olean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean/Mathlib/Order/Interval/Finset/Nat.olean
/workspace/b-f043-actual-zero-gcd-20261210.3Cl0TX/ReciprocalActualPairZeroGcd.olean
PHASE_IMPORT_ONLY
Finset.sum_image.{u_1, u_2, u_4} {ι : Type u_1} {κ : Type u_2} {M : Type u_4} [AddCommMonoid M] {f : ι → M}
  [DecidableEq ι] {s : Finset κ} {g : κ → ι} : Set.InjOn g ↑s → ∑ x ∈ Finset.image g s, f x = ∑ x ∈ s, f (g x)
Finset.sum_product.{u_3, u_4, u_5} {α : Type u_3} {β : Type u_4} {γ : Type u_5} [AddCommMonoid β] (s : Finset γ)
  (t : Finset α) (f : γ × α → β) : ∑ x ∈ s ×ˢ t, f x = ∑ x ∈ s, ∑ y ∈ t, f (x, y)
Finset.sum_mul_sum.{u_1, u_2, u_4} {ι : Type u_1} {κ : Type u_2} {R : Type u_4} [NonUnitalNonAssocSemiring R]
  (s : Finset ι) (t : Finset κ) (f : ι → R) (g : κ → R) : (∑ i ∈ s, f i) * ∑ j ∈ t, g j = ∑ i ∈ s, ∑ j ∈ t, f i * g j
	Command being timed: "timeout 55s lean -DElab.async=false -DwarningAsError=true ImportOnly.lean"
	User time (seconds): 2.00
	System time (seconds): 0.70
	Percent of CPU this job got: 97%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:02.77
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 1712944
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 214
	Minor (reclaiming a frame) page faults: 42334
	Voluntary context switches: 289
	Involuntary context switches: 9
	Swaps: 0
	File system inputs: 67552
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
IMPORT_ONLY_PASS
PHASE_STRICT
ReciprocalPairGcdGroupSum.lean:62:10: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  ∑ x ∈ ?s ×ˢ ?t, ?f x
in the target expression
  ∑ z ∈ R.product (R.product R), W z = ∑ _g ∈ R, ∑ a ∈ R, ∑ b ∈ R, F a * F b

A U : ℕ
R : Finset ℕ := Icc 1 U
F : ℕ → ℝ := fun a => ↑(a.gcd A) / ↑a
G : ℕ × ℕ → ℕ × ℕ × ℕ := fun p => (p.1.gcd p.2, p.1 / p.1.gcd p.2, p.2 / p.1.gcd p.2)
W : ℕ × ℕ × ℕ → ℝ := fun z => F z.2.1 * F z.2.2
hrec1 : ∀ (p : ℕ × ℕ), (G p).1 * (G p).2.1 = p.1
hrec2 : ∀ (p : ℕ × ℕ), (G p).1 * (G p).2.2 = p.2
hinj : Set.InjOn G ↑(R.product R)
hsub : image G (R.product R) ⊆ R.product (R.product R)
hW : ∀ (z : ℕ × ℕ × ℕ), 0 ≤ W z
⊢ ∑ z ∈ R.product (R.product R), W z = ∑ _g ∈ R, ∑ a ∈ R, ∑ b ∈ R, F a * F b
'ImbalancedChen.Part3.reciprocal_pair_gcd_group_sum_le' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
Command exited with non-zero status 1
	Command being timed: "timeout 45s lean -DElab.async=false -DwarningAsError=true -o ReciprocalPairGcdGroupSum.olean -i ReciprocalPairGcdGroupSum.ilean ReciprocalPairGcdGroupSum.lean"
	User time (seconds): 1.05
	System time (seconds): 0.36
	Percent of CPU this job got: 100%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:01.41
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 1726304
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 7
	Minor (reclaiming a frame) page faults: 42273
	Voluntary context switches: 226
	Involuntary context switches: 5
	Swaps: 0
	File system inputs: 6416
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 1

```
Direct import resolution, import-only55s, strict45s; 2cpu5000MiB,115s total. Do not repeat if same import blocker. Main and reuse skills reread. Newly accepted local declaration +1; new archive +1; candidate reindex +1; new certified finite coverage 0; new S1/frozen closures 0. Remaining actual normalized gcd bound, harmonic, reindex acceptance, phase and sharp prefix and variation, second moment and actual owner consumer. F041/F043 OPEN. No new external input, no A/C/G19 edits or proof scope expansion.
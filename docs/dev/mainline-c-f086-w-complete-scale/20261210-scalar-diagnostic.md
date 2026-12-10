# F086 actual W complete-scale: bounded diagnostic (2026-12-10)

Parent: `d7c50681ab04e8ddc47e3d92254cb2c00d50ae5a`, original source blob `65832b7b7857ec36fa2334113e47b25c17847d67`. Active phase S1, b=3/4. No changes to frozen F086 or its actual W family.

## Evidence and scope

The original isolated module job matched all 33 inherited named object SHA-256 values, resolved the C15 import, then timed out during strict compilation (180 s, exit 137). No mathematical diagnostic was returned; timeout alone does not determine whether the problem was elaboration, CPU, or memory. Source SHA256 `fbc959ef30e3445daa87cdecc2eee792f5c941902fcf7e1ac10751376c4f8175`.

The next diagnostic extracts only the new scalar obligations into a small Lean context. It checked the actual hypotheses and conclusion of the four added fields, with no assertion of the original W family or the full module. The diagnostic command was `lean -DwarningAsError=true Scalar.lean`, Lean 4.33.0-rc1. No additional mathematical hypotheses beyond the local scale hypotheses inherited or constructed by the candidate are used. This is a scratch proof, not a newly accepted production supplier.

```lean
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
set_option maxHeartbeats 100000
set_option profiler true
theorem scaleFields {N : ℕ} {x U z kappa : ℝ}
    (hk : 0 < kappa) (hx : 1 < x)
    (hNx : (N : ℝ) ≤ x ^ (1 + kappa))
    (hcN : Nat.ceil ((Real.exp (Real.exp 1)) ^ (1 + kappa)) < N)
    (hz : 0 < z) (hzhi : z ≤ 1 / 128)
    (hUlo : x ^ (2 * z) ≤ U)
    (hUhi : U ≤ x ^ (1 / 3 + z / 2)) :
    Real.exp (Real.exp 1) < x ∧ 1 ≤ U ∧ 1 ≤ x / U ∧ U * (x / U) = x := by
  let L := Real.exp (Real.exp 1)
  have hcast : ((Nat.ceil (L ^ (1 + kappa)) : ℕ) : ℝ) < (N : ℝ) := by
    exact_mod_cast hcN
  have hlarge : L < x := by
    by_contra hn
    have hxl : x ≤ L := le_of_not_gt hn
    have hp : x ^ (1 + kappa) ≤ L ^ (1 + kappa) :=
      Real.rpow_le_rpow (zero_lt_one.trans hx).le hxl (by linarith)
    have hceil : L ^ (1 + kappa) ≤ (Nat.ceil (L ^ (1 + kappa)) : ℝ) := Nat.le_ceil _
    exact (not_lt_of_ge ((hNx.trans hp).trans hceil)) hcast
  have hU1 : 1 ≤ U :=
    (Real.one_le_rpow hx.le (by linarith)).trans hUlo
  have hUp : 0 < U := zero_lt_one.trans_le hU1
  have hUx : U ≤ x := by
    calc
      U ≤ x ^ (1 / 3 + z / 2) := hUhi
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
      _ = x := Real.rpow_one x
  have hV : 1 ≤ x / U := by
    apply (le_div_iff₀ hUp).2
    simpa only [one_mul] using hUx
  have hscale : U * (x / U) = x := by
    field_simp [hUp.ne']
  exact ⟨hlarge, hU1, hV, hscale⟩
#print axioms scaleFields
```

## Actual task receipts

```json
{
  "original": {
    "task_id": "768b58187ad547488e03bbd0a6e07c76",
    "state": "timed_out",
    "cwd": "/workspace",
    "timeout_seconds": 180,
    "cpus": 2,
    "memory_mib": 4096,
    "created": 1796861864.3146229,
    "started": 1796861882.8967967,
    "ended": 1796862063.1607225,
    "exit_code": 137,
    "cancel": 0,
    "truncated": 0
  },
  "scalar": {
    "task_id": "76d588048c6240b1a525acfe31197645",
    "state": "succeeded",
    "cwd": "/workspace",
    "timeout_seconds": 90,
    "cpus": 2,
    "memory_mib": 4096,
    "created": 1796862109.072215,
    "started": 1796862109.0792382,
    "ended": 1796862115.32356,
    "exit_code": 0,
    "cancel": 0,
    "truncated": 0
  },
  "secondCandidate": {
    "task_id": "4f39568382614be99db7309f5cec66cf",
    "state": "running",
    "cwd": "/workspace",
    "timeout_seconds": 240,
    "cpus": 2,
    "memory_mib": 6144,
    "created": 1796862171.892616,
    "started": 1796862210.1877,
    "ended": null,
    "exit_code": null,
    "cancel": 0,
    "truncated": 0
  }
}
```

Scalar log (actual):

```
WORKDIR=/workspace/c-f086-scale-diagnostic-20261210.sPJ5tg
SCALAR_CHECK_START

real	0m6.206s
user	0m1.790s
sys	0m1.608s
'scaleFields' depends on axioms: [propext, Classical.choice, Quot.sound]
elaboration took 284ms
cumulative profiling times:
	attribute application 0.00965ms
	congr simp thm 1.37ms
	elaboration 293ms
	fix level params 0.335ms
	instantiate metavars 0.234ms
	interpretation 0.0125ms
	let-to-have transformation 0.0284ms
	linting 19.5ms
	module linting 0.00104ms
	norm_num 59.5ms
	overlappingInstancesLinter 0.799ms
	parsing 1.98ms
	process pre-definitions 1.73ms
	ring 7.64ms
	share common exprs 3.34ms
	simp 10.1ms
	tactic execution 104ms
	tacticAnalysis 4.12ms
	type checking 12.2ms
	typeclass inference 87.9ms
SCALAR_CHECK_PASS

```

Second candidate observed log:

```
WORKDIR=/workspace/c-f086-w-complete-scale-v2-20261210.FH3jNv
Inherited object identity PASS 33
f60e16c7c58e037e6fd6c9b955c0437dab17a7c8a485766a78830c0fe956e189  src/ImbalancedChen/P5OriginalWCompleteScale.lean
81cc7b25025a8327bb6db0de4d4d5f7403648d36
STRICT_COMPILE_START
import took 38.9s
.olean serialization took 834ms
elaboration took 125ms
cumulative profiling times:
	.olean serialization 834ms
	attribute application 0.0326ms
	congr simp thm 1.22ms
	elaboration 151ms
	fix level params 0.579ms
	import 38.9s
	initialization 25.5ms
	instantiate metavars 1.13ms
	interpretation 585ms
	let-to-have transformation 5.73ms
	linting 24.9ms
	module linting 0.025ms
	norm_num 42.4ms
	overlappingInstancesLinter 7.93ms
	parsing 24.7ms
	process pre-definitions 7.01ms
	ring 9.78ms
	share common exprs 5.25ms
	simp 6.94ms
	tactic execution 167ms
	tacticAnalysis 56.2ms
	type checking 30.5ms
	typeclass inference 300ms

real	0m41.011s
user	0m6.272s
sys	0m10.304s
STRICT_COMPILE_PASS
'ImbalancedChen.P5Z.OriginalWCompleteScale.exists_actual_outerSigma_all_rank_mesh_W_with_complete_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

real	0m4.899s
user	0m3.334s
sys	0m1.520s

```

The second candidate extracts the residue/large-scale proof and U/V proof as two private declarations, with the public theorem header byte-identical to the first candidate. This is bounded elaboration isolation, not a new formula. Do not infer success from a submitted job. Verify exact source, named object bindings, strict compile, axioms and independent kernel, then retain the incremental objects and archive. No prior objects are deleted or rebuilt. If the second module attempt times out, stop proliferating wrappers and locate the precise slow elaboration stage before a third attempt. Full MediumAdmissible, actual alpha/beta carriers, Fret-discrepancy, signed Medium/PP, density and independent error payments remain open. Actual terminal consumer: P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers, joint h1011, not separate U10/U11 endpoints.

Delta at observation: scalar scratch check PASS; production ancestor closures +0; frozen F formulas +0; S1 roots +0; new finite coverage +0. No Release upload or restoration claimed.

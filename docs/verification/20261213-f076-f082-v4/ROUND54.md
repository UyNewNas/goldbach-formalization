# Round 54 — explicit compact covering grid and total mass bound

Original V4 F076.mass.domain/F076.2 scope; manuscript pin b09e5791235ea2249ebc100db9d728251b276efa. No changed source constants, arithmetic labels, masks or numerical data.

New F076V4GridCompact.lean commit 7131e9a0934fd4fd07542cbc038b9072db21deb2. Five candidates: mesh_count_cover, mesh_edges, grid_compact, compact_tuple_mass, actual_grid_bounds. Use n=ceil((A-a)/h)+1; cells (a+jh-h,a+jh] cover [a,A] uniquely, stay inside [a-h,A+h], hence inside [a/2,A+a/2] for 0<h<=a/2. Actual prime tuple union lies in this compact box. Uniform full tuple mass bound follows from a fixed expanded Cartesian Mertens interval, no outer erased-coordinate premise. Apply checked bad_grid_absolute with the same actual grid to remove the compact membership premise. The original coefficient must be zero outside original support, including grid overshoot. Original sign/label binding and continuous integral comparison remain explicit open obligations.

Strict task 6f491fa333d44232861b37c6a5a01cdf checks exact accepted AllWallPayment and EnvelopeMass object hashes. Observed state failed. Actual output:

ImbalancedChen/F076V4GridCompact.lean:21:49: error: Variable name `hAA` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hAA

Note: This linter can be disabled with `set_option linter.unusedVariables false`
ImbalancedChen/F076V4GridCompact.lean:60:5: error: Variable name `ha` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _ha

Note: This linter can be disabled with `set_option linter.unusedVariables false`
ImbalancedChen/F076V4GridCompact.lean:99:53: error: linarith failed to find a contradiction
I : Type u_1
inst✝¹ : Fintype I
inst✝ : DecidableEq I
a A : ℝ
ha : 0 < a
hA : a < A
hl : 0 < a / 2
hr : a / 2 < A
ht : ∀ᶠ (x : ℕ) in atTop, dist (mass x (a / 2) A) (Real.log (A / (a / 2))) < 1
N : ℕ
hmass : -1 < mass N (a / 2) A - Real.log (A / (a / 2)) ∧ mass N (a / 2) A - Real.log (A / (a / 2)) < 1
hN : 1 < N
P : Finset (I → ℕ)
hp : ∀ p ∈ P, ∀ (i : I), Nat.Prime (p i) ∧ a ≤ coord N p i ∧ coord N p i ≤ A
Q : Finset (I → ℕ) := Fintype.piFinset fun x => primeInterval N (a / 2) A
p : I → ℕ
hpP : p ∈ P
i : I
hprime : Nat.Prime (p i)
hlo : a ≤ coord N p i
hhi : coord N p i ≤ A
hNr : 1 < ↑N
he : ↑(p i) = ↑N ^ (Real.log ↑(p i) / Real.log ↑N)
a✝ : Real.log ↑(p i) / Real.log ↑N ≤ a / 2
⊢ False
failed
'ImbalancedChen.F076V4GridCompact.mesh_count_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'ImbalancedChen.F076V4GridCompact.mesh_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'ImbalancedChen.F076V4GridCompact.grid_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'ImbalancedChen.F076V4GridCompact.compact_tuple_mass' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.F076V4GridCompact.actual_grid_bounds' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]


F082 cumulative 90/154, run 49087821873/job 150997310987 observed in_progress. No new trajectory acceptance inferred. F078 historic recovery remains open. No full formula promotion or independent serialized replay.

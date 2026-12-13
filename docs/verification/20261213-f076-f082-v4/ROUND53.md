# Round 53 — finite true-wall simultaneous payment

Original V4 F076.mass.domain scope, frozen manuscript b09e5791235ea2249ebc100db9d728251b276efa. No original coefficients, labels, masks, or numerical data changed.

New F076V4AllWallPayment.lean commit 0ce0b2579fd69e0206a2ddb21e902cfb3c9b9fc1, two candidate theorems finite_strip_control and bad_grid_absolute. For a fixed finite wall type W and reserve>0, allocate reserve/(card W+1) per wall; choose eta_w>0 using compact_strip_absolute for nonconstant walls, constant-wall strip empty. Use K_w=2 sum_i|c_wi|/eta_w, D=1+sum_w K_w, h0=1/D. Then all 0<h<=h0 satisfy 2 radius_w(h)<=eta_w. Finite eventual_all yields a single threshold for all walls and all finite compact-domain actual tuple subsets, with h also allowed to vary below h0. Combine actual bad_mass_le_strips to bound total unresolved grid mass by reserve. Compact coordinate membership of entire grid tuple union remains explicit; no arbitrary measurable mask convergence asserted. Original wall/label binding and continuous product integral comparison still open.

Strict task 6ea16b5b00c3461f85485377de41eb0a checks previously accepted WallOuterBound and GridUnion exact object hashes. Latest state failed. Output:

ImbalancedChen/F076V4AllWallPayment.lean:61:14: error: don't know how to synthesize implicit argument `s`
  @Finset.sum_nonneg W ℝ Real.instAddCommMonoid Real.instPreorder K ?m.360 IsOrderedAddMonoid.toAddLeftMono fun w x =>
    hK w
context:
I : Type u_1
W : Type u_2
inst✝² : Fintype I
inst✝¹ : DecidableEq I
inst✝ : Fintype W
c : W → I → ℝ
b : W → ℝ
a A reserve : ℝ
ha : 0 < a
hA : a < A
hr : 0 < reserve
e : ℝ := ⋯
he : 0 < e
eta : W → ℝ
heta : ∀ (w : W), 0 < eta w
hstrip :
  ∀ (w : W),
    ∀ᶠ (N : ℕ) in atTop,
      ∀ (P : Finset (I → ℕ)),
        (∀ p ∈ P, ∀ (i : I), Nat.Prime (p i) ∧ a ≤ coord N p i ∧ coord N p i ≤ A) →
          (∀ p ∈ P, (∃ i, c w i ≠ 0) ∧ |affineValue (c w) (b w) (coord N p)| ≤ eta w) → ∑ p ∈ P, tupleWeight p ≤ e
K : W → ℝ := ⋯
hK : ∀ (w : W), 0 ≤ K w
D : ℝ := ⋯
⊢ Finset W
ImbalancedChen/F076V4AllWallPayment.lean:61:39: error(lean.inferBinderTypeFailed): Failed to infer binder type
ImbalancedChen/F076V4AllWallPayment.lean:120:4: error: Application type mismatch: The argument
  hN h hh hle (gridPrimes N base h cells) hp
has type
  ∑ w,
      ∑
        p ∈
          @Finset.filter (I → ℕ) (stripTest c b N h w) (fun a => instDecidable_imbalancedChen (stripTest c b N h w a))
            (gridPrimes N base h cells),
        tupleWeight p ≤
    reserve
but is expected to have type
  ∑ w,
      ∑
        p ∈
          @Finset.filter (I → ℕ)
            ((fun w p =>
                (∃ i, c w i ≠ 0) ∧
                  |affineValue (c w) (b w) fun i => Real.log ↑(p i) / Real.log ↑N| ≤ 2 * radius (c w) h)
              w)
            (fun a => instDecidableAnd) (gridPrimes N base h cells),
        tupleWeight p ≤
    reserve
in the application
  LE.le.trans (bad_mass_le_strips N base h cells c b hN1 hh) (hN h hh hle (gridPrimes N base h cells) hp)
'ImbalancedChen.F076V4AllWallPayment.finite_strip_control' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.F076V4AllWallPayment.bad_grid_absolute' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]


F082 through090 cumulative 90/154; run 49087821873/job 150997310987 observed in_progress. No new per-module acceptance inferred. F078 historical objects remain unrecovered. No formula promotion, independent serialized replay, or numerical regeneration.

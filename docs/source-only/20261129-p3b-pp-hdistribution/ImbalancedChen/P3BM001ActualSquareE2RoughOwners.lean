import ImbalancedChen.P3BM001ActualSquareE2W2

/-!
F041, frozen ana:W2-definition. Partition each of the four actual rough
factors into its own unique half-open dyadic interval. The two smooth
factorizations and all cross-owner terms remain in the exact signed sum.
Each first s interval supplies its own S/s normalization before Cauchy.
-/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators
open private f041Z f041SmoothPairs f041RoughPairs f041UpperWeight f041Core
  f041UpperPrefix f041_sum_rectangle_coord from
  ImbalancedChen.P3BM001ActualSquareE2Factors
open private f041W2Coeff f041W2InnerTerm f041W2_term_eq
  f041W2OuterRectangle f041W2HCarrier f041W2FCarrier from
  ImbalancedChen.P3BM001ActualSquareE2W2

/-- The two individual factor caps give a finite logarithmic owner bank. -/
def f041RoughOwnerBank (a : MediumAtom) : Finset (ℕ × ℕ) :=
  dyadicIndexCarrier ⌊2*a.Q2⌋₊ ×ˢ dyadicIndexCarrier ⌊2*a.Q3⌋₊

/-- One independently owned pair, still intersected with actual supports. -/
def f041RoughOwnedPairs (a : MediumAtom) (u : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (actualRoughSupport (f041Z a) a.Q2 ∩ dyadicCarrier u.1) ×ˢ
    (actualRoughSupport (f041Z a) a.Q3 ∩ dyadicCarrier u.2)

private theorem f041RoughPairs_sum_owners (a : MediumAtom) (f : (ℕ × ℕ) → ℂ) :
    (∑ z ∈ f041RoughPairs a, f z) =
      ∑ u ∈ f041RoughOwnerBank a, ∑ z ∈ f041RoughOwnedPairs a u, f z := by
  have hmap : ∀ z ∈ f041RoughPairs a,
      (Nat.log2 z.1, Nat.log2 z.2) ∈ f041RoughOwnerBank a := by
    intro z hz
    obtain ⟨hs,hr⟩ := mem_product.mp hz
    have hs' := mem_Icc.mp (mem_filter.mp hs).1
    have hr' := mem_Icc.mp (mem_filter.mp hr).1
    exact mem_product.mpr ⟨log2_mem_dyadicIndexCarrier hs'.1 hs'.2,
      log2_mem_dyadicIndexCarrier hr'.1 hr'.2⟩
  have hfiber (u : ℕ × ℕ) :
      (f041RoughPairs a).filter (fun z => (Nat.log2 z.1,Nat.log2 z.2) = u) =
        f041RoughOwnedPairs a u := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz,hu⟩ := mem_filter.mp hz
      obtain ⟨hs,hr⟩ := mem_product.mp hz
      have hs0 := (mem_Icc.mp (mem_filter.mp hs).1).1
      have hr0 := (mem_Icc.mp (mem_filter.mp hr).1).1
      exact mem_product.mpr ⟨mem_inter.mpr ⟨hs,
        (mem_dyadicCarrier_iff_log2 hs0).mpr (congrArg Prod.fst hu)⟩,
        mem_inter.mpr ⟨hr,
        (mem_dyadicCarrier_iff_log2 hr0).mpr (congrArg Prod.snd hu)⟩⟩
    · intro hz
      obtain ⟨hs,hr⟩ := mem_product.mp hz
      obtain ⟨hs,hds⟩ := mem_inter.mp hs
      obtain ⟨hr,hdr⟩ := mem_inter.mp hr
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hs,hr⟩, ?_⟩
      exact Prod.ext
        ((mem_dyadicCarrier_iff_log2 (dyadicCarrier_pos hds)).mp hds)
        ((mem_dyadicCarrier_iff_log2 (dyadicCarrier_pos hdr)).mp hdr)
  have h := sum_fiberwise_of_maps_to (s := f041RoughPairs a)
    (t := f041RoughOwnerBank a) (g := fun z => (Nat.log2 z.1,Nat.log2 z.2)) hmap f
  rw [← h]
  apply sum_congr rfl
  intro u _
  rw [hfiber]

/-- Literal fixed-smooth-label Fourier slice with four independent owners. -/
def f041FourierRoughSlice
    (a : MediumAtom) (d k sep : ℕ) (H : ℝ)
    (i : Fin 3) (y : E2GridIndex → ℕ) (b₁ b₂ : ℕ)
    (t : ZMod (f041FourierPeriod a))
    (p₁ p₂ u₁ u₂ : ℕ × ℕ) : ℂ :=
  let lo := actualSquareE3CellLo a k i
  let hi := Function.update
    (Function.update (Function.update y (.inl 0) (lo (.inl 0)))
      (.inl 1) (lo (.inl 1))) (.inl 2) (lo (.inl 2))
  ∑ v ∈ RectangularAbel.rectangle lo hi,
    ∑ z₂ ∈ f041RoughOwnedPairs a u₂, ∑ z₁ ∈ f041RoughOwnedPairs a u₁,
      f041FourierWeight a d b₁ p₁ z₁ t * star (f041UpperWeight a d b₂ p₂ z₂) *
        f041Core a d k sep H i y
          (Function.update (Function.update v (.inl 2) (z₂.1*z₂.2))
            (.inl 1) (z₁.1*z₁.2))

/-- Actual W2 slice normalized by the first s owner's lower endpoint. -/
def f041W2RoughSlice
    (a : MediumAtom) (d k sep : ℕ) (H : ℝ)
    (i : Fin 3) (y : E2GridIndex → ℕ) (b₁ b₂ : ℕ)
    (t : ZMod (f041FourierPeriod a))
    (p₁ p₂ u₁ u₂ : ℕ × ℕ) : ℂ :=
  let S₁ : ℕ := 2^u₁.1
  ∑ v ∈ f041W2OuterRectangle a k i y,
    ∑ z₂ ∈ f041RoughOwnedPairs a u₂,
    ∑ r₁ ∈ actualRoughSupport (f041Z a) a.Q3 ∩ dyadicCarrier u₁.2,
    ∑ n₂ ∈ a.alphaCarrier, ∑ f ∈ f041W2FCarrier a d i,
      f041W2Coeff a d k sep S₁ b₁ b₂ i y p₁ p₂ t
        (v (.inl 3)) n₂ r₁ z₂.2 z₂.1 f *
      (∑ s₁ ∈ actualRoughSupport (f041Z a) a.Q2 ∩ dyadicCarrier u₁.1,
       ∑ j ∈ f041W2HCarrier a k i y,
        f041W2InnerTerm a p₁ S₁ t H
          (v (.inl 3)) n₂ r₁ z₂.2 z₂.1 s₁ f j)

set_option maxHeartbeats 1000000 in
/-- The original signed summand is unchanged by the owner's S/s1 factor. -/
theorem f041FourierRoughSlice_eq_W2RoughSlice
    (a : MediumAtom) (d k sep : ℕ) (H : ℝ)
    (i : Fin 3) (y : E2GridIndex → ℕ) (b₁ b₂ : ℕ)
    (t : ZMod (f041FourierPeriod a)) (p₁ p₂ u₁ u₂ : ℕ × ℕ) :
    f041FourierRoughSlice a d k sep H i y b₁ b₂ t p₁ p₂ u₁ u₂ =
      f041W2RoughSlice a d k sep H i y b₁ b₂ t p₁ p₂ u₁ u₂ := by
  let lo := actualSquareE3CellLo a k i
  let hi := Function.update
    (Function.update (Function.update y (.inl 0) (lo (.inl 0)))
      (.inl 1) (lo (.inl 1))) (.inl 2) (lo (.inl 2))
  let hidx : E2GridIndex := .inr ()
  let J := f041W2HCarrier a k i y
  let V := f041W2OuterRectangle a k i y
  let Z₂ := f041RoughOwnedPairs a u₂
  let U₁ := actualRoughSupport (f041Z a) a.Q2 ∩ dyadicCarrier u₁.1
  let R₁ := actualRoughSupport (f041Z a) a.Q3 ∩ dyadicCarrier u₁.2
  let N₂ := a.alphaCarrier
  let F := f041W2FCarrier a d i
  let S₁ : ℕ := 2^u₁.1
  unfold f041FourierRoughSlice
  dsimp only
  rw [f041_sum_rectangle_coord lo hi hidx]
  have hJ : Icc (lo hidx) (hi hidx) = J := by rfl
  rw [hJ]
  change (∑ v ∈ V, ∑ j ∈ J, ∑ z₂ ∈ Z₂,
    ∑ z₁ ∈ f041RoughOwnedPairs a u₁, _) = _
  unfold f041W2RoughSlice
  dsimp only
  apply sum_congr rfl
  intro v _
  rw [sum_comm]
  apply sum_congr rfl
  intro z₂ _
  have hz : f041RoughOwnedPairs a u₁ = U₁ ×ˢ R₁ := rfl
  rw [hz]
  simp only [sum_product]
  conv_rhs => simp only [mul_sum]
  let g (r n : ℕ) (f : ℤ) (s j : ℕ) :=
    f041W2Coeff a d k sep S₁ b₁ b₂ i y p₁ p₂ t (v (.inl 3)) n r z₂.2 z₂.1 f *
      f041W2InnerTerm a p₁ S₁ t H (v (.inl 3)) n r z₂.2 z₂.1 s f j
  change _ = ∑ r ∈ R₁, ∑ n ∈ N₂, ∑ f ∈ F, ∑ s ∈ U₁, ∑ j ∈ J, g r n f s j
  simp_rw [sum_comm (s := F) (t := U₁)]
  simp_rw [sum_comm (s := N₂) (t := U₁)]
  rw [sum_comm (s := R₁) (t := U₁)]
  simp_rw [sum_comm (s := F) (t := J)]
  simp_rw [sum_comm (s := N₂) (t := J)]
  simp_rw [sum_comm (s := R₁) (t := J)]
  rw [sum_comm (s := U₁) (t := J)]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro s₁ hs
  apply sum_congr rfl
  intro r₁ _
  unfold f041Core
  dsimp only
  simp only [Function.update_self]
  rw [mul_sum]
  apply sum_congr rfl
  intro n₂ _
  rw [mul_sum]
  apply sum_congr rfl
  intro f _
  exact f041W2_term_eq a d k sep S₁ b₁ b₂ i y p₁ p₂ t H
    (v (.inl 3)) n₂ r₁ z₂.2 z₂.1 s₁ f j (by dsimp [S₁]; positivity)
    (mem_Icc.mp (mem_filter.mp (mem_inter.mp hs).1).1).1

set_option maxHeartbeats 1000000 in
/-- All four owners and both independent smooth labels reconstruct the
literal Fourier prefix exactly, including every cross-owner contribution. -/
theorem actualSquareE3_FourierPrefix_eq_owned_W2
    (a : MediumAtom) (d k sep : ℕ) (H : ℝ)
    (i : Fin 3) (y : E2GridIndex → ℕ) (b₁ b₂ : ℕ)
    (t : ZMod (f041FourierPeriod a)) :
    f041FourierPrefix a d k sep H i y b₁ b₂ t =
      ∑ u₂ ∈ f041RoughOwnerBank a, ∑ u₁ ∈ f041RoughOwnerBank a,
      ∑ p₂ ∈ f041SmoothPairs a, ∑ p₁ ∈ f041SmoothPairs a,
        f041W2RoughSlice a d k sep H i y b₁ b₂ t p₁ p₂ u₁ u₂ := by
  simp_rw [← f041FourierRoughSlice_eq_W2RoughSlice]
  unfold f041FourierPrefix f041FourierRoughSlice
  dsimp only
  let lo := actualSquareE3CellLo a k i
  let hi := Function.update
    (Function.update (Function.update y (.inl 0) (lo (.inl 0)))
      (.inl 1) (lo (.inl 1))) (.inl 2) (lo (.inl 2))
  let V := RectangularAbel.rectangle lo hi
  let P := f041SmoothPairs a
  let A := f041RoughOwnerBank a
  simp_rw [f041RoughPairs_sum_owners]
  let g (v : E2GridIndex → ℕ) (p₂ z₂ p₁ z₁ : ℕ × ℕ) :=
    f041FourierWeight a d b₁ p₁ z₁ t * star (f041UpperWeight a d b₂ p₂ z₂) *
      f041Core a d k sep H i y
        (Function.update (Function.update v (.inl 2) (z₂.1*z₂.2))
          (.inl 1) (z₁.1*z₁.2))
  change (∑ v ∈ V, ∑ p₂ ∈ P, ∑ u₂ ∈ A, ∑ z₂ ∈ f041RoughOwnedPairs a u₂,
    ∑ p₁ ∈ P, ∑ u₁ ∈ A, ∑ z₁ ∈ f041RoughOwnedPairs a u₁, g v p₂ z₂ p₁ z₁) =
    ∑ u₂ ∈ A, ∑ u₁ ∈ A, ∑ p₂ ∈ P, ∑ p₁ ∈ P,
    ∑ v ∈ V, ∑ z₂ ∈ f041RoughOwnedPairs a u₂,
    ∑ z₁ ∈ f041RoughOwnedPairs a u₁, g v p₂ z₂ p₁ z₁
  simp_rw [sum_comm (s := P) (t := A)]
  rw [sum_comm (s := V) (t := A)]
  apply sum_congr rfl
  intro u₂ _
  simp_rw [sum_comm (s := f041RoughOwnedPairs a u₂) (t := A)]
  simp_rw [sum_comm (s := P) (t := A)]
  rw [sum_comm (s := V) (t := A)]
  apply sum_congr rfl
  intro u₁ _
  rw [sum_comm (s := V) (t := P)]
  apply sum_congr rfl
  intro p₂ _
  simp_rw [sum_comm (s := f041RoughOwnedPairs a u₂) (t := P)]
  rw [sum_comm (s := V) (t := P)]

/-- Exact return to the original bare prefix: four upper endpoints, one
common Fourier period, and the full independent-owner W2 sum. -/
theorem actualSquareE3_prefix_eq_four_owned_W2
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    {j k d : ℕ} (hd : d ∈ dyadicCarrier j)
    (sep : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (hy : y ∈ RectangularAbel.rectangle (actualSquareE3CellLo a k i)
      (actualSquareE3CellHi a k (actualSquareE2Cutoff a j k) i)) :
    let H := actualSquareE2Cutoff a j k
    let lo := actualSquareE3CellLo a k i
    let W := fun b₁ b₂ =>
      ∑ t : ZMod (f041FourierPeriod a), (f041FourierEnvelope _ t : ℂ) *
      ∑ u₂ ∈ f041RoughOwnerBank a, ∑ u₁ ∈ f041RoughOwnerBank a,
      ∑ p₂ ∈ f041SmoothPairs a, ∑ p₁ ∈ f041SmoothPairs a,
        f041W2RoughSlice a d k sep H i y b₁ b₂ t p₁ p₂ u₁ u₂
    (∑ x ∈ RectangularAbel.rectangle lo y,
      E3Finite.bareCoefficient a.alphaCarrier d a.residue (-(⌊H⌋₊:ℤ)) H
        (a.U/(Real.log a.scale)^sep) (actualSquareE3BoxCoefficient a d) x) =
      (W (y (.inl 1)) (y (.inl 2)) - W (lo (.inl 1)-1) (y (.inl 2))) -
      (W (y (.inl 1)) (lo (.inl 2)-1) - W (lo (.inl 1)-1) (lo (.inl 2)-1)) := by
  dsimp only
  rw [actualSquareE3_prefix_eq_fourUpperCutoffs ha hd sep i y hy]
  simp_rw [actualSquareE3_upperPrefix_eq_Fourier,
    actualSquareE3_FourierPrefix_eq_owned_W2]

#print axioms f041FourierRoughSlice_eq_W2RoughSlice
#print axioms actualSquareE3_FourierPrefix_eq_owned_W2
#print axioms actualSquareE3_prefix_eq_four_owned_W2
end
end ImbalancedChen.Part3.M001

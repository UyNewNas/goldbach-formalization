import ImbalancedChen.F075V4OwnerWallTransfer

/-!
F075: finite all-rank historical-wall mass for a fixed positive rough
lower exponent. The bound uses the rank of the ACTUAL retained owner.
A label's other members need not be retained themselves. The fixed-alpha
estimate does not authorize choosing alpha after its strip tolerance.
-/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope
noncomputable section
open scoped Classical BigOperators
open P2OriginalLowerCompactStartCapConstructor
open P2LowerFiniteCellRounding (rawSupport label «universe»)
open P2OriginalLowerRoundedCellOwnership
open P5OriginalStartsCommonBetaCount

/-- Every active label, not just a mixed rounded cell, has the actual
rank ceiling furnished by the original raw support theorem. -/
theorem f075_active_label_rank_le (policy : List ℕ → Bool) (N cap d : ℕ)
    (alpha w tau : ℝ) (hN : 1 < (N : ℝ)) (ha : 0 < alpha)
    (hraw : ∀ e ∈ rawSupport policy N cap ((N : ℝ)^alpha) ((N : ℝ)^w),
      (e : ℝ) ≤ (N : ℝ)^topCap)
    (hl : label N tau d ∈ retainedLabels policy N cap ((N : ℝ)^alpha) ((N : ℝ)^w) tau) :
    roundingDivisorRank d ≤ ⌈topCap/alpha⌉₊ := by
  let owner := retainedCellOwner policy N cap ((N : ℝ)^alpha) ((N : ℝ)^w)
    tau (label N tau d)
  obtain ⟨ho,hlabel⟩ := retainedCellOwner_raw_and_label policy N cap _ _ tau hl
  have hr := actual_policy_retained_rank_le_topCap policy alpha w hN ha hraw ho
  rw [rounding_label_rank_eq hlabel] at hr
  exact hr

/-- All historical-wall members of rank at least three, without
multiplying a prefix's weight by an unproved owner multiplicity. -/
def f075AllOwnerWallMembers (policy : List ℕ → Bool) (N cap : ℕ)
    (w z tau seed meshWidth : ℝ) : Finset ℕ :=
  («universe» N cap w z).filter fun d =>
    3 ≤ roundingDivisorRank d ∧
    d ∈ f075OwnerWallMembers policy (roundingDivisorRank d-3) N cap w z tau seed meshWidth

theorem f075_allOwnerWallMembers_rank_le
    (policy : List ℕ → Bool) (N cap d : ℕ) (alpha w tau seed meshWidth : ℝ)
    (hN : 1 < (N : ℝ)) (ha : 0 < alpha)
    (hraw : ∀ e ∈ rawSupport policy N cap ((N : ℝ)^alpha) ((N : ℝ)^w),
      (e : ℝ) ≤ (N : ℝ)^topCap)
    (hd : d ∈ f075AllOwnerWallMembers policy N cap ((N : ℝ)^alpha)
      ((N : ℝ)^w) tau seed meshWidth) :
    roundingDivisorRank d ≤ ⌈topCap/alpha⌉₊ := by
  obtain ⟨_,_,hmem⟩ := Finset.mem_filter.mp hd
  exact f075_active_label_rank_le policy N cap d alpha w tau hN ha hraw
    (Finset.mem_filter.mp hmem).2.2.1

/-- For any upper bound M on the original retained ranks, partition
the actual all-rank member mass by its complete rank, minus three.
Each modulus is counted once. -/
theorem f075_allOwnerWall_mass_eq_rank_sum
    (policy : List ℕ → Bool) (N cap M : ℕ) (w z tau seed meshWidth : ℝ)
    (hrank : ∀ d ∈ f075AllOwnerWallMembers policy N cap w z tau seed meshWidth,
      roundingDivisorRank d ≤ M) :
    (∑ d ∈ f075AllOwnerWallMembers policy N cap w z tau seed meshWidth,
      1/(Nat.totient d : ℝ)) =
    ∑ k ∈ Finset.range (M+1),
      ∑ d ∈ f075OwnerWallMembers policy k N cap w z tau seed meshWidth,
        1/(Nat.totient d : ℝ) := by
  classical
  let U := f075AllOwnerWallMembers policy N cap w z tau seed meshWidth
  have hmap : ∀ d ∈ U, roundingDivisorRank d-3 ∈ Finset.range (M+1) := by
    intro d hd
    exact Finset.mem_range.mpr (by have h := hrank d hd; omega)
  have hfibre (k : ℕ) :
      U.filter (fun d => roundingDivisorRank d-3=k) =
        f075OwnerWallMembers policy k N cap w z tau seed meshWidth := by
    ext d
    constructor
    · intro hd
      obtain ⟨hu,hk⟩ := Finset.mem_filter.mp hd
      exact hk ▸ (Finset.mem_filter.mp hu).2.2
    · intro hd
      have hu := (Finset.mem_filter.mp hd).1
      have hr := (Finset.mem_filter.mp hd).2.1
      have hk : roundingDivisorRank d-3=k := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hu, by omega, hk.symm ▸ hd⟩, hk⟩
  have heq := Finset.sum_fiberwise_of_maps_to hmap (fun d => 1/(Nat.totient d : ℝ))
  calc
    _ = ∑ k ∈ Finset.range (M+1),
        ∑ d ∈ U.filter (fun d => roundingDivisorRank d-3=k),
          1/(Nat.totient d : ℝ) := heq.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hfibre k]

/-- A single positive width and threshold pay the full actual
rough-modulus wall mass for FIXED alpha. This does not claim the width
can be retained when alpha is subsequently decreased. -/
theorem exists_f075_allOwnerWall_mass_lt (alpha w eta : ℝ)
    (ha : 0 < alpha) (haw : alpha < w) (heta : 0 < eta) :
    ∃ width : ℝ, 0 < width ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ (policy : List ℕ → Bool) (N cap : ℕ) (rho meshWidth tau : ℝ),
        N0 ≤ N → 0 ≤ rho → 0 < tau → rho+4*meshWidth+4*tau ≤ width →
        (∀ e ∈ rawSupport policy N cap ((N : ℝ)^alpha) ((N : ℝ)^w),
          (e : ℝ) ≤ (N : ℝ)^topCap) →
        (∑ d ∈ f075AllOwnerWallMembers policy N cap
          ((N : ℝ)^alpha) ((N : ℝ)^w) tau (baselineCap rho) meshWidth,
          1/(Nat.totient d : ℝ)) < eta := by
  classical
  let M := ⌈topCap/alpha⌉₊
  have hsmall : 0 < eta/(M+1:ℝ) := by positivity
  have hper (k : Fin (M+1)) := exists_f075_ownerWall_rank_mass_lt k.val
    alpha w (eta/(M+1:ℝ)) ha haw hsmall
  choose widths hwidths Nlarge hNlarge hmass using hper
  let W := (Finset.univ : Finset (Fin (M+1))).image widths
  have hW : W.Nonempty := ⟨widths 0, Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
  let width := W.min' hW
  have hpos : 0 < width := by
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp (Finset.min'_mem W hW)
    change 0 < W.min' hW
    rw [← he]
    exact hwidths i
  have hle (k : Fin (M+1)) : width ≤ widths k :=
    Finset.min'_le W _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
  obtain ⟨Nstar,hstar⟩ := Finite.exists_le Nlarge
  refine ⟨width,hpos,max 2 Nstar,le_max_left _ _,?_⟩
  intro policy N cap rho meshWidth tau hN hrho ht hw hraw
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hNr : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hNstar : Nstar ≤ N := (le_max_right _ _).trans hN
  have hrank := f075_allOwnerWallMembers_rank_le policy N cap
  rw [f075_allOwnerWall_mass_eq_rank_sum policy N cap M _ _ tau (baselineCap rho)
    meshWidth (fun d hd => hrank d alpha w tau (baselineCap rho) meshWidth hNr ha hraw hd)]
  have hs (k : ℕ) (hk : k ∈ Finset.range (M+1)) :
      (∑ d ∈ f075OwnerWallMembers policy k N cap ((N : ℝ)^alpha)
        ((N : ℝ)^w) tau (baselineCap rho) meshWidth,1/(Nat.totient d : ℝ)) <
        eta/(M+1:ℝ) := by
    let i : Fin (M+1) := ⟨k,Finset.mem_range.mp hk⟩
    exact hmass i policy N cap rho meshWidth tau
      ((hstar i).trans hNstar) hrho ht (hw.trans (hle i))
  calc
    _ < ∑ _k ∈ Finset.range (M+1), eta/(M+1:ℝ) := by
      apply Finset.sum_lt_sum
      · intro k hk
        exact (hs k hk).le
      · exact ⟨0,Finset.mem_range.mpr (Nat.succ_pos M),
          hs 0 (Finset.mem_range.mpr (Nat.succ_pos M))⟩
    _ = eta := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      field_simp

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_active_label_rank_le
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_allOwnerWall_mass_eq_rank_sum
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_allOwnerWall_mass_lt

import ImbalancedChen.F075V4RestoredOwnerWall
import ImbalancedChen.P5OriginalStartsRoundingWalls

/-!
F075: transfer the historical wall from a genuine retained owner to
each member of its rounded label, then bound the complete-rank rough
modulus mass. The rank and positive fine rough cutoff are fixed for
the mass limit. No assertion uniform as that cutoff shrinks is made.
In particular the prefix mass alone is not substituted for the full
rough-modulus mass; suffix multiplicities are retained.
-/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open scoped Classical BigOperators
open P2LowerFiniteCellRounding (label «universe» universe_squarefree)
open P2LowerCanonicalRetainedTrace (canonical_subword_of_universe)
open P2LowerCapPlanIntegerRetention (coordinate)
open P2OriginalLowerRoundedCellOwnership
open P5OriginalStartsCommonBetaCount
open P2OriginalLowerCompactStartCapConstructor

/-- The second historical cube form lifted to the entire ordered word. -/
def f075OwnerCubeForm (k : ℕ) : (Fin (k+3) → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj 0 + (3 : ℝ) • ContinuousLinearMap.proj 1

theorem f075_ownerCubeForm_apply (k : ℕ) (t : Fin (k+3) → ℝ) :
    f075OwnerCubeForm k t = t 0 + 3*t 1 := by
  simp [f075OwnerCubeForm]

theorem f075_ownerCubeForm_ne_zero (k : ℕ) : f075OwnerCubeForm k ≠ 0 := by
  intro h
  have h' := congrArg (fun f : (Fin (k+3) → ℝ) →L[ℝ] ℝ => f (fun _ => 1)) h
  rw [f075_ownerCubeForm_apply] at h'
  norm_num at h'

/-- Every member of the SAME rounded label has the first two actual
log-prime coordinates within tau of its owner. The cube form changes
by at most 4*tau, regardless of the suffix length. -/
theorem f075_same_label_cube_close (k N d owner : ℕ) (tau : ℝ)
    (ht : 0 < tau) (hd : roundingDivisorRank d = k+3)
    (hl : label N tau d = label N tau owner) :
    |f075OwnerCubeForm k (actualPrimeTupleLog N (roundingDivisorTuple (k+3) d)) -
      f075OwnerCubeForm k (actualPrimeTupleLog N (roundingDivisorTuple (k+3) owner))|
      ≤ 4*tau := by
  have ho : roundingDivisorRank owner = k+3 :=
    (rounding_label_rank_eq hl).symm.trans hd
  have h0 := rounding_same_label_close ht hd ho hl (0 : Fin (k+3))
  have h1 := rounding_same_label_close ht hd ho hl (1 : Fin (k+3))
  rw [f075_ownerCubeForm_apply, f075_ownerCubeForm_apply]
  change |coordinate N (roundingDivisorTuple (k+3) d 0) +
      3 * coordinate N (roundingDivisorTuple (k+3) d 1) -
      (coordinate N (roundingDivisorTuple (k+3) owner 0) +
      3 * coordinate N (roundingDivisorTuple (k+3) owner 1))| ≤ 4*tau
  obtain ⟨h0l,h0u⟩ := abs_le.mp h0
  obtain ⟨h1l,h1u⟩ := abs_le.mp h1
  exact abs_le.mpr ⟨by linarith only [h0l,h1l], by linarith only [h0u,h1u]⟩

/-- In the owner historical-miss case, the actual member lies in the
unbuffered historical wall enlarged by the literal rounding mesh. -/
theorem f075_owner_wall_transfers_to_member (k N d owner : ℕ)
    (rho meshWidth tau : ℝ) (hrho : 0 ≤ rho) (ht : 0 < tau)
    (hd : roundingDivisorRank d = k+3)
    (hl : label N tau d = label N tau owner)
    (hmiss : 0 < baselineCap rho -
      f075OwnerCubeForm k (actualPrimeTupleLog N (roundingDivisorTuple (k+3) owner)))
    (hsmall : baselineCap rho -
      f075OwnerCubeForm k (actualPrimeTupleLog N (roundingDivisorTuple (k+3) owner))
      ≤ 4*meshWidth) :
    |f075OwnerCubeForm k (actualPrimeTupleLog N (roundingDivisorTuple (k+3) d)) -
      baselineCap 0| ≤ rho + 4*meshWidth + 4*tau := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp (f075_same_label_cube_close k N d owner tau ht hd hl)
  unfold baselineCap at hmiss hsmall ⊢
  simp only [sub_zero]
  exact abs_le.mpr ⟨by linarith only [hlo,hsmall],
    by linarith only [hhi,hmiss,hrho]⟩

/-- The exact set of rough members of active labels whose actual
retained owner hits the historical-miss strip. This is a superset of
all nonzero small/rough products in those labels. Each d occurs once. -/
def f075OwnerWallMembers (policy : List ℕ → Bool) (k N cap : ℕ)
    (w z tau seed meshWidth : ℝ) : Finset ℕ :=
  («universe» N cap w z).filter fun d =>
    roundingDivisorRank d = k+3 ∧
    label N tau d ∈ retainedLabels policy N cap w z tau ∧
    let owner := retainedCellOwner policy N cap w z tau (label N tau d)
    0 < seed -
      f075OwnerCubeForm k (actualPrimeTupleLog N (roundingDivisorTuple (k+3) owner)) ∧
    seed -
      f075OwnerCubeForm k (actualPrimeTupleLog N (roundingDivisorTuple (k+3) owner))
      ≤ 4*meshWidth

/-- A squarefree actual rough divisor has an injective complete
chronological tuple and its product is the divisor. No injection is
asserted for just the first three coordinates. -/
private theorem f075_complete_tuple_data {r N cap d : ℕ} (w z : ℝ)
    (hd : d ∈ «universe» N cap w z) (hr : roundingDivisorRank d = r) :
    (∏ i, roundingDivisorTuple r d i) = d ∧
    Function.Injective (roundingDivisorTuple r d) := by
  have hword := roundingDivisorTuple_word hr
  have hprod : (∏ i, roundingDivisorTuple r d i) = d := by
    rw [← List.prod_ofFn, hword, List.prod_reverse,
      Nat.prod_primeFactorsList (universe_squarefree N cap w z hd).ne_zero]
  have hsub := (canonical_subword_of_universe N cap w z hd).1
  have hnd := (roughPrimeUniverse_nodup N cap w z).sublist hsub
  rw [← hword] at hnd
  refine ⟨hprod, ?_⟩
  intro i j hij
  apply Fin.ext
  have hi : i.val < (List.ofFn (roundingDivisorTuple r d)).length := by simp
  have hj : j.val < (List.ofFn (roundingDivisorTuple r d)).length := by simp
  have he : (List.ofFn (roundingDivisorTuple r d))[i.val]'hi =
      (List.ofFn (roundingDivisorTuple r d))[j.val]'hj := by
    simpa only [List.getElem_ofFn] using hij
  exact hnd.getElem_inj_iff.mp he

/-- Actual member mass, not owner count or three-coordinate prefix
mass. The entire rank is injected into the actual prime box. -/
theorem f075_ownerWall_rank_mass_le (policy : List ℕ → Bool) (k N cap : ℕ)
    (alpha w rho meshWidth tau width : ℝ)
    (hrho : 0 ≤ rho) (ht : 0 < tau)
    (hwidth : rho + 4*meshWidth + 4*tau ≤ width) :
    (∑ d ∈ f075OwnerWallMembers policy k N cap
      ((N : ℝ)^alpha) ((N : ℝ)^w) tau (baselineCap rho) meshWidth,
      1 / (Nat.totient d : ℝ)) ≤
    actualPrimeAffineWallStripMass N
      (fun _ : Fin (k+3) => alpha) (fun _ => w)
      (fun _ : Fin 1 => f075OwnerCubeForm k) (fun _ => baselineCap 0) width := by
  classical
  let U := f075OwnerWallMembers policy k N cap
    ((N : ℝ)^alpha) ((N : ℝ)^w) tau (baselineCap rho) meshWidth
  let T := (actualPrimeBoxTuples N (fun _ : Fin (k+3) => alpha) (fun _ => w)).filter
    (fun p => actualPrimeTupleLog N p ∈ primeAffineWallStrip
      (fun _ : Fin 1 => f075OwnerCubeForm k) (fun _ => baselineCap 0) width)
  let f := roundingDivisorTuple (k+3)
  have hdata (d : ℕ) (hd : d ∈ U) :
      d ∈ «universe» N cap ((N : ℝ)^alpha) ((N : ℝ)^w) ∧
      roundingDivisorRank d = k+3 :=
    ⟨(Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2.1⟩
  have hT (d : ℕ) (hd : d ∈ U) : f d ∈ T := by
    obtain ⟨hu,hr,hl,hmiss,hsmall⟩ := Finset.mem_filter.mp hd
    let owner := retainedCellOwner policy N cap ((N : ℝ)^alpha) ((N : ℝ)^w)
      tau (label N tau d)
    have hlabel : label N tau owner = label N tau d :=
      (retainedCellOwner_raw_and_label policy N cap _ _ tau hl).2
    apply Finset.mem_filter.mpr
    refine ⟨mem_actualPrimeBoxTuples_iff.mpr (fun i => ?_), ⟨0, ?_⟩⟩
    · exact (mem_roughPrimeUniverse.mp
        (roundingDivisorTuple_mem_carrier _ _ hu hr i)).2
    · exact (f075_owner_wall_transfers_to_member k N d owner rho meshWidth tau
        hrho ht hr hlabel.symm hmiss hsmall).trans hwidth
  have hprod (d : ℕ) (hd : d ∈ U) : (∏ i, f d i) = d :=
    (f075_complete_tuple_data _ _ (hdata d hd).1 (hdata d hd).2).1
  have hinj : Set.InjOn f ↑U := by
    intro d hd e he h
    rw [← hprod d hd, ← hprod e he, h]
  have hsub : U.image f ⊆ T := by
    intro p hp
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hp
    exact hT d hd
  change (∑ d ∈ U, 1/(Nat.totient d : ℝ)) ≤
    ∑ p ∈ T, ∏ i, 1/((p i : ℝ)-1)
  calc
    _ = ∑ d ∈ U, ∏ i, 1/((f d i : ℝ)-1) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [← actualPrimeBoxTuple_reciprocalTotient (Finset.mem_filter.mp (hT d hd)).1
        (f075_complete_tuple_data _ _ (hdata d hd).1 (hdata d hd).2).2, hprod d hd]
    _ = ∑ p ∈ U.image f, ∏ i, 1/((p i : ℝ)-1) :=
      (Finset.sum_image (f := fun p : Fin (k+3) → ℕ => ∏ i, 1/((p i : ℝ)-1)) hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
      actualPrimeBoxWeight_nonneg (Finset.mem_filter.mp hp).1)

/-- The genuine complete-rank rough mass is small if the coarse
history and fine mesh satisfy the width bound for this fixed alpha
and rank. In contrast to the rank-three prefix theorem, the wall
tolerance here depends on alpha and k. -/
theorem exists_f075_ownerWall_rank_mass_lt (k : ℕ) (alpha w eta : ℝ)
    (ha : 0 < alpha) (haw : alpha < w) (heta : 0 < eta) :
    ∃ width : ℝ, 0 < width ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ (policy : List ℕ → Bool) (N cap : ℕ) (rho meshWidth tau : ℝ),
        N0 ≤ N → 0 ≤ rho → 0 < tau → rho+4*meshWidth+4*tau ≤ width →
        (∑ d ∈ f075OwnerWallMembers policy k N cap
          ((N : ℝ)^alpha) ((N : ℝ)^w) tau (baselineCap rho) meshWidth,
          1/(Nat.totient d : ℝ)) < eta := by
  obtain ⟨width,hw,N0,hN0,hmass⟩ :=
    exists_actualPrimeAffineWallStrip_mass_lt ha haw
      (fun _ : Fin 1 => f075OwnerCubeForm k) (fun _ => baselineCap 0)
      (fun _ => f075_ownerCubeForm_ne_zero k) eta heta
  refine ⟨width,hw,N0,hN0,?_⟩
  intro policy N cap rho meshWidth tau hN hrho ht hwidth
  exact (f075_ownerWall_rank_mass_le policy k N cap alpha w rho meshWidth tau width
    hrho ht hwidth).trans_lt (hmass N hN)


/-- Every actual nonzero product with a retained owner in this strip
is included in the complete member mass. No independent owner choice
or injectivity of three-prime prefixes is assumed. -/
theorem f075_active_product_mem_ownerWallMembers
    (policy : List ℕ → Bool) (k N cap : ℕ)
    (w z tau L seed meshWidth : ℝ) (s d : ℕ)
    (hs : s ∈ actualSmallRosserSupport N cap w)
    (hd : d ∈ «universe» N cap w z)
    (hr : roundingDivisorRank d = k+3)
    (hactive : P2LowerFiniteCellBetaCompiler.rho policy N cap w z tau L (s*d) ≠ 0) :
    let owner := retainedCellOwner policy N cap w z tau (label N tau d)
    0 < seed -
      f075OwnerCubeForm k (actualPrimeTupleLog N (roundingDivisorTuple (k+3) owner)) →
    seed -
      f075OwnerCubeForm k (actualPrimeTupleLog N (roundingDivisorTuple (k+3) owner))
      ≤ 4*meshWidth →
    d ∈ f075OwnerWallMembers policy k N cap w z tau seed meshWidth := by
  dsimp only
  intro hmiss hsmall
  exact Finset.mem_filter.mpr ⟨hd, hr,
    label_mem_of_nonzero_rounded_product policy N cap w z tau L hs hd hactive,
    hmiss, hsmall⟩

/-- A compact owner coordinate can leave the half-open compact
interval only within a tau-strip at one of its two endpoints.
This also records the exact top endpoint, rather than treating a
missing compact code as a nonzero fresh row. -/
theorem f075_same_label_compact_endpoint (k N d owner : ℕ)
    (a b tau : ℝ) (ht : 0 < tau)
    (hd : roundingDivisorRank d = k+3)
    (hl : label N tau d = label N tau owner) (i : Fin (k+3))
    (hc : coordinate N (roundingDivisorTuple (k+3) owner i) ∈ Set.Ico a b) :
    coordinate N (roundingDivisorTuple (k+3) d i) ∈ Set.Ico a b ∨
      |coordinate N (roundingDivisorTuple (k+3) d i)-a| ≤ tau ∨
      |coordinate N (roundingDivisorTuple (k+3) d i)-b| ≤ tau := by
  have ho : roundingDivisorRank owner = k+3 :=
    (rounding_label_rank_eq hl).symm.trans hd
  obtain ⟨hlow,hhigh⟩ := abs_le.mp (rounding_same_label_close ht hd ho hl i)
  let x := coordinate N (roundingDivisorTuple (k+3) d i)
  let y := coordinate N (roundingDivisorTuple (k+3) owner i)
  have hy0 : a ≤ y := hc.1
  have hy1 : y < b := hc.2
  by_cases hxa : a ≤ x
  · by_cases hxb : x < b
    · exact Or.inl ⟨hxa,hxb⟩
    · right; right
      have hge : b ≤ x := le_of_not_gt hxb
      change |x-b| ≤ tau
      rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      change x-y ≤ tau at hhigh
      linarith only [hhigh,hy1]
  · right; left
    have hlt : x < a := lt_of_not_ge hxa
    change |x-a| ≤ tau
    rw [abs_of_nonpos (sub_nonpos.mpr hlt.le)]
    change -tau ≤ x-y at hlow
    linarith only [hlow,hy0]


end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_same_label_cube_close
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_owner_wall_transfers_to_member
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_ownerWall_rank_mass_le
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_ownerWall_rank_mass_lt

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_active_product_mem_ownerWallMembers
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_same_label_compact_endpoint

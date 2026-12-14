import ImbalancedChen.F043V4AllGroupMediumSW
import ImbalancedChen.P5ActualAllRankOccurrenceFourierBridge
import ImbalancedChen.P5OriginalPrimeAtlasReserveBranches
import ImbalancedChen.P4BOriginalRankTwoChartScales

/-!
F043.11.rev1 / F043.6.roles. SOURCE CANDIDATE.
Use a nonzero point of the original all-group integerChartWeight
on a fixed complementary fibre. No mode-wise deletion of a dead
geometric fibre. All ranks are literal Fin k, with k<=K.
The atlas-to-Fin occurrence dictionary and uniform fixed geometric
family/ambient support are still caller obligations.
-/
namespace ImbalancedChen.P5Z.F043V4AllGroupLiveWindow
noncomputable section
open Classical Filter
open scoped BigOperators
open ImbalancedChen
open ActualAllRankOccurrenceFourierBridge
open AdmissibleAllRankIntegerGeometricFamily
open ActualEtaPsiOccurrenceBudget (eta eta_zero psi)
open ActualHBPostModulusLogCutoff (completeProduct)
open HBRightClosedDyadicRoles (Block owner owner_owns)
open ActualHBDyadicProductWindow (lower lower_pos owns_bounds)
open OrderedFactorTupleRectangleReindex (rectangle mem_rectangle owns_pos)
open P4BOriginalHighRankComplementBlocks (fibre complement)
open P4BOriginalRankTwoChartScales (psi_window)
open ActualHBMediumBranchPartition (firstMedium firstMedium_some Medium)
open OriginalChartRoughCutoff (argument chartCutoff roughF)
open F043V4AllGroupMediumSW

def localX {t : ℕ} (bs : Fin t → Block) (i : Fin t) (C : Block) : ℝ :=
  (lower (bs i):ℝ)*(lower C:ℝ)

theorem live_fibre_product_bounds {t : ℕ} {bs : Fin t → Block}
    {i : Fin t} {C : Block} {y : Fin t → ℕ} (hy : y ∈ fibre bs i C) :
    localX bs i C ≤ (completeProduct y:ℝ) ∧
      (completeProduct y:ℝ) ≤ 4*localX bs i C := by
  obtain ⟨hr,hc⟩ := Finset.mem_filter.mp hy
  have ho := (mem_rectangle bs y).mp hr
  have hcpos : 0 < complement i y :=
    Finset.prod_pos (fun j _ => owns_pos (ho j))
  have hcomp := owner_owns hcpos
  rw [hc] at hcomp
  have hprod : completeProduct y = y i * complement i y :=
    (Finset.mul_prod_erase Finset.univ y (Finset.mem_univ i)).symm
  have hl := Nat.mul_le_mul (owns_bounds (ho i)).1 (owns_bounds hcomp).1
  have hu := Nat.mul_le_mul (owns_bounds (ho i)).2 (owns_bounds hcomp).2
  rw [←hprod] at hl hu
  refine ⟨by unfold localX; exact_mod_cast hl,?_⟩
  have hupper : completeProduct y ≤ 4*(lower (bs i)*lower C) :=
    hu.trans_eq (by ring)
  unfold localX
  exact_mod_cast hupper

/-- All original group windows follow from the actual grouped smooth
profile. The ambient carrier provides the physical upper support;
no per-slot bound is imposed on zero-profile tuples. -/
theorem live_original_group_windows {kStar t : ℕ} (F : Family kStar)
    {N : ℕ} (hN : 0 < N) (k : Fin (kStar+1))
    (own : Fin t → Fin k.val) (R : Fin k.val → ℝ) (trim : ℝ)
    (y : Fin t → ℕ) (hR : ∀ j, 0 < R j)
    (hw : integerChartWeight F N k own R trim y ≠ 0) :
    (N:ℝ)^(1-trim) < (completeProduct y:ℝ) ∧
      ∀ j, R j/2 < (integerGroupProduct own y j:ℝ) ∧
        (integerGroupProduct own y j:ℝ) < 2*R j := by
  have hprod : (∏ j : Fin k.val, (integerGroupProduct own y j:ℝ)) =
      (completeProduct y:ℝ) := by
    exact_mod_cast complete_product_grouped own y
  unfold integerChartWeight at hw
  have he := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hw).1).2
  have hp := (mul_ne_zero_iff.mp hw).2
  have hden := Real.rpow_pos_of_pos (show (0:ℝ)<N by exact_mod_cast hN) (1-trim)
  refine ⟨?_,?_⟩
  · by_contra hn
    apply he
    apply eta_zero
    have h : (∏ j : Fin k.val, (integerGroupProduct own y j:ℕ) : ℝ) ≤
        (N:ℝ)^(1-trim) := by
      push_cast
      rw [hprod]
      exact le_of_not_gt hn
    exact (div_le_one hden).mpr h
  · intro j
    exact psi_window (hR j) (Finset.prod_ne_zero_iff.mp hp j (Finset.mem_univ _))

theorem group_window_complete_bounds {k t : ℕ} (own : Fin t → Fin k)
    (R : Fin k → ℝ) (y : Fin t → ℕ)
    (hR : ∀ j, 0 < R j)
    (hw : ∀ j, R j/2 ≤ (integerGroupProduct own y j:ℝ) ∧
      (integerGroupProduct own y j:ℝ) ≤ 2*R j) :
    (∏ j,R j)/(2:ℝ)^k ≤ (completeProduct y:ℝ) ∧
      (completeProduct y:ℝ) ≤ (2:ℝ)^k*(∏ j,R j) := by
  have hprod : (∏ j : Fin k, (integerGroupProduct own y j:ℝ)) =
      (completeProduct y:ℝ) := by exact_mod_cast complete_product_grouped own y
  have hlo := Finset.prod_le_prod (s:=Finset.univ)
    (fun j _ => (div_pos (hR j) (by norm_num : (0:ℝ)<2)).le)
    (fun j _ => (hw j).1)
  have hhi := Finset.prod_le_prod (s:=Finset.univ)
    (fun j _ => Nat.cast_nonneg (integerGroupProduct own y j))
    (fun j _ => (hw j).2)
  rw [Finset.prod_div_distrib,hprod] at hlo
  rw [Finset.prod_mul_distrib,hprod] at hhi
  simpa using And.intro hlo hhi

/-- Local scale x belongs to the genuine trimmed complete integer.
The X comparisons pay the original chart constants for all k<=K. -/
theorem live_allGroup_scale {kStar t K : ℕ} (F : Family kStar)
    {N : ℕ} (hN : 0 < N) (k : Fin (kStar+1)) (hk : k.val ≤ K)
    (own : Fin t → Fin k.val) (R : Fin k.val → ℝ) (trim C0 : ℝ)
    (hR : ∀ j, 0 < R j)
    {bs : Fin t → Block} {i : Fin t} {C : Block}
    {y : Fin t → ℕ} (hy : y ∈ fibre bs i C)
    (hw : integerChartWeight F N k own R trim y ≠ 0)
    (hambient : (completeProduct y:ℝ) ≤ C0*N) :
    let x := localX bs i C
    let X := ∏ j,R j
    (1/4:ℝ)*(N:ℝ)^(1-trim) ≤ x ∧ x ≤ C0*N ∧
      X ≤ (2:ℝ)^(K+2)*x ∧ x ≤ (2:ℝ)^K*X := by
  obtain ⟨ht,hg⟩ := live_original_group_windows F hN k own R trim y hR hw
  obtain ⟨hl,hu⟩ := live_fibre_product_bounds hy
  obtain ⟨hXlo,hXhi⟩ := group_window_complete_bounds own R y hR
    (fun j => ⟨(hg j).1.le,(hg j).2.le⟩)
  have hp : (2:ℝ)^k.val ≤ (2:ℝ)^K :=
    pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hk
  have hx0 : 0 ≤ localX bs i C := by unfold localX; positivity
  have hX0 : 0 ≤ ∏ j,R j := Finset.prod_nonneg (fun j _ => (hR j).le)
  have h1 : (∏ j,R j) ≤ (2:ℝ)^k.val*(4*localX bs i C) := by
    have h := (div_le_iff₀ (by positivity : (0:ℝ)<2^k.val)).mp (hXlo.trans hu)
    nlinarith
  refine ⟨by linarith,hl.trans hambient,?_,hl.trans (hXhi.trans
    (mul_le_mul_of_nonneg_right hp hX0))⟩
  calc
    _ ≤ (2:ℝ)^k.val*(4*localX bs i C) := h1
    _ ≤ (2:ℝ)^K*(4*localX bs i C) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by rw [pow_add]; norm_num; ring

/-- Select the actual FIRST medium occurrence of the whole ordered
word, not the largest coordinate or a reselected arithmetic slot. -/
theorem first_original_medium_window {t : ℕ} (bs : Fin t → Block)
    (i : Fin t) (X zeta : ℝ)
    (h : firstMedium (X^(3*zeta)) (X^(1/3+zeta/4)) (List.ofFn bs) = some i.val) :
    X^(3*zeta) ≤ (lower (bs i):ℝ) ∧
      (lower (bs i):ℝ) ≤ X^(1/3+zeta/4) := by
  obtain ⟨hi,hm,_⟩ := firstMedium_some h
  simpa [Medium] using hm

/-- Fixed powers absorb the chart constants before the local atom
is quantified. Only a positive zeta and the fixed rank K are used. -/
theorem eventually_medium_local_window (K : ℕ) {zeta : ℝ}
    (hz : 0 < zeta) (hz' : zeta ≤ 1/128) :
    ∃ x0 : ℝ, 1 < x0 ∧ ∀ x ≥ x0, ∀ X U : ℝ, 0 < X →
      X ≤ (2:ℝ)^(K+2)*x → x ≤ (2:ℝ)^K*X →
      X^(3*zeta) ≤ U → U ≤ X^(1/3+zeta/4) →
      1 < U ∧ x^(2*zeta) ≤ U ∧ U ≤ x^(1/3+zeta/2) ∧ 2*U ≤ x := by
  let d : ℝ := (2:ℝ)^K
  let e : ℝ := (2:ℝ)^(K+2)
  have hd : 0 < d := by dsimp [d]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  have hgap : 0 < 1-(1/3+zeta/2) := by linarith
  obtain ⟨a,ha⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_rpow_atTop hz).eventually_ge_atTop (d^(3*zeta)))
  obtain ⟨b,hb⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_rpow_atTop (show 0<zeta/4 by linarith)).eventually_ge_atTop
      (e^(1/3+zeta/4)))
  obtain ⟨c,hc⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_rpow_atTop hgap).eventually_ge_atTop (2:ℝ))
  refine ⟨max 2 (max a (max b c)),by linarith [le_max_left (2:ℝ) (max a (max b c))],?_⟩
  intro x hx X U hX hXhi hxX hUlo hUhi
  have hx1 : 1 < x := by linarith [le_max_left (2:ℝ) (max a (max b c))]
  have hx0 : 0 < x := by linarith
  have hxa : a≤x := ((le_max_left a (max b c)).trans (le_max_right _ _)).trans hx
  have hxb : b≤x := ((le_max_left b c).trans
    ((le_max_right a (max b c)).trans (le_max_right _ _))).trans hx
  have hxc : c≤x := ((le_max_right b c).trans
    ((le_max_right a (max b c)).trans (le_max_right _ _))).trans hx
  have h1 : x^(2*zeta) ≤ U := by
    have hp := Real.rpow_le_rpow hx0.le hxX (by linarith : 0≤3*zeta)
    rw [Real.mul_rpow hd.le hX.le] at hp
    have h := mul_le_mul_of_nonneg_right (ha x hxa)
      (Real.rpow_nonneg hx0.le (2*zeta))
    rw [←Real.rpow_add hx0,show zeta+2*zeta=3*zeta by ring] at h
    have hh := h.trans hp
    exact (le_of_mul_le_mul_left hh (Real.rpow_pos_of_pos hd _)).trans hUlo
  have h2 : U ≤ x^(1/3+zeta/2) := by
    have hp := Real.rpow_le_rpow hX.le hXhi (by linarith : 0≤1/3+zeta/4)
    rw [Real.mul_rpow he.le hx0.le] at hp
    apply (hUhi.trans hp).trans
    calc
      _ ≤ x^(zeta/4)*x^(1/3+zeta/4) :=
        mul_le_mul_of_nonneg_right (hb x hxb) (Real.rpow_nonneg hx0.le _)
      _ = _ := by rw [←Real.rpow_add hx0]; congr 1 <;> ring
  refine ⟨(Real.one_lt_rpow hx1 (by linarith : 0<2*zeta)).trans_le h1,h1,h2,?_⟩
  calc
    _ ≤ x^(1-(1/3+zeta/2))*x^(1/3+zeta/2) :=
      mul_le_mul (hc x hxc) h2
        (by linarith [Real.one_lt_rpow hx1 (by linarith : 0<2*zeta)]) (Real.rpow_nonneg hx0.le _)
    _ = x := by rw [←Real.rpow_add hx0,show 1-(1/3+zeta/2)+(1/3+zeta/2)=1 by ring,Real.rpow_one]

#print axioms live_fibre_product_bounds
#print axioms live_original_group_windows
#print axioms group_window_complete_bounds
#print axioms live_allGroup_scale
#print axioms first_original_medium_window
#print axioms eventually_medium_local_window
end
end ImbalancedChen.P5Z.F043V4AllGroupLiveWindow

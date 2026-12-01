import ImbalancedChen.P3BM001BDHUniformSW
import ImbalancedChen.P3BM001BDHActualHigh
import ImbalancedChen.P3BM001BDHHighBudget

/-! The filtered BDH estimate on the original MediumAtom family.
The only analytic premise is the manuscript's UniformAuxiliarySW;
the high-conductor mean is supplied by its existing proved theorem.
Every constant precedes the atom, auxiliary integer and modulus cutoff.
The fixed power margin is retained explicitly for the actual caller. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset Filter Topology
open scoped BigOperators

/-- Unweighted ana:filtered-BDH, with the full original auxiliary
coprimality filter and its explicit divisor cost. -/
theorem uniformAuxiliarySW_centeredEnergy_logAccuracy
    {ι : Type*} (F : ι → MediumAtom) (C0 : ℕ)
    (hSW : UniformAuxiliarySW F C0)
    (hU : ∀ i, 1 ≤ (F i).U) (hV : ∀ i, 1 ≤ (F i).V)
    (ha : ∀ i, ∀ n ∈ (F i).alphaCarrier, ‖(F i).alpha n‖ ≤ 1)
    {delta : ℝ} (hdelta : 0 < delta) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 1 < x0 ∧
      ∀ i : ι, x0 ≤ (F i).scale →
      ∀ r H : ℕ, 0 < r → 0 < H → (H : ℝ) ≤ (F i).scale →
        (H : ℝ) ≤ (F i).U * (F i).scale^(-delta) →
        (∑ ell ∈ Icc 1 H,
          centeredEnergy (F i).alphaCarrier (F i).alpha ell r) ≤
          C * (r.divisors.card : ℝ)^(2*C0) * (F i).U^2 /
            (Real.log (F i).scale)^A := by
  let eta : ℝ := min (delta/2) (1/2)
  have heta : 0 < eta := lt_min (by linarith) (by norm_num)
  have hetah : eta ≤ 1/2 := min_le_right _ _
  have hetad : eta ≤ delta/2 := min_le_left _ _
  have heta1 : eta < 1 := lt_of_le_of_lt hetah (by norm_num)
  obtain ⟨CL0, hCL0, xL, hxL, hlow⟩ :=
    uniformAuxSW_lowConductor_logAccuracy F C0 A (2*(A+13)+1) hSW
  let CL : ℝ := CL0^2 * 2^(2^(2*C0+1) : ℕ)
  have hCL : 0 < CL := by dsimp [CL]; positivity
  obtain ⟨CH, hCH, hhigh⟩ := bdhHighEnergy_sum_le heta heta1
  obtain ⟨xG, hgeom⟩ := eventually_atTop.mp
    (eventually_bdhHigh_logBudget A hdelta heta.le hetah hetad)
  let KH : ℝ := 12 * 5^12 * CH
  have hKH : 0 < KH := by dsimp [KH]; positivity
  refine ⟨CL + KH, add_pos hCL hKH,
    max (max xL xG) (Real.exp 2),
    hxL.trans_le ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro i hi r H hr hH hHx hmargin
  let d := F i
  let N := Nat.floor (2*d.U)
  let R := bdhLogConductorCutoff A d.scale
  have hiL : xL ≤ d.scale :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hi
  have hiG : xG ≤ d.scale :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hi
  have hlog : 2 ≤ Real.log d.scale := by
    calc
      2 = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log d.scale := Real.log_le_log (Real.exp_pos 2)
        ((le_max_right _ _).trans hi)
  have hlogpos : 0 < Real.log d.scale := by linarith
  have hU0 : 0 ≤ d.U := (by norm_num : (0 : ℝ) ≤ 1).trans (hU i)
  have hUx : d.U ≤ d.scale :=
    le_mul_of_one_le_right hU0 (hV i)
  have hN : 0 < N := by
    exact (Nat.one_le_floor_iff (2*d.U)).mpr (by linarith [hU i])
  have hNU : (N : ℝ) ≤ 2*d.U := Nat.floor_le (by linarith [hU i])
  have hS : d.alphaCarrier ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨hnl, hnu⟩ := mem_Icc.mp (mem_filter.mp hn).1
    have hc : 1 ≤ Nat.ceil d.U := by
      exact_mod_cast (hU i).trans (Nat.le_ceil d.U)
    exact mem_Icc.mpr ⟨hc.trans hnl, hnu⟩
  have hR : 0 < R := bdhLogConductorCutoff_pos A (by linarith)
  have hRb : (R : ℝ) ≤ (Real.log d.scale)^(2*(A+13)+1) :=
    bdhLogConductorCutoff_le_log_pow A hlog
  have hl := hlow i hiL hU0 r H R hr hH hHx hRb
  have hh := (hhigh N H R r hN hH hR hr d.alphaCarrier d.alpha hS (ha i)).trans
    (hgeom d.scale hiG d.U CH N H (hU i) hUx hCH.le hN hH hNU hHx hmargin)
  have htau : (1 : ℝ) ≤ r.divisors.card := by
    have hmem : 1 ∈ r.divisors := Nat.mem_divisors.mpr ⟨one_dvd r, hr.ne'⟩
    exact_mod_cast (Finset.card_pos.mpr ⟨1, hmem⟩)
  have htaupow : (1 : ℝ) ≤ (r.divisors.card : ℝ)^(2*C0) := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
      htau (2*C0)
  have hhigh' : (∑ ell ∈ Icc 1 H, bdhHighEnergy d.alphaCarrier d.alpha r ell R) ≤
      KH * (r.divisors.card : ℝ)^(2*C0) * d.U^2 / (Real.log d.scale)^A := by
    refine hh.trans ?_
    change KH * d.U^2 / (Real.log d.scale)^A ≤ _
    calc
      _ = KH * 1 * d.U^2 / (Real.log d.scale)^A := by ring
      _ ≤ _ := by gcongr
  calc
    _ = ∑ ell ∈ Icc 1 H,
        (bdhLowEnergy d.alphaCarrier d.alpha r ell R +
          bdhHighEnergy d.alphaCarrier d.alpha r ell R) := by
      apply sum_congr rfl
      intro ell hell
      exact centeredEnergy_eq_low_add_high d.alphaCarrier d.alpha r ell R
        (mem_Icc.mp hell).1 hR
    _ = (∑ ell ∈ Icc 1 H, bdhLowEnergy d.alphaCarrier d.alpha r ell R) +
        ∑ ell ∈ Icc 1 H, bdhHighEnergy d.alphaCarrier d.alpha r ell R :=
      sum_add_distrib
    _ ≤ CL * (r.divisors.card : ℝ)^(2*C0) * d.U^2 / (Real.log d.scale)^A +
        KH * (r.divisors.card : ℝ)^(2*C0) * d.U^2 / (Real.log d.scale)^A :=
      add_le_add hl hhigh'
    _ = _ := by ring

/-- The fixed-divisor-weight version of ana:filtered-BDH. The SW
divisor cost is square-rooted by the exact Cauchy transfer and remains
explicit in the original auxiliary integer. The exponent A is real,
as in the manuscript's arbitrary logarithmic precision convention. -/
theorem uniformAuxiliarySW_weightedCenteredEnergy_logAccuracy
    {ι : Type*} (F : ι → MediumAtom) (C0 : ℕ)
    (hSW : UniformAuxiliarySW F C0)
    (hU : ∀ i, 1 ≤ (F i).U) (hV : ∀ i, 1 ≤ (F i).V)
    (ha : ∀ i, ∀ n ∈ (F i).alphaCarrier, ‖(F i).alpha n‖ ≤ 1)
    {delta : ℝ} (hdelta : 0 < delta) (w : ℕ) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 1 < x0 ∧
      ∀ i : ι, x0 ≤ (F i).scale →
      ∀ r H : ℕ, 0 < r → 0 < H → (H : ℝ) ≤ (F i).scale →
        (H : ℝ) ≤ (F i).U * (F i).scale^(-delta) →
        (∑ ell ∈ Icc 1 H, (ell.divisors.card : ℝ)^w *
          centeredEnergy (F i).alphaCarrier (F i).alpha ell r) ≤
          C * (r.divisors.card : ℝ)^C0 * (F i).U^2 /
            (Real.log (F i).scale)^A := by
  let a := Nat.ceil A
  let j : ℕ := 2^(2*w)
  obtain ⟨C, hC, x0, hx0, hbound⟩ :=
    uniformAuxiliarySW_centeredEnergy_logAccuracy F C0 hSW hU hV ha hdelta (2*a+j)
  let K : ℝ := 6*C*2^j
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K+1, by positivity, max x0 (Real.exp 2),
    hx0.trans_le (le_max_left _ _), ?_⟩
  intro i hi r H hr hH hHx hmargin
  let d := F i
  let l := Real.log d.scale
  let T : ℝ := (r.divisors.card : ℝ)^C0
  let W : ℝ := ∑ ell ∈ Icc 1 H, (ell.divisors.card : ℝ)^w *
    centeredEnergy d.alphaCarrier d.alpha ell r
  have hi0 : x0 ≤ d.scale := (le_max_left _ _).trans hi
  have hxe : Real.exp 2 ≤ d.scale := (le_max_right _ _).trans hi
  have hl : 2 ≤ l := by
    calc
      2 = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ l := Real.log_le_log (Real.exp_pos 2) hxe
  have hl0 : 0 < l := by linarith
  have hx1 : 1 ≤ d.scale := (Real.one_le_exp (by norm_num)).trans hxe
  have hHU : (H : ℝ) ≤ d.U := hmargin.trans
    (mul_le_of_le_one_right (by linarith [hU i])
      (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)))
  have hHR : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hlogH : 1+Real.log (H : ℝ) ≤ 2*l := by
    have hh := Real.log_le_log (by positivity : (0 : ℝ) < H) hHx
    change Real.log (H : ℝ) ≤ l at hh
    linarith
  have hlogH0 : 0 ≤ 1+Real.log (H : ℝ) := by
    have hh := Real.log_nonneg hHR
    linarith
  have hI : Ioc 0 H = Icc 1 H := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  have hs := centeredEnergy_weighted_BDH_transfer d.U (H : ℝ)
    d.alphaCarrier d.alpha (hU i) hHR hHU (Finset.filter_subset _ _)
    (ha i) r w
  simp only [Nat.floor_natCast, hI] at hs
  have hu := hbound i hi0 r H hr hH hHx hmargin
  have hTp : (r.divisors.card : ℝ)^(2*C0) = T^2 := by
    dsimp [T]
    rw [Nat.mul_comm 2 C0, pow_mul]
  have hbudget : W^2 ≤ K*T^2*d.U^4/l^(2*a) := by
    calc
      _ ≤ (∑ ell ∈ Icc 1 H, centeredEnergy d.alphaCarrier d.alpha ell r) *
          (6*d.U^2*(1+Real.log (H : ℝ))^j) := hs
      _ ≤ (C*(r.divisors.card : ℝ)^(2*C0)*d.U^2/l^(2*a+j)) *
          (6*d.U^2*(1+Real.log (H : ℝ))^j) :=
        mul_le_mul_of_nonneg_right hu (by positivity)
      _ ≤ (C*(r.divisors.card : ℝ)^(2*C0)*d.U^2/l^(2*a+j)) *
          (6*d.U^2*(2*l)^j) := by gcongr
      _ = _ := by
        rw [hTp, pow_add l (2*a) j, mul_pow]
        dsimp [K]
        field_simp [hl0.ne'] <;> ring
  have hKsq : K ≤ (K+1)^2 := by nlinarith
  have hsq : W^2 ≤ ((K+1)*T*d.U^2/l^a)^2 := by
    calc
      _ ≤ K*T^2*d.U^4/l^(2*a) := hbudget
      _ ≤ (K+1)^2*T^2*d.U^4/l^(2*a) := by gcongr
      _ = _ := by
        simp only [div_pow, mul_pow, ←pow_mul, show 2*a=a*2 by omega] <;>
          norm_num <;> ring
  have hnonneg : 0 ≤ (K+1)*T*d.U^2/l^a := by dsimp [T]; positivity
  have hW : W ≤ (K+1)*T*d.U^2/l^a := by nlinarith only [hsq, hnonneg]
  refine hW.trans ?_
  change (K+1)*T*d.U^2/l^a ≤ (K+1)*T*d.U^2/l^A
  have hp : l^A ≤ l^a := by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil A)
  exact div_le_div_of_nonneg_left (by dsimp [T]; positivity)
    (Real.rpow_pos_of_pos hl0 A) hp

/-- Literal `ana:filtered-BDH` cutoff and divisor cost. The factor eight
is absorbed into a single threshold before the atom and the auxiliary
integer are selected. Real divisor orders are dominated by their ceiling.
The source has `Y = Q*D >= 1` and `Y <= U*x^(-sigma/3)`. -/
theorem uniformAuxiliarySW_filteredBDH
    {ι : Type*} (F : ι → MediumAtom) (C0 : ℕ)
    (hSW : UniformAuxiliarySW F C0)
    (hU : ∀ i, 1 ≤ (F i).U) (hV : ∀ i, 1 ≤ (F i).V)
    (ha : ∀ i, ∀ n ∈ (F i).alphaCarrier, ‖(F i).alpha n‖ ≤ 1)
    {sigma : ℝ} (hsigma : 0 < sigma) (w A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 1 < x0 ∧
      ∀ i : ι, x0 ≤ (F i).scale →
      ∀ (r : ℕ) (Y : ℝ), 0 < r → 1 ≤ Y →
        Y ≤ (F i).U * (F i).scale^(-sigma/3) →
        (∑ ell ∈ Icc 1 (Nat.floor (8*Y)), (ell.divisors.card : ℝ)^w *
          centeredEnergy (F i).alphaCarrier (F i).alpha ell r) ≤
          C * (r.divisors.card : ℝ)^(2*C0) * (F i).U^2 /
            (Real.log (F i).scale)^A := by
  obtain ⟨C, hC, xB, hxB, hbound⟩ :=
    uniformAuxiliarySW_weightedCenteredEnergy_logAccuracy F C0 hSW hU hV ha
      (by linarith : 0 < sigma/6) (Nat.ceil w) A
  obtain ⟨x8, hx8⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (by linarith : 0 < sigma/6)).eventually_ge_atTop (8 : ℝ))
  refine ⟨C, hC, max (max xB x8) (Real.exp 2),
    hxB.trans_le ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro i hi r Y hr hY hmargin
  let d := F i
  let H := Nat.floor (8*Y)
  have hiB : xB ≤ d.scale :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hi
  have hi8 : x8 ≤ d.scale :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hi
  have hxe : Real.exp 2 ≤ d.scale := (le_max_right _ _).trans hi
  have hx1 : 1 ≤ d.scale := (Real.one_le_exp (by norm_num)).trans hxe
  have hx0 : 0 < d.scale := zero_lt_one.trans_le hx1
  have hU0 : 0 ≤ d.U := zero_le_one.trans (hU i)
  have hUx : d.U ≤ d.scale := le_mul_of_one_le_right hU0 (hV i)
  have hH : 0 < H := (Nat.one_le_floor_iff (8*Y)).mpr (by linarith)
  have hfloor : (H : ℝ) ≤ 8*Y := Nat.floor_le (by linarith)
  have hHmargin : (H : ℝ) ≤ d.U * d.scale^(-(sigma/6)) := by
    calc
      _ ≤ 8*Y := hfloor
      _ ≤ 8*(d.U*d.scale^(-sigma/3)) :=
        mul_le_mul_of_nonneg_left hmargin (by norm_num)
      _ = d.U*(8*d.scale^(-sigma/3)) := by ring
      _ ≤ d.U*(d.scale^(sigma/6)*d.scale^(-sigma/3)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hx8 d.scale hi8) (by positivity)) hU0
      _ = d.U*d.scale^(-(sigma/6)) := by
        rw [← Real.rpow_add hx0]
        congr 2
        ring
  have hHU : (H : ℝ) ≤ d.U := hHmargin.trans
    (mul_le_of_le_one_right hU0
      (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)))
  have hHx : (H : ℝ) ≤ d.scale := hHU.trans hUx
  have hrealWeight :
      (∑ ell ∈ Icc 1 H, (ell.divisors.card : ℝ)^w *
        centeredEnergy d.alphaCarrier d.alpha ell r) ≤
      ∑ ell ∈ Icc 1 H, (ell.divisors.card : ℝ)^(Nat.ceil w) *
        centeredEnergy d.alphaCarrier d.alpha ell r := by
    apply sum_le_sum
    intro ell hell
    have hell0 : 0 < ell := (mem_Icc.mp hell).1
    have htau : (1 : ℝ) ≤ ell.divisors.card := by
      exact_mod_cast (Finset.card_pos.mpr
        ⟨1, Nat.one_mem_divisors.mpr hell0.ne'⟩)
    have hw : (ell.divisors.card : ℝ)^w ≤
        (ell.divisors.card : ℝ)^(Nat.ceil w) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le htau (Nat.le_ceil w)
    apply mul_le_mul_of_nonneg_right hw
    unfold centeredEnergy
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hh := hbound i hiB r H hr hH hHx hHmargin
  have htau : (1 : ℝ) ≤ r.divisors.card := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hr.ne'⟩)
  have htaupow : (r.divisors.card : ℝ)^C0 ≤ (r.divisors.card : ℝ)^(2*C0) :=
    pow_le_pow_right₀ htau (by omega)
  refine (hrealWeight.trans hh).trans ?_
  gcongr
  exact Real.rpow_nonneg (Real.log_nonneg hx1) A

end
end ImbalancedChen.Part3.M001

import ImbalancedChen.P3BActualJointSingleton
import ImbalancedChen.Part3LongSlotBrunNormalization
import ImbalancedChen.P3BActualTwoLongProfile
import ImbalancedChen.P3BActualNoMediumShortSupport
import ImbalancedChen.P5ActualHBMediumRoleSupports
import Batteries.Tactic.OpenPrivate

/-! The one-long part of the original singleton Heath–Brown expansion
in 1106 `coef:prime-product-insertion` and `app:brun`. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedCompiler

noncomputable section
open Classical Filter Finset Part3
open scoped BigOperators Topology
open P5Z.ActualRoughHeathBrownWords P5Z.HBRightClosedDyadicRoles
open P5Z.ActualHBDyadicOccurrenceFamily P5Z.ActualHBDyadicProductWindow
open P5Z.ActualHBMediumBranchPartition P5Z.ActualHBMediumRoleSupports
open P3BActualHBSelectedOccurrence P3BActualNoMediumShortSupport
open P3BActualTwoLongFibres P3BActualTwoLongProfile P3BActualMediumRoleProfile
open P3BSharpTwoLongMellin P3BActualSmoothFourierInsertion P3BActualSmoothChartPartition P4B
open AnalyticNumberTheory.Mertens
open OriginalCommonBetaActualParameters OriginalJointPresievedArithmeticSupport
open private weighted_Ioc_prefix_bound from ImbalancedChen.P3BSharpTwoLongMellin
open private mass mass_selectedShort_le lower_mul_erased from ImbalancedChen.P3BActualTwoLongMass
open private selectedLong_nonzero_mem sum_eq_of_mutual_support from ImbalancedChen.P3BActualTwoLongFibres
open private sum_mul_finiteProductKernel from ImbalancedChen.Part3PrimeProductChartTransfer
open private part3LongSlotWeightedAP from ImbalancedChen.Part3LongSlotBrunTransfer

open private dyadicCutoff_lo dyadicCutoff_hi from ImbalancedChen.P3BActualSmoothChartPartition
open private jointSingletonTrim from ImbalancedChen.P3BActualJointSingleton

set_option autoImplicit false

private def oneLongKernel (Q S P : Finset ℕ) (N : ℕ)
    (rho α : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ q ∈ Q, rho q * ∑ m ∈ S,
    α m * finiteProductKernel q N (m * n) * (brunRoughIndicator P n : ℂ)

private theorem oneLongKernel_prefix
    (Q S P : Finset ℕ) (N L U : ℕ) (rho α : ℕ → ℂ) :
    (∑ n ∈ Ioc L U, oneLongKernel Q S P N rho α n) =
      part3LongSlotWeightedSignedError S Q α rho L U N
        (fun n => (brunRoughIndicator P n : ℝ)) := by
  unfold oneLongKernel part3LongSlotWeightedSignedError
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← mul_sum, sum_comm]
  congr 1
  apply sum_congr rfl
  intro m _
  have h_eq : (part3LongSlotWeightedRemainder L U q N m
      (fun n => (brunRoughIndicator P n : ℝ)) : ℂ) =
      ∑ n ∈ Ioc L U, (brunRoughIndicator P n : ℂ) * finiteProductKernel q N (m*n) := by
    rw [sum_mul_finiteProductKernel]
    simp only [part3LongSlotWeightedRemainder, part3LongSlotWeightedAP, part3LongSlotWeightedMean,
      sum_filter, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_intCast]
  rw [h_eq, mul_sum]
  apply sum_congr rfl
  intro n _
  ring

private theorem eventually_modulated_oneLong (θ : ℝ) (hθ : θ < 1)
    (A K : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ (S Q P : Finset ℕ) (α rho : ℕ → ℂ) (L H z : ℕ),
      1 ≤ z → (z : ℝ) ≤ (N : ℝ) ^ (2 / (Real.log (Real.log (N : ℝ))) ^ 3) →
      (∀ p ∈ P, p.Prime ∧ p ≤ z) → (∀ q ∈ Q, 0 < q) → (∀ q ∈ Q, N.Coprime q) →
      (∑ m ∈ S, ‖α m‖) * (∑ q ∈ Q, ‖rho q‖) ≤ (N : ℝ) ^ θ →
      (∑ m ∈ S, ‖α m‖) * (H : ℝ) * (∑ q ∈ Q, ‖rho q‖ / q.totient) ≤
        C * (N : ℝ) * Real.log (N : ℝ) ^ K →
      ∀ f : ℕ → ℂ,
      ‖∑ n ∈ Ioc L H, f n * oneLongKernel Q S P N rho α n‖ ≤
        intervalVariation L H f * ((N : ℝ) / Real.log (N : ℝ) ^ A) := by
  have h := tendsto_natCast_atTop_atTop.eventually
    (eventually_longSlot_brunRough_logAccuracy θ hθ A K C 1 hC zero_lt_one)
  filter_upwards [h, eventually_one_le_nat_log] with N hN hlog
  intro S Q P α rho L H z hz hzx hP hq ha hmass hmean f
  apply weighted_Ioc_prefix_bound L H f _ _ (by positivity : 0 ≤ (N : ℝ) / Real.log (N : ℝ) ^ A)
  intro U hU
  rw [oneLongKernel_prefix]
  have hmeanU :
      (∑ m ∈ S, ‖α m‖) * (U : ℝ) * (∑ q ∈ Q, ‖rho q‖ / q.totient) ≤
        C * (N : ℝ) * Real.log (N : ℝ) ^ K := by
    refine le_trans ?_ hmean
    gcongr
  simpa only [one_mul] using hN S Q P α rho L U N z hz hzx hP hq ha hmass hmeanU

/-- One original group's signed Heath–Brown order coefficient at the
group's own Mellin frequency, before the unit-modulus chart-centre phase. -/
def singletonRetainedMass (z y eta : ℝ) (o : Fin 3) (row : List Block) (n : ℕ) : ℂ :=
  orderScalar o * blockCoefficient z y o.val n row * (n : ℂ) ^ (Complex.I * (eta : ℂ))

private theorem singletonRetainedMass_eq_fibres
    (z y eta : ℝ) (o : Fin 3) (row : List Block) (hlen : row.length = 2 * (o.val + 1))
    (i : Fin row.length) (S : Finset ℕ)
    (hS : ∀ m, selectedShortCoefficient z y eta o row i m ≠ 0 → m ∈ S)
    {b : ℕ} (hb : 0 < b) :
    singletonRetainedMass z y eta o row b =
      finiteProductMass (selectedCarrier (row[i.val]'i.isLt) ×ˢ S) (fun d => d.1 * d.2)
        (fun d => selectedLongCoefficient z y eta o row hlen i d.1 *
          selectedShortCoefficient z y eta o row i d.2) b := by
  let f := selectedLongCoefficient z y eta o row hlen i
  let α := selectedShortCoefficient z y eta o row i
  let F := selectedCarrier (row[i.val]'i.isLt) ×ˢ S
  let term (d : ℕ × ℕ) : ℂ := if d.1*d.2=b then f d.1 * α d.2 else 0
  have hdiv :
      singletonRetainedMass z y eta o row b = ∑ d ∈ b.divisorsAntidiagonal, term d := by
    rw [singletonRetainedMass, blockCoefficient_eq_selectedOccurrence z y o.val b row hlen i.isLt,
      mul_sum, sum_mul]
    apply sum_congr rfl
    intro d hd
    have he := (Nat.mem_divisorsAntidiagonal.mp hd).1
    rw [show term d = f d.1 * α d.2 by simp only [term, if_pos he]]
    rw [← he, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    simp only [f, α, selectedLongCoefficient, selectedShortCoefficient]
    ring
  rw [hdiv]
  change (∑ d ∈ b.divisorsAntidiagonal, term d) = ∑ d ∈ F, term d
  apply sum_eq_of_mutual_support
  · intro d hd hn
    have he := (Nat.mem_divisorsAntidiagonal.mp hd).1
    have hw : f d.1 * α d.2 ≠ 0 := by simpa only [term, if_pos he] using hn
    exact mem_product.mpr ⟨selectedLong_nonzero_mem _ _ _ _ _ _ _ _ (mul_ne_zero_iff.mp hw).1,
      hS _ (mul_ne_zero_iff.mp hw).2⟩
  · intro d _ ht
    by_contra hn
    have he : d.1 * d.2 ≠ b := fun he => hn (Nat.mem_divisorsAntidiagonal.mpr ⟨he, hb.ne'⟩)
    exact ht (if_neg he)

private theorem singletonRetainedError_eq_oneLong
    (N k : ℕ) (z y eta : ℝ) (o : Fin 3) (row : List Block)
    (hlen : row.length = 2 * (o.val + 1)) (i : Fin row.length)
    (hb : row[i.val]'i.isLt = .dyadic k) (hU : (1 : ℝ) < ((2^k:ℕ):ℝ))
    (r : Role) (hrEq : (roles o.val)[i.val]'(by rw [roles_length,←hlen]; exact i.isLt) = r)
    (hr : r = .one ∨ r = .logarithm) (hz : 0 ≤ z) (hH : 2^(k+1) ≤ 2*N)
    (Q : Finset ℕ) (rho : ℕ → ℂ)
    (hS : ∀ m, selectedShortCoefficient z y eta o row i m ≠ 0 → m ∈ Icc 1 N) :
    let α := selectedShortCoefficient z y eta o row i
    let P := primesUpTo (Nat.floor z)
    finiteProductSignedError (Icc 1 (2*N*N)) Q N rho (singletonRetainedMass z y eta o row) =
      (roleScalar ((2^k:ℕ):ℝ) r : ℂ) *
        ∑ n ∈ Ioc (2^k) (2^(k+1)), longProfile k r eta n * oneLongKernel Q (Icc 1 N) P N rho α n := by
  intro α P
  let J := Ioc (2^k) (2^(k+1))
  let S := Icc 1 N
  let f := selectedLongCoefficient z y eta o row hlen i
  let B := Icc 1 (2*N*N)
  let w (d : ℕ × ℕ) : ℂ := f d.1 * α d.2
  have hMass (b : ℕ) (hbB : b ∈ B) :
      singletonRetainedMass z y eta o row b =
        finiteProductMass (J ×ˢ S) (fun d => d.1*d.2) w b := by
    have h := singletonRetainedMass_eq_fibres z y eta o row hlen i S hS (mem_Icc.mp hbB).1
    rw [hb] at h
    exact h
  have hB (d : ℕ × ℕ) (hd : d ∈ J ×ˢ S) (_ : w d ≠ 0) : d.1*d.2 ∈ B := by
    obtain ⟨hFirst, hSecond⟩ := mem_product.mp hd
    obtain ⟨hp, hHi⟩ := mem_Ioc.mp hFirst
    obtain ⟨hlo, hN⟩ := mem_Icc.mp hSecond
    exact mem_Icc.mpr ⟨Nat.mul_pos ((Nat.zero_le _).trans_lt hp) hlo,
      Nat.mul_le_mul (hHi.trans hH) hN⟩
  have hleft : finiteProductSignedError B Q N rho (singletonRetainedMass z y eta o row) =
      ∑ q ∈ Q, rho q * ∑ n ∈ J, ∑ m ∈ S, f n * α m * finiteProductKernel q N (n*m) := by
    have hreplace : finiteProductSignedError B Q N rho (singletonRetainedMass z y eta o row) =
        finiteProductSignedError B Q N rho (finiteProductMass (J ×ˢ S) (fun d => d.1*d.2) w) := by
      unfold finiteProductSignedError
      apply sum_congr rfl
      intro q _
      congr 1
      exact sum_congr rfl fun b hb => by rw [hMass b hb]
    rw [hreplace, finiteProductSignedError_fibres _ _ _ _ _ _ _ hB]
    simp only [sum_product, w]
  change finiteProductSignedError B Q N rho (singletonRetainedMass z y eta o row) = _
  rw [hleft]
  simp only [oneLongKernel]
  simp_rw [mul_sum]
  rw [sum_comm (s := Q) (t := J)]
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro m _
  rw [show f n = _ from selectedLongCoefficient_eq_profile z y eta hz o row hlen i k hb hU r hrEq hr n hn]
  rw [Nat.mul_comm n m]
  ring

private theorem erasedLowerProduct_le {row : List Block} (i : Fin row.length) {A : ℝ}
    (hA : 0 ≤ A)
    (hs : ∀ k (hk : k < row.length), k ≠ i.val → (lower (row[k]'hk) : ℝ) ≤ A) :
    (((row.eraseIdx i.val).map lower).prod : ℝ) ≤ A ^ (row.length - 1) := by
  have bound (bs : List Block) (hs : ∀ b ∈ bs, (lower b : ℝ) ≤ A) :
      ((bs.map lower).prod : ℝ) ≤ A ^ bs.length := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.prod_cons, Nat.cast_mul, List.length_cons, pow_succ']
      exact mul_le_mul (hs b (by simp)) (ih (fun d hd => hs d (by simp [hd])))
        (Nat.cast_nonneg _) hA
  have h := bound (row.eraseIdx i.val) (fun b hb => by
    obtain ⟨k, hk, hne, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp hb
    exact hs k hk hne)
  rwa [List.length_eraseIdx_of_lt i.isLt] at h

private def shortLogConstant : ℝ := (2 : ℝ) ^ 5

private theorem eventually_original_singleton_short_mass {ζ : ℝ} (hζ : 0 < ζ)
    (hpower : 30 * ζ < 1 / 20) :
    ∀ᶠ N : ℕ in atTop, ∀ (X z y eta : ℝ) (o : Fin 3) (row : List Block),
      row.length = 2*(o.val+1) → ∀ i : Fin row.length,
      1 ≤ X → X ≤ 2*N →
      (∀ k (hk : k < row.length), k ≠ i.val → (lower (row[k]'hk) : ℝ) < originalLower X ζ) →
      let α := selectedShortCoefficient z y eta o row i
      (∀ m, α m ≠ 0 → m ∈ Icc 1 N) ∧
      (∑ m ∈ Icc 1 N, ‖α m‖) ≤ (N : ℝ) ^ (1 / 20 : ℝ) := by
  have hSupp := eventually_const_mul_rpow_le_rpow 64
    (alpha := (1/40 : ℝ)) (beta := 1) (by norm_num)
  have hPower := tendsto_natCast_atTop_atTop.eventually
    (eventually_const_mul_log_rpow_le_rpow (6 * shortLogConstant) 5 (1 / 40 : ℝ) (by norm_num))
  filter_upwards [hSupp, hPower, eventually_one_le_nat_log, eventually_ge_atTop (2 : ℕ)]
    with N hSuppN hPowerN hlog hN
  intro X z y eta o row hlen i hX hXN hs α
  let a := originalLower X ζ
  have ha : 1 ≤ a := Real.one_le_rpow hX (by positivity)
  have hlen5 : row.length - 1 ≤ 5 := by have := o.isLt; omega
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hsmall : a ^ (5 : ℕ) ≤ 2 * (N : ℝ) ^ (1 / 40 : ℝ) := by
    calc
      _ = X ^ (15*ζ) := by
        dsimp [a, originalLower]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hX)]
        congr 1
        norm_num
        ring
      _ ≤ X ^ (1 / 40 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
      _ ≤ (2*(N:ℝ)) ^ (1 / 40 : ℝ) := Real.rpow_le_rpow (by linarith) hXN (by norm_num)
      _ ≤ 2 * (N:ℝ) ^ (1 / 40 : ℝ) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg _)]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  constructor
  · intro m hn
    have hrest : ((occurrenceFactors z y (roles o.val) row).eraseIdx i.val).prod m ≠ 0 := by
      intro hz
      exact hn (by simp only [α, selectedShortCoefficient, hz, mul_zero, zero_mul])
    obtain ⟨hm, hbound⟩ := erasedOccurrenceProduct_positive_le_short z y (roles o.val) row
      ((roles_length o.val).trans hlen.symm) i ha hs hrest
    apply mem_Icc.mpr
    refine ⟨hm, ?_⟩
    have ha' : 1 ≤ 2*a := by linarith
    have hh : (m:ℝ) ≤ N := by
      calc
        _ ≤ (2*a)^(row.length-1) := hbound
        _ ≤ (2*a)^(5:ℕ) := pow_le_pow_right₀ ha' hlen5
        _ = 32*a^(5:ℕ) := by rw [mul_pow]; norm_num
        _ ≤ 64*(N:ℝ)^(1/40:ℝ) := by linarith only [hsmall]
        _ ≤ _ := by simpa only [Real.rpow_one] using hSuppN
    exact_mod_cast hh
  · have hprod := erasedLowerProduct_le i (zero_le_one.trans ha) (fun k hk hne => (hs k hk hne).le)
    let L := Real.log (N:ℝ)
    have hL : 1 ≤ L := hlog
    have hTwoL : 1+L≤2*L := by linarith
    have hmass (h : 1 ≤ 1+L) := pow_le_pow_right₀ h hlen5
    calc
      _ ≤ 3*(1+L)^(row.length-1)*(((row.eraseIdx i.val).map lower).prod:ℝ) :=
        mass_selectedShort_le N z y eta o row hlen i
      _ ≤ 3*(1+L)^(5:ℕ)*a^(5:ℕ) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hmass (by linarith)) (by norm_num))
          (hprod.trans (pow_le_pow_right₀ ha hlen5)) (by positivity) (by positivity)
      _ ≤ 3*(2*L)^(5:ℕ)*(2*(N:ℝ)^(1/40:ℝ)) := by
        gcongr
      _ = ((6*shortLogConstant)*L^(5:ℕ))*(N:ℝ)^(1/40:ℝ) := by
        rw [shortLogConstant, mul_pow]
        ring
      _ ≤ (N:ℝ)^(1/40:ℝ)*(N:ℝ)^(1/40:ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [L, Real.rpow_ofNat] using hPowerN
      _ = (N:ℝ)^(1/20:ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num

private theorem singleton_retained_carrier (N : ℕ) (z y eta : ℝ)
    (o : Fin 3) (row : List Block) {p : ℕ} (hpN : p ≤ N)
    (hz : 0 ≤ z) (hp : blockCoefficient z y o.val p row ≠ 0)
    (Q : Finset ℕ) (rho : ℕ → ℂ) (hN : 32 ≤ N) :
    finiteProductSignedError (Icc 1 (64*N)) Q N rho (singletonRetainedMass z y eta o row) =
      finiteProductSignedError (Icc 1 (2*N*N)) Q N rho (singletonRetainedMass z y eta o row) := by
  have hprod := (actual_block_product_window hz hp).2.1
  have hj : o.val ∈ Finset.range 3 := Finset.mem_range.mpr o.isLt
  unfold finiteProductSignedError
  apply sum_congr rfl
  intro q _
  congr 1
  apply Finset.sum_subset
  · intro b hb
    have h : 64*N ≤ 2*N*N := by
      have hN' : 64 ≤ 2*N := by omega
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right N hN'
    exact mem_Icc.mpr ⟨(mem_Icc.mp hb).1, (mem_Icc.mp hb).2.trans h⟩
  · intro b hb hb'
    have hz0 : blockCoefficient z y o.val b row = 0 := by
      by_contra h
      have hcap := (actual_block_six_slot_window hz hj h).2.2
      exact hb' (mem_Icc.mpr ⟨(mem_Icc.mp hb).1,
        hcap.trans (Nat.mul_le_mul_left 64 (hprod.trans hpN))⟩)
    simp only [singletonRetainedMass, hz0, mul_zero, zero_mul]

/-- The original single-group dyadic window on C's actual smooth test. -/
def jointSingletonChartWeight (A N : ℕ) (κ : ℝ) (j : ℕ) (t : Fin 1 → Fin (N + 1)) : ℝ :=
  jointSingletonSmoothWeight A N κ t *
    originalDyadicChartWeight dyadicCutoff 0 (fun _ => j) t

/-- A single original group has doubled scale (2R), so the rough cutoff
uses that scale before choosing any Heath–Brown order or occurrence. -/
def singletonChartRoughness (K j : ℕ) : ℝ :=
  roughChartCutoff K (2 * (2 : ℝ)^j)

private theorem occupied_singleton_chart_bounds {A N : ℕ} {κ : ℝ} {j : ℕ}
    {t : Fin 1 → Fin (N + 1)} (hN : 0 < N)
    (ht : jointSingletonChartWeight A N κ j t ≠ 0) :
    (N : ℝ)^(1-κ) ≤ 2*(2:ℝ)^j ∧ (2:ℝ)^j ≤ 2*N := by
  have hT := mul_ne_zero_iff.mp ht
  have hWindow : originalDyadicWindow dyadicCutoff (j : ℤ) ((t 0).val : ℝ) ≠ 0 := by
    simpa only [originalDyadicChartWeight, Fin.prod_univ_one, zero_add] using hT.2
  have hw := originalDyadicWindow_support dyadicCutoff (j : ℤ) ((t 0).val : ℝ)
    dyadicCutoff_lo dyadicCutoff_hi hWindow
  rw [zpow_natCast] at hw
  have hLow := (lt_div_iff₀ (by positivity)).mp hw.1
  have hHigh := (div_lt_iff₀ (by positivity)).mp hw.2
  have hpN : ((t 0).val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (t 0).isLt
  have ha : 0 < (N : ℝ) ^ (1-κ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  have hcut := (mul_ne_zero_iff.mp hT.1).2
  unfold jointSingletonTrim at hcut
  have hn := smoothGateUpperStep_nonzero_support (by norm_num : (0 : ℝ) < 1) hcut
  simp only [labelledProduct, Fin.prod_univ_one] at hn
  have hratio : 1 < ((t 0).val : ℝ) / (N : ℝ) ^ (1-κ) := by linarith
  have hp : (N : ℝ) ^ (1-κ) < ((t 0).val : ℝ) := by
    simpa only [one_mul] using (lt_div_iff₀ ha).mp hratio
  exact ⟨(hp.trans hHigh).le, by linarith⟩

private theorem eventually_singleton_rough_budget (K : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, ∀ j : ℕ, (N : ℝ)^a ≤ 2*(2:ℝ)^j → (2:ℝ)^j ≤ 2*N →
      1 ≤ Nat.floor (singletonChartRoughness K j) ∧
      ((Nat.floor (singletonChartRoughness K j):ℕ):ℝ) ≤
        (N:ℝ)^(2/(Real.log (Real.log (N:ℝ)))^3) := by
  let C : ℝ := (2:ℝ)^(6*K+2)*4
  have hlo : ∀ᶠ N : ℕ in atTop, Real.exp (Real.exp 3) ≤ (N:ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  have hhi : ∀ᶠ N : ℕ in atTop, C*(N:ℝ) ≤ (N:ℝ)^2 := by
    simpa only [Real.rpow_one, Real.rpow_natCast] using
      (eventually_const_mul_rpow_le_rpow C (alpha:=1) (beta:=((2:ℕ):ℝ)) (by norm_num))
  filter_upwards [hlo, hhi, tendsto_natCast_atTop_atTop.eventually
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1),
    eventually_ge_atTop (2:ℕ)] with N hLo hHi hLL hN
  intro j hLow hUp
  let v := (2:ℝ)^(6*K+2)*(2*(2:ℝ)^j)
  have hvLo : Real.exp (Real.exp 3) ≤ v :=
    hLo.trans (hLow.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))))
  have hvHi : v ≤ (N:ℝ)^2 := by
    refine le_trans ?_ hHi
    dsimp [v,C]
    calc
      _ ≤ (2:ℝ)^(6*K+2)*(2*(2*N)) := by gcongr
      _ = _ := by ring
  have hv1 : 1 ≤ v := (Real.one_lt_exp_iff.mpr (Real.exp_pos 3)).le.trans hvLo
  let z := singletonChartRoughness K j
  have hz1 : 1 ≤ z := by
    change 1 ≤ v ^ (1/(Real.log (Real.log v))^3)
    apply Real.one_le_rpow hv1
    have hlog : Real.exp 3 ≤ Real.log v := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (Real.exp 3)) hvLo
    have hloglog : 3 ≤ Real.log (Real.log v) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 3) hlog
    exact div_nonneg zero_le_one (pow_nonneg (by linarith) _)
  refine ⟨Nat.le_floor (by simpa using hz1), ?_⟩
  have hNpos : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hlogpos : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hL : Real.log (Real.log (N:ℝ)) ≤ Real.log (Real.log ((N:ℝ)^2)) := by
    apply Real.log_le_log hlogpos
    rw [Real.log_pow]
    norm_num
    linarith
  change 1≤Real.log (Real.log (N:ℝ)) at hLL
  have hExp : ((N:ℝ)^2) ^ (1/(Real.log (Real.log ((N:ℝ)^2)))^3) ≤
      (N:ℝ)^(2/(Real.log (Real.log (N:ℝ)))^3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    norm_num only [Nat.cast_ofNat]
    rw [mul_one_div]
    apply div_le_div_of_nonneg_left (by norm_num)
    · exact pow_pos (by linarith) 3
    · simpa only [Real.rpow_ofNat] using pow_le_pow_left₀ (by linarith) hL 3
  exact (Nat.floor_le (zero_le_one.trans hz1)).trans
    ((Part3.LongProfileSupport.roughCutoff_mono_of_exp_exp_three hvLo hvHi).trans hExp)

private theorem eventually_singleton_mobius_below_long {a ζ : ℝ} (ha : 0 < a) (hζ : 0 < ζ) :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℝ, 1 ≤ X → (N:ℝ)^a ≤ 2*X →
      (2*X)^(1/3:ℝ) ≤ originalUpper X ζ := by
  have hG : ∀ᶠ N : ℕ in atTop,
      2*(2:ℝ)^(4/ζ) ≤ (N:ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [hG] with N hg
  intro X hX hXlower
  have hXpos : 0<X := zero_lt_one.trans_le hX
  have hbase : (2:ℝ)^(4/ζ) ≤ X := by linarith only [hg, hXlower]
  have hLong : 2 ≤ X^(ζ/4) := by
    have h := Real.rpow_le_rpow (by positivity : 0≤(2:ℝ)^(4/ζ)) hbase (by positivity : 0≤ζ/4)
    rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
      show 4/ζ*(ζ/4)=1 by field_simp [hζ.ne'], Real.rpow_one] at h
    exact h
  unfold originalUpper
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hXpos.le, Real.rpow_add hXpos]
  rw [mul_comm (X^(1/3:ℝ))]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_self_of_one_le
    (by norm_num : (1:ℝ)≤2) (by norm_num : (1/3:ℝ)≤1)).trans hLong) (by positivity)

/-- The occupied no-Medium row with exactly one long occurrence in C's
original smooth singleton test has arbitrary retained-mode log accuracy.
The original physical filter is applied to the actual joint modulus family. -/
theorem eventually_actual_joint_singleton_oneLong_polylog_logAccuracy
    (K A freqPower : ℕ) {κ ζ : ℝ} (hκ : κ < 1) (hζ : 0 < ζ) (hpower : 30*ζ < 1/20) :
    ∀ᶠ N : ℕ in atTop, ∀ (n : ℕ) (eta : ℚ), 0 < eta → ∀ (nu eps : ℝ),
      0 < nu → 0 < eps → eps < epsilonBudget n eta nu →
      ∀ (E : ℕ × ℕ → Prop) (keep : ℕ → Prop) (_ : DecidablePred keep) (j : ℕ) (o : Fin 3) (row : List Block)
        (t : Fin 1 → Fin (N+1)) (τ : ℝ),
        |τ| ≤ 2*Real.pi*(1+Real.log (N:ℝ)^freqPower) →
        jointSingletonChartWeight 3 N κ j t ≠ 0 →
        let X := (2:ℝ)^j
        let z := singletonChartRoughness K j
        let y := (2*X)^(1/3:ℝ)
        blockCoefficient z y o.val (t 0).val row ≠ 0 →
        firstMedium (originalLower X ζ) (originalUpper X ζ) row = none →
        (longBlocks (originalUpper X ζ) row).length = 1 →
        let w := (N:ℝ)^(nu*eps^2)
        let B := (N:ℝ)^(nu*eps)
        let Q := (jointSupport n N eta w E).filter keep
        let rho := jointPresievedSigma n N eta w B E
        ‖finiteProductSignedError (Icc 1 (64*N)) Q N (fun q => (rho q:ℂ))
          (singletonRetainedMass z y τ o row)‖ ≤
          (2*(2+4*Real.pi))*(N:ℝ)/Real.log (N:ℝ)^A := by
  have ha : 0 < 1-κ := sub_pos.mpr hκ
  have hBrun := eventually_modulated_oneLong (13/20:ℝ) (by norm_num) (A+(freqPower+1)) 6 1536 (by norm_num)
  filter_upwards [eventually_original_singleton_short_mass hζ hpower,
    eventually_singleton_rough_budget K ha, eventually_singleton_mobius_below_long ha hζ,
    hBrun, eventually_one_le_nat_log, eventually_ge_atTop (32:ℕ)]
    with N hShortN hRoughN hMobiusN hBrunN hlog hN
  intro n eta heta nu eps hnu heps he E keep _ j o row t τ hτ ht X z y hOcc hBranch hOne w B Q rho
  have hX : 1 ≤ X := one_le_pow₀ (by norm_num)
  have hNpos : 0 < N := by omega
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hBounds := occupied_singleton_chart_bounds hNpos ht
  have hz : 0 ≤ z := by
    change 0 ≤ roughChartCutoff K (2*(2:ℝ)^j)
    unfold roughChartCutoff
    positivity
  have hpN : (t 0).val ≤ N := Nat.le_of_lt_succ (t 0).isLt
  have hProd := actual_block_product_window hz hOcc
  let l := Real.log (N:ℝ)
  have hl : 0<l := zero_lt_one.trans_le hlog
  let J := originalUpper X ζ
  have hJ : 1 ≤ J := Real.one_le_rpow hX (by linarith)
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hOne
  have hbmem : b ∈ longBlocks J row := by rw [hb]; simp
  have hbm := List.mem_filter.mp hbmem
  obtain ⟨k, hk, hkEq⟩ := List.mem_iff_getElem.mp hbm.1
  let i : Fin row.length := ⟨k, hk⟩
  have hLong : J < (lower (row[i.val]'i.isLt) : ℝ) := by
    simpa [longBlocks, i, hkEq] using hbm.2
  have hs := remaining_indices_short_of_noMedium row i hBranch hOne hLong
  let r := (roles o.val)[i.val]'(by rw [roles_length,←hProd.1]; exact i.isLt)
  have hrMem : (r, row[i.val]'i.isLt) ∈ (roles o.val).zip row := by
    have hi : i.val < ((roles o.val).zip row).length := by
      rw [List.length_zip, roles_length, ←hProd.1, min_self]
      exact i.isLt
    have hmem := List.getElem_mem hi
    rwa [List.getElem_zip] at hmem
  have hy : y ≤ J := hMobiusN X hX hBounds.1
  have hr : r = .one ∨ r = .logarithm :=
    actual_long_role_is_unweighted hz hy hOcc _ hrMem hLong
  have hU : (1:ℝ) < (lower (row[i.val]'i.isLt) : ℝ) := hJ.trans_lt hLong
  obtain ⟨k, hk, hk1⟩ : ∃ k : ℕ, row[i.val]'i.isLt = .dyadic k ∧ (1:ℝ)<((2^k:ℕ):ℝ) := by
    generalize hb : row[i.val]'i.isLt = a at hU ⊢
    cases a with
    | unit => simp [lower] at hU
    | dyadic k => exact ⟨k, rfl, hU⟩
  have hcap : 2^k ≤ N := by
    have v := (hProd.2.2.2 _ (List.getElem_mem i.isLt)).trans hpN
    rw [hk] at v
    exact v
  have hH : 2^(k+1) ≤ 2*N := by simpa only [pow_succ, Nat.mul_comm] using Nat.mul_le_mul_left 2 hcap
  let P := primesUpTo (Nat.floor z)
  let S := Icc 1 N
  let α := selectedShortCoefficient z y τ o row i
  let Q' := Q.filter (fun q => rho q ≠ 0)
  let ρ (q : ℕ) := (rho q:ℂ)
  let M := ∑ m ∈ S, ‖α m‖
  obtain ⟨hα, hM⟩ := hShortN X z y τ o row hProd.1 i hX hBounds.2 hs
  have hdata (q : ℕ) (hq : q ∈ Q') :=
    actual_joint_arithmetic_support (by omega : 1<N) heta hnu heps he E (mem_filter.mp hq).2
  have hQsub : Q' ⊆ Icc 1 (Nat.floor ((N:ℝ)^(3/5:ℝ))) := by
    intro q hq
    have hScale := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (153/256:ℝ)≤3/5)
    exact mem_Icc.mpr ⟨(hdata q hq).1, Nat.le_floor ((hdata q hq).2.2.2.2.le.trans hScale)⟩
  have hQN : Q' ⊆ Icc 1 N := by
    intro q hq
    have hScale := Real.rpow_le_self_of_one_le hN1 (by norm_num : (153/256:ℝ)≤1)
    exact mem_Icc.mpr ⟨(hdata q hq).1, by exact_mod_cast (hdata q hq).2.2.2.2.le.trans hScale⟩
  have hρ (q : ℕ) (hq : q ∈ Q') : ‖ρ q‖ ≤ 1 := by
    simpa only [ρ, Complex.norm_real, Real.norm_eq_abs] using (hdata q hq).2.2.2.1
  have hρSum : ∑ q ∈ Q', ‖ρ q‖ ≤ (N:ℝ)^(3/5:ℝ) := by
    calc
      _ ≤ ∑ _q ∈ Q', (1:ℝ) := sum_le_sum hρ
      _ ≤ (Nat.floor ((N:ℝ)^(3/5:ℝ)) : ℝ) := by
        simp only [sum_const, nsmul_eq_mul, mul_one]
        have hcard := card_le_card hQsub
        rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
        exact_mod_cast hcard
      _ ≤ _ := Nat.floor_le (by positivity)
  have hPr : M * (∑ q ∈ Q', ‖ρ q‖) ≤ (N:ℝ)^(13/20:ℝ) := by
    refine (mul_le_mul hM hρSum (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add (by positivity)]
    norm_num
  have hMD : M * (2^(k+1):ℕ) ≤ 192*(N:ℝ)*l^5 := by
    let T := ((row.eraseIdx i.val).map lower).prod
    have h := lower_mul_erased row i
    rw [hk] at h
    have hTN : ((2^k*T:ℕ):ℝ) ≤ N := by
      have hEq : 2^k*T = (row.map lower).prod := h
      exact_mod_cast (show 2^k*T ≤ N by rw [hEq]; exact hProd.2.1.trans hpN)
    have hL : 1+l ≤ 2*l := by linarith
    have hlen5 : row.length-1 ≤ 5 := by have := o.isLt; omega
    have hmass := mass_selectedShort_le N z y τ o row hProd.1 i
    change M ≤ 3*(1+l)^(row.length-1)*(T:ℝ) at hmass
    have hmass' : M ≤ 3*(2*l)^(5:ℕ)*(T:ℝ) := hmass.trans (by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (pow_le_pow_right₀ (by linarith) hlen5).trans
        (pow_le_pow_left₀ (by positivity) hL _))
    calc
      _ ≤ (3*(2*l)^(5:ℕ)*(T:ℝ)) * (2^(k+1):ℕ) := mul_le_mul_of_nonneg_right hmass' (by positivity)
      _ = 192*l^5 * ((2^k*T:ℕ):ℝ) := by simp only [pow_succ, Nat.cast_mul, Nat.cast_ofNat]; ring
      _ ≤ 192*l^5*(N:ℝ) := mul_le_mul_of_nonneg_left hTN (by positivity)
      _ = _ := by ring
  have hMeanρ : (∑ q ∈ Q', ‖ρ q‖ / (q.totient:ℝ)) ≤ 8*l := by
    refine le_trans (sum_le_sum fun q hq => div_le_div_of_nonneg_right (hρ q hq) (by positivity)) ?_
    have h := sum_reciprocal_totient_subset_le_log Q' N hQN
    rw [max_eq_right hN1] at h
    exact h.trans (by dsimp only [l]; linarith)
  have hMean : M * (2^(k+1):ℕ) * (∑ q ∈ Q', ‖ρ q‖ / q.totient) ≤ 1536*(N:ℝ)*l^6 := by
    calc
      _ ≤ (192*(N:ℝ)*l^5)*(8*l) :=
        mul_le_mul hMD hMeanρ (sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = _ := by ring
  obtain ⟨hz1,hzx⟩ := hRoughN j hBounds.1 hBounds.2
  let f := longProfile k r τ
  have hEst := hBrunN S Q' P α ρ (2^k) (2^(k+1)) (Nat.floor z) hz1 hzx
    (fun p hp => mem_primesUpTo.mp hp) (fun q hq => (hdata q hq).1)
    (fun q hq => (hdata q hq).2.2.1.symm) hPr hMean f
  have hlF : 1 ≤ l^freqPower := one_le_pow₀ hlog
  have hVar : intervalVariation (2^k) (2^(k+1)) f ≤ (2+4*Real.pi)*l^freqPower := by
    refine (longProfile_intervalVariation_le k r τ hk1).trans ?_
    have hFreq : |τ| ≤ 4*Real.pi*l^freqPower := hτ.trans (by
      nlinarith only [mul_nonneg (Real.pi_pos.le) (sub_nonneg.mpr hlF)])
    nlinarith only [hFreq,hlF]
  have hQexact (C : Finset ℕ) :
      finiteProductSignedError C Q' N ρ (singletonRetainedMass z y τ o row) =
        finiteProductSignedError C Q N ρ (singletonRetainedMass z y τ o row) := by
    unfold finiteProductSignedError
    apply sum_subset (filter_subset _ _)
    intro q hq hnot
    have hzero : rho q = 0 := by
      by_contra hn
      exact hnot (mem_filter.mpr ⟨hq, hn⟩)
    simp only [ρ,hzero,Complex.ofReal_zero,zero_mul]
  rw [← hQexact, singleton_retained_carrier N z y τ o row hpN hz hOcc Q' ρ hN,
    singletonRetainedError_eq_oneLong N k z y τ o row hProd.1 i hk hk1 r rfl hr hz hH Q' ρ hα]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (roleScalar_pos hk1 r)]
  have hScalar := longRoleScalar_le_log N k r hk1 hcap hlog
  calc
    _ ≤ (2*l) * (((2+4*Real.pi)*l^freqPower) * ((N:ℝ)/l^(A+(freqPower+1)))) := by
      apply mul_le_mul hScalar _ (norm_nonneg _) (by positivity)
      exact hEst.trans (mul_le_mul_of_nonneg_right hVar (by positivity))
    _ = _ := by
      rw [pow_add l A, pow_succ l freqPower]
      field_simp
      ring

theorem eventually_actual_joint_singleton_oneLong_logAccuracy
    (K A : ℕ) {κ ζ : ℝ} (hκ : κ < 1) (hζ : 0 < ζ) (hpower : 30*ζ < 1/20) :
    ∀ᶠ N : ℕ in atTop, ∀ (n : ℕ) (eta : ℚ), 0 < eta → ∀ (nu eps : ℝ),
      0 < nu → 0 < eps → eps < epsilonBudget n eta nu →
      ∀ (E : ℕ × ℕ → Prop) (cutoff j : ℕ) (o : Fin 3) (row : List Block)
        (t : Fin 1 → Fin (N+1)) (τ : ℝ),
        |τ| ≤ 2*Real.pi*(1+Real.log (N:ℝ)) →
        jointSingletonChartWeight 3 N κ j t ≠ 0 →
        let X := (2:ℝ)^j
        let z := singletonChartRoughness K j
        let y := (2*X)^(1/3:ℝ)
        blockCoefficient z y o.val (t 0).val row ≠ 0 →
        firstMedium (originalLower X ζ) (originalUpper X ζ) row = none →
        (longBlocks (originalUpper X ζ) row).length = 1 →
        let w := (N:ℝ)^(nu*eps^2)
        let B := (N:ℝ)^(nu*eps)
        let Q := (jointSupport n N eta w E).filter (fun q => cutoff < q)
        let rho := jointPresievedSigma n N eta w B E
        ‖finiteProductSignedError (Icc 1 (64*N)) Q N (fun q => (rho q:ℂ))
          (singletonRetainedMass z y τ o row)‖ ≤
          (2*(2+4*Real.pi))*(N:ℝ)/Real.log (N:ℝ)^A := by
  filter_upwards [eventually_actual_joint_singleton_oneLong_polylog_logAccuracy K A 1 hκ hζ hpower] with N hN
  intro n eta heta nu eps hnu heps he E cutoff
  simpa only [pow_one] using hN n eta heta nu eps hnu heps he E (fun q => cutoff < q) inferInstance

end
end ImbalancedChen.P5Z.OriginalJointPresievedCompiler

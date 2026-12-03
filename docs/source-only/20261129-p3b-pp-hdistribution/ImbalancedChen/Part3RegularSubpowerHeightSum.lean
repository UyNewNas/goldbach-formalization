import ImbalancedChen.Part3RegularPositiveMeasureExhaustion
import Batteries.Tactic.OpenPrivate

/-! F041: pay the height subpower of the cited regular large sieve.
The manuscript's infinite height integral cannot drop T^δ. Reuse the
existing positive-measure exhaustion and shell scalar estimates. -/
namespace ImbalancedChen.Part3.RegularPositiveMeasureExhaustion20261102
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators ComplexConjugate Topology
open RegularCumulativeShellPayment20261102
open private scalar_pair_scale sqrt_four_height finite_geometric_le from ImbalancedChen.Part3RegularPositiveMeasureExhaustion
variable {α : Type*} [MeasurableSpace α]
private theorem continuous_shell_payment_subpower (μ : Measure α) (t : α → ℝ) (H A B : α → ℂ)
    (ht : Measurable t)
    (hF : AEStronglyMeasurable (fun x => H x*A x*conj (B x)) μ)
    {K C Y u v A2 B2 δ : ℝ} (_hδ : 0 ≤ δ) (hδ' : δ ≤ 1/4) (hK : 1 ≤ K) (hC : 0 ≤ C) (hY : 0 ≤ Y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hA2 : 0 ≤ A2) (hB2 : 0 ≤ B2)
    (hMA : ∀ T : ℝ, 1 ≤ T → MemLp A 2 (μ.restrict (spectralCut t T)))
    (hMB : ∀ T : ℝ, 1 ≤ T → MemLp B 2 (μ.restrict (spectralCut t T)))
    (hCumA : ∀ T : ℝ, 1 ≤ T → (∫ x in spectralCut t T, ‖A x‖^2 ∂μ) ≤ T^δ*((T^2+u)*A2))
    (hCumB : ∀ T : ℝ, 1 ≤ T → (∫ x in spectralCut t T, ‖B x‖^2 ∂μ) ≤ T^δ*((T^2+v)*B2))
    (hdecay : ∀ x, K ≤ |t x| → ‖H x‖ ≤ C*(1/(|t x|^2*Real.sqrt |t x|)+Y/|t x|^3))
    (j : ℕ) :
    IntegrableOn (fun x => H x*A x*conj (B x)) (spectralShell t K j) μ ∧
      (∫ x in spectralShell t K j, ‖H x*A x*conj (B x)‖ ∂μ) ≤
        24*C*K^δ*pairBudget K u v A2 B2 *
          (((3 : ℝ)/4)^j/(K^2*Real.sqrt K)+Y*((3 : ℝ)/8)^j/K^3) := by
  classical
  have hKpos : 0 < K := lt_of_lt_of_le (by norm_num) hK
  have hp : 1 ≤ (4 : ℝ)^j := one_le_pow₀ (by norm_num)
  have hupper : 1 ≤ (4 : ℝ)^(j+1)*K := by
    have hp' : 1 ≤ (4 : ℝ)^(j+1) := one_le_pow₀ (by norm_num)
    have hh := mul_le_mul_of_nonneg_left hK (show 0 ≤ (4 : ℝ)^(j+1) by positivity)
    exact hp'.trans (by simpa only [mul_one] using hh)
  have hsub := Measure.restrict_mono (spectralShell_subset t K j) (le_refl μ)
  have ha := (hMA _ hupper).mono_measure hsub
  have hb := (hMB _ hupper).mono_measure hsub
  let U : ℝ := (4 : ℝ)^(j+1)*K
  have hU : 0 < U := by dsimp [U]; positivity
  let F := U^δ
  have hFp : 0 ≤ F := Real.rpow_nonneg hU.le _
  have hEA : (∫ x in spectralShell t K j, ‖A x‖^2 ∂μ) ≤ F * (((4*(4 : ℝ)^j*K)^2+u)*A2) := by
    calc
      _ ≤ ∫ x in spectralCut t U, ‖A x‖^2 ∂μ :=
        integral_mono_measure hsub (Eventually.of_forall fun x => sq_nonneg _)
          (hMA _ hupper).norm.integrable_sq
      _ ≤ U^δ*((U^2+u)*A2) := hCumA _ hupper
      _ = _ := by dsimp only [F, U]; rw [pow_succ]; ring
  have hEB : (∫ x in spectralShell t K j, ‖B x‖^2 ∂μ) ≤ F * (((4*(4 : ℝ)^j*K)^2+v)*B2) := by
    calc
      _ ≤ ∫ x in spectralCut t U, ‖B x‖^2 ∂μ :=
        integral_mono_measure hsub (Eventually.of_forall fun x => sq_nonneg _)
          (hMB _ hupper).norm.integrable_sq
      _ ≤ U^δ*((U^2+v)*B2) := hCumB _ hupper
      _ = _ := by dsimp only [F, U]; rw [pow_succ]; ring
  let d : ℝ := C*(1/(((4 : ℝ)^j*K)^2*Real.sqrt ((4 : ℝ)^j*K))+Y/((4 : ℝ)^j*K)^3)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hH : ∀ᵐ x ∂μ.restrict (spectralShell t K j), ‖H x‖ ≤ d := by
    filter_upwards [ae_restrict_mem (measurableSet_spectralShell ht K j)] with x hx
    exact transform_decay_on_shell {x} t H hK hC hY (fun i _ hi => hdecay i hi) j x
      (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self x,hx⟩)
  obtain ⟨hint,hbound⟩ := integral_absolute_transform_budget
    (μ.restrict (spectralShell t K j)) H A B
      (MA := F * (((4*(4 : ℝ)^j*K)^2+u)*A2))
      (MB := F * (((4*(4 : ℝ)^j*K)^2+v)*B2))
      hd (by positivity) (by positivity)
      (hF.mono_measure Measure.restrict_le_self) ha hb hH hEA hEB
  have hroot :
      Real.sqrt ((F * (((4*(4 : ℝ)^j*K)^2+u)*A2)) *
        (F * (((4*(4 : ℝ)^j*K)^2+v)*B2))) =
      F * Real.sqrt ((((4*(4 : ℝ)^j*K)^2+u)*A2)*(((4*(4 : ℝ)^j*K)^2+v)*B2)) := by
    rw [show (F * (((4*(4 : ℝ)^j*K)^2+u)*A2)) *
        (F * (((4*(4 : ℝ)^j*K)^2+v)*B2)) =
      F^2 * ((((4*(4 : ℝ)^j*K)^2+u)*A2)*(((4*(4 : ℝ)^j*K)^2+v)*B2)) by ring,
      Real.sqrt_mul (sq_nonneg F), Real.sqrt_sq hFp]
  rw [hroot] at hbound
  have hfour : (4 : ℝ)^δ ≤ 3/2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hδ'
    refine h.trans ?_
    have hp4 : ((4 : ℝ)^(1/4 : ℝ))^4 = 4 := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    have hp0 : 0 ≤ (4 : ℝ)^(1/4 : ℝ) := by positivity
    by_contra! hbad
    have hpow := pow_lt_pow_left₀ hbad (by norm_num : (0 : ℝ) ≤ 3/2) (by decide : (4 : ℕ) ≠ 0)
    norm_num at hpow
    linarith
  have hFcap : F ≤ (3/2 : ℝ)^(j+1)*K^δ := by
    dsimp only [F, U]
    rw [Real.mul_rpow (by positivity : 0 ≤ (4 : ℝ)^(j+1)) hKpos.le,
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [mul_comm ((j+1 : ℕ) : ℝ) δ, Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 4)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hfour _) (by positivity)
  have hbase : 0 ≤ pairBudget K u v A2 B2 := pairBudget_nonneg _ _ _ _ _
  have hgeom : d * (16*((4 : ℝ)^j)^2) =
      16*C*(((1 : ℝ)/2)^j/(K^2*Real.sqrt K)+Y*((1 : ℝ)/4)^j/K^3) := by
    dsimp [d]
    rw [sqrt_four_height hKpos j]
    have hp0 : (4 : ℝ)^j ≠ 0 := by positivity
    have hq0 : (2 : ℝ)^j ≠ 0 := by positivity
    have hs0 : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hKpos).ne'
    simp only [div_pow,one_pow]
    field_simp [hp0,hq0,hKpos.ne',hs0]
  refine ⟨hint,?_⟩
  calc
    _ ≤ d*(F*Real.sqrt ((((4*(4 : ℝ)^j*K)^2+u)*A2)*(((4*(4 : ℝ)^j*K)^2+v)*B2))) := hbound
    _ ≤ d*(F*((16*((4 : ℝ)^j)^2)*pairBudget K u v A2 B2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (scalar_pair_scale hp hu hv hA2 hB2) hFp) hd
    _ = F * (d*(16*((4 : ℝ)^j)^2)) * pairBudget K u v A2 B2 := by ring
    _ ≤ ((3/2 : ℝ)^(j+1)*K^δ) * (d*(16*((4 : ℝ)^j)^2)) * pairBudget K u v A2 B2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFcap (by positivity)) hbase
    _ = _ := by
      rw [hgeom, pow_succ]
      have h1 : (3/4 : ℝ)^j = (3/2 : ℝ)^j * (1/2 : ℝ)^j := by rw [← mul_pow]; norm_num
      have h2 : (3/8 : ℝ)^j = (3/2 : ℝ)^j * (1/4 : ℝ)^j := by rw [← mul_pow]; norm_num
      rw [h1, h2]
      ring


private theorem continuous_cutoff_payment_subpower (μ : Measure α) (t : α → ℝ) (H A B : α → ℂ)
    (ht : Measurable t)
    (hF : AEStronglyMeasurable (fun x => H x*A x*conj (B x)) μ)
    {K C Y E u v A2 B2 δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/4) (hK : 1 ≤ K) (hC : 0 ≤ C) (hY : 0 ≤ Y) (hE : 0 ≤ E)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hA2 : 0 ≤ A2) (hB2 : 0 ≤ B2)
    (hMA : ∀ T : ℝ, 1 ≤ T → MemLp A 2 (μ.restrict (spectralCut t T)))
    (hMB : ∀ T : ℝ, 1 ≤ T → MemLp B 2 (μ.restrict (spectralCut t T)))
    (hCumA : ∀ T : ℝ, 1 ≤ T → (∫ x in spectralCut t T, ‖A x‖^2 ∂μ) ≤ T^δ*((T^2+u)*A2))
    (hCumB : ∀ T : ℝ, 1 ≤ T → (∫ x in spectralCut t T, ‖B x‖^2 ∂μ) ≤ T^δ*((T^2+v)*B2))
    (hlow : ∀ x ∈ spectralCut t K, ‖H x‖ ≤ E)
    (hdecay : ∀ x, K ≤ |t x| → ‖H x‖ ≤ C*(1/(|t x|^2*Real.sqrt |t x|)+Y/|t x|^3))
    (J : ℕ) :
    IntegrableOn (fun x => H x*A x*conj (B x)) (spectralCut t ((4 : ℝ)^J*K)) μ ∧
      (∫ x in spectralCut t ((4 : ℝ)^J*K), ‖H x*A x*conj (B x)‖ ∂μ) ≤
        K^δ*(E+C*(96/(K^2*Real.sqrt K)+48*Y/K^3))*pairBudget K u v A2 B2 := by
  have hK0 : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 1).trans hK
  have hlH : ∀ᵐ x ∂μ.restrict (spectralCut t K), ‖H x‖ ≤ E := by
    filter_upwards [ae_restrict_mem (measurableSet_spectralCut ht K)] with x hx
    exact hlow x hx
  obtain ⟨hli,hlb⟩ := integral_absolute_transform_budget (μ.restrict (spectralCut t K))
    H A B (MA := K^δ*((K^2+u)*A2)) (MB := K^δ*((K^2+v)*B2)) hE (by positivity) (by positivity)
      (hF.mono_measure Measure.restrict_le_self) (hMA K hK) (hMB K hK)
      hlH (hCumA K hK) (hCumB K hK)
  have hKδ : 0 ≤ K^δ := Real.rpow_nonneg hK0 _
  have hroot : Real.sqrt ((K^δ*((K^2+u)*A2))*(K^δ*((K^2+v)*B2))) =
      K^δ * pairBudget K u v A2 B2 := by
    rw [show (K^δ*((K^2+u)*A2))*(K^δ*((K^2+v)*B2)) =
      (K^δ)^2 * (((K^2+u)*A2)*((K^2+v)*B2)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hKδ, pairBudget]
  rw [hroot] at hlb
  have hs := continuous_shell_payment_subpower μ t H A B ht hF hδ hδ' hK hC hY hu hv hA2 hB2
    hMA hMB hCumA hCumB hdecay
  have hi (j : ℕ) : IntegrableOn (fun x => H x*A x*conj (B x))
      (spectralCut t ((4 : ℝ)^j*K)) μ := by
    induction j with
    | zero => simpa only [pow_zero,one_mul,IntegrableOn] using hli
    | succ j ih =>
      rw [spectralCut_step t hK0 j]
      exact integrableOn_union.mpr ⟨ih,(hs j).1⟩
  have hdecomp (j : ℕ) :
      (∫ x in spectralCut t ((4 : ℝ)^j*K), ‖H x*A x*conj (B x)‖ ∂μ) =
        (∫ x in spectralCut t K, ‖H x*A x*conj (B x)‖ ∂μ) +
          ∑ l ∈ Finset.range j, ∫ x in spectralShell t K l, ‖H x*A x*conj (B x)‖ ∂μ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [spectralCut_step t hK0 j,
        setIntegral_union (spectralCut_disjoint_shell t K j)
          (measurableSet_spectralShell ht K j) (hi j).norm (hs j).1.norm,
        ih,Finset.sum_range_succ]
      ring
  have hhalf : (∑ j ∈ Finset.range J, ((3 : ℝ)/4)^j) ≤ 4 := by
    convert finite_geometric_le (r := (3 : ℝ)/4) (by norm_num) (by norm_num) J using 1; norm_num
  have hquarter : (∑ j ∈ Finset.range J, ((3 : ℝ)/8)^j) ≤ 2 := by
    have h := finite_geometric_le (r := (3 : ℝ)/8) (by norm_num) (by norm_num) J
    exact h.trans (by norm_num)
  have htail : (∑ j ∈ Finset.range J, ∫ x in spectralShell t K j, ‖H x*A x*conj (B x)‖ ∂μ) ≤
      C*K^δ*pairBudget K u v A2 B2*(96/(K^2*Real.sqrt K)+48*Y/K^3) := by
    calc
      _ ≤ ∑ j ∈ Finset.range J, 24*C*K^δ*pairBudget K u v A2 B2 *
          (((3 : ℝ)/4)^j/(K^2*Real.sqrt K)+Y*((3 : ℝ)/8)^j/K^3) :=
        Finset.sum_le_sum (fun j _ => (hs j).2)
      _ = 24*C*K^δ*pairBudget K u v A2 B2 *
          ((∑ j ∈ Finset.range J, ((3 : ℝ)/4)^j)/(K^2*Real.sqrt K)+
            Y*(∑ j ∈ Finset.range J, ((3 : ℝ)/8)^j)/K^3) := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_div]
      _ ≤ 24*C*K^δ*pairBudget K u v A2 B2*(4/(K^2*Real.sqrt K)+Y*2/K^3) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (pairBudget_nonneg _ _ _ _ _))
        exact add_le_add (div_le_div_of_nonneg_right hhalf (by positivity))
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hquarter hY) (by positivity))
      _ = _ := by ring
  refine ⟨hi J,?_⟩
  rw [hdecomp J]
  calc
    _ ≤ E*(K^δ*pairBudget K u v A2 B2) +
        C*K^δ*pairBudget K u v A2 B2*(96/(K^2*Real.sqrt K)+48*Y/K^3) := add_le_add hlb htail
    _ = _ := by ring


/-- The same manuscript spectral summation, with the actual height-dependent
subpower in the cited cumulative large sieve retained throughout. -/
theorem regular_R1_integrable_subpower (μ : Measure α) (t : α → ℝ) (H A B : α → ℂ)
    (ht : Measurable t)
    (hF : AEStronglyMeasurable (fun x => H x*A x*conj (B x)) μ)
    {C Y u v A2 B2 δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/4) (hC : 0 ≤ C) (hY : 0 < Y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hA2 : 0 ≤ A2) (hB2 : 0 ≤ B2)
    (hMA : ∀ T : ℝ, 1 ≤ T → MemLp A 2 (μ.restrict (spectralCut t T)))
    (hMB : ∀ T : ℝ, 1 ≤ T → MemLp B 2 (μ.restrict (spectralCut t T)))
    (hCumA : ∀ T : ℝ, 1 ≤ T → (∫ x in spectralCut t T, ‖A x‖^2 ∂μ) ≤ T^δ*((T^2+u)*A2))
    (hCumB : ∀ T : ℝ, 1 ≤ T → (∫ x in spectralCut t T, ‖B x‖^2 ∂μ) ≤ T^δ*((T^2+v)*B2))
    (hlow : ∀ x ∈ spectralCut t (regularBase Y), ‖H x‖ ≤ C*(1+|Real.log Y|)/(1+Y))
    (hdecay : ∀ x, regularBase Y ≤ |t x| →
      ‖H x‖ ≤ C*(1/(|t x|^2*Real.sqrt |t x|)+Y/|t x|^3)) :
    Integrable (fun x => H x*A x*conj (B x)) μ ∧
      (∫ x, ‖H x*A x*conj (B x)‖ ∂μ) ≤
        1540*C*(regularBase Y)^δ*(1+|Real.log Y|)/(1+Y)*
          Real.sqrt (((1+Y^2+u)*A2)*((1+Y^2+v)*B2)) := by
  have hK : 1 ≤ regularBase Y := le_max_left _ _
  have hKY : 2*Y ≤ regularBase Y := le_max_right _ _
  have hKpos : 0 < regularBase Y := zero_lt_one.trans_le hK
  have hE : 0 ≤ C*(1+|Real.log Y|)/(1+Y) := by positivity
  have htail := regular_tail_cost_le hK hY.le hKY
  have hpair := regularBase_pairBudget_le (Y := Y) hu hv hA2 hB2
  have htail' : 96/((regularBase Y)^2*Real.sqrt (regularBase Y))+48*Y/(regularBase Y)^3 ≤
      384/(1+Y) := by
    have hnn : 0 ≤ Y/(regularBase Y)^3 := by positivity
    have hdiff : 3*(32/((regularBase Y)^2*Real.sqrt (regularBase Y))+
        (64/3 : ℝ)*Y/(regularBase Y)^3) -
        (96/((regularBase Y)^2*Real.sqrt (regularBase Y))+48*Y/(regularBase Y)^3) =
        16*(Y/(regularBase Y)^3) := by ring
    calc
      _ ≤ 3*(32/((regularBase Y)^2*Real.sqrt (regularBase Y))+
        (64/3 : ℝ)*Y/(regularBase Y)^3) := by linarith only [hdiff, hnn]
      _ ≤ 3*(128/(1+Y)) := mul_le_mul_of_nonneg_left htail (by norm_num)
      _ = _ := by ring
  have hcoef : C*(1+|Real.log Y|)/(1+Y)+
      C*(96/((regularBase Y)^2*Real.sqrt (regularBase Y))+48*Y/(regularBase Y)^3) ≤
        385*C*(1+|Real.log Y|)/(1+Y) := by
    have ht' := mul_le_mul_of_nonneg_left htail' hC
    have hcabs : 0 ≤ C*|Real.log Y| := mul_nonneg hC (abs_nonneg _)
    calc
      _ ≤ C*(1+|Real.log Y|)/(1+Y)+C*(384/(1+Y)) := add_le_add le_rfl ht'
      _ = (C*(1+|Real.log Y|)+384*C)/(1+Y) := by ring
      _ ≤ (385*C*(1+|Real.log Y|))/(1+Y) := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  apply integrable_exhaustion_of_cut_bound μ t (fun x => H x*A x*conj (B x)) hK (by positivity) hF
  intro J
  obtain ⟨hi,hb⟩ := continuous_cutoff_payment_subpower μ t H A B ht hF hδ hδ'
    hK hC hY.le hE hu hv hA2 hB2 hMA hMB hCumA hCumB hlow hdecay J
  refine ⟨hi,?_⟩
  calc
    _ ≤ (regularBase Y)^δ*(C*(1+|Real.log Y|)/(1+Y)+
      C*(96/((regularBase Y)^2*Real.sqrt (regularBase Y))+48*Y/(regularBase Y)^3))*
        pairBudget (regularBase Y) u v A2 B2 := hb
    _ ≤ ((regularBase Y)^δ*(385*C*(1+|Real.log Y|)/(1+Y)))*
        (4*Real.sqrt (((1+Y^2+u)*A2)*((1+Y^2+v)*B2))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hcoef (by positivity)) hpair (pairBudget_nonneg _ _ _ _ _) (by positivity)
    _ = _ := by ring

end
end ImbalancedChen.Part3.RegularPositiveMeasureExhaustion20261102

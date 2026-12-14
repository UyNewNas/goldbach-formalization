import ImbalancedChen.P5OriginalJointPresievedSingletonTrim
import ImbalancedChen.P5ActualEtaPsiOccurrenceBudget
import ImbalancedChen.P5U1011SingletonPrimeTrimCharts

/-! F086: weighted payment for the literal original eta transition.
The actual independent source is rank one; never trim a modulus factor.
SOURCE ONLY / UNCOMPILED. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
noncomputable section
open Classical Filter Set
open scoped BigOperators
open OriginalJointPresievedCompiler OriginalJointPresievedCentrePayment
open OriginalCommonBetaActualParameters
open ActualEtaPsiOccurrenceBudget (eta eta_bounds eta_zero eta_one)

theorem weighted_low_singleton_primitive_pointwise (Y N q : ℕ) (hq : 0<q)
    (omega : ℕ→ℝ) (hw : ∀ p∈chenPrimePrefix Y, 0≤omega p ∧ omega p≤1) :
    |finitePrimitiveDiscrepancy (chenPrimePrefix Y) omega N q| ≤
      1 + 2*((Y:ℝ)+1)/(Nat.totient q:ℝ) := by
  have hqp : (0:ℝ)<q := by exact_mod_cast hq
  have hphi : (0:ℝ)<Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
  have hphiq : (Nat.totient q:ℝ)≤q := by exact_mod_cast Nat.totient_le q
  have hA : 0≤finiteCongruenceMass (chenPrimePrefix Y) (fun _=>1) N q := by
    unfold finiteCongruenceMass
    positivity
  have hB : 0≤finiteCoprimeMass (chenPrimePrefix Y) (fun _=>1) q := by
    unfold finiteCoprimeMass
    positivity
  have hA' : finiteCongruenceMass (chenPrimePrefix Y) (fun _=>1) N q ≤
      (Y:ℝ)/q+1 := by
    have hc : (((chenPrimePrefix Y).filter (fun p=>Nat.ModEq q p N)).card:ℝ)≤
      (Y/q:ℕ)+1 := by exact_mod_cast primePrefix_AP_card_le_div_add_one Y N q
    have hd : ((Y/q:ℕ):ℝ)≤(Y:ℝ)/q := by
      apply (le_div_iff₀ hqp).mpr
      exact_mod_cast Nat.div_mul_le_self Y q
    simpa only [finiteCongruenceMass,Finset.sum_const,nsmul_eq_mul,mul_one]
      using hc.trans (add_le_add_right hd 1)
  have hB' : finiteCoprimeMass (chenPrimePrefix Y) (fun _=>1) q≤(Y:ℝ)+1 := by
    unfold finiteCoprimeMass
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (primePrefix_card_le_succ Y)
  have hfrac : (Y:ℝ)/q≤((Y:ℝ)+1)/(Nat.totient q:ℝ) :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg Y) hphi hphiq).trans
      (div_le_div_of_nonneg_right (by linarith) hphi.le)
  have hAw := finiteCongruenceMass_nonneg (chenPrimePrefix Y) omega N q (fun p hp => (hw p hp).1)
  have hBw := finiteCoprimeMass_nonneg (chenPrimePrefix Y) omega q (fun p hp => (hw p hp).1)
  have hAm := finiteCongruenceMass_mono (chenPrimePrefix Y) omega (fun _=>1) N q (fun p hp => (hw p hp).2)
  have hBm := finiteCoprimeMass_mono (chenPrimePrefix Y) omega (fun _=>1) q (fun p hp => (hw p hp).2)
  unfold finitePrimitiveDiscrepancy
  calc
    _ ≤ |finiteCongruenceMass (chenPrimePrefix Y) omega N q| +
      |finiteCoprimeMass (chenPrimePrefix Y) omega q/(Nat.totient q:ℝ)| := by
      simpa only [sub_zero,zero_sub,abs_neg] using
        (abs_sub_le (finiteCongruenceMass (chenPrimePrefix Y) omega N q) 0
          (finiteCoprimeMass (chenPrimePrefix Y) omega q/(Nat.totient q:ℝ)))
    _ ≤ ((Y:ℝ)/q+1)+((Y:ℝ)+1)/(Nat.totient q:ℝ) := by
      rw [abs_of_nonneg hAw,abs_of_nonneg (div_nonneg hBw hphi.le)]
      exact add_le_add (hAm.trans hA') (div_le_div_of_nonneg_right (hBm.trans hB') hphi.le)
    _ ≤ _ := by linarith


theorem weighted_low_singleton_signed_sum_le (N Y Q : ℕ) (S : Finset ℕ)
    (rho omega : ℕ→ℝ) (hw : ∀ p∈chenPrimePrefix Y, 0≤omega p ∧ omega p≤1)
    (hS : S⊆Finset.Icc 1 Q)
    (hrho : ∀ q∈S, |rho q|≤1) :
    |∑ q∈S, rho q*finitePrimitiveDiscrepancy (chenPrimePrefix Y) omega N q|≤
      (Q:ℝ)+8*((Y:ℝ)+1)*(1+Real.log (max 1 (Q:ℝ))) := by
  have hcard : (S.card:ℝ)≤Q := by
    exact_mod_cast (show S.card≤Q by
      simpa only [Nat.card_Icc,Nat.add_sub_cancel] using Finset.card_le_card hS)
  have hs := sum_reciprocal_totient_subset_le_log S Q hS
  calc
    _ ≤ ∑ q∈S, |rho q*finitePrimitiveDiscrepancy (chenPrimePrefix Y) omega N q| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q∈S, (1+2*((Y:ℝ)+1)/(Nat.totient q:ℝ)) := by
      apply Finset.sum_le_sum
      intro q hq
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hrho q hq) (abs_nonneg _)).trans
        (by simpa only [one_mul] using weighted_low_singleton_primitive_pointwise Y N q
          (Finset.mem_Icc.mp (hS hq)).1 omega hw)
    _ = (S.card:ℝ)+2*((Y:ℝ)+1)*∑ q∈S,1/(Nat.totient q:ℝ) := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro q hq
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hs (show 0≤2*((Y:ℝ)+1) by positivity)
      linarith


/-- Exactly the historical eta, rather than a new smoothing profile. -/
def singletonTrimWeight (N : ℕ) (trim : ℝ) (p : ℕ) : ℝ :=
  eta ((p:ℝ)/(N:ℝ)^(1-trim))

def singletonTrimResidual (N : ℕ) (trim : ℝ) (p : ℕ) : ℝ :=
  1-singletonTrimWeight N trim p

theorem singletonTrimWeight_eq_historical (N : ℕ) (trim : ℝ) (p : ℕ) :
    singletonTrimWeight N trim p =
      U1011SingletonPrimeTrimCharts.primeTrim N trim p := by
  rfl

theorem singletonTrimResidual_bounds (N : ℕ) (trim : ℝ) (p : ℕ) :
    0≤singletonTrimResidual N trim p ∧ singletonTrimResidual N trim p≤1 := by
  obtain ⟨h0,h1⟩ := eta_bounds ((p:ℝ)/(N:ℝ)^(1-trim))
  unfold singletonTrimResidual singletonTrimWeight
  constructor <;> linarith

theorem singletonTrimResidual_zero {N p : ℕ} (hN : 0<N) (trim : ℝ)
    (hp : 2*(N:ℝ)^(1-trim)≤p) :
    singletonTrimResidual N trim p=0 := by
  have hT := Real.rpow_pos_of_pos (show (0:ℝ)<N by exact_mod_cast hN) (1-trim)
  have h := (le_div_iff₀ hT).mpr hp
  unfold singletonTrimResidual singletonTrimWeight
  rw [eta_one h]
  ring

theorem singletonTrimWeight_nonzero_scale {N p : ℕ} (hN : 0<N)
    (trim : ℝ) (hp : singletonTrimWeight N trim p≠0) :
    (N:ℝ)^(1-trim)<p := by
  have hT := Real.rpow_pos_of_pos (show (0:ℝ)<N by exact_mod_cast hN) (1-trim)
  by_contra h
  apply hp
  exact eta_zero ((div_le_one hT).mpr (le_of_not_gt h))

/-- Exact restriction of the weighted residual to a finite low prefix.
No low prime is discarded from the original count. -/
theorem singletonTrimResidual_restrict (N q : ℕ) (hN : 0<N) (trim : ℝ) :
    let Y := min N (Nat.floor (2*(N:ℝ)^(1-trim)))
    finitePrimitiveDiscrepancy (chenPrimePrefix N) (singletonTrimResidual N trim) N q =
      finitePrimitiveDiscrepancy (chenPrimePrefix Y) (singletonTrimResidual N trim) N q := by
  dsimp only
  apply finitePrimitiveDiscrepancy_eq_of_subset
  · intro p hp
    obtain ⟨h,pP⟩ := mem_chenPrimePrefix.mp hp
    exact mem_chenPrimePrefix.mpr ⟨h.trans (min_le_left _ _),pP⟩
  · intro p hp hnot
    obtain ⟨hpN,hprime⟩ := mem_chenPrimePrefix.mp hp
    have h : ¬p≤Nat.floor (2*(N:ℝ)^(1-trim)) := by
      intro h
      exact hnot (mem_chenPrimePrefix.mpr ⟨le_min hpN h,hprime⟩)
    have hfloor : Nat.floor (2*(N:ℝ)^(1-trim)) < p := lt_of_not_ge h
    exact singletonTrimResidual_zero hN trim (Nat.lt_of_floor_lt hfloor).le

/-- Exact smooth split, with the actual signed modulus coefficient and
the same primitive mean on both terms. -/
theorem actual_singletonPP_smooth_split (n N : ℕ) (etaQ : ℚ) (w B trim : ℝ)
    (E : ℕ×ℕ→Prop) :
    actualCommonBetaSingletonPP n N etaQ w B E =
      Part3.primeProductSignedError 1 N N (activeSupport n N etaQ w B E)
        (jointPresievedSigma n N etaQ w B E)
        (P5S1SingletonPP.singletonWeight N (singletonTrimWeight N trim)) +
      Part3.primeProductSignedError 1 N N (activeSupport n N etaQ w B E)
        (jointPresievedSigma n N etaQ w B E)
        (P5S1SingletonPP.singletonWeight N (singletonTrimResidual N trim)) := by
  unfold actualCommonBetaSingletonPP
  simp only [P5S1SingletonPP.primeProductSignedError_singleton_eq]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  rw [←mul_add,←finitePrimitiveDiscrepancy_add]
  apply congrArg (fun z:ℝ=>jointPresievedSigma n N etaQ w B E q*z)
  apply finitePrimitiveDiscrepancy_congr
  intro p hp
  unfold singletonTrimResidual
  ring

/-- The original smooth transition has a global power-saving payment.
Y=floor(2*N^(1-trim)) (capped at N), not floor(N^(1-trim)).
The arithmetic coefficient is unchanged. -/
theorem eventually_actual_smooth_singleton_residual_paid
    (n : ℕ) (etaQ : ℚ) (nu epsilon trim reserve : ℝ)
    (heta : 0<etaQ) (hnu : 0<nu) (he : 0<epsilon)
    (hb : epsilon<epsilonBudget n etaQ nu) (ht : 0<trim) (ht1 : trim<1)
    (hr : 0<reserve) :
    ∀ᶠ N : ℕ in atTop, ∀ E : ℕ×ℕ→Prop,
      |Part3.primeProductSignedError 1 N N
        (activeSupport n N etaQ ((N:ℝ)^(nu*epsilon^2)) ((N:ℝ)^(nu*epsilon)) E)
        (jointPresievedSigma n N etaQ ((N:ℝ)^(nu*epsilon^2)) ((N:ℝ)^(nu*epsilon)) E)
        (P5S1SingletonPP.singletonWeight N (singletonTrimResidual N trim))|≤
        reserve*singularNormalization N := by
  have hcap := eventually_powerLog_le_singularNormalization 1 (153/256) 0 (by norm_num)
    (reserve/2) (half_pos hr)
  have htrim := eventually_powerLog_le_singularNormalization 48 (1-trim) 1 (by linarith)
    (reserve/2) (half_pos hr)
  filter_upwards [hcap,htrim,eventually_one_le_nat_log,eventually_gt_atTop (1:ℕ)] with
    N hcap htrim hL hN
  intro E
  rw [P5S1SingletonPP.primeProductSignedError_singleton_eq]
  simp_rw [singletonTrimResidual_restrict N _ (by omega : 0<N) trim]
  let Y := min N (Nat.floor (2*(N:ℝ)^(1-trim)))
  let Q := Nat.floor ((N:ℝ)^(153/256:ℝ))
  have hq : (Q:ℝ)≤(N:ℝ)^(153/256:ℝ) := Nat.floor_le (by positivity)
  have hn : (1:ℝ)≤N := by exact_mod_cast hN.le
  have hqN : (Q:ℝ)≤N := hq.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn
      (by norm_num : (153/256:ℝ)≤1))
  have hlog : Real.log (max 1 (Q:ℝ))≤Real.log (N:ℝ) :=
    Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) (max_le hn hqN)
  have hY : (Y:ℝ)≤2*(N:ℝ)^(1-trim) :=
    (show (Y:ℝ)≤(Nat.floor (2*(N:ℝ)^(1-trim)):ℝ) by
      exact_mod_cast min_le_right N (Nat.floor (2*(N:ℝ)^(1-trim)))).trans
      (Nat.floor_le (by positivity))
  have hY1 : (Y:ℝ)+1≤3*(N:ℝ)^(1-trim) := by
    linarith [Real.one_le_rpow hn (by linarith : 0≤1-trim)]
  obtain ⟨_,_,hamp⟩ := actual_common_beta_active_profile hN heta hnu he hb E
  have h := weighted_low_singleton_signed_sum_le N Y Q _ _
    (singletonTrimResidual N trim) (fun p _=>singletonTrimResidual_bounds N trim p)
    (actual_common_beta_active_subset_cap hN heta hnu he hb E) hamp
  calc
    _ ≤ _ := h
    _ ≤ (N:ℝ)^(153/256:ℝ)+48*(N:ℝ)^(1-trim)*Real.log (N:ℝ) := by
      have hh := mul_le_mul hY1 (show 1+Real.log (max 1 (Q:ℝ))≤2*Real.log (N:ℝ) by linarith)
        (by have := Real.log_nonneg (le_max_left (1:ℝ) (Q:ℝ)); linarith) (by positivity)
      linarith
    _ ≤ _ := by
      simp only [pow_zero,pow_one,one_mul,mul_one] at hcap htrim
      linarith

/-- The independent PP source has ONE original slot. Use the literal
chi=1-eta of the historical atlas in the exact dyadic partition, without
adding any of the modulus labels to the source rank. -/
theorem actual_retained_singleton_eq_original_charts
    (n N : ℕ) (etaQ : ℚ) (w B trim : ℝ) (E : ℕ×ℕ→Prop) :
    Part3.primeProductSignedError 1 N N (activeSupport n N etaQ w B E)
      (jointPresievedSigma n N etaQ w B E)
      (P5S1SingletonPP.singletonWeight N (singletonTrimWeight N trim)) =
      ∑ j∈Fintype.piFinset (fun _ : Fin 1 => Finset.range (Nat.log 2 N+2)),
        Part3.primeProductSignedError 1 N N (activeSupport n N etaQ w B E)
          (jointPresievedSigma n N etaQ w B E)
          (fun p=>singletonTrimWeight N trim (p 0).val *
            Part3.originalDyadicChartWeight ActualEtaPsiOccurrenceBudget.chi 0 j p) := by
  unfold P5S1SingletonPP.singletonWeight
  apply Part3.primeProductSignedError_eq_sum_originalDyadicCharts
  · intro s hs
    simp [ActualEtaPsiOccurrenceBudget.chi,eta_zero hs]
  · intro s hs
    simp [ActualEtaPsiOccurrenceBudget.chi,eta_one hs]
  · intro p hp _ i
    have hprime := (Finset.mem_filter.mp hp).2 i
    have hi : (1:ℝ)≤(p i).val := by exact_mod_cast hprime.one_le
    norm_num
    linarith only [hi]
  · intro p hp _ i
    have hindex : (0:ℤ)-1+((Nat.log 2 N+2:ℕ):ℤ) =
        ((Nat.log 2 N+1:ℕ):ℤ) := by omega
    rw [hindex,zpow_natCast,div_le_one (by positivity)]
    exact_mod_cast (Nat.le_of_lt_succ (p i).isLt).trans
      (Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) N).le

theorem retained_singleton_chart_count (N : ℕ) :
    (Fintype.piFinset (fun _ : Fin 1=>Finset.range (Nat.log 2 N+2))).card =
      Nat.log 2 N+2 := by
  simp [Fintype.card_piFinset]

#print axioms actual_retained_singleton_eq_original_charts
#print axioms retained_singleton_chart_count

#print axioms weighted_low_singleton_primitive_pointwise
#print axioms weighted_low_singleton_signed_sum_le
#print axioms singletonTrimWeight_eq_historical
#print axioms singletonTrimResidual_bounds
#print axioms singletonTrimResidual_zero
#print axioms singletonTrimWeight_nonzero_scale
#print axioms singletonTrimResidual_restrict
#print axioms actual_singletonPP_smooth_split
#print axioms eventually_actual_smooth_singleton_residual_paid
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor

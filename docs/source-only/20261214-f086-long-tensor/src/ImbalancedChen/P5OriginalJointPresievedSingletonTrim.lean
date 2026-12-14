import ImbalancedChen.P5OriginalJointPresievedSingletonPPBridge

/-! F086 V4: elementary low-prime trim on the independent PP test.
The modulus cap and unit coefficient are the original actual ones.
No distribution estimate is needed for this power-saving trim.
SOURCE ONLY / UNCOMPILED. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
noncomputable section
open Classical Filter Set
open scoped BigOperators
open OriginalJointPresievedCompiler OriginalJointPresievedCentrePayment
open OriginalJointPresievedArithmeticSupport OriginalCommonBetaActualParameters

/-- The quotient map is injective on one genuine residue class. -/
theorem primePrefix_AP_card_le_div_add_one (Y N q : ℕ) :
    ((chenPrimePrefix Y).filter (fun p=>Nat.ModEq q p N)).card ≤ Y/q+1 := by
  let T := (chenPrimePrefix Y).filter (fun p=>Nat.ModEq q p N)
  let U := T.image (fun p=>p/q)
  have hinj : Set.InjOn (fun p : ℕ=>p/q) (T:Set ℕ) := by
    intro p hp s hs heq
    have hpm := (Finset.mem_filter.mp hp).2
    have hsm := (Finset.mem_filter.mp hs).2
    have hm : p%q=s%q := hpm.trans hsm.symm
    calc
      p = p%q+q*(p/q) := (Nat.mod_add_div p q).symm
      _ = s%q+q*(s/q) := by rw [hm,heq]
      _ = s := Nat.mod_add_div s q
  have hu : U⊆Finset.range (Y/q+1) := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_chenPrimePrefix.mp (Finset.mem_filter.mp hp).1).1))
  calc
    T.card = U.card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := by simpa using Finset.card_le_card hu

theorem primePrefix_card_le_succ (Y : ℕ) :
    (chenPrimePrefix Y).card ≤ Y+1 := by
  simpa using Finset.card_le_card (Finset.filter_subset Nat.Prime (Finset.range (Y+1)))

/-- An integer class count suffices for the low-prime part. The
coprime mean is bounded by its actual total mass, not dropped. -/
theorem low_singleton_primitive_pointwise (Y N q : ℕ) (hq : 0<q) :
    |finitePrimitiveDiscrepancy (chenPrimePrefix Y) (fun _=>1) N q| ≤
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
  unfold finitePrimitiveDiscrepancy
  calc
    _ ≤ |finiteCongruenceMass (chenPrimePrefix Y) (fun _=>1) N q| +
      |finiteCoprimeMass (chenPrimePrefix Y) (fun _=>1) q/(Nat.totient q:ℝ)| := by
      simpa only [sub_zero,zero_sub,abs_neg] using
        (abs_sub_le (finiteCongruenceMass (chenPrimePrefix Y) (fun _=>1) N q) 0
          (finiteCoprimeMass (chenPrimePrefix Y) (fun _=>1) q/(Nat.totient q:ℝ)))
    _ ≤ ((Y:ℝ)/q+1)+((Y:ℝ)+1)/(Nat.totient q:ℝ) := by
      rw [abs_of_nonneg hA,abs_of_nonneg (div_nonneg hB hphi.le)]
      exact add_le_add hA' (div_le_div_of_nonneg_right hB' hphi.le)
    _ ≤ _ := by linarith

/-- One actual physical coefficient, no fine-key multiplicity. -/
theorem low_singleton_signed_sum_le (N Y Q : ℕ) (S : Finset ℕ)
    (rho : ℕ→ℝ) (hS : S⊆Finset.Icc 1 Q)
    (hrho : ∀ q∈S, |rho q|≤1) :
    |∑ q∈S, rho q*finitePrimitiveDiscrepancy (chenPrimePrefix Y) (fun _=>1) N q|≤
      (Q:ℝ)+8*((Y:ℝ)+1)*(1+Real.log (max 1 (Q:ℝ))) := by
  have hcard : (S.card:ℝ)≤Q := by
    exact_mod_cast (show S.card≤Q by
      simpa only [Nat.card_Icc,Nat.add_sub_cancel] using Finset.card_le_card hS)
  have hs := sum_reciprocal_totient_subset_le_log S Q hS
  calc
    _ ≤ ∑ q∈S, |rho q*finitePrimitiveDiscrepancy (chenPrimePrefix Y) (fun _=>1) N q| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q∈S, (1+2*((Y:ℝ)+1)/(Nat.totient q:ℝ)) := by
      apply Finset.sum_le_sum
      intro q hq
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hrho q hq) (abs_nonneg _)).trans
        (by simpa only [one_mul] using low_singleton_primitive_pointwise Y N q
          (Finset.mem_Icc.mp (hS hq)).1)
    _ = (S.card:ℝ)+2*((Y:ℝ)+1)*∑ q∈S,1/(Nat.totient q:ℝ) := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro q hq
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hs (show 0≤2*((Y:ℝ)+1) by positivity)
      linarith

/-- The actual full physical support is bounded by floor(N^theta),
not by the independent PP product cap. -/
theorem actual_common_beta_active_subset_cap {n N : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (hb : epsilon<epsilonBudget n eta nu) (E : ℕ×ℕ→Prop) :
    activeSupport n N eta ((N:ℝ)^(nu*epsilon^2)) ((N:ℝ)^(nu*epsilon)) E ⊆
      Finset.Icc 1 (Nat.floor ((N:ℝ)^(153/256:ℝ))) := by
  intro q hq
  have h := actual_joint_arithmetic_support hN heta hnu he hb E (Finset.mem_filter.mp hq).2
  exact Finset.mem_Icc.mpr ⟨h.1,Nat.le_floor h.2.2.2.2.le⟩

/-- Any fixed positive trim yields power saving, at the unchanged
physical modulus exponent. No beta or mesh choice depends on N. -/
theorem eventually_actual_low_singleton_paid
    (n : ℕ) (eta : ℚ) (nu epsilon trim reserve : ℝ)
    (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (hb : epsilon<epsilonBudget n eta nu) (ht : 0<trim) (ht1 : trim<1)
    (hr : 0<reserve) :
    ∀ᶠ N : ℕ in atTop, ∀ E : ℕ×ℕ→Prop,
      ∀ Y : ℕ, (Y:ℝ)≤(N:ℝ)^(1-trim) →
      |∑ q∈activeSupport n N eta ((N:ℝ)^(nu*epsilon^2)) ((N:ℝ)^(nu*epsilon)) E,
        jointPresievedSigma n N eta ((N:ℝ)^(nu*epsilon^2)) ((N:ℝ)^(nu*epsilon)) E q*
          finitePrimitiveDiscrepancy (chenPrimePrefix Y) (fun _=>1) N q|≤
        reserve*singularNormalization N := by
  have hcap := eventually_powerLog_le_singularNormalization 1 (153/256) 0 (by norm_num)
    (reserve/2) (half_pos hr)
  have htrim := eventually_powerLog_le_singularNormalization 32 (1-trim) 1 (by linarith)
    (reserve/2) (half_pos hr)
  filter_upwards [hcap,htrim,eventually_one_le_nat_log,eventually_gt_atTop (1:ℕ)] with
    N hcap htrim hL hN
  intro E Y hY
  let Q := Nat.floor ((N:ℝ)^(153/256:ℝ))
  have hq : (Q:ℝ)≤(N:ℝ)^(153/256:ℝ) := Nat.floor_le (by positivity)
  have hn : (1:ℝ)≤N := by exact_mod_cast hN.le
  have hqN : (Q:ℝ)≤N := hq.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn
      (by norm_num : (153/256:ℝ)≤1))
  have hlog : Real.log (max 1 (Q:ℝ))≤Real.log (N:ℝ) :=
    Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) (max_le hn hqN)
  have hY1 : (Y:ℝ)+1≤2*(N:ℝ)^(1-trim) := by
    linarith [Real.one_le_rpow hn (by linarith : 0≤1-trim)]
  obtain ⟨_,_,hamp⟩ := actual_common_beta_active_profile hN heta hnu he hb E
  have h := low_singleton_signed_sum_le N Y Q _ _
    (actual_common_beta_active_subset_cap hN heta hnu he hb E) hamp
  calc
    _ ≤ _ := h
    _ ≤ (N:ℝ)^(153/256:ℝ)+32*(N:ℝ)^(1-trim)*Real.log (N:ℝ) := by
      have hh := mul_le_mul hY1 (show 1+Real.log (max 1 (Q:ℝ))≤2*Real.log (N:ℝ) by linarith)
        (by have := Real.log_nonneg (le_max_left (1:ℝ) (Q:ℝ)); linarith) (by positivity)
      linarith
    _ ≤ _ := by
      simp only [pow_zero,pow_one,one_mul,mul_one] at hcap htrim
      linarith

#print axioms primePrefix_AP_card_le_div_add_one
#print axioms low_singleton_primitive_pointwise
#print axioms low_singleton_signed_sum_le
#print axioms actual_common_beta_active_subset_cap
#print axioms eventually_actual_low_singleton_paid
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor

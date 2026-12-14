import ImbalancedChen.P5OriginalJointPresievedSingletonAtlas
import ImbalancedChen.P5SingletonProperPowerCount
import ImbalancedChen.P3BM001ResidueSubpower

/-! F086 V4: pay the actual atlas proper-power reserve, including its
chart-dependent rough projector. Take absolute values BEFORE summing
the chart weights, and use the positive exact chi partition. The old
unprojected signed proper-power bound is NOT used to infer this bound.
SOURCE ONLY / UNCOMPILED. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
noncomputable section
open Classical Filter
open scoped BigOperators
open OriginalJointPresievedCompiler OriginalJointPresievedCentrePayment
open OriginalJointPresievedArithmeticSupport OriginalCommonBetaActualParameters
open ImbalancedChen.PrimeProducts
open LicensedOriginalIntegerProfile ExactOriginalSmoothDyadicPartition
open ActualLabelledPrimeSmoothCharts OriginalPrimeAllGroupHBDiscrepancy
open IndependentPrimeSourceWordDictionary
open Part3.AllKLambdaChartCorrection Part3.AllKFamilyLambdaCorrectionBound
open Part3.OriginalProperPowerActualChart
open SingletonProperPowerCount

def singletonPowerCarrier (N : ℕ) : Finset ℕ :=
  (Finset.range (N+1)).filter (fun b=>IsPrimePow b ∧ ¬b.Prime)

theorem properChartWords_one_eq (N : ℕ) :
    properChartWords N 1=(singletonPowerCarrier N).image (fun b=>[b]) := by
  ext ps
  constructor
  · intro hp
    obtain ⟨hw,hs,hn⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlen,hmem⟩ := words_spec (Finset.Icc 1 N) 1 ps hw
    cases ps with
    | nil => simp at hlen
    | cons b bs =>
      have hb : bs=[] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst bs
      have hnp : ¬b.Prime := by
        intro h
        apply hn
        simpa [primeOnly] using h
      have hpow : IsPrimePow b := by
        rcases hs b (by simp) with h|h
        · exact (hnp h).elim
        · exact h.1
      exact Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
          (Finset.mem_Icc.mp (hmem b (by simp))).2),hpow,hnp⟩,rfl⟩
  · rintro hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hcap,hpow,hnp⟩ := Finset.mem_filter.mp hb
    have hpos : 0<b := by
      obtain ⟨p,j,hp,hj,rfl⟩ := (isPrimePow_nat_iff b).mp hpow
      exact pow_pos hp.pos _
    refine Finset.mem_filter.mpr ⟨?_,?_,?_⟩
    · apply words_mem (Finset.Icc 1 N) 1 [b] (by simp)
      intro p hp
      have heq : p=b := by simpa using hp
      subst p
      exact Finset.mem_Icc.mpr ⟨hpos,Nat.le_of_lt_succ (Finset.mem_range.mp hcap)⟩
    · simpa [supportedWord] using (show b.Prime ∨ (IsPrimePow b ∧ ¬b.Prime) from Or.inr ⟨hpow,hnp⟩)
    · simpa [primeOnly] using hnp

theorem singleton_chi_bounds (s : ℝ) :
    0≤ActualEtaPsiOccurrenceBudget.chi s ∧ ActualEtaPsiOccurrenceBudget.chi s≤1 := by
  obtain ⟨h0,h1⟩ := ActualEtaPsiOccurrenceBudget.eta_bounds s
  unfold ActualEtaPsiOccurrenceBudget.chi
  constructor <;> linarith

theorem singleton_chi_antitone : Antitone ActualEtaPsiOccurrenceBudget.chi := by
  intro x y hxy
  have h := Real.smoothTransition.monotone (show x-1≤y-1 by linarith)
  change 1-Real.smoothTransition (y-1)≤1-Real.smoothTransition (x-1)
  linarith

/-- Exact positive dyadic partition controls the TOTAL chart amplitude,
even though each chart has its own rough cutoff. -/
theorem singleton_chart_norm_sum_le_one (N b : ℕ) (trim : ℝ)
    (hb : 1≤b) (hcap : b≤N) :
    (∑ js∈chartBank N 1, ‖originalChart singletonUnitLicence N trim js [b]‖)≤1 := by
  let chi := ActualEtaPsiOccurrenceBudget.chi
  have hnorm (js : List ℕ) (hjs : js∈chartBank N 1) :
      ‖tupleProfile chi js [b]‖=(tupleProfile chi js [b]).re := by
    have hlen := (words_spec _ _ _ hjs).1
    cases js with
    | nil => simp at hlen
    | cons j tail =>
      have ht : tail=[] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst tail
      have hp := bump_bounds chi singleton_chi_antitone singleton_chi_bounds
        (show 0≤(b:ℝ)/R j by positivity)
      simp only [tupleProfile,mul_one,psi,Complex.norm_real,Real.norm_eq_abs,
        Complex.ofReal_re,abs_of_nonneg hp.1]
  have hpartition : (∑ js∈chartBank N 1, tupleProfile chi js [b])=1 := by
    simpa only [List.length_singleton] using
      chart_partition chi (fun t ht=>actual_chi_one ht) (fun t ht=>actual_chi_zero ht)
        N [b] (by intro p hp; have h : p=b := by simpa using hp; subst p; exact ⟨hb,hcap⟩)
  have hmass : (∑ js∈chartBank N 1, ‖tupleProfile chi js [b]‖)=1 := by
    calc
      _ = ∑ js∈chartBank N 1, (tupleProfile chi js [b]).re :=
        Finset.sum_congr rfl hnorm
      _ = (∑ js∈chartBank N 1, tupleProfile chi js [b]).re := by simp
      _ = _ := by rw [hpartition]; norm_num
  calc
    _ ≤ ∑ js∈chartBank N 1, ‖tupleProfile chi js [b]‖ := by
      apply Finset.sum_le_sum
      intro js hjs
      unfold originalChart chartTerm trimmedWeight
      rw [singletonUnitLicence_list (by simp : ([b]:List ℕ).length=1)]
      simp only [Complex.ofReal_one,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      obtain ⟨h0,h1⟩ := ActualEtaPsiOccurrenceBudget.eta_bounds
        (([b].prod:ℝ)/(N:ℝ)^(1-trim))
      exact mul_le_of_le_one_right (norm_nonneg _) (by simpa only [abs_of_nonneg h0] using h1)
    _ = _ := hmass

/-- Take absolute values of the ACTUAL chart correction, not of an
unprojected signed proper-power sum. After the chart partition, only
the complete integer b and its original residue kernel remain. -/
theorem singleton_atlas_proper_reserve_norm_le
    (N : ℕ) (trim : ℝ) (Q : Finset ℕ) (rho : ℕ→ℂ) :
    ‖∑ js∈chartBank N 1,properPowerReserve singletonUnitLicence 1 N N trim Q rho js‖ ≤
      ∑ b∈singletonPowerCarrier N,‖wordKernel Q rho N [b]‖ := by
  unfold properPowerReserve
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun js _=>norm_sum_le _ _)).trans ?_
  rw [Finset.sum_comm]
  rw [properChartWords_one_eq,Finset.sum_image (by
    intro a ha b hb h; simpa using h)]
  apply Finset.sum_le_sum
  intro b hb
  have hcap := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
  have hpos : 1≤b := by
    obtain ⟨p,j,hp,hj,rfl⟩ := (isPrimePow_nat_iff b).mp (Finset.mem_filter.mp hb).2.1
    exact pow_pos hp.pos _
  calc
    _ ≤ ∑ js∈chartBank N 1,
      ‖originalChart singletonUnitLicence N trim js [b]‖*‖wordKernel Q rho N [b]‖ := by
      apply Finset.sum_le_sum
      intro js hjs
      simp only [norm_mul]
      have hλ := lambdaWord_norm_le_one [b]
      have hr := roughWord_norm_le_one (beforeHBCutoff 1 js) [b]
      have hc := norm_nonneg (originalChart singletonUnitLicence N trim js [b])
      have hk := norm_nonneg (wordKernel Q rho N [b])
      calc
        _ ≤ (1*‖originalChart singletonUnitLicence N trim js [b]‖)*
            (1*‖wordKernel Q rho N [b]‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hλ hc)
            (mul_le_mul_of_nonneg_right hr hk) (by positivity) (by positivity)
        _ = _ := by ring
    _ = (∑ js∈chartBank N 1,‖originalChart singletonUnitLicence N trim js [b]‖)*
          ‖wordKernel Q rho N [b]‖ := by rw [Finset.sum_mul]
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (singleton_chart_norm_sum_le_one N b trim hpos hcap) (norm_nonneg _)

/-- Same-rho kernel bound at a positive physical modulus. The coprime
mean remains present; exact b=N is NOT treated by a divisor count at zero. -/
theorem singleton_wordKernel_norm_le (N b : ℕ) (Q : Finset ℕ) (rho : ℕ→ℝ)
    (hrho : ∀ q∈Q, |rho q|≤1) :
    ‖wordKernel Q (fun q=>(rho q:ℂ)) N [b]‖≤
      ((Q.filter (fun q=>Nat.ModEq q b N)).card:ℝ)+
        ∑ q∈Q,1/(q.totient:ℝ) := by
  unfold wordKernel
  simp only [List.prod_singleton]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ q∈Q, ((if Nat.ModEq q b N then (1:ℝ) else 0)+1/(q.totient:ℝ)) := by
      apply Finset.sum_le_sum
      intro q hq
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,residueKernel_real,
        Complex.norm_real,Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right (hrho q hq) (abs_nonneg _)).trans ?_
      rw [one_mul]
      by_cases hc : Nat.ModEq q b N <;> by_cases hp : b.Coprime q <;>
        simp [hc,hp,abs_of_nonneg (show (0:ℝ)≤1/(q.totient:ℝ) by positivity),
          abs_sub_le _ 0 _] <;> positivity
    _ = _ := by
      rw [Finset.sum_add_distrib,←Finset.sum_filter]
      simp

theorem singleton_wordKernel_offcentre_count_le {N b : ℕ} (hb : b<N)
    (Q : Finset ℕ) :
    (Q.filter (fun q=>Nat.ModEq q b N)).card≤(N-b).divisors.card := by
  apply Finset.card_le_card
  intro q hq
  exact Nat.mem_divisors.mpr
    ⟨(Nat.modEq_iff_dvd' hb.le).mp (Finset.mem_filter.mp hq).2,by omega⟩

/-- Original same-coefficient proper-power kernel mass is negligible.
The proof uses the historical O(sqrt N log N) proper-power count,
tau(N-b)<<N^1/4 for b<N, and the true sublinear support at b=N.
It therefore pays the complete atlas, with no chart-count loss. -/
theorem eventually_singleton_proper_kernel_paid (reserve : ℝ) (hr : 0<reserve) :
    ∀ᶠ N : ℕ in atTop, ∀ (Q : Finset ℕ) (rho : ℕ→ℝ),
      Q⊆Finset.Icc 1 (Nat.floor ((N:ℝ)^(153/256:ℝ))) →
      (∀ q∈Q, |rho q|≤1) →
      (∑ b∈singletonPowerCarrier N, ‖wordKernel Q (fun q=>(rho q:ℂ)) N [b]‖)≤
        reserve*singularNormalization N := by
  obtain ⟨D,hD,hτ⟩ := Part3.M001.divisor_pow_subpower 1 (by norm_num : (0:ℝ)<1/4)
  let C : ℝ := 4/Real.log 2
  filter_upwards [eventually_ge_atTop (2:ℕ),eventually_one_le_nat_log,
    eventually_powerLog_le_singularNormalization (C*D) (3/4) 1 (by norm_num) (reserve/3) (by positivity),
    eventually_powerLog_le_singularNormalization (8*C) (1/2) 2 (by norm_num) (reserve/3) (by positivity),
    eventually_powerLog_le_singularNormalization 1 (153/256) 0 (by norm_num) (reserve/3) (by positivity)]
    with N hN hL hpay1 hpay2 hpay3
  intro Q rho hQ hrho
  let T := (N:ℝ)^(153/256:ℝ)
  let S := singletonPowerCarrier N
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hT : T≤N := by
    simpa only [T,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1
      (by norm_num : (153/256:ℝ)≤1)
  have hcardQ : (Q.card:ℝ)≤T := by
    have h := Finset.card_le_card hQ
    have h' : Q.card≤Nat.floor T := by simpa using h
    exact (Nat.cast_le.mpr h').trans (Nat.floor_le (by positivity))
  have hQN : Q⊆Finset.Icc 1 N := by
    intro q hq
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (hQ hq)
    exact Finset.mem_Icc.mpr ⟨hl,by exact_mod_cast
      (Nat.cast_le.mpr hu : (q:ℝ)≤Nat.floor T).trans
        ((Nat.floor_le (by positivity)).trans hT)⟩
  have hrec : (∑ q∈Q,1/(q.totient:ℝ))≤8*Real.log (N:ℝ) := by
    have h := sum_reciprocal_totient_subset_le_log Q N hQN
    rw [max_eq_right hN1] at h
    linarith
  have hcard : (S.card:ℝ)≤C*(N:ℝ)^(1/2:ℝ)*Real.log (N:ℝ) := by
    apply le_trans _ (properPowerCount_twoMul_le N hN)
    exact_mod_cast Finset.card_le_card (show S⊆(Finset.range (2*N+1)).filter
      (fun n=>IsPrimePow n ∧ ¬n.Prime) from by
      intro b hb
      obtain ⟨hc,hp⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hc; omega),hp⟩)
  have hpoint (b : ℕ) (hb : b∈S) :
      ‖wordKernel Q (fun q=>(rho q:ℂ)) N [b]‖≤
        (D*(N:ℝ)^(1/4:ℝ)+8*Real.log (N:ℝ))+(if b=N then T else 0) := by
    have hbase := singleton_wordKernel_norm_le N b Q rho hrho
    by_cases heq : b=N
    · have hc : ((Q.filter (fun q=>Nat.ModEq q b N)).card:ℝ)≤T :=
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hcardQ
      simp only [heq,if_true]
      have hp : 0≤D*(N:ℝ)^(1/4:ℝ) := by positivity
      linarith
    · have hbn : b<N := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        omega
      have hdiv := hτ (N-b) (by omega)
      rw [pow_one] at hdiv
      have hco : (((N-b).divisors.card:ℕ):ℝ)≤D*(N:ℝ)^(1/4:ℝ) :=
        hdiv.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le _ _)) (by norm_num)) hD.le)
      have hc := (Nat.cast_le.mpr (singleton_wordKernel_offcentre_count_le hbn Q)).trans hco
      simpa only [heq,if_false,add_zero] using hbase.trans (add_le_add hc hrec)
  have hsingle : (∑ b∈S, if b=N then T else 0)≤T := by
    by_cases h : N∈S <;> simp [h,show 0≤T by positivity]
  calc
    _ ≤ ∑ b∈S,(D*(N:ℝ)^(1/4:ℝ)+8*Real.log (N:ℝ))+(if b=N then T else 0) :=
      Finset.sum_le_sum hpoint
    _ ≤ (S.card:ℝ)*(D*(N:ℝ)^(1/4:ℝ)+8*Real.log (N:ℝ))+T := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      exact add_le_add_left hsingle _
    _ ≤ (C*(N:ℝ)^(1/2:ℝ)*Real.log (N:ℝ))*(D*(N:ℝ)^(1/4:ℝ)+8*Real.log (N:ℝ))+T :=
      add_le_add_right (mul_le_mul_of_nonneg_right hcard (by positivity)) _
    _ = (C*D)*(N:ℝ)^(3/4:ℝ)*Real.log (N:ℝ)+(8*C)*(N:ℝ)^(1/2:ℝ)*(Real.log (N:ℝ))^2+T := by
      have he : (N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/4:ℝ)=(N:ℝ)^(3/4:ℝ) := by
        rw [←Real.rpow_add hN0,show (1/2:ℝ)+1/4=3/4 by norm_num]
      rw [mul_add]
      calc
        _ = (C*D)*((N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/4:ℝ))*Real.log (N:ℝ)+
          (8*C)*(N:ℝ)^(1/2:ℝ)*(Real.log (N:ℝ))^2+T := by ring
        _ = _ := by rw [he]
    _ ≤ _ := by
      simp only [pow_one,pow_zero,one_mul,mul_one] at hpay1 hpay2 hpay3
      dsimp [T]
      linarith

theorem eventually_actual_common_beta_atlas_proper_paid
    (n : ℕ) (etaQ : ℚ) (nu epsilon trim reserve : ℝ)
    (heta : 0<etaQ) (hnu : 0<nu) (he : 0<epsilon)
    (hb : epsilon<epsilonBudget n etaQ nu) (hr : 0<reserve) :
    ∀ᶠ N : ℕ in atTop, ∀ E : ℕ×ℕ→Prop,
      let Q := activeSupport n N etaQ ((N:ℝ)^(nu*epsilon^2)) ((N:ℝ)^(nu*epsilon)) E
      let rho := jointPresievedSigma n N etaQ ((N:ℝ)^(nu*epsilon^2)) ((N:ℝ)^(nu*epsilon)) E
      ‖∑ js∈chartBank N 1,properPowerReserve singletonUnitLicence 1 N N trim
        Q (fun q=>(rho q:ℂ)) js‖≤reserve*singularNormalization N := by
  filter_upwards [eventually_singleton_proper_kernel_paid reserve hr,eventually_gt_atTop (1:ℕ)]
    with N hpaid hN
  intro E
  dsimp only
  obtain ⟨_,_,hamp⟩ := actual_common_beta_active_profile hN heta hnu he hb E
  exact (singleton_atlas_proper_reserve_norm_le N trim _ _).trans
    (hpaid _ _ (actual_common_beta_active_subset_cap hN heta hnu he hb E) hamp)

#print axioms properChartWords_one_eq
#print axioms singleton_chart_norm_sum_le_one
#print axioms singleton_atlas_proper_reserve_norm_le
#print axioms singleton_wordKernel_norm_le
#print axioms eventually_singleton_proper_kernel_paid
#print axioms eventually_actual_common_beta_atlas_proper_paid
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor

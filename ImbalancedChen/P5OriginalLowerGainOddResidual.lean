import ImbalancedChen.P5OriginalLowerGainFourIntegral
import ImbalancedChen.P1ActualUpperClosedParameterUniformity

/-! F089, third and fifth ordinary lower gains. The existing closed
upper residual theorem handles the legal wall; the test extension is
used off the legal domain only. No own-cube test is inserted at odd rank. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators Topology
open P2OriginalLowerCompactStartCapConstructor P5OriginalStartsCommonBetaCount
open MathlibNt.SieveTheory

def lowerGainPlusResidual {k : ℕ} (N cap : ℕ) (lambda : ℝ)
    (p : Fin (k+1) → ℕ) : ℝ :=
  actualSmallRosserPlusDensity N cap (p (Fin.last k):ℝ)
    ((N:ℝ)^lambda / (∏ i, p i : ℕ)) * Real.log (N:ℝ) / singularSeries N

def lowerGainPlusExtended {k : ℕ} (lambda : ℝ) (t : Fin (k+1) → ℝ) : ℝ :=
  (2 * Real.exp (-Real.eulerMascheroniConstant) / t (Fin.last k)) *
    P1FourthNearOneKernel.closedUpper (max 1 ((lambda-∑ i,t i)/t (Fin.last k)))

def lowerGainPlusProfile {k : ℕ} (lambda : ℝ) (t : Fin (k+1) → ℝ) : ℝ :=
  (2 * Real.exp (-Real.eulerMascheroniConstant) / t (Fin.last k)) *
    suzukiContinuousUpperFactor ((lambda-∑ i,t i)/t (Fin.last k))

theorem continuousOn_lowerGainPlusExtended {k : ℕ} {a b : ℝ}
    (ha : 0 < a) (lambda : ℝ) :
    ContinuousOn (lowerGainPlusExtended (k:=k) lambda)
      (univ.pi (fun _ => Icc a b)) := by
  have ht : Continuous (fun t : Fin (k+1) → ℝ => t (Fin.last k)) := by fun_prop
  have hsum : Continuous (fun t : Fin (k+1) → ℝ => ∑ i,t i) := by fun_prop
  have hne : ∀ t ∈ univ.pi (fun _ : Fin (k+1) => Icc a b), t (Fin.last k) ≠ 0 :=
    fun t ht => (ha.trans_le (ht _ (mem_univ _)).1).ne'
  have harg : ContinuousOn (fun t : Fin (k+1) → ℝ =>
      max 1 ((lambda-∑ i,t i)/t (Fin.last k))) (univ.pi (fun _ => Icc a b)) :=
    continuousOn_const.sup ((continuousOn_const.sub hsum.continuousOn).div ht.continuousOn hne)
  exact (continuousOn_const.div ht.continuousOn hne).mul
    (P1FourthNearOneKernel.continuousOn_closedUpper.comp harg
      (fun t _ => le_max_left 1 ((lambda-∑ i,t i)/t (Fin.last k))))

theorem lowerGainPlusExtended_eq_profile {k : ℕ} (lambda : ℝ)
    (t : Fin (k+1) → ℝ) (hu : 0 < t (Fin.last k))
    (hlegal : (∑ i,t i)+t (Fin.last k) < lambda) :
    lowerGainPlusExtended lambda t = lowerGainPlusProfile lambda t := by
  have hs : 1 < (lambda-∑ i,t i)/t (Fin.last k) := by
    apply (lt_div_iff₀ hu).mpr
    linarith
  simp only [lowerGainPlusExtended,lowerGainPlusProfile,max_eq_right hs.le,
    P1FourthNearOneKernel.closedUpper_eq_actual hs]

/-- Same actual arithmetic residual, uniformly on the closed legal part
of the positive coordinate cube. Used only at the odd ranks 3 and 5. -/
theorem exists_lowerGainPlus_uniform_threshold (k : ℕ) (a b lambda : ℝ)
    (ha : 0 < a) (eta : ℝ) (heta : 0 < eta) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      ∀ cap : ℕ, (N:ℝ)^b ≤ (cap:ℝ) →
      ∀ p ∈ actualPrimeBoxTuples N (fun _ : Fin (k+1) => a) (fun _ => b),
        (∑ i,actualPrimeTupleLog N p i)+actualPrimeTupleLog N p (Fin.last k) ≤ lambda →
        |lowerGainPlusResidual N cap lambda p -
          lowerGainPlusExtended lambda (actualPrimeTupleLog N p)| < eta := by
  let C : Set (Fin (k+1) → ℝ) := univ.pi (fun _ => Icc a b) ∩
    {t | (∑ i,t i)+t (Fin.last k) ≤ lambda}
  let F : (Fin (k+1) → ℝ) → ℝ × ℝ := fun t => (lambda-∑ i,t i,t (Fin.last k))
  let T : Set (ℝ × ℝ) := F '' C
  have hform : Continuous (fun t : Fin (k+1) → ℝ => (∑ i,t i)+t (Fin.last k)) := by fun_prop
  have hC : IsCompact C := (isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right
    (isClosed_le hform continuous_const)
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hT : IsCompact T := hC.image hF
  have hparam : ∀ q ∈ T, 0 < q.2 ∧ q.2 ≤ q.1 := by
    rintro q ⟨t,ht,rfl⟩
    have hh := ht.2
    change (∑ i,t i)+t (Fin.last k) ≤ lambda at hh
    exact ⟨ha.trans_le (ht.1 _ (mem_univ _)).1,by dsimp [F]; linarith⟩
  obtain ⟨N₀,hN₀,hbound⟩ :=
    exists_p1_actualSmallRosserPlusDensity_closed_quotient_compact_normalized_threshold
      T hT hparam eta heta
  refine ⟨N₀,hN₀,?_⟩
  intro N hN hEven cap hcap p hp hlegal
  have hN1 : 1 < N := by omega
  have hpi := mem_actualPrimeBoxTuples_iff.mp hp
  have hpos : ∀ i, 0 < p i := fun i => (hpi i).1.pos
  have hx := ((mem_actualPrimeBoxTuples_log_iff hN1 _ _ p).mp hp).2
  have ht : actualPrimeTupleLog N p ∈ C :=
    ⟨fun i _ => ⟨(mem_logPrimeBox.mp hx i).1,(mem_logPrimeBox.mp hx i).2.le⟩,hlegal⟩
  have hP : (0:ℝ) < (∏ i,p i : ℕ) := by
    exact_mod_cast Finset.prod_pos (fun i _ => hpos i)
  have hy : (0:ℝ) < p (Fin.last k) := by exact_mod_cast hpos (Fin.last k)
  have hparams : actualRosserQuotientParameters (N:ℝ) (∏ i,p i : ℕ)
      (p (Fin.last k):ℝ) lambda = F (actualPrimeTupleLog N p) := by
    change (lambda-Real.log (∏ i,p i : ℕ)/Real.log (N:ℝ),
      actualPrimeTupleLog N p (Fin.last k)) =
      (lambda-∑ i,actualPrimeTupleLog N p i,actualPrimeTupleLog N p (Fin.last k))
    rw [actualPrimeTupleLog_sum_prod p hpos]
  have hh := hbound N hN hEven _ _ lambda hP hy
    (by rw [hparams]; exact mem_image_of_mem F ht) cap
    ((hpi (Fin.last k)).2.2.2.le.trans hcap)
  have hu : 0 < actualPrimeTupleLog N p (Fin.last k) :=
    ha.trans_le (ht.1 _ (mem_univ _)).1
  have hs : 1 ≤ (lambda-∑ i,actualPrimeTupleLog N p i)/actualPrimeTupleLog N p (Fin.last k) := by
    apply (le_div_iff₀ hu).mpr
    linarith
  simpa only [lowerGainPlusResidual,lowerGainPlusExtended,hparams,F,max_eq_right hs] using hh

def lowerGainPlusCellSum (k N cap : ℕ) (a b lambda : ℝ)
    (R : Set (Fin (k+1) → ℝ)) : ℝ :=
  ∑ p ∈ actualPrimeBoxTuples N (fun _ : Fin (k+1) => a) (fun _ => b),
    (∏ i,1/((p i:ℝ)-1)) * (if actualPrimeTupleLog N p ∈ R
      then lowerGainPlusResidual N cap lambda p else 0)

theorem tendsto_lowerGainPlusCellSum (k : ℕ) {r : ℕ} (a b lambda : ℝ)
    (ha : 0 < a) (hab : a < b) (m : ℕ) (j : Fin (k+1) → Fin (m+1))
    (L : Fin r → (Fin (k+1) → ℝ) →L[ℝ] ℝ) (c : Fin r → ℝ)
    (hL : ∀ i,L i ≠ 0)
    (hlegal : ∀ t ∈ logPrimeMeshCell a b m j ∩ primeAffineGateRegion L c,
      (∑ i,t i)+t (Fin.last k) < lambda)
    (cap : ℕ → ℕ)
    (hcap : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N},
      (N:ℝ)^b ≤ (cap N:ℝ)) :
    Tendsto (fun N : ℕ => lowerGainPlusCellSum k N (cap N) a b lambda
      (logPrimeMeshCell a b m j ∩ primeAffineGateRegion L c))
      (atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N})
      (𝓝 (∫ t in logPrimeMeshCell a b m j ∩ primeAffineGateRegion L c,
        lowerGainPlusProfile lambda t * ∏ i,1/t i)) := by
  let l : Filter ℕ := atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N}
  let R := logPrimeMeshCell a b m j ∩ primeAffineGateRegion L c
  let T (N : ℕ) := actualPrimeBoxTuples N (fun _ : Fin (k+1) => a) (fun _ => b)
  let w (_N : ℕ) (p : Fin (k+1) → ℕ) := ∏ i,1/((p i:ℝ)-1)
  let f (N : ℕ) (p : Fin (k+1) → ℕ) :=
    if actualPrimeTupleLog N p ∈ R then lowerGainPlusResidual N (cap N) lambda p else 0
  let g (N : ℕ) (p : Fin (k+1) → ℕ) :=
    R.indicator (lowerGainPlusExtended lambda) (actualPrimeTupleLog N p)
  have hmasslimit := (tendsto_actualPrimeBoxMass (fun _ : Fin (k+1) => a)
    (fun _ => b) (fun _ => ha) (fun _ => hab)).mono_left (show l ≤ atTop from inf_le_left)
  obtain ⟨M,hM,hmass⟩ := exists_eventually_bounded_mass_of_tendsto hmasslimit
  have hw : ∀ᶠ N in l, ∀ p ∈ T N, 0 ≤ w N p :=
    Eventually.of_forall (fun _ _ hp => actualPrimeBoxWeight_nonneg hp)
  have hfg : ∀ eta > 0, ∀ᶠ N in l, ∀ p ∈ T N, |f N p-g N p| < eta := by
    intro eta heta
    obtain ⟨N₀,_hN₀,hbound⟩ := exists_lowerGainPlus_uniform_threshold k a b lambda ha eta heta
    have hNat : ∀ᶠ N in l, N₀ ≤ N := (eventually_ge_atTop N₀).filter_mono inf_le_left
    have hEven : ∀ᶠ N in l, 0<N ∧ Even N := Eventually.filter_mono inf_le_right (by simp)
    filter_upwards [hNat,hEven,hcap] with N hN hE hc p hp
    by_cases hR : actualPrimeTupleLog N p ∈ R
    · simpa only [f,g,if_pos hR,indicator_of_mem hR] using
        hbound N hN hE.2 (cap N) hc p hp (hlegal _ hR).le
    · simpa only [f,g,if_neg hR,indicator_of_notMem hR,sub_self,abs_zero] using heta
  have herror := tendsto_nonneg_weighted_sum_sub_zero_of_uniform T w f g M hM hw hmass hfg
  have hfixed := (tendsto_actualPrimeBoxTestSum_cube_IcoCell_affineGates ha hab m j L c hL
    (lowerGainPlusExtended lambda) (continuousOn_lowerGainPlusExtended ha lambda)).mono_left
      (show l ≤ atTop from inf_le_left)
  have hint : (∫ t in R, lowerGainPlusExtended lambda t * ∏ i,1/t i) =
      ∫ t in R, lowerGainPlusProfile lambda t * ∏ i,1/t i := by
    apply setIntegral_congr_fun
      ((measurableSet_logPrimeMeshCell _ _ _ _).inter (measurableSet_primeAffineGateRegion _ _))
    intro t ht
    have hu := ha.trans_le (mem_logPrimeBox.mp (logPrimeMeshCell_subset_box hab m j ht.1) (Fin.last k)).1
    dsimp only
    rw [lowerGainPlusExtended_eq_profile lambda t hu (hlegal t ht)]
  change Tendsto _ _ (𝓝 (∫ t in R, lowerGainPlusExtended lambda t * ∏ i,1/t i)) at hfixed
  rw [hint] at hfixed
  have hh := herror.add hfixed
  have hh' : Tendsto (fun N => ∑ p ∈ T N,w N p * f N p) l
      (𝓝 (∫ t in R, lowerGainPlusProfile lambda t * ∏ i,1/t i)) := by
    simpa only [actualPrimeBoxTestSum,T,w,g,R,sub_add_cancel,zero_add] using hh
  apply hh'.congr'
  exact Eventually.of_forall (fun N => by
    unfold lowerGainPlusCellSum
    dsimp only [T,w,f,R]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> rfl)

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope


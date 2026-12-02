import ImbalancedChen.P5OriginalLowerGainIdealSuccessors
import ImbalancedChen.P5OriginalLowerGainCertificateRestriction

/-! Joint compact integral transport for the actual original F089 history.
The three ranks share one finite policy sequence. Arithmetic N limits are
the existing accepted suppliers and are not exchanged with this limit. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators Topology
open P2OriginalLowerCompactStartCapConstructor

private theorem compactPlus_continuous {k : ℕ} (t : Fin (k+1) → ℝ) :
    Continuous (fun lam : ℝ => lowerGainPlusExtended lam t) := by
  unfold lowerGainPlusExtended
  apply continuous_const.mul
  exact P1FourthNearOneKernel.continuousOn_closedUpper.comp_continuous
    (continuous_const.max ((continuous_id.sub continuous_const).div_const _))
    (fun lam => show 1 ≤ max 1 ((lam-∑ i,t i)/t (Fin.last k)) from le_max_left _ _)

private theorem compactMinus_continuous {k : ℕ} (t : Fin (k+1) → ℝ)
    (ht : 0 < t (Fin.last k)) :
    Continuous (fun lam : ℝ => primeOwnCubeGatedProfile lam t) := by
  have heq : (fun lam : ℝ => primeOwnCubeGatedProfile lam t) =
      fun lam => 4 * actualExtendedThirdLowerFactor
        ((lam-∑ i,t i)/t (Fin.last k))/t (Fin.last k) := by
    funext lam
    rw [p1PrimeOwnCubeGatedProfile_eq_profile lam t ht,
      p1PrimeTupleMinusProfile_eq_lowerFactor lam t ht]
  rw [heq]
  exact (continuous_const.mul (continuous_actualExtendedThirdLowerFactor.comp
    ((continuous_id.sub continuous_const).div_const _))).div_const _

private theorem compactPlus_norm {k : ℕ} {a : ℝ} (ha : 0<a)
    (t : Fin (k+1) → ℝ) (ht : a ≤ t (Fin.last k)) (lam : ℝ) :
    ‖lowerGainPlusExtended lam t‖ ≤ 4/a := by
  have hu : 0<t (Fin.last k) := ha.trans_le ht
  have hfac : 0 ≤ 2*Real.exp (-Real.eulerMascheroniConstant)/t (Fin.last k) := by positivity
  have hn : 0 ≤ lowerGainPlusExtended lam t :=
    mul_nonneg hfac (P1FourthNearOneKernel.closedUpper_nonneg (le_max_left _ _))
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  calc
    lowerGainPlusExtended lam t ≤
        (2*Real.exp (-Real.eulerMascheroniConstant)/t (Fin.last k)) *
          OriginalU2CoupledRecurrenceSourceOnly.A :=
      mul_le_mul_of_nonneg_left
        (P1FourthNearOneKernel.closedUpper_le_amplitude (le_max_left _ _)) hfac
    _ = 4/t (Fin.last k) := by
      rw [div_mul_eq_mul_div, P1FourthNearOneKernel.normalization]
    _ ≤ 4/a := div_le_div_of_nonneg_left (by norm_num) ha ht

private theorem compactMinus_norm {k : ℕ} {a : ℝ} (ha : 0<a)
    (t : Fin (k+1) → ℝ) (ht : a ≤ t (Fin.last k)) (lam : ℝ) :
    ‖primeOwnCubeGatedProfile lam t‖ ≤
      (4/(2*Real.exp Real.eulerMascheroniConstant))/a := by
  have hu : 0<t (Fin.last k) := ha.trans_le ht
  rw [Real.norm_eq_abs,
    abs_of_nonneg (p1PrimeOwnCubeGatedProfile_nonneg lam t hu),
    p1PrimeOwnCubeGatedProfile_eq_profile lam t hu,
    p1PrimeTupleMinusProfile_eq_lowerFactor lam t hu]
  calc
    _ ≤ (4*(1/(2*Real.exp Real.eulerMascheroniConstant)))/t (Fin.last k) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (actualExtendedThirdLowerFactor_le_normalization _) (by norm_num))
        hu.le
    _ ≤ (4*(1/(2*Real.exp Real.eulerMascheroniConstant)))/a :=
      div_le_div_of_nonneg_left (by positivity) ha ht
    _ = _ := by ring

private theorem compactMinus_continuousOn {k : ℕ} {a b : ℝ} (ha : 0<a) (lam : ℝ) :
    ContinuousOn (fun t : Fin (k+1) → ℝ => primeOwnCubeGatedProfile lam t)
      (univ.pi (fun _ => Icc a b)) := by
  have hcoord : Continuous (fun t : Fin (k+1) → ℝ => t (Fin.last k)) := by fun_prop
  have hsum : Continuous (fun t : Fin (k+1) → ℝ => ∑ i,t i) := by fun_prop
  have hne : ∀ t ∈ univ.pi (fun _ : Fin (k+1) => Icc a b), t (Fin.last k) ≠ 0 :=
    fun t ht => (ha.trans_le (ht _ (mem_univ _)).1).ne'
  have hc : ContinuousOn (fun t : Fin (k+1) → ℝ =>
      4 * actualExtendedThirdLowerFactor ((lam-∑ i,t i)/t (Fin.last k))/t (Fin.last k))
      (univ.pi (fun _ => Icc a b)) :=
    (continuousOn_const.mul
      (continuous_actualExtendedThirdLowerFactor.comp_continuousOn
        ((continuousOn_const.sub hsum.continuousOn).div hcoord.continuousOn hne))).div
      hcoord.continuousOn hne
  apply hc.congr
  intro t ht
  have hu : 0 < t (Fin.last k) := ha.trans_le (ht (Fin.last k) (mem_univ _)).1
  dsimp only
  rw [p1PrimeOwnCubeGatedProfile_eq_profile lam t hu,
    p1PrimeTupleMinusProfile_eq_lowerFactor lam t hu]

private def compactMeshKernel {k r : ℕ} (a b : ℝ) (m : ℕ)
    (L : Fin r → (Fin k → ℝ) →L[ℝ] ℝ)
    (c : (Fin k → Fin (m+1)) → Fin r → ℝ)
    (f : (Fin k → Fin (m+1)) → (Fin k → ℝ) → ℝ)
    (t : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k → Fin (m+1),
    (logPrimeMeshCell a b m j ∩ primeAffineGateRegion L (c j)).indicator
      (fun x => f j x * ∏ i,1/x i) t

private theorem compactMeshKernel_at {k r m : ℕ} {a b : ℝ} (hab : a<b)
    (L : Fin r → (Fin k → ℝ) →L[ℝ] ℝ)
    (c : (Fin k → Fin (m+1)) → Fin r → ℝ)
    (f : (Fin k → Fin (m+1)) → (Fin k → ℝ) → ℝ)
    (t : Fin k → ℝ) (j : Fin k → Fin (m+1))
    (ht : t ∈ logPrimeMeshCell a b m j) :
    compactMeshKernel a b m L c f t =
      if t ∈ primeAffineGateRegion L (c j) then f j t * ∏ i,1/t i else 0 := by
  unfold compactMeshKernel
  rw [Finset.sum_eq_single j]
  · by_cases hg : t ∈ primeAffineGateRegion L (c j) <;> simp [ht,hg]
  · intro q _ hq
    apply indicator_of_notMem
    intro h
    exact hq (logPrimeMeshCell_unique hab.le h.1 ht)
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

private theorem compactMesh_integrable {k r : ℕ} {a b : ℝ} (ha : 0<a) (m : ℕ)
    (L : Fin r → (Fin k → ℝ) →L[ℝ] ℝ)
    (c : (Fin k → Fin (m+1)) → Fin r → ℝ)
    (f : (Fin k → Fin (m+1)) → (Fin k → ℝ) → ℝ)
    (hf : ∀ j, ContinuousOn (f j) (univ.pi (fun _ => Icc a b))) :
    IntegrableOn (compactMeshKernel a b m L c f)
      (logPrimeBox (fun _ => a) (fun _ => b)) := by
  exact integrable_finsetSum _ (fun j _ =>
    (integrableOn_logPrimeBox_test_cube ha (f j) (hf j)).indicator
      ((measurableSet_logPrimeMeshCell _ _ _ _).inter
        (measurableSet_primeAffineGateRegion _ _)))

private theorem compactMesh_integral {k r : ℕ} {a b : ℝ} (ha : 0<a) (hab : a<b)
    (m : ℕ) (L : Fin r → (Fin k → ℝ) →L[ℝ] ℝ)
    (c : (Fin k → Fin (m+1)) → Fin r → ℝ)
    (f : (Fin k → Fin (m+1)) → (Fin k → ℝ) → ℝ)
    (hf : ∀ j, ContinuousOn (f j) (univ.pi (fun _ => Icc a b))) :
    (∫ t in logPrimeBox (fun _ => a) (fun _ => b), compactMeshKernel a b m L c f t) =
      ∑ j : Fin k → Fin (m+1),
        ∫ t in logPrimeMeshCell a b m j ∩ primeAffineGateRegion L (c j),
          f j t * ∏ i,1/t i := by
  unfold compactMeshKernel
  rw [integral_finsetSum _ (fun j _ =>
    (integrableOn_logPrimeBox_test_cube ha (f j) (hf j)).indicator
      ((measurableSet_logPrimeMeshCell _ _ _ _).inter
        (measurableSet_primeAffineGateRegion _ _)))]
  apply Finset.sum_congr rfl
  intro j _
  rw [setIntegral_indicator
    ((measurableSet_logPrimeMeshCell _ _ _ _).inter (measurableSet_primeAffineGateRegion _ _))]
  rw [inter_eq_right.mpr
    (show logPrimeMeshCell a b m j ∩ primeAffineGateRegion L (c j) ⊆
      logPrimeBox (fun _ => a) (fun _ => b) from
      fun _ ht => logPrimeMeshCell_subset_box hab m j ht.1)]

private theorem compactMesh_norm {k r : ℕ} {a b M : ℝ} (ha : 0<a) (hab : a<b)
    (hM : 0≤M) (m : ℕ) (L : Fin r → (Fin k → ℝ) →L[ℝ] ℝ)
    (c : (Fin k → Fin (m+1)) → Fin r → ℝ)
    (f : (Fin k → Fin (m+1)) → (Fin k → ℝ) → ℝ)
    (hf : ∀ j t, t ∈ logPrimeBox (fun _ => a) (fun _ => b) → ‖f j t‖ ≤ M)
    (t : Fin k → ℝ) (ht : t ∈ logPrimeBox (fun _ => a) (fun _ => b)) :
    ‖compactMeshKernel a b m L c f t‖ ≤ M * ∏ i,1/t i := by
  obtain ⟨j,hj⟩ := exists_logPrimeMeshCell a b m ht
  rw [compactMeshKernel_at hab L c f t j hj]
  have hw : 0 ≤ ∏ i,1/t i :=
    Finset.prod_nonneg (fun i _ => one_div_nonneg.mpr
      (ha.trans_le (mem_logPrimeBox.mp ht i).1).le)
  split_ifs
  · rw [norm_mul,Real.norm_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right (hf j t ht) hw
  · simpa only [norm_zero] using mul_nonneg hM hw

private theorem compactMesh_limit {k r : ℕ} {a b M : ℝ} (ha : 0<a) (hab : a<b)
    (hM : 0≤M) (m : ℕ → ℕ) (L : Fin r → (Fin k → ℝ) →L[ℝ] ℝ)
    (c : (n : ℕ) → (Fin k → Fin (m n+1)) → Fin r → ℝ)
    (f : (n : ℕ) → (Fin k → Fin (m n+1)) → (Fin k → ℝ) → ℝ)
    (g : (Fin k → ℝ) → ℝ)
    (hf : ∀ n j, ContinuousOn (f n j) (univ.pi (fun _ => Icc a b)))
    (hbound : ∀ n j t, t ∈ logPrimeBox (fun _ => a) (fun _ => b) → ‖f n j t‖ ≤ M)
    (hpoint : ∀ t ∈ logPrimeBox (fun _ => a) (fun _ => b),
      Tendsto (fun n => compactMeshKernel a b (m n) L (c n) (f n) t) atTop
        (𝓝 (g t * ∏ i,1/t i))) :
    Tendsto (fun n => ∑ j : Fin k → Fin (m n+1),
      ∫ t in logPrimeMeshCell a b (m n) j ∩ primeAffineGateRegion L (c n j),
        f n j t * ∏ i,1/t i) atTop
      (𝓝 (∫ t in logPrimeBox (fun _ => a) (fun _ => b), g t * ∏ i,1/t i)) := by
  have hb := integrableOn_logPrimeBox_test_cube (b := b) ha (fun _ : Fin k → ℝ => M) continuousOn_const
  have hl := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (logPrimeBox (fun _ : Fin k => a) (fun _ => b)))
    (fun t : Fin k → ℝ => M * ∏ i,1/t i)
    (fun n => (compactMesh_integrable ha (m n) L (c n) (f n) (hf n)).aestronglyMeasurable)
    hb
    (fun n => by
      filter_upwards [ae_restrict_mem (measurableSet_logPrimeBox _ _)] with t ht
      exact compactMesh_norm ha hab hM (m n) L (c n) (f n) (hbound n) t ht)
    (by
      filter_upwards [ae_restrict_mem (measurableSet_logPrimeBox _ _)] with t ht
      exact hpoint t ht)
  convert hl using 1
  funext n
  exact (compactMesh_integral ha hab (m n) L (c n) (f n) (hf n)).symm

/- Pointwise convergence follows the actual third-to-fifth history. -/

private theorem compact_three_point_tendsto
    (S : CompactStart) (t : Fin 3 → ℝ)
    (m : ℕ → ℕ) (e : ℕ → ℚ) (rho : ℕ → ℝ)
    (j : (n : ℕ) → Fin 3 → Fin (m n+1))
    (ht : ∀ n,t ∈ logPrimeMeshCell (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (m n) (j n))
    (he : ∀ n,0<e n) (hrho : ∀ n,0≤rho n)
    (hrhoMax : ∀ n,rho n≤1/2500)
    (hmesh : ∀ n,logPrimeMeshStep (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (m n)<(e n:ℝ)/10)
    (he0 : Tendsto (fun n => (e n:ℝ)) atTop (nhds 0))
    (hrho0 : Tendsto rho atTop (nhds 0))
    (hd0 : Tendsto (fun n => logPrimeMeshStep (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (m n)) atTop (nhds 0)) :
    Tendsto
      (fun n => if StrictAnti t ∧ t 0+3*t 1<baselineCap (rho n) then
        lowerGainPlusExtended (baselineCap (rho n)) t -
          lowerGainPlusExtended (lowerGainThreeNew S (m n) (e n) (rho n) (j n)) t
        else 0)
      atTop
      (nhds (if StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) then
        lowerGainPlusExtended (249/448) t -
          lowerGainPlusExtended (lowerGainIdealThird S t) t else 0)) := by
  by_cases hI : StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ)
  · rw [if_pos hI]
    let d := fun n => logPrimeMeshStep (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (m n)
    let E := fun n => rho n+7*(e n:ℝ)/2+21/2*d n
    let C := lowerGainIdealThird S t
    have hd (n : ℕ) : 0≤d n :=
      (logPrimeMeshStep_pos (by exact_mod_cast S.epsilon_lt_start) (m n)).le
    have hE0 : Tendsto E atTop (nhds 0) := by
      simpa only [mul_zero,zero_div,add_zero] using
        (hrho0.add ((he0.const_mul 7).div_const 2)).add (hd0.const_mul (21/2))
    have hmargin0 : Tendsto (fun n => rho n+4*d n) atTop (nhds 0) := by
      simpa only [mul_zero,add_zero] using hrho0.add (hd0.const_mul 4)
    have hm := (tendsto_order.mp hmargin0).2
      (249/448-(t 0+3*t 1)) (by linarith only [hI.2])
    have henc : ∀ᶠ n in atTop,
        (C-E n≤lowerGainThreeNew S (m n) (e n) (rho n) (j n) ∧
          lowerGainThreeNew S (m n) (e n) (rho n) (j n)≤C) ∧
        (StrictAnti t ∧ t 0+3*t 1<baselineCap (rho n)) := by
      filter_upwards [hm] with n hmn
      have hg : t 0+3*t 1+4*d n<baselineCap (rho n) := by
        unfold baselineCap
        linarith only [hmn]
      have hc := lowerGainThree_ideal_enclosure
        S (m n) (e n) (he n) (rho n) (hrho n) (hrhoMax n)
        (j n) t (ht n) hI.1 (hmesh n) hg
      exact ⟨hc,hI.1,by linarith only [hg,hd n]⟩
    have hlow : Tendsto (fun n => C-E n) atTop (nhds C) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hE0
    have hcap : Tendsto
        (fun n => lowerGainThreeNew S (m n) (e n) (rho n) (j n))
        atTop (nhds C) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
        (henc.mono fun _ h => h.1.1) (henc.mono fun _ h => h.1.2)
    have hbase : Tendsto (fun n => baselineCap (rho n))
        atTop (nhds (249/448:ℝ)) := by
      simpa only [baselineCap,sub_zero] using tendsto_const_nhds.sub hrho0
    have hp := (((compactPlus_continuous t).tendsto (249/448)).comp hbase).sub
      (((compactPlus_continuous t).tendsto C).comp hcap)
    apply hp.congr'
    filter_upwards [henc] with n hn
    simp only [if_pos hn.2,Function.comp_apply]
  · rw [if_neg hI]
    have hnot (n : ℕ) : ¬(StrictAnti t ∧ t 0+3*t 1<baselineCap (rho n)) := by
      intro hn
      apply hI
      have hb : baselineCap (rho n)≤(249/448:ℝ) := by
        unfold baselineCap
        linarith only [hrho n]
      exact ⟨hn.1,hn.2.trans_le hb⟩
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall (fun n => by simp only [if_neg (hnot n)])

private theorem compact_four_point_tendsto
    (S : CompactStart) (t : Fin 4 → ℝ)
    (m : ℕ → ℕ) (e : ℕ → ℚ) (rho : ℕ → ℝ)
    (j : (n : ℕ) → Fin 4 → Fin (m n+1))
    (ht : ∀ n,t ∈ logPrimeMeshCell (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (m n) (j n))
    (he : ∀ n,0<e n) (hrho : ∀ n,0≤rho n)
    (hrhoMax : ∀ n,rho n≤1/2500)
    (hmesh : ∀ n,logPrimeMeshStep (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (m n)<(e n:ℝ)/10)
    (he0 : Tendsto (fun n => (e n:ℝ)) atTop (nhds 0))
    (hrho0 : Tendsto rho atTop (nhds 0))
    (hd0 : Tendsto (fun n => logPrimeMeshStep (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (m n)) atTop (nhds 0)) :
    Tendsto
      (fun n => if StrictAnti t ∧ t 0+3*t 1<baselineCap (rho n) ∧
          t 0+t 1+t 2+3*t 3<lowerGainFourOld S (m n) (e n) (rho n) (j n) then
        primeOwnCubeGatedProfile (lowerGainFourNew S (m n) (e n) (rho n) (j n)) t -
          primeOwnCubeGatedProfile (lowerGainFourOld S (m n) (e n) (rho n) (j n)) t
        else 0)
      atTop
      (nhds (if StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) ∧
          t 0+t 1+t 2+3*t 3<lowerGainIdealThird S
            (historicalPrefixProject (by decide : 3≤4) t) then
        primeOwnCubeGatedProfile (lowerGainIdealFourth S t) t -
          primeOwnCubeGatedProfile (lowerGainIdealThird S
            (historicalPrefixProject (by decide : 3≤4) t)) t else 0)) := by
  let t3 := historicalPrefixProject (by decide : 3≤4) t
  let C3 := lowerGainIdealThird S t3
  let C4 := lowerGainIdealFourth S t
  have hupper (n : ℕ) : lowerGainFourOld S (m n) (e n) (rho n) (j n)≤C3 :=
    lowerGainThreeNew_le_ideal S (m n) (e n) (he n) (rho n) (hrho n)
      (historicalPrefixProject (by decide : 3≤4) (j n)) t3
      (mem_logPrimeMeshCell_historicalPrefixProject (by decide : 3≤4) (ht n))
      (hmesh n)
  by_cases hI : StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) ∧
      t 0+t 1+t 2+3*t 3<C3
  · rw [if_pos hI]
    let d := fun n => logPrimeMeshStep (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (m n)
    let E := fun n => rho n+7*(e n:ℝ)/2+21/2*d n
    have hd (n : ℕ) : 0≤d n :=
      (logPrimeMeshStep_pos (by exact_mod_cast S.epsilon_lt_start) (m n)).le
    have hE0 : Tendsto E atTop (nhds 0) := by
      simpa only [mul_zero,zero_div,add_zero] using
        (hrho0.add ((he0.const_mul 7).div_const 2)).add (hd0.const_mul (21/2))
    have hb0 : Tendsto (fun n => 2*(e n:ℝ)+27/2*d n) atTop (nhds 0) := by
      simpa only [mul_zero,add_zero] using (he0.const_mul 2).add (hd0.const_mul (27/2))
    have hh3 : Tendsto (fun n => rho n+4*d n) atTop (nhds 0) := by
      simpa only [mul_zero,add_zero] using hrho0.add (hd0.const_mul 4)
    have hh4 : Tendsto (fun n => E n+6*d n) atTop (nhds 0) := by
      simpa only [mul_zero,add_zero] using hE0.add (hd0.const_mul 6)
    obtain ⟨delta,hdelta,h4⟩ := lowerGainFour_ideal_enclosure S t
    have hb := (tendsto_order.mp hb0).2 delta hdelta
    have h3 := (tendsto_order.mp hh3).2
      (249/448-(t 0+3*t 1)) (by linarith only [hI.2.1])
    have h4margin := (tendsto_order.mp hh4).2
      (C3-(t 0+t 1+t 2+3*t 3)) (by linarith only [hI.2.2])
    have henc : ∀ᶠ n in atTop,
        (C3-E n≤lowerGainFourOld S (m n) (e n) (rho n) (j n) ∧
          lowerGainFourOld S (m n) (e n) (rho n) (j n)≤C3) ∧
        (C4-E n≤lowerGainFourNew S (m n) (e n) (rho n) (j n) ∧
          lowerGainFourNew S (m n) (e n) (rho n) (j n)≤C4) ∧
        (StrictAnti t ∧ t 0+3*t 1<baselineCap (rho n) ∧
          t 0+t 1+t 2+3*t 3<lowerGainFourOld S (m n) (e n) (rho n) (j n)) := by
      filter_upwards [hb,h3,h4margin] with n hbn h3n h4n
      have hg3 : t 0+3*t 1+4*d n<baselineCap (rho n) := by
        unfold baselineCap
        linarith only [h3n]
      have hg4 : t 0+t 1+t 2+3*t 3+E n+6*d n<C3 := by
        linarith only [h4n]
      have ho := lowerGainFourOld_ideal_enclosure
        S (m n) (e n) (he n) (rho n) (hrho n) (hrhoMax n)
        (j n) t (ht n) hI.1 (hmesh n) hg3
      have hn := h4 (m n) (e n) (he n) (rho n) (hrho n) (hrhoMax n)
        (j n) (ht n) hI.1 (hmesh n) hbn.le hg3 hg4
      have ho' : C3-E n≤lowerGainFourOld S (m n) (e n) (rho n) (j n) := ho.1
      exact ⟨ho,hn,hI.1,by linarith only [hg3,hd n],
        by linarith only [ho',hg4,hd n]⟩
    have hlow (C : ℝ) : Tendsto (fun n => C-E n) atTop (nhds C) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hE0
    have hOld : Tendsto
        (fun n => lowerGainFourOld S (m n) (e n) (rho n) (j n))
        atTop (nhds C3) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlow C3) tendsto_const_nhds
        (henc.mono fun _ h => h.1.1) (henc.mono fun _ h => h.1.2)
    have hNew : Tendsto
        (fun n => lowerGainFourNew S (m n) (e n) (rho n) (j n))
        atTop (nhds C4) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlow C4) tendsto_const_nhds
        (henc.mono fun _ h => h.2.1.1) (henc.mono fun _ h => h.2.1.2)
    have ha : (0:ℝ)<S.epsilon := by exact_mod_cast S.epsilon_pos
    have hab : (S.epsilon:ℝ)<(startCutoff S.start:ℝ) := by
      exact_mod_cast S.epsilon_lt_start
    have htlast : 0<t (Fin.last 3) := ha.trans_le
      (mem_logPrimeBox.mp (logPrimeMeshCell_subset_box hab (m 0) (j 0) (ht 0)) _).1
    have hp := (((compactMinus_continuous t htlast).tendsto C4).comp hNew).sub
      (((compactMinus_continuous t htlast).tendsto C3).comp hOld)
    apply hp.congr'
    filter_upwards [henc] with n hn
    simp only [if_pos hn.2.2,Function.comp_apply]
  · rw [if_neg hI]
    have hnot (n : ℕ) : ¬(StrictAnti t ∧ t 0+3*t 1<baselineCap (rho n) ∧
        t 0+t 1+t 2+3*t 3<lowerGainFourOld S (m n) (e n) (rho n) (j n)) := by
      intro hn
      apply hI
      have hb : baselineCap (rho n)≤(249/448:ℝ) := by
        unfold baselineCap
        linarith only [hrho n]
      exact ⟨hn.1,hn.2.1.trans_le hb,hn.2.2.trans_le (hupper n)⟩
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall (fun n => by simp only [if_neg (hnot n)])

private theorem compact_five_point_tendsto
    (S : CompactStart) (t : Fin 5 → ℝ)
    (m : ℕ → ℕ) (e : ℕ → ℚ) (rho : ℕ → ℝ)
    (j : (n : ℕ) → Fin 5 → Fin (m n+1))
    (ht : ∀ n,t ∈ logPrimeMeshCell (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (m n) (j n))
    (he : ∀ n,0<e n) (hrho : ∀ n,0≤rho n)
    (hrhoMax : ∀ n,rho n≤1/2500)
    (hmesh : ∀ n,logPrimeMeshStep (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (m n)<(e n:ℝ)/10)
    (he0 : Tendsto (fun n => (e n:ℝ)) atTop (nhds 0))
    (hrho0 : Tendsto rho atTop (nhds 0))
    (hd0 : Tendsto (fun n => logPrimeMeshStep (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (m n)) atTop (nhds 0)) :
    Tendsto
      (fun n => if StrictAnti t ∧ t 0+3*t 1<baselineCap (rho n) ∧
          t 0+t 1+t 2+3*t 3<lowerGainFiveThird S (m n) (e n) (rho n) (j n) then
        lowerGainPlusExtended (lowerGainFiveOld S (m n) (e n) (rho n) (j n)) t -
          lowerGainPlusExtended (lowerGainFiveNew S (m n) (e n) (rho n) (j n)) t
        else 0)
      atTop
      (nhds (if StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) ∧
          t 0+t 1+t 2+3*t 3<lowerGainIdealThird S
            (historicalPrefixProject (by decide : 3≤4)
              (historicalPrefixProject (by decide : 4≤5) t)) then
        lowerGainPlusExtended (lowerGainIdealFourth S
          (historicalPrefixProject (by decide : 4≤5) t)) t -
          lowerGainPlusExtended (lowerGainIdealFifth S t) t else 0)) := by
  let t4 := historicalPrefixProject (by decide : 4≤5) t
  let t3 := historicalPrefixProject (by decide : 3≤4) t4
  let j4 := fun n => historicalPrefixProject (by decide : 4≤5) (j n)
  let C3 := lowerGainIdealThird S t3
  let C4 := lowerGainIdealFourth S t4
  let C5 := lowerGainIdealFifth S t
  have hupper (n : ℕ) : lowerGainFiveThird S (m n) (e n) (rho n) (j n)≤C3 :=
    lowerGainThreeNew_le_ideal S (m n) (e n) (he n) (rho n) (hrho n)
      (historicalPrefixProject (by decide : 3≤4) (j4 n)) t3
      (mem_logPrimeMeshCell_historicalPrefixProject (by decide : 3≤4)
        (mem_logPrimeMeshCell_historicalPrefixProject (by decide : 4≤5) (ht n)))
      (hmesh n)
  by_cases hI : StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) ∧
      t 0+t 1+t 2+3*t 3<C3
  · rw [if_pos hI]
    have hc := tendsto_lowerGain_joint_caps S t hI.1 m e rho j ht
      he hrho hrhoMax hmesh he0 hrho0 hd0 hI.2.1 hI.2.2
    dsimp only at hc
    have hOld : Tendsto
        (fun n => lowerGainFiveOld S (m n) (e n) (rho n) (j n))
        atTop (nhds C4) := hc.2.1
    have hNew : Tendsto
        (fun n => lowerGainFiveNew S (m n) (e n) (rho n) (j n))
        atTop (nhds C5) := hc.2.2.1
    have hbase : Tendsto (fun n => baselineCap (rho n))
        atTop (nhds (249/448:ℝ)) := by
      simpa only [baselineCap,sub_zero] using tendsto_const_nhds.sub hrho0
    have hthird := (tendsto_order.mp hbase).1 (t 0+3*t 1) hI.2.1
    have hgate : ∀ᶠ n in atTop,
        StrictAnti t ∧ t 0+3*t 1<baselineCap (rho n) ∧
          t 0+t 1+t 2+3*t 3<lowerGainFiveThird S (m n) (e n) (rho n) (j n) := by
      filter_upwards [hthird,hc.2.2.2] with n h3n h4n
      have hd : 0≤logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) (m n) :=
        (logPrimeMeshStep_pos (by exact_mod_cast S.epsilon_lt_start) (m n)).le
      have h4n' : t 0+t 1+t 2+3*t 3+
          6*logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) (m n)<
            lowerGainFiveThird S (m n) (e n) (rho n) (j n) := h4n
      exact ⟨hI.1,h3n,by linarith only [h4n',hd]⟩
    have hp := (((compactPlus_continuous t).tendsto C4).comp hOld).sub
      (((compactPlus_continuous t).tendsto C5).comp hNew)
    apply hp.congr'
    filter_upwards [hgate] with n hn
    simp only [if_pos hn,Function.comp_apply]
  · rw [if_neg hI]
    have hnot (n : ℕ) : ¬(StrictAnti t ∧ t 0+3*t 1<baselineCap (rho n) ∧
        t 0+t 1+t 2+3*t 3<lowerGainFiveThird S (m n) (e n) (rho n) (j n)) := by
      intro hn
      apply hI
      have hb : baselineCap (rho n)≤(249/448:ℝ) := by
        unfold baselineCap
        linarith only [hrho n]
      exact ⟨hn.1,hn.2.1.trans_le hb,hn.2.2.trans_le (hupper n)⟩
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall (fun n => by simp only [if_neg (hnot n)])

/-- The original third ordinary gain on the fixed positive compact box.
The residual is the manuscript profile, not its off-domain extension. -/
def lowerGainIdealThreeIntegral (S : CompactStart) : ℝ :=
  ∫ t in logPrimeBox (fun _ : Fin 3 => (S.epsilon:ℝ))
      (fun _ => (startCutoff S.start:ℝ)),
    (if StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) then
      lowerGainPlusProfile (249/448) t -
        lowerGainPlusProfile (lowerGainIdealThird S t) t else 0) * ∏ i,1/t i

/-- The full fourth ordinary gain, with its original third-parent history. -/
def lowerGainIdealFourIntegral (S : CompactStart) : ℝ :=
  ∫ t in logPrimeBox (fun _ : Fin 4 => (S.epsilon:ℝ))
      (fun _ => (startCutoff S.start:ℝ)),
    (if StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) ∧
        t 0+t 1+t 2+3*t 3<lowerGainIdealThird S
          (historicalPrefixProject (by decide : 3≤4) t) then
      primeOwnCubeGatedProfile (lowerGainIdealFourth S t) t -
        primeOwnCubeGatedProfile (lowerGainIdealThird S
          (historicalPrefixProject (by decide : 3≤4) t)) t else 0) * ∏ i,1/t i

/-- The original fifth ordinary gain uses the full fourth cap from the
same ideal history, including every inherited fourth state. -/
def lowerGainIdealFiveIntegral (S : CompactStart) : ℝ :=
  ∫ t in logPrimeBox (fun _ : Fin 5 => (S.epsilon:ℝ))
      (fun _ => (startCutoff S.start:ℝ)),
    (if StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) ∧
        t 0+t 1+t 2+3*t 3<lowerGainIdealThird S
          (historicalPrefixProject (by decide : 3≤4)
            (historicalPrefixProject (by decide : 4≤5) t)) then
      lowerGainPlusProfile (lowerGainIdealFourth S
        (historicalPrefixProject (by decide : 4≤5) t)) t -
        lowerGainPlusProfile (lowerGainIdealFifth S t) t else 0) * ∏ i,1/t i

theorem tendsto_lowerGainThreeIntegral_compact
    (S : CompactStart) (m : ℕ → ℕ) (e : ℕ → ℚ) (rho : ℕ → ℝ)
    (he : ∀ n,0<e n) (hrho : ∀ n,0≤rho n)
    (hrhoMax : ∀ n,rho n≤1/2500)
    (hmesh : ∀ n,logPrimeMeshStep (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (m n)<(e n:ℝ)/10)
    (he0 : Tendsto (fun n => (e n:ℝ)) atTop (nhds 0))
    (hrho0 : Tendsto rho atTop (nhds 0))
    (hd0 : Tendsto (fun n => logPrimeMeshStep (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (m n)) atTop (nhds 0)) :
    Tendsto (fun n => lowerGainThreeIntegral S (m n) (e n) (rho n)) atTop
      (nhds (lowerGainIdealThreeIntegral S)) := by
  have ha : (0:ℝ)<S.epsilon := by exact_mod_cast S.epsilon_pos
  have hab : (S.epsilon:ℝ)<(startCutoff S.start:ℝ) := by
    exact_mod_cast S.epsilon_lt_start
  let c := fun n (_j : Fin 3 → Fin (m n+1)) => lowerGainThreeBounds (baselineCap (rho n))
  let f := fun n (j : Fin 3 → Fin (m n+1)) (t : Fin 3 → ℝ) =>
    lowerGainPlusExtended (baselineCap (rho n)) t -
      lowerGainPlusExtended (lowerGainThreeNew S (m n) (e n) (rho n) j) t
  let g := fun t : Fin 3 → ℝ =>
    if StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) then
      lowerGainPlusProfile (249/448) t -
        lowerGainPlusProfile (lowerGainIdealThird S t) t else 0
  have hf : ∀ n j, ContinuousOn (f n j)
      (univ.pi (fun _ : Fin 3 => Icc (S.epsilon:ℝ) (startCutoff S.start:ℝ))) := by
    intro n j
    exact (continuousOn_lowerGainPlusExtended ha _).sub
      (continuousOn_lowerGainPlusExtended ha _)
  have hb : ∀ n j t,
      t ∈ logPrimeBox (fun _ : Fin 3 => (S.epsilon:ℝ)) (fun _ => (startCutoff S.start:ℝ)) →
      ‖f n j t‖ ≤ 8/(S.epsilon:ℝ) := by
    intro n j t ht
    have hu := (mem_logPrimeBox.mp ht (Fin.last 2)).1
    calc
      ‖f n j t‖ ≤ ‖lowerGainPlusExtended (baselineCap (rho n)) t‖ +
          ‖lowerGainPlusExtended (lowerGainThreeNew S (m n) (e n) (rho n) j) t‖ :=
        norm_sub_le _ _
      _ ≤ 4/(S.epsilon:ℝ)+4/(S.epsilon:ℝ) :=
        add_le_add (compactPlus_norm ha t hu _) (compactPlus_norm ha t hu _)
      _ = 8/(S.epsilon:ℝ) := by ring
  have hp : ∀ t ∈ logPrimeBox (fun _ : Fin 3 => (S.epsilon:ℝ))
        (fun _ => (startCutoff S.start:ℝ)),
      Tendsto (fun n => compactMeshKernel (S.epsilon:ℝ)
        (startCutoff S.start:ℝ) (m n) lowerGainThreeForms (c n) (f n) t)
        atTop (nhds (g t * ∏ i,1/t i)) := by
    intro t ht
    choose j hj using fun n => exists_logPrimeMeshCell
      (S.epsilon:ℝ) (startCutoff S.start:ℝ) (m n) ht
    have hpoint := (compact_three_point_tendsto S t m e rho j hj
      he hrho hrhoMax hmesh he0 hrho0 hd0).mul_const (∏ i,1/t i)
    have hideal : (if StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) then
        lowerGainPlusExtended (249/448) t -
          lowerGainPlusExtended (lowerGainIdealThird S t) t else 0) = g t := by
      dsimp only [g]
      by_cases hg : StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ)
      · rw [if_pos hg,if_pos hg]
        have hu : 0<t (Fin.last 2) := ha.trans_le (mem_logPrimeBox.mp ht _).1
        have ho : (∑ i,t i)+t (Fin.last 2)<(249/448:ℝ) := by
          change (∑ i : Fin 3,t i)+t 2<(249/448:ℝ)
          rw [Fin.sum_univ_three]
          have h21 := hg.1 (by decide : (1:Fin 3)<2)
          linarith only [hg.2,h21]
        have hC : (249/448:ℝ)≤lowerGainIdealThird S t := by
          exact le_max_left _ _
        rw [lowerGainPlusExtended_eq_profile _ t hu ho,
          lowerGainPlusExtended_eq_profile _ t hu (ho.trans_le hC)]
      · simp only [if_neg hg]
    rw [hideal] at hpoint
    apply hpoint.congr'
    apply Eventually.of_forall
    intro n
    dsimp only
    rw [compactMeshKernel_at hab lowerGainThreeForms (c n) (f n) t (j n) (hj n)]
    dsimp only [c,f]
    rw [mem_lowerGainThreeRegion]
    by_cases hg : StrictAnti t ∧ t 0+3*t 1<baselineCap (rho n)
    · simp only [if_pos hg]
    · simp only [if_neg hg,zero_mul]
  have hlim := compactMesh_limit (M := 8/(S.epsilon:ℝ)) ha hab (by positivity)
    m lowerGainThreeForms c f g hf hb hp
  change Tendsto _ atTop (nhds (∫ t in logPrimeBox
    (fun _ : Fin 3 => (S.epsilon:ℝ)) (fun _ => (startCutoff S.start:ℝ)),
      g t * ∏ i,1/t i))
  apply hlim.congr'
  apply Eventually.of_forall
  intro n
  unfold lowerGainThreeIntegral
  apply Finset.sum_congr rfl
  intro j _
  rw [lowerGainThreeCellIntegral_eq_difference]
  apply setIntegral_congr_fun ((measurableSet_logPrimeMeshCell _ _ _ _).inter
    (measurableSet_primeAffineGateRegion _ _))
  intro t ht
  have hu : 0<t (Fin.last 2) := ha.trans_le
    (mem_logPrimeBox.mp (logPrimeMeshCell_subset_box hab (m n) j ht.1) _).1
  have ho := lowerGainThree_region_legal S (m n) (e n) (rho n) j _ le_rfl t ht
  have hn := lowerGainThree_region_legal S (m n) (e n) (rho n) j _
    (lowerGainThreeOld_le_new S (m n) (e n) (rho n) j) t ht
  dsimp only [f]
  rw [lowerGainPlusExtended_eq_profile _ t hu ho,
    lowerGainPlusExtended_eq_profile _ t hu hn]

theorem tendsto_lowerGainFourIntegral_compact
    (S : CompactStart) (m : ℕ → ℕ) (e : ℕ → ℚ) (rho : ℕ → ℝ)
    (he : ∀ n,0<e n) (hrho : ∀ n,0≤rho n)
    (hrhoMax : ∀ n,rho n≤1/2500)
    (hmesh : ∀ n,logPrimeMeshStep (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (m n)<(e n:ℝ)/10)
    (he0 : Tendsto (fun n => (e n:ℝ)) atTop (nhds 0))
    (hrho0 : Tendsto rho atTop (nhds 0))
    (hd0 : Tendsto (fun n => logPrimeMeshStep (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (m n)) atTop (nhds 0)) :
    Tendsto (fun n => lowerGainFourIntegral S (m n) (e n) (rho n)) atTop
      (nhds (lowerGainIdealFourIntegral S)) := by
  have ha : (0:ℝ)<S.epsilon := by exact_mod_cast S.epsilon_pos
  have hab : (S.epsilon:ℝ)<(startCutoff S.start:ℝ) := by
    exact_mod_cast S.epsilon_lt_start
  let c := fun n (j : Fin 4 → Fin (m n+1)) =>
    lowerGainFourBounds (baselineCap (rho n)) (lowerGainFourOld S (m n) (e n) (rho n) j)
  let f := fun n (j : Fin 4 → Fin (m n+1)) (t : Fin 4 → ℝ) =>
    primeOwnCubeGatedProfile (lowerGainFourNew S (m n) (e n) (rho n) j) t -
      primeOwnCubeGatedProfile (lowerGainFourOld S (m n) (e n) (rho n) j) t
  let g := fun t : Fin 4 → ℝ =>
    if StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) ∧
        t 0+t 1+t 2+3*t 3<lowerGainIdealThird S
          (historicalPrefixProject (by decide : 3≤4) t) then
      primeOwnCubeGatedProfile (lowerGainIdealFourth S t) t -
        primeOwnCubeGatedProfile (lowerGainIdealThird S
          (historicalPrefixProject (by decide : 3≤4) t)) t else 0
  have hf : ∀ n j, ContinuousOn (f n j)
      (univ.pi (fun _ : Fin 4 => Icc (S.epsilon:ℝ) (startCutoff S.start:ℝ))) := by
    intro n j
    exact (compactMinus_continuousOn ha _).sub (compactMinus_continuousOn ha _)
  have hb : ∀ n j t,
      t ∈ logPrimeBox (fun _ : Fin 4 => (S.epsilon:ℝ)) (fun _ => (startCutoff S.start:ℝ)) →
      ‖f n j t‖ ≤ (8/(2*Real.exp Real.eulerMascheroniConstant))/(S.epsilon:ℝ) := by
    intro n j t ht
    have hu := (mem_logPrimeBox.mp ht (Fin.last 3)).1
    calc
      ‖f n j t‖ ≤
          ‖primeOwnCubeGatedProfile (lowerGainFourNew S (m n) (e n) (rho n) j) t‖ +
          ‖primeOwnCubeGatedProfile (lowerGainFourOld S (m n) (e n) (rho n) j) t‖ :=
        norm_sub_le _ _
      _ ≤ (4/(2*Real.exp Real.eulerMascheroniConstant))/(S.epsilon:ℝ) +
          (4/(2*Real.exp Real.eulerMascheroniConstant))/(S.epsilon:ℝ) :=
        add_le_add (compactMinus_norm ha t hu _) (compactMinus_norm ha t hu _)
      _ = _ := by ring
  have hp : ∀ t ∈ logPrimeBox (fun _ : Fin 4 => (S.epsilon:ℝ))
        (fun _ => (startCutoff S.start:ℝ)),
      Tendsto (fun n => compactMeshKernel (S.epsilon:ℝ)
        (startCutoff S.start:ℝ) (m n) lowerGainFourForms (c n) (f n) t)
        atTop (nhds (g t * ∏ i,1/t i)) := by
    intro t ht
    choose j hj using fun n => exists_logPrimeMeshCell
      (S.epsilon:ℝ) (startCutoff S.start:ℝ) (m n) ht
    have hpoint := (compact_four_point_tendsto S t m e rho j hj
      he hrho hrhoMax hmesh he0 hrho0 hd0).mul_const (∏ i,1/t i)
    apply hpoint.congr'
    apply Eventually.of_forall
    intro n
    dsimp only
    rw [compactMeshKernel_at hab lowerGainFourForms (c n) (f n) t (j n) (hj n)]
    dsimp only [c,f]
    rw [mem_lowerGainFourRegion]
    by_cases hg : StrictAnti t ∧ t 0+3*t 1<baselineCap (rho n) ∧
        t 0+t 1+t 2+3*t 3<lowerGainFourOld S (m n) (e n) (rho n) (j n)
    · simp only [if_pos hg]
    · simp only [if_neg hg,zero_mul]
  have hlim := compactMesh_limit
    (M := (8/(2*Real.exp Real.eulerMascheroniConstant))/(S.epsilon:ℝ))
    ha hab (by positivity) m lowerGainFourForms c f g hf hb hp
  simpa only [lowerGainFourIntegral,lowerGainFourCellIntegral,
    lowerGainIdealFourIntegral,c,f,g] using hlim

theorem tendsto_lowerGainFiveIntegral_compact
    (S : CompactStart) (m : ℕ → ℕ) (e : ℕ → ℚ) (rho : ℕ → ℝ)
    (he : ∀ n,0<e n) (hrho : ∀ n,0≤rho n)
    (hrhoMax : ∀ n,rho n≤1/2500)
    (hmesh : ∀ n,logPrimeMeshStep (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (m n)<(e n:ℝ)/10)
    (he0 : Tendsto (fun n => (e n:ℝ)) atTop (nhds 0))
    (hrho0 : Tendsto rho atTop (nhds 0))
    (hd0 : Tendsto (fun n => logPrimeMeshStep (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (m n)) atTop (nhds 0)) :
    Tendsto (fun n => lowerGainFiveIntegral S (m n) (e n) (rho n)) atTop
      (nhds (lowerGainIdealFiveIntegral S)) := by
  have ha : (0:ℝ)<S.epsilon := by exact_mod_cast S.epsilon_pos
  have hab : (S.epsilon:ℝ)<(startCutoff S.start:ℝ) := by
    exact_mod_cast S.epsilon_lt_start
  let c := fun n (j : Fin 5 → Fin (m n+1)) =>
    lowerGainFiveBounds (baselineCap (rho n)) (lowerGainFiveThird S (m n) (e n) (rho n) j)
  let f := fun n (j : Fin 5 → Fin (m n+1)) (t : Fin 5 → ℝ) =>
    lowerGainPlusExtended (lowerGainFiveOld S (m n) (e n) (rho n) j) t -
      lowerGainPlusExtended (lowerGainFiveNew S (m n) (e n) (rho n) j) t
  let g := fun t : Fin 5 → ℝ =>
    if StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) ∧
        t 0+t 1+t 2+3*t 3<lowerGainIdealThird S
          (historicalPrefixProject (by decide : 3≤4)
            (historicalPrefixProject (by decide : 4≤5) t)) then
      lowerGainPlusProfile (lowerGainIdealFourth S
        (historicalPrefixProject (by decide : 4≤5) t)) t -
        lowerGainPlusProfile (lowerGainIdealFifth S t) t else 0
  have hf : ∀ n j, ContinuousOn (f n j)
      (univ.pi (fun _ : Fin 5 => Icc (S.epsilon:ℝ) (startCutoff S.start:ℝ))) := by
    intro n j
    exact (continuousOn_lowerGainPlusExtended ha _).sub
      (continuousOn_lowerGainPlusExtended ha _)
  have hb : ∀ n j t,
      t ∈ logPrimeBox (fun _ : Fin 5 => (S.epsilon:ℝ)) (fun _ => (startCutoff S.start:ℝ)) →
      ‖f n j t‖ ≤ 8/(S.epsilon:ℝ) := by
    intro n j t ht
    have hu := (mem_logPrimeBox.mp ht (Fin.last 4)).1
    calc
      ‖f n j t‖ ≤ ‖lowerGainPlusExtended (lowerGainFiveOld S (m n) (e n) (rho n) j) t‖ +
          ‖lowerGainPlusExtended (lowerGainFiveNew S (m n) (e n) (rho n) j) t‖ :=
        norm_sub_le _ _
      _ ≤ 4/(S.epsilon:ℝ)+4/(S.epsilon:ℝ) :=
        add_le_add (compactPlus_norm ha t hu _) (compactPlus_norm ha t hu _)
      _ = 8/(S.epsilon:ℝ) := by ring
  have hp : ∀ t ∈ logPrimeBox (fun _ : Fin 5 => (S.epsilon:ℝ))
        (fun _ => (startCutoff S.start:ℝ)),
      Tendsto (fun n => compactMeshKernel (S.epsilon:ℝ)
        (startCutoff S.start:ℝ) (m n) lowerGainFiveForms (c n) (f n) t)
        atTop (nhds (g t * ∏ i,1/t i)) := by
    intro t ht
    choose j hj using fun n => exists_logPrimeMeshCell
      (S.epsilon:ℝ) (startCutoff S.start:ℝ) (m n) ht
    have hpoint := (compact_five_point_tendsto S t m e rho j hj
      he hrho hrhoMax hmesh he0 hrho0 hd0).mul_const (∏ i,1/t i)
    let t4 := historicalPrefixProject (by decide : 4≤5) t
    let t3 := historicalPrefixProject (by decide : 3≤4) t4
    let C3 := lowerGainIdealThird S t3
    let C4 := lowerGainIdealFourth S t4
    let C5 := lowerGainIdealFifth S t
    have hideal : (if StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) ∧
        t 0+t 1+t 2+3*t 3<C3 then
        lowerGainPlusExtended C4 t - lowerGainPlusExtended C5 t else 0) = g t := by
      dsimp only [g]
      by_cases hg : StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) ∧
          t 0+t 1+t 2+3*t 3<C3
      · rw [if_pos hg,if_pos hg]
        have hu : 0<t (Fin.last 4) := ha.trans_le (mem_logPrimeBox.mp ht _).1
        have h34 : C3≤C4 := by
          exact Finset.le_sup' id (Finset.mem_insert_self _ _)
        have h45 : C4≤C5 := by
          exact Finset.le_sup' id (Finset.mem_insert_self _ _)
        have ho : (∑ i,t i)+t (Fin.last 4)<C4 := by
          have hsum : (∑ i : Fin 5,t i) = t 0+t 1+t 2+t 3+t 4 := by
            simp [Fin.sum_univ_succ]
            ring
          rw [hsum]
          have h43 := hg.1 (by decide : (3:Fin 5)<4)
          change t 0+t 1+t 2+t 3+t 4+t 4<C4
          linarith only [hg.2.2,h43,h34]
        rw [lowerGainPlusExtended_eq_profile _ t hu ho,
          lowerGainPlusExtended_eq_profile _ t hu (ho.trans_le h45)]
      · simp only [C3,t3,t4] at hg
        simp only [C3,t3,t4,if_neg hg]
    rw [hideal] at hpoint
    apply hpoint.congr'
    apply Eventually.of_forall
    intro n
    dsimp only
    rw [compactMeshKernel_at hab lowerGainFiveForms (c n) (f n) t (j n) (hj n)]
    dsimp only [c,f]
    rw [mem_lowerGainFiveRegion]
    by_cases hg : StrictAnti t ∧ t 0+3*t 1<baselineCap (rho n) ∧
        t 0+t 1+t 2+3*t 3<lowerGainFiveThird S (m n) (e n) (rho n) (j n)
    · simp only [if_pos hg]
    · simp only [if_neg hg,zero_mul]
  have hlim := compactMesh_limit (M := 8/(S.epsilon:ℝ)) ha hab (by positivity)
    m lowerGainFiveForms c f g hf hb hp
  change Tendsto _ atTop (nhds (∫ t in logPrimeBox
    (fun _ : Fin 5 => (S.epsilon:ℝ)) (fun _ => (startCutoff S.start:ℝ)),
      g t * ∏ i,1/t i))
  apply hlim.congr'
  apply Eventually.of_forall
  intro n
  unfold lowerGainFiveIntegral
  apply Finset.sum_congr rfl
  intro j _
  rw [lowerGainFiveCellIntegral_eq_difference]
  apply setIntegral_congr_fun ((measurableSet_logPrimeMeshCell _ _ _ _).inter
    (measurableSet_primeAffineGateRegion _ _))
  intro t ht
  have hu : 0<t (Fin.last 4) := ha.trans_le
    (mem_logPrimeBox.mp (logPrimeMeshCell_subset_box hab (m n) j ht.1) _).1
  have ho := lowerGainFive_region_legal S (m n) (e n) (rho n) j _ le_rfl t ht
  have hn := lowerGainFive_region_legal S (m n) (e n) (rho n) j _
    (lowerGainFiveOld_le_new S (m n) (e n) (rho n) j) t ht
  dsimp only [f]
  rw [lowerGainPlusExtended_eq_profile _ t hu ho,
    lowerGainPlusExtended_eq_profile _ t hu hn]

/-- The six compact integral limits use the same refinement index and
the same actual table parameters, with the original 3+1 multiplicity. -/
theorem tendsto_lowerGain_grouped_compact
    (Sa Sh : CompactStart) (m : ℕ → ℕ) (e : ℕ → ℚ) (rho : ℕ → ℝ)
    (he : ∀ n,0<e n) (hrho : ∀ n,0≤rho n) (hrhoMax : ∀ n,rho n≤1/2500)
    (hma : ∀ n,logPrimeMeshStep (Sa.epsilon:ℝ) (startCutoff Sa.start:ℝ) (m n)<(e n:ℝ)/10)
    (hmh : ∀ n,logPrimeMeshStep (Sh.epsilon:ℝ) (startCutoff Sh.start:ℝ) (m n)<(e n:ℝ)/10)
    (he0 : Tendsto (fun n => (e n:ℝ)) atTop (𝓝 0))
    (hrho0 : Tendsto rho atTop (𝓝 0))
    (hda : Tendsto (fun n => logPrimeMeshStep (Sa.epsilon:ℝ)
      (startCutoff Sa.start:ℝ) (m n)) atTop (𝓝 0))
    (hdh : Tendsto (fun n => logPrimeMeshStep (Sh.epsilon:ℝ)
      (startCutoff Sh.start:ℝ) (m n)) atTop (𝓝 0)) :
    Tendsto (fun n =>
      3*(lowerGainThreeIntegral Sa (m n) (e n) (rho n) +
         lowerGainFourIntegral Sa (m n) (e n) (rho n) +
         lowerGainFiveIntegral Sa (m n) (e n) (rho n)) +
        (lowerGainThreeIntegral Sh (m n) (e n) (rho n) +
         lowerGainFourIntegral Sh (m n) (e n) (rho n) +
         lowerGainFiveIntegral Sh (m n) (e n) (rho n))) atTop
      (𝓝 (3*(lowerGainIdealThreeIntegral Sa + lowerGainIdealFourIntegral Sa +
          lowerGainIdealFiveIntegral Sa) +
        (lowerGainIdealThreeIntegral Sh + lowerGainIdealFourIntegral Sh +
          lowerGainIdealFiveIntegral Sh))) := by
  exact (((tendsto_lowerGainThreeIntegral_compact Sa m e rho he hrho hrhoMax hma he0 hrho0 hda).add
    (tendsto_lowerGainFourIntegral_compact Sa m e rho he hrho hrhoMax hma he0 hrho0 hda)).add
    (tendsto_lowerGainFiveIntegral_compact Sa m e rho he hrho hrhoMax hma he0 hrho0 hda)).const_mul 3 |>.add
      (((tendsto_lowerGainThreeIntegral_compact Sh m e rho he hrho hrhoMax hmh he0 hrho0 hdh).add
        (tendsto_lowerGainFourIntegral_compact Sh m e rho he hrho hrhoMax hmh he0 hrho0 hdh)).add
        (tendsto_lowerGainFiveIntegral_compact Sh m e rho he hrho hrhoMax hmh he0 hrho0 hdh))

/-- Choose one actual finite policy before the arithmetic N limit. The
existing six fixed-policy arithmetic limits are consumed unchanged.
The positive cutoff is fixed; removing it and the original numeric
certificate are separate manuscript obligations. -/
theorem exists_originalLowerGain_common_compact_limit
    (Sa Sh : CompactStart) (hSa : Sa.start = .first) (hSh : Sh.start = .second)
    (eta : ℝ) (heta : 0<eta) :
    ∃ (m : ℕ) (e : ℚ) (rho : ℝ), 0<e ∧ 0<rho ∧ rho≤1/2500 ∧
      logPrimeMeshStep (Sa.epsilon:ℝ) (startCutoff Sa.start:ℝ) m<(e:ℝ)/10 ∧
      logPrimeMeshStep (Sh.epsilon:ℝ) (startCutoff Sh.start:ℝ) m<(e:ℝ)/10 ∧
      |(3*(lowerGainThreeIntegral Sa m e rho + lowerGainFourIntegral Sa m e rho +
            lowerGainFiveIntegral Sa m e rho) +
          (lowerGainThreeIntegral Sh m e rho + lowerGainFourIntegral Sh m e rho +
            lowerGainFiveIntegral Sh m e rho)) -
        (3*(lowerGainIdealThreeIntegral Sa + lowerGainIdealFourIntegral Sa +
            lowerGainIdealFiveIntegral Sa) +
          (lowerGainIdealThreeIntegral Sh + lowerGainIdealFourIntegral Sh +
            lowerGainIdealFiveIntegral Sh))|<eta ∧
      Tendsto (fun N : ℕ =>
        (3*(actualLowerStageGain Sa m e rho (417/5000) 2 N +
            actualLowerStageGain Sa m e rho (417/5000) 3 N +
            actualLowerStageGain Sa m e rho (417/5000) 4 N) +
          (actualLowerStageGain Sh m e rho (19/125) 2 N +
            actualLowerStageGain Sh m e rho (19/125) 3 N +
            actualLowerStageGain Sh m e rho (19/125) 4 N)) *
          Real.log (N:ℝ)/singularSeries N)
        (atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N})
        (𝓝 (3*(lowerGainThreeIntegral Sa m e rho + lowerGainFourIntegral Sa m e rho +
              lowerGainFiveIntegral Sa m e rho) +
            (lowerGainThreeIntegral Sh m e rho + lowerGainFourIntegral Sh m e rho +
              lowerGainFiveIntegral Sh m e rho))) := by
  let m : ℕ → ℕ := fun n => 25000*(n+1)
  let e : ℕ → ℚ := fun n => 1/(2500*((n:ℚ)+1))
  let rho : ℕ → ℝ := fun n => e n
  have he (n : ℕ) : 0<e n := by dsimp [e]; positivity
  have heR (n : ℕ) : (0:ℝ)<e n := by exact_mod_cast he n
  have heq (n : ℕ) : (e n:ℝ)=1/(2500*((n:ℝ)+1)) := by
    dsimp [e]
    push_cast
    rfl
  have hrho (n : ℕ) : 0≤rho n := (heR n).le
  have hrhoMax (n : ℕ) : rho n≤1/2500 := by
    change (e n:ℝ)≤1/2500
    rw [heq]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by
        have hn : (0:ℝ)≤(n:ℝ) := Nat.cast_nonneg n
        nlinarith)
  have he0 : Tendsto (fun n => (e n:ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/2500)
    simp only [mul_zero] at h
    convert h using 1
    funext n
    rw [heq]
    field_simp
  have hrho0 : Tendsto rho atTop (𝓝 0) := he0
  have hmesh (S : CompactStart) (n : ℕ) :
      logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) (m n)<(e n:ℝ)/10 := by
    have ha : (0:ℝ)<S.epsilon := by exact_mod_cast S.epsilon_pos
    have hw : (startCutoff S.start:ℝ) ≤ (19/125:ℝ) := by
      cases S.start <;> norm_num [startCutoff]
    have hn : (0:ℝ)<(n:ℝ)+1 := by positivity
    have hwid : (startCutoff S.start:ℝ)-(S.epsilon:ℝ)<1 := by linarith
    have hed : (e n:ℝ)/10=1/(25000*((n:ℝ)+1)) := by
      rw [heq]
      field_simp
      ring
    rw [hed]
    unfold logPrimeMeshStep
    apply (div_lt_div_iff₀ (by positivity : (0:ℝ)<(m n:ℝ)+1)
      (by positivity : (0:ℝ)<25000*((n:ℝ)+1))).mpr
    dsimp [m]
    push_cast
    have hprod := mul_pos (sub_pos.mpr hwid) hn
    nlinarith only [hprod]
  have hd0 (S : CompactStart) :
      Tendsto (fun n => logPrimeMeshStep (S.epsilon:ℝ)
        (startCutoff S.start:ℝ) (m n)) atTop (𝓝 0) := by
    have hu : Tendsto (fun n => (e n:ℝ)/10) atTop (𝓝 0) := by
      simpa only [zero_div] using he0.div_const 10
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall (fun n =>
        (logPrimeMeshStep_pos (by exact_mod_cast S.epsilon_lt_start) (m n)).le))
      (Eventually.of_forall (fun n => (hmesh S n).le))
  have hlim := tendsto_lowerGain_grouped_compact Sa Sh m e rho he hrho hrhoMax
    (hmesh Sa) (hmesh Sh) he0 hrho0 (hd0 Sa) (hd0 Sh)
  obtain ⟨n,hn⟩ := ((Metric.tendsto_nhds.mp hlim) eta heta).exists
  refine ⟨m n,e n,rho n,he n,heR n,hrhoMax n,hmesh Sa n,hmesh Sh n,?_,?_⟩
  · simpa only [Real.dist_eq] using hn
  · exact tendsto_actualLowerStageGain_grouped_normalized Sa Sh (m n) (e n) (rho n)
      hSa hSh (hrhoMax n)

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

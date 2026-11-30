import ImbalancedChen.P1Full87ActualReverseAdmission
import ImbalancedChen.P4AOriginalFull87SourcePrimeTests
import ImbalancedChen.P1ActualUpperClosedParameterUniformity

/-! F030 (sv:eighth-density): actual raw sixth-to-eighth saving on the
original 87-cell bank, with the same actual chronology and a common
pre-N choice of precision. No assumed prime-sum approximation. -/
namespace ImbalancedChen.P1Full87ActualIntegralGain
noncomputable section
open scoped Classical BigOperators Topology
open Filter Set MeasureTheory VariableEnvelope
open P5OriginalCommonRefinedConstructor (OriginalData)
open P4AOriginalFull87SourceDictionary (Cell comparison)
open P4AOriginalFull87StrictActionTrim (trim trim_subset_source)
open P4AOriginalFull87HistoryCore (width width_pos width_tendsto)
open P4AOriginalFull87EighthKernelControl
open P4AOriginalFull87SourcePrimeTests
open P4AOriginalFull87FiniteEighthCap (finiteCap)
open P4AOriginalFull87SevenCubeAdmission (pre point pre_length pre_ofFn tuple_pre)
open P1Full87ActualFiniteEighth (parent6 policy selectedCap)
open P1Full87ActualOwnerCoverage (read_on_trim trim_pairwise_disjoint)
open P1Full87ActualSignedGain (HistoryOnTrim actualParent nextExponent tupleResidual weight)
open P1Full87ActualReverseAdmission (tuples raw_difference_eq_box exists_joint_history_support)
open P1Full87ActualEighthKernel (actual_kernel_transport)
open P4AOriginalVariableFifthPhysicalLedger (raw)

abbrev mass (N : ℕ) := actualPrimeBoxMass N (fun _ : Fin 8 => cutoff) (fun _ => mu)

private def window : Set (ℝ × ℝ) :=
  (Icc cutoff (3 * mu) ×ˢ Icc cutoff mu) ∩ {q | q.1 ≤ 3 * q.2}

/-- A single ordinary Rosser threshold precedes every target, word,
rounded policy and selected cap. -/
private theorem quotient_window (eta : ℝ) (heta : 0 < eta) :
    ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (p : Fin 8 → ℕ), (∀ i, 0 < p i) → ∀ L : ℝ,
      let t := actualPrimeTupleLog N p
      cutoff ≤ t 7 → t 7 ≤ mu → t 7 ≤ L - total t → L - total t ≤ 3 * t 7 →
      ∀ cap : ℕ, p 7 ≤ cap →
        |actualSmallRosserPlusDensity N cap (p 7 : ℝ) ((N : ℝ)^L / (∏ i, p i : ℕ)) *
          Real.log (N : ℝ) / singularSeries N - 4 / (L - total t)| < eta := by
  have compact : IsCompact window := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_fst (continuous_const.mul continuous_snd))
  obtain ⟨N0,hN0,h⟩ :=
    exists_p1_actualSmallRosserPlusDensity_cube_compact_normalized_threshold window compact
      (fun q hq => ⟨cutoff_pos.trans_le hq.1.2.1, cutoff_pos.trans_le hq.1.1.1, hq.2⟩) eta heta
  refine ⟨N0, hN0, ?_⟩
  intro N hN hEven p hp L
  dsimp only
  intro hcut hupper hlo hhi cap hcap
  let t := actualPrimeTupleLog N p
  have hpar : actualRosserQuotientParameters (N : ℝ) (∏ i, p i : ℕ) (p 7 : ℝ) L =
      (L - total t, t 7) := by
    change (L - Real.log (∏ i, p i : ℕ) / Real.log (N : ℝ), actualPrimeTupleLog N p 7) =
      (L - ∑ i, actualPrimeTupleLog N p i, actualPrimeTupleLog N p 7)
    rw [actualPrimeTupleLog_sum_prod p hp]
  obtain ⟨hl,hc⟩ := actualRosserQuotientParameters_exact (N : ℝ) (∏ i, p i : ℕ) (p 7 : ℝ) L
    (by exact_mod_cast (show 1 < N by omega))
    (by exact_mod_cast Finset.prod_pos (fun i (_ : i ∈ (Finset.univ : Finset (Fin 8))) => hp i))
    (by exact_mod_cast hp 7)
  rw [hpar] at hl hc
  have hwin : (L - total t, t 7) ∈ window :=
    ⟨⟨⟨hcut.trans hlo, hhi.trans (by change _ ≤ 3 * mu; linarith)⟩, hcut, hupper⟩, hhi⟩
  have hcap' : (p 7 : ℝ) ≤ (cap : ℝ) := by exact_mod_cast hcap
  have hh := h N hN hEven (L - total t, t 7) hwin cap (by simpa only [hc] using hcap')
  simpa only [hl,hc] using hh



private theorem point_eq_tuple_log (N : ℕ) (p : Fin 8 → ℕ) :
    point (N:ℝ) p = actualPrimeTupleLog N p := by
  change primeHistoryLogCoordinates (N:ℝ) 8 (pre p) = actualPrimeTupleLog N p
  unfold primeHistoryLogCoordinates actualPrimeTupleLog
  rw [tuple_pre]

/-- Actual continuous test lower bound, charging the full prime cube
once, and keeping the sign of every finite residual difference. -/
theorem exists_actual_test_lower (eta : ℝ) (heta : 0 < eta) :
    ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (r n : ℕ) (d : OriginalData) (m : ℕ) (f : Bool), 0 ≤ d.e →
      4 * width n < width r → HistoryOnTrim r d m N →
      (∀ h : List ℕ, h.length = 8 → (∀ p ∈ h, 0 < p) → ∀ c : Cell,
        primeHistoryLogCoordinates (N:ℝ) 8 h ∈ trim c (width r) →
        P1ThirdFallbackSupport.supported (d.e:ℝ) d.chi d.m d.omega (N:ℝ)
          (rosserAncestor 3 h)) →
      ∀ (cap : ℕ) (z : ℝ), (N:ℝ)^mu ≤ z → z ≤ (cap:ℝ) →
      (∑ c : Cell, testSum N r c) ≤
        (raw (parent6 d m N f) N cap 0 z - raw (policy (width r) n d m N f) N cap 0 z) *
          Real.log (N:ℝ) / singularSeries N +
          (roundingConstant * width n + 2 * eta) * mass N := by
  obtain ⟨N0,hN0,hw⟩ := quotient_window eta heta
  refine ⟨N0,hN0,?_⟩
  intro N hN hEven r n d m f he hn hh hsup cap z hz hcap
  have hNn : 1 < N := by omega
  have hNr : 1 < (N:ℝ) := by exact_mod_cast hNn
  let E := roundingConstant * width n + 2 * eta
  have hE : 0 ≤ E := add_nonneg (mul_nonneg roundingConstant_pos.le (width_pos n).le)
    (mul_nonneg (by norm_num) heta.le)
  have hpoint (p : Fin 8 → ℕ) (hp : p ∈ tuples N) :
      (∑ c : Cell, test r c (actualPrimeTupleLog N p)) ≤ tupleResidual r n d m N cap f p + E := by
    obtain ⟨hpr,hb⟩ := (mem_actualPrimeBoxTuples_log_iff hNn _ _ p).mp hp
    let t := actualPrimeTupleLog N p
    have hpt : point (N:ℝ) p = t := point_eq_tuple_log N p
    by_cases active : ∃ c, t ∈ trim c (width r)
    · obtain ⟨c,ht⟩ := active
      have hs := trim_subset_source c (width_pos r) ht
      have hsum : (∑ c' : Cell, test r c' t) = test r c t :=
        Finset.sum_eq_single_of_mem c (Finset.mem_univ _) (fun c' _ hdc =>
          test_off_trim r c' hb (fun hd => Set.disjoint_left.mp (trim_pairwise_disjoint hdc (width_pos r) (width_pos r)) hd ht))
      change (∑ c' : Cell, test r c' t) ≤ _
      rw [hsum]
      have ht' : point (N:ℝ) p ∈ trim c (width r) := hpt.symm ▸ ht
      have hpos : ∀ i, 0 < p i := fun i => (hpr i).1.pos
      have hprepos : ∀ x ∈ pre p, 0 < x := by
        intro x hx
        rw [pre_ofFn] at hx
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hx)
        exact hpos i
      have hr := hh (pre p) (pre_length p) hprepos c ht'
      have hk := actual_kernel_transport r n hn d m (N:ℝ) f (pre p) (pre_length p) c ht'
        (hr.1 f) hr.2
      have hgeom : cutoff < t 7 ∧ t 7 < actualParent d m N f (pre p) - total t ∧
          actualParent d m N f (pre p) ≤ comparison c t ∧
          comparison c t < (finiteCap n c t : ℝ) ∧ (finiteCap n c t : ℝ) - total t < 3 * t 7 ∧
          kernel c t ≤ residual (total t) (product t) (actualParent d m N f (pre p))
            (finiteCap n c t) + roundingConstant * width n := by
        rw [← hpt]
        exact hk
      obtain ⟨ha,hP,hPR,hRM,hM,hker⟩ := hgeom
      let P := actualParent d m N f (pre p)
      let L := (finiteCap n c t : ℝ)
      have hlast : p 7 ≤ cap := by
        have hlastR : (p 7:ℝ) ≤ (cap:ℝ) := calc
          _ = (N:ℝ)^actualPrimeTupleLog N p 7 := (actualPrimeTupleLog_rpow hNn p hpos 7).symm
          _ ≤ (N:ℝ)^mu := Real.rpow_le_rpow_of_exponent_le hNr.le (mem_logPrimeBox.mp hb 7).2.le
          _ ≤ _ := hz.trans hcap
        exact_mod_cast hlastR
      have hold := hw N hN hEven p hpos P ha.le (mem_logPrimeBox.mp hb 7).2.le hP.le
        (by change _ ≤ 3 * t 7; linarith) cap hlast
      have hnew := hw N hN hEven p hpos L ha.le (mem_logPrimeBox.mp hb 7).2.le
        (by change _ ≤ L - total t; dsimp [L]; linarith) hM.le cap hlast
      have hj := (source_product_lower hs).2
      have hj1 : product t ≤ 1 := Finset.prod_le_one
        (fun i _ => (cutoff_pos.trans (source_coordinate_lower hs i)).le)
        (fun i _ => ((mem_logPrimeBox.mp hb i).2.le).trans (by norm_num [mu]))
      have hprof : profile c t = kernel c t * product t := by
        have hd := profile_density hs
        simp only [div_eq_mul_inv,one_mul,Finset.prod_inv_distrib] at hd
        change profile c t * (product t)⁻¹ = kernel c t at hd
        calc
          profile c t = (profile c t * (product t)⁻¹) * product t := by
            rw [mul_assoc,inv_mul_cancel₀ hj.ne',mul_one]
          _ = kernel c t * product t := by rw [hd]
      have hprod := mul_le_mul_of_nonneg_right hker hj.le
      have hPL : 0 < P - total t := cutoff_pos.trans (ha.trans hP)
      have hLL : 0 < L - total t := by dsimp [L]; linarith
      have hres : residual (total t) (product t) P L * product t =
          4 / (P - total t) - 4 / (L - total t) := by
        rw [residual_eq_reciprocal _ _ _ _ hPL.ne' hLL.ne' hj.ne']
        field_simp [hPL.ne',hLL.ne',hj.ne'] <;> ring
      change kernel c t * product t ≤
        (residual (total t) (product t) P L + roundingConstant * width n) * product t at hprod
      rw [add_mul,hres,← hprof] at hprod
      have hround := mul_le_mul_of_nonneg_left hj1 (mul_nonneg roundingConstant_pos.le (width_pos n).le)
      rw [mul_one] at hround
      change primeHistoryLogCoordinates (N:ℝ) 8 (pre p) ∈ trim c (width r) at ht'
      change primeHistoryLogCoordinates (N:ℝ) 8 (pre p) = t at hpt
      have ht'' : P1HistoricalFifthFiniteFallbackPolicy.point (N:ℝ) 8 (pre p) ∈ trim c (width r) := by
        simpa only [P1HistoricalFifthFiniteFallbackPolicy.point,
          rosserAncestor_self_of_length 8 _ (pre_length p)] using ht'
      have ha' := read_on_trim (width r) (width_pos r) n (N:ℝ) (pre p) (pre_length p).ge c ht''
      rw [show P1HistoricalFifthFiniteFallbackPolicy.point (N:ℝ) 8 (pre p) = t by
        simpa only [P1HistoricalFifthFiniteFallbackPolicy.point,
          rosserAncestor_self_of_length 8 _ (pre_length p)] using hpt] at ha'
      change test r c t ≤ tupleResidual r n d m N cap f p + E
      have heq : P1Full87ActualSignedGain.pre p = pre p := (pre_ofFn p).symm
      simp only [tupleResidual,heq,nextExponent,ha',actualPrimeTupleInitialSaving,sub_mul,sub_div]
      change test r c t ≤
        actualSmallRosserPlusDensity N cap (p 7:ℝ) ((N:ℝ)^P / (∏ i, p i : ℕ)) *
          Real.log (N:ℝ) / singularSeries N -
        actualSmallRosserPlusDensity N cap (p 7:ℝ) ((N:ℝ)^L / (∏ i, p i : ℕ)) *
          Real.log (N:ℝ) / singularSeries N + E
      dsimp only [E]
      linarith only [(test_bounds r c t).2,hprod,hround,(abs_lt.mp hold).1,(abs_lt.mp hnew).2]
    · have off : ∀ c, t ∉ trim c (width r) := fun c hc => active ⟨c,hc⟩
      have hzero (c : Cell) : test r c (actualPrimeTupleLog N p) = 0 := test_off_trim r c hb (off c)
      have hz' := P1Full87ActualSignedGain.tupleResidual_off r n d m N cap f p (fun c hc =>
        off c (by rw [← hpt]; simpa only [point,pre_ofFn] using hc))
      simp only [hzero,Finset.sum_const_zero,hz',zero_add]
      exact hE
  rw [raw_difference_eq_box r n d m N cap f z he hNn hz hcap hn hh hsup]
  simp only [testSum,actualPrimeBoxTestSum]
  rw [Finset.sum_comm]
  change (∑ p ∈ tuples N, ∑ c : Cell, (∏ i, weight (p i)) * test r c (actualPrimeTupleLog N p)) ≤ _
  simp_rw [← Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ tuples N, (∏ i, weight (p i)) * (tupleResidual r n d m N cap f p + E) :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hpoint p hp) (actualPrimeBoxWeight_nonneg hp)
    _ = _ := by simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,mass,actualPrimeBoxMass]; ring

/-- F030: the original sum of 87 source integrals is achieved by the
actual ordinary eighth splice up to ANY positive error. The choices
r,n,e,chi,m0 precede N. Both actual above-mu parent flags are allowed. -/
theorem exists_ordinary_source_gain (eps : ℝ) (heps : 0 < eps) :
    ∃ r0 : ℕ, ∀ r ≥ r0, ∃ n0 : ℕ, ∀ n ≥ n0,
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℚ, 0 < (e:ℝ) → (e:ℝ) < e0 →
    ∀ chi : ℝ, 0 < chi → chi ≤ (e:ℝ)/10 →
    ∃ m0 : ℕ, ∃ N0 : ℕ, 2 ≤ N0 ∧
    ∀ d : OriginalData, d.e = e → d.chi = chi → m0 ≤ d.m → d.omega ≤ 1/100 →
    ∀ m N : ℕ, N0 ≤ N → Even N → ∀ f : Bool,
    ∀ cap : ℕ, ∀ z : ℝ, (N:ℝ)^mu ≤ z → z ≤ (cap:ℝ) →
      (∑ c : Cell, cellIntegral c) - eps <
        (raw (parent6 d m N f) N cap 0 z - raw (policy (width r) n d m N f) N cap 0 z) *
          Real.log (N:ℝ) / singularSeries N := by
  have hab : cutoff < mu := by norm_num [cutoff,mu]
  let B := ∏ _i : Fin 8, Real.log (mu / cutoff)
  have hB : 0 ≤ B := Finset.prod_nonneg (fun _ _ =>
    Real.log_nonneg ((one_le_div cutoff_pos).mpr hab.le))
  have hB1 : 0 < B + 1 := by linarith
  let eta := eps / (8 * (B + 1))
  have heta : 0 < eta := div_pos heps (mul_pos (by norm_num) hB1)
  have hbudget : eta * (B + 1) = eps / 8 := by
    dsimp only [eta]
    field_simp [hB1.ne'] <;> ring
  have hInt : Tendsto (fun r => ∑ c : Cell, testIntegral r c) atTop
      (𝓝 (∑ c : Cell, cellIntegral c)) :=
    tendsto_finsetSum Finset.univ (fun c _ => testIntegral_tendsto c)
  obtain ⟨r0,hr0⟩ := eventually_atTop.1 (hInt.eventually
    (lt_mem_nhds (show (∑ c : Cell, cellIntegral c) - eps / 4 < _ by linarith)))
  obtain ⟨Na,hNa,ha⟩ := exists_actual_test_lower eta heta
  have hm : ∀ᶠ N : ℕ in atTop, mass N < B + 1 :=
    (tendsto_actualPrimeBoxMass (fun _ : Fin 8 => cutoff) (fun _ => mu)
      (fun _ => cutoff_pos) (fun _ => hab)).eventually
      (gt_mem_nhds (lt_add_one B))
  obtain ⟨Nm,hNm⟩ := eventually_atTop.1 hm
  have hrnd : ∀ᶠ n : ℕ in atTop, roundingConstant * width n < eta := by
    have h := (tendsto_const_nhds (x := roundingConstant)).mul width_tendsto
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds heta)
  obtain ⟨nr,hnr⟩ := eventually_atTop.1 hrnd
  refine ⟨r0,?_⟩
  intro r hr
  obtain ⟨nc,hnc⟩ := P4AOriginalFull87FiniteEighthCap.exists_uniform_cap_resolution (width r) (width_pos r)
  have hprime : Tendsto (fun N => ∑ c : Cell, testSum N r c) atTop
      (𝓝 (∑ c : Cell, testIntegral r c)) :=
    tendsto_finsetSum Finset.univ (fun c _ => testSum_tendsto r c)
  obtain ⟨Np,hNp⟩ := eventually_atTop.1 (hprime.eventually
    (lt_mem_nhds (show (∑ c : Cell, testIntegral r c) - eps / 4 < _ by linarith)))
  refine ⟨max nr nc,?_⟩
  intro n hn
  obtain ⟨e0,he0,hh⟩ := exists_joint_history_support r
  refine ⟨e0,he0,?_⟩
  intro e he hee chi hchi hchie
  obtain ⟨m0,h⟩ := hh e he hee chi hchi hchie
  refine ⟨m0,max Na (max Nm Np),hNa.trans (le_max_left _ _),?_⟩
  intro d hde hdc hdm hom m N hN hEven f cap z hz hcap
  have hNaN : Na ≤ N := (le_max_left _ _).trans hN
  have hmN := hNm N ((le_max_left Nm Np).trans ((le_max_right _ _).trans hN))
  have hpN := hNp N ((le_max_right Nm Np).trans ((le_max_right _ _).trans hN))
  have hNr : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have heR : 0 ≤ d.e := by rw [hde]; exact_mod_cast he.le
  obtain ⟨hHist,hSupport⟩ := h d hde hdc hdm hom m N hNr
  have hcost := ha N hNaN hEven r n d m f heR
    (hnc n ((le_max_right _ _).trans hn)) hHist hSupport cap z hz hcap
  have hm0 : 0 ≤ mass N :=
    Finset.sum_nonneg (fun p hp => actualPrimeBoxWeight_nonneg hp)
  have hround := hnr n ((le_max_left _ _).trans hn)
  have hmul : (roundingConstant * width n + 2 * eta) * mass N ≤ (3 * eta) * (B + 1) :=
    mul_le_mul (by linarith) hmN.le hm0 (by positivity)
  have hbudget3 : (3 * eta) * (B + 1) = 3 * eps / 8 := by
    rw [mul_assoc,hbudget]
    ring
  linarith only [hr0 r hr,hpN,hcost,hmul,hbudget3,heps]

end
end ImbalancedChen.P1Full87ActualIntegralGain


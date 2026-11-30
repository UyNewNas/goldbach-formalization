import ImbalancedChen.P1HistoricalFifthChangedParentSignedPP
import ImbalancedChen.P4BPhysicalShellMass
import ImbalancedChen.P4BOrderBoundaryMass
import ImbalancedChen.P4BLogSavingBudget

/-! P1.5: pay the actual two-sided smooth mass gap by a contracted
half-product source and the already proved order strip.  This avoids four
new independent inside-strip estimates. -/
namespace ImbalancedChen.P1HistoricalFifthChangedParentSharpMass
noncomputable section
open Filter Topology
open scoped Classical BigOperators
open Part3 P4B P4BLabelledPairDictionary P4BLabelledLogGeometry
open P4BOrderBoundaryMass P4BPhysicalShellMass
open P1HistoricalFifthChangedParentSignedPP

/-- The existing dilated source mass argument also works for a contraction:
only positivity of the fixed factor is needed. -/
theorem tendsto_contracted_source_mass {b c : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (hc : 0 < c) :
    Tendsto (fun N : ℕ =>
      ((realHalfProductSource b (Nat.floor (c * (N : ℝ))) 0).card : ℝ) /
        ((N : ℝ) / Real.log (N : ℝ)))
      atTop (𝓝 (c * Real.log (1 / b))) := by
  let M := fun N : ℕ => Nat.floor (c * (N : ℝ))
  have hM : Tendsto M atTop atTop := tendsto_dilation_floor_atTop hc
  have hM2 : ∀ᶠ N : ℕ in atTop, 2 ≤ M N :=
    hM.eventually (eventually_ge_atTop (2 : ℕ))
  have hratio := tendsto_dilation_floor_div hc.le
  have hlogratio : Tendsto (fun N : ℕ =>
      Real.log ((M N : ℝ) / (N : ℝ))) atTop (𝓝 (Real.log c)) :=
    (Real.continuousAt_log hc.ne').tendsto.comp hratio
  have hlogTop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := hlogratio.div_atTop hlogTop
  have hlog : Tendsto (fun N : ℕ =>
      Real.log (M N : ℝ) / Real.log (N : ℝ)) atTop (𝓝 1) := by
    have hs : Tendsto (fun N : ℕ => Real.log ((M N : ℝ)/(N : ℝ)) /
        Real.log (N : ℝ) + 1) atTop (𝓝 1) := by
      simpa only [zero_add] using
        hsmall.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    apply hs.congr'
    filter_upwards [hM2, eventually_ge_atTop (2 : ℕ)] with N hm hn
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hMp : (0 : ℝ) < M N := by exact_mod_cast (show 0 < M N by omega)
    rw [Real.log_div hMp.ne' (zero_lt_one.trans hN1).ne']
    field_simp [(Real.log_pos hN1).ne'] <;> ring
  have hscale : Tendsto (fun N : ℕ =>
      ((M N : ℝ) / Real.log (M N : ℝ)) /
        ((N : ℝ) / Real.log (N : ℝ))) atTop (𝓝 c) := by
    have hs := hratio.div hlog (by norm_num : (1 : ℝ) ≠ 0)
    rw [div_one] at hs
    apply hs.congr'
    filter_upwards [hM2, eventually_ge_atTop (2 : ℕ)] with N hm hn
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hM1 : (1 : ℝ) < M N := by exact_mod_cast (show 1 < M N by omega)
    dsimp only [Pi.div_apply, M]
    field_simp [(zero_lt_one.trans hN1).ne', (zero_lt_one.trans hM1).ne',
      (Real.log_pos hN1).ne', (Real.log_pos hM1).ne']
  have hsource := (tendsto_source_zero_mass hb hb1).comp hM
  have hs := hsource.mul hscale
  rw [mul_comm (Real.log (1 / b)) c] at hs
  apply hs.congr'
  filter_upwards [hM2, eventually_ge_atTop (2 : ℕ)] with N hm hn
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hM1 : (1 : ℝ) < M N := by exact_mod_cast (show 1 < M N by omega)
  change ((realHalfProductSource b (M N) 0).card : ℝ) /
      ((M N : ℝ) / Real.log (M N : ℝ)) *
        (((M N : ℝ) / Real.log (M N : ℝ)) / ((N : ℝ) / Real.log (N : ℝ))) =
      ((realHalfProductSource b (M N) 0).card : ℝ) / ((N : ℝ) / Real.log (N : ℝ))
  field_simp [(zero_lt_one.trans hN1).ne', (zero_lt_one.trans hM1).ne',
    (Real.log_pos hN1).ne', (Real.log_pos hM1).ne']

/-- On the tighter source, all non-order margins have the prescribed
positive buffer.  The already counted order strip pays the last wall. -/
theorem innerRamp_eq_one_of_tight_pair
    {b b' kappa c width : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hk : 0 ≤ kappa) (hc : 0 < c) (hc1 : c ≤ 1)
    (hbb : b ≤ b') (hw : 0 < width)
    (hwk : width ≤ kappa / 2)
    (hwb : width ≤ (b'-b) * ((1-kappa)/2))
    (hwc : width ≤ -Real.log c)
    {t : Fin 2 → Fin (N+1)}
    (ht : tuplePair t ∈ realHalfProductPairs b' (Nat.floor (c*(N:ℝ)))
      (manuscriptHalfProductCutoff (kappa/2) N))
    (horder : tuplePair t ∉ orderStrip kappa width N) :
    smoothPhysicalPairInnerRamp b N (manuscriptHalfProductCutoff kappa N) width t = 1 := by
  let r := (tuplePair t).1
  let p := (tuplePair t).2
  let x := Real.log (r : ℝ) / Real.log (N : ℝ)
  let y := Real.log (p : ℝ) / Real.log (N : ℝ)
  let T := manuscriptHalfProductCutoff kappa N
  let T' := manuscriptHalfProductCutoff (kappa/2) N
  have ⟨hr,hp,hrp,hpow,hcut,hprod⟩ : r.Prime ∧ p.Prime ∧ r ≤ p ∧
      (p : ℝ)^b' < (r : ℝ) ∧ T' ≤ (r*p : ℕ) ∧
      r*p ≤ Nat.floor (c*(N:ℝ)) := mem_realHalfProductPairs.mp ht
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNp := zero_lt_one.trans hNr
  have hlog := Real.log_pos hNr
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hTle : T ≤ T' :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hNr.le (by linarith : 1-kappa ≤ 1-kappa/2))
      (by norm_num)
  have hcut0 := hTle.trans hcut
  have hMreal : (Nat.floor (c*(N:ℝ)) : ℝ) ≤ c*(N:ℝ) :=
    Nat.floor_le (mul_nonneg hc.le hNp.le)
  have hM : Nat.floor (c*(N:ℝ)) ≤ N := by
    exact_mod_cast hMreal.trans (by nlinarith : c*(N:ℝ) ≤ (N:ℝ))
  have hprodN := hprod.trans hM
  have hxy : x ≤ y := (order_iff_normalized_logs hNr hrr hpr).mp hrp
  have horderGap : width ≤ y-x := by
    by_contra hn
    apply horder
    change (r,p) ∈ orderStrip kappa width N
    apply mem_orderStrip.mpr
    refine ⟨hr,hp,hcut0,hprodN,?_⟩
    change |x-y| ≤ width
    rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
    linarith
  have hpowLog : b'*y < x := (power_iff_normalized_logs b' hNr hrr hpr).mp hpow
  have hy : (1-kappa)/2 ≤ y :=
    P4BNormalizedImbalanceStripMass.logq_div_logN_lower hN hr hp hrp hcut0
  have hbad : width ≤ x-b*y := by
    have hpays := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hbb)
    nlinarith only [hwb, hpays, hpowLog]
  have hT'p : 0 < T' := mul_pos (by norm_num) (Real.rpow_pos_of_pos hNp _)
  have hlow : Real.log T' / Real.log (N:ℝ) ≤ x+y :=
    (lowerCutoff_iff_normalized_logs hNr hT'p hrr hpr).mp hcut
  have hlogC (k : ℝ) :
      Real.log (manuscriptHalfProductCutoff k N) =
      Real.log 2 + (1-k)*Real.log (N:ℝ) := by
    unfold manuscriptHalfProductCutoff
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0)
      (Real.rpow_pos_of_pos hNp _).ne', Real.log_rpow hNp]
  have hshift : Real.log T' / Real.log (N:ℝ) =
      Real.log T / Real.log (N:ℝ) + kappa/2 := by
    dsimp only [T,T']
    rw [hlogC, hlogC]
    field_simp [hlog.ne'] <;> ring
  have hlower : width ≤ x+y-Real.log T / Real.log (N:ℝ) := by linarith
  have hprodR : (r:ℝ)*(p:ℝ) ≤ c*(N:ℝ) := by
    rw [← Nat.cast_mul]
    exact (Nat.cast_le.mpr hprod).trans hMreal
  have hupper := Real.log_le_log (mul_pos hrr hpr) hprodR
  rw [Real.log_mul hrr.ne' hpr.ne', Real.log_mul hc.ne' hNp.ne'] at hupper
  unfold smoothPhysicalPairInnerRamp
  apply Finset.prod_eq_one
  intro i hi
  apply smoothGateUpperStep_eq_one hw
  apply sub_nonneg.mpr
  fin_cases i
  · change width ≤ physicalPairMargins b N T t (0:Fin 4)
    rw [physicalPairMargins_eq_original_of_ne_upper b T N t (by decide : (0:Fin 4) ≠ 3)]
    exact horderGap
  · change width ≤ physicalPairMargins b N T t (1:Fin 4)
    rw [physicalPairMargins_eq_original_of_ne_upper b T N t (by decide : (1:Fin 4) ≠ 3)]
    exact hbad
  · change width ≤ physicalPairMargins b N T t (2:Fin 4)
    rw [physicalPairMargins_eq_original_of_ne_upper b T N t (by decide : (2:Fin 4) ≠ 3)]
    exact hlower
  · change width ≤ physicalPairMargins b N T t (3:Fin 4)
    rw [physicalPairMargins_upper_eq_log_gap b T hNr]
    change width ≤ Real.log (N:ℝ)-Real.log (r:ℝ)-Real.log (p:ℝ)
    linarith

/-- The contracted source embeds into the literal original labelled carrier.
Only the existing order strip is removed; products are not duplicated. -/
theorem tight_source_card_le_inner_add_order
    {b b' kappa c width : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hk : 0 ≤ kappa) (hc : 0 < c) (hc1 : c ≤ 1)
    (hbb : b ≤ b') (hw : 0 < width)
    (hwk : width ≤ kappa/2)
    (hwb : width ≤ (b'-b)*((1-kappa)/2))
    (hwc : width ≤ -Real.log c) :
    ((realHalfProductSource b' (Nat.floor (c*(N:ℝ)))
      (manuscriptHalfProductCutoff (kappa/2) N)).card : ℝ) ≤
      (∑ t ∈ labelledPrimeTuples 2 N,
        smoothPhysicalPairInnerRamp b N (manuscriptHalfProductCutoff kappa N) width t) +
      ((orderStrip kappa width N).card : ℝ) := by
  let M := Nat.floor (c*(N:ℝ))
  let P := realHalfProductPairs b' M (manuscriptHalfProductCutoff (kappa/2) N)
  let O := orderStrip kappa width N
  let G := P.filter (fun a => a ∉ O)
  let S := labelledPrimeTuples 2 N
  let V := smoothPhysicalPairInnerRamp b N (manuscriptHalfProductCutoff kappa N) width
  let I := S.filter (fun t => V t = 1)
  have hM : M ≤ N := by
    have h := Nat.floor_le (mul_nonneg hc.le (Nat.cast_nonneg N))
    exact_mod_cast h.trans (by nlinarith : c*(N:ℝ) ≤ (N:ℝ))
  let f : ℕ × ℕ → (Fin 2 → Fin (N+1)) := fun a =>
    if h : a.1 ≤ N ∧ a.2 ≤ N then pairTuple N a h.1 h.2 else fun _ => 0
  have hpair (a : ℕ × ℕ) (ha : a ∈ G) : tuplePair (f a) = a := by
    have hP := (Finset.mem_filter.mp ha).1
    have h := pair_coordinates_le hP
    have hN' : a.1 ≤ N ∧ a.2 ≤ N := ⟨h.1.trans hM,h.2.trans hM⟩
    simp only [f, dif_pos hN', tuplePair_pairTuple]
  have hGI : G.card ≤ I.card := by
    apply Finset.card_le_card_of_injOn f
    · intro a ha
      have hp := (Finset.mem_filter.mp ha).1
      have haeq := hpair a ha
      have ht : tuplePair (f a) ∈ P := by rwa [haeq]
      have hpr : Nat.Prime a.1 ∧ Nat.Prime a.2 := by
        have h := mem_realHalfProductPairs.mp hp
        exact ⟨h.1,h.2.1⟩
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        intro i
        fin_cases i
        · change Nat.Prime (tuplePair (f a)).1
          rw [haeq]
          exact hpr.1
        · change Nat.Prime (tuplePair (f a)).2
          rw [haeq]
          exact hpr.2
      · exact innerRamp_eq_one_of_tight_pair hN hk hc hc1 hbb hw hwk hwb hwc
          ht (by rw [haeq]; exact (Finset.mem_filter.mp ha).2)
    · intro a ha a' ha' heq
      rw [← hpair a ha, ← hpair a' ha', heq]
  have hI : (I.card : ℝ) ≤ ∑ t ∈ S, V t := by
    have heq : (I.card : ℝ) = ∑ t ∈ I, V t := by
      rw [show (I.card:ℝ) = ∑ _t ∈ I, (1:ℝ) by simp]
      apply Finset.sum_congr rfl
      intro t ht
      exact (Finset.mem_filter.mp ht).2.symm
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun t _ _ => (innerRamp_bounds b N _ width t).1)
  have hOG : P.card ≤ G.card + O.card := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := P) (fun a => a ∈ O)
    have hO : (P.filter (fun a => a ∈ O)).card ≤ O.card :=
      Finset.card_le_card fun a ha => (Finset.mem_filter.mp ha).2
    change (P.filter (fun a => a ∈ O)).card + G.card = P.card at hsplit
    omega
  have hcP : ((realHalfProductSource b' M (manuscriptHalfProductCutoff (kappa/2) N)).card : ℝ) =
      (P.card : ℝ) := by rw [realHalfProductPairs_card_eq]
  rw [hcP]
  have hcast : (P.card : ℝ) ≤ (G.card : ℝ)+(O.card : ℝ) := by exact_mod_cast hOG
  have hcast2 : (G.card : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hGI
  linarith only [hcast,hcast2,hI]

/-- Choose one fixed positive smoothing width BEFORE the natural threshold.
The true inner/outer mass difference is arbitrarily small on N/log N.
No estimate on the individual positive-side strips is needed. -/
theorem exists_inner_outer_massGap_reserve
    {b kappa : ℝ} (hbHalf : (1/2:ℝ) < b) (hb1 : b < 1)
    (hk : 0 < kappa) (hk1 : kappa < 1)
    (eta widthMax : ℝ) (heta : 0 < eta) (hmax : 0 < widthMax) :
    ∃ width : ℝ, 0 < width ∧ width ≤ widthMax ∧
      ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Even N →
        (∑ t ∈ labelledPrimeTuples 2 N,
          smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff kappa N) width t) -
        (∑ t ∈ labelledPrimeTuples 2 N,
          smoothPhysicalPairInnerRamp b N (manuscriptHalfProductCutoff kappa N) width t) ≤
        eta * ((N:ℝ)/Real.log (N:ℝ)) := by
  have hb : 0 < b := by linarith
  let J := Real.log (1/b)
  have hJ : 0 < J := Real.log_pos ((one_lt_div hb).mpr hb1)
  let s := min (J/2) (eta/16)
  have hs : 0 < s := lt_min (by linarith) (by linarith)
  have hsJ : s ≤ J/2 := min_le_left _ _
  have hse : s ≤ eta/16 := min_le_right _ _
  let b' := Real.exp (s-J)
  have hb'p : 0 < b' := Real.exp_pos _
  have hb'1 : b' < 1 := by
    change Real.exp (s-J) < 1
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hJlog : J = -Real.log b := by
    dsimp only [J]
    rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) hb.ne', Real.log_one, zero_sub]
  have hbb' : b < b' := by
    calc
      b = Real.exp (-J) := by rw [hJlog, neg_neg, Real.exp_log hb]
      _ < Real.exp (s-J) := Real.exp_lt_exp.mpr (by linarith)
  have hJ' : Real.log (1/b') = J-s := by
    dsimp only [b']
    rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) (Real.exp_pos _).ne',
      Real.log_one, Real.log_exp]
    ring
  let c := J/(J+eta/16)
  have hden : 0 < J+eta/16 := by linarith
  have hc : 0 < c := div_pos hJ hden
  have hc1 : c < 1 := (div_lt_one hden).mpr (by linarith)
  have hcPay : (1-c)*J = c*(eta/16) := by
    dsimp only [c]
    field_simp [hden.ne'] <;> ring
  have hcPayLe : c*(eta/16) ≤ eta/16 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc1.le) (show 0 ≤ eta/16 by linarith)]
  have hsPay : c*s ≤ eta/16 :=
    (mul_le_mul_of_nonneg_right hc1.le hs.le).trans (by simpa using hse)
  have hgap : J-c*Real.log (1/b') < eta/4 := by
    rw [hJ']
    have heq : J-c*(J-s) = (1-c)*J+c*s := by ring
    rw [heq,hcPay]
    linarith only [hcPayLe,hsPay,heta]
  have heta4 : 0 < eta/4 := by linarith
  obtain ⟨u, hu, huMax, No, hNo2, houter⟩ :=
    exists_physical_supported_strip_sum_reserve hbHalf hb1 hk hk1 (eta/4) widthMax heta4 hmax
  obtain ⟨a, ha, ha1, halog, v, hv, hvMax, Nr, hNr2, horder⟩ :=
    exists_orderStrip_mass_reserve hk hk1 heta4
  let B := (b'-b)*((1-kappa)/2)
  have hB : 0 < B := mul_pos (sub_pos.mpr hbb') (by linarith)
  have hC : 0 < -Real.log c := neg_pos.mpr (Real.log_neg hc hc1)
  let width := min u (min v (min (kappa/2) (min B (-Real.log c))))
  have hw : 0 < width := lt_min hu (lt_min hv (lt_min (by linarith) (lt_min hB hC)))
  have hwu : width ≤ u := min_le_left _ _
  have hwv : width ≤ v := (min_le_right _ _).trans (min_le_left _ _)
  have hwk : width ≤ kappa/2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hwB : width ≤ B :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hwC : width ≤ -Real.log c :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hmass := (tendsto_realHalfProductSource_manuscriptCutoff_mass_of_suppliers hb hb1 hk).sub
    (tendsto_contracted_source_mass hb'p hb'1 hc)
  have hnear := hmass.eventually (gt_mem_nhds hgap)
  have hsmall := eventually_manuscriptHalfProductCutoff_add_one_le_massScale
    (κ := kappa/2) (by linarith) (eta/4) heta4
  have hfinal : ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ (Even N →
      (∑ t ∈ labelledPrimeTuples 2 N,
        smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff kappa N) width t) -
      (∑ t ∈ labelledPrimeTuples 2 N,
        smoothPhysicalPairInnerRamp b N (manuscriptHalfProductCutoff kappa N) width t) ≤
        eta * ((N:ℝ)/Real.log (N:ℝ))) := by
    filter_upwards [hnear, hsmall, eventually_ge_atTop No, eventually_ge_atTop Nr,
      eventually_ge_atTop (2:ℕ)] with N hnearN hsmallN hno hnr hN
    refine ⟨hN, ?_⟩
    intro hEven
    let T := manuscriptHalfProductCutoff kappa N
    let T' := manuscriptHalfProductCutoff (kappa/2) N
    let M := Nat.floor (c*(N:ℝ))
    let X := (N:ℝ)/Real.log (N:ℝ)
    have hNreal : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hX : 0 < X := div_pos (zero_lt_one.trans hNreal) (Real.log_pos hNreal)
    have hT : 0 < T := mul_pos (by norm_num) (Real.rpow_pos_of_pos (zero_lt_one.trans hNreal) _)
    have hT' : 0 ≤ T' := manuscriptHalfProductCutoff_nonneg _ _
    have hnearN' : ((realHalfProductSource b N T).card:ℝ)/X -
        ((realHalfProductSource b' M 0).card:ℝ)/X < eta/4 := hnearN
    have hdiff : ((realHalfProductSource b N T).card:ℝ) -
        ((realHalfProductSource b' M 0).card:ℝ) ≤ (eta/4)*X := by
      apply le_of_lt
      apply (div_lt_iff₀ hX).mp
      rw [sub_div]
      exact hnearN'
    have hcut : ((realHalfProductSource b' M 0).card:ℝ) -
        ((realHalfProductSource b' M T').card:ℝ) ≤ (eta/4)*X := by
      have h := P4BSublinearCutoffMass.source_card_abs_sub_le_cutoffs_add_one b' M
        (T := (0:ℝ)) (U := T') (by norm_num) hT'
      refine (le_abs_self _).trans (h.trans ?_)
      simpa only [zero_add] using hsmallN
    have hcards : (∑ i : Fin 4, ((physicalSupportedStrip width b N T i).card:ℝ)) ≤
        (eta/4)*X := by
      refine (Finset.sum_le_sum (fun i _ => physicalSupportedStrip_cast_card_mono hwu i)).trans ?_
      exact houter N hno hEven
    have hUpper := sum_smoothPhysicalPairOuterRamp_le_source_card_add_supported_strip_cards
      (b := b) (T := T) hNreal hT hw
    have hOrder : ((orderStrip kappa width N).card:ℝ) ≤ (eta/4)*X := by
      have hle : ((orderStrip kappa width N).card:ℝ) ≤
          ((orderStrip kappa v N).card:ℝ) := by
        exact_mod_cast Finset.card_le_card (P4BSupportedOrderStripMass.orderStrip_mono hwv)
      exact hle.trans (horder N hnr)
    have hInner := tight_source_card_le_inner_add_order (b := b) (b' := b')
      (kappa := kappa) (c := c) (width := width) hN hk.le hc hc1.le hbb'.le hw hwk hwB hwC
    change (∑ t ∈ labelledPrimeTuples 2 N, smoothPhysicalPairOuterRamp b N T width t) -
      (∑ t ∈ labelledPrimeTuples 2 N, smoothPhysicalPairInnerRamp b N T width t) ≤ eta*X
    change ((realHalfProductSource b' M T').card:ℝ) ≤
      (∑ t ∈ labelledPrimeTuples 2 N, smoothPhysicalPairInnerRamp b N T width t) +
        ((orderStrip kappa width N).card:ℝ) at hInner
    linarith only [hUpper,hcards,hOrder,hInner,hdiff,hcut]
  obtain ⟨N0,hN0⟩ := Filter.eventually_atTop.mp hfinal
  exact ⟨width,hw,hwu.trans huMax,N0,(hN0 N0 le_rfl).1,fun N hN => (hN0 N hN).2⟩

open P2OriginalFourthCapProducerInterface
open P1HistoricalFifthChangedParentDistributionDecomposition
open P4BOuterRampRoughness

variable (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
  (e : ℚ) (q : ℕ) (chi omega : ℝ)

/-- The two literal actual policies, not a new arbitrary signed coefficient. -/
abbrev retainAt (common : Bool) (N : ℕ) : List ℕ → Bool :=
  if common then commonPolicy rows4 licensed4 e q chi omega N false
    else oldPolicy rows4 licensed4 e q chi omega N false

/-- The fixed two-member genuine smooth source family. -/
abbrev rampAt (b kappa width : ℝ) (N : ℕ) (outer : Bool)
    (t : Fin 2 → Fin (N+1)) : ℝ :=
  if outer then smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff kappa N) width t
    else smoothPhysicalPairInnerRamp b N (manuscriptHalfProductCutoff kappa N) width t

/-- All sharp-source geometry and mass losses are discharged.  The two
remaining analytic inputs are precisely the original actual density envelope
and the signed smooth PP insertion for the two actual policy families.
The width is chosen before using the PP constants and threshold. -/
theorem eventually_sharpPrimitive_small_of_actual_smoothPP_and_density
    {b kappa theta widthMax : ℝ}
    (hbHalf : (1/2:ℝ) < b) (hb1 : b < 1)
    (hk : 0 < kappa) (hk1 : kappa < 1)
    (hwMax : 0 < widthMax)
    (hgapMax : 2*widthMax ≤ baseline b kappa-theta)
    (cap : ℕ → ℕ) (w z L : ℕ → ℝ)
    (hgate : ∀ᶠ N : ℕ in atTop, 1 < L N ∧ w N ≤ L N ∧
      w N ≤ z N ∧ z N ≤ (cap N : ℝ) ∧ z N ≤ (N:ℝ)^theta)
    (C : ℝ) (hC : 0 < C)
    (hdensity : ∀ᶠ N : ℕ in atTop, Even N →
      |physicalDensitySum
        (actualSmallRoughModuli (retainAt rows4 licensed4 e q chi omega true N)
          N (cap N) (w N) (z N))
        (actualSmallRoughRho (retainAt rows4 licensed4 e q chi omega true N)
          N (cap N) (w N) (z N) (L N))| +
      |physicalDensitySum
        (actualSmallRoughModuli (retainAt rows4 licensed4 e q chi omega false N)
          N (cap N) (w N) (z N))
        (actualSmallRoughRho (retainAt rows4 licensed4 e q chi omega false N)
          N (cap N) (w N) (z N) (L N))| ≤
        C * singularSeries N / Real.log (N:ℝ))
    (hPP : ∀ width : ℝ, 0 < width → width ≤ widthMax → ∀ common : Bool,
      UniformPrimeProductTarget (ι := Bool) 2 (fun N : ℕ => N)
        (fun N => actualSmallRoughModuli
          (retainAt rows4 licensed4 e q chi omega common N) N (cap N) (w N) (z N))
        (fun N => actualSmallRoughRho
          (retainAt rows4 licensed4 e q chi omega common N) N (cap N) (w N) (z N) (L N))
        (fun N outer => rampAt b kappa width N outer)) :
    ∀ tolerance : ℝ, 0 < tolerance → ∀ᶠ N : ℕ in atTop, Even N →
      |changedParentPrimitiveError
        (realHalfProductSource b N (manuscriptHalfProductCutoff kappa N))
        (fun _ => (1:ℝ)) rows4 licensed4 e q chi omega
        N (cap N) (w N) (z N) (L N)| ≤ tolerance * singularNormalization N := by
  intro tolerance ht
  have hb : 0 < b := by linarith
  have hhalfC : 0 < tolerance/(2*C) := div_pos ht (mul_pos (by norm_num) hC)
  obtain ⟨width,hw,hwle,N0,hN02,hmass⟩ :=
    exists_inner_outer_massGap_reserve hbHalf hb1 hk hk1
      (tolerance/(2*C)) widthMax hhalfC hwMax
  have hgap : 2*width ≤ baseline b kappa-theta := by linarith
  have hEach (common : Bool) :
      ∀ᶠ N : ℕ in atTop, Even N → ∀ outer : Bool,
        |primeProductSignedError 2 N N
          (actualSmallRoughModuli (retainAt rows4 licensed4 e q chi omega common N)
            N (cap N) (w N) (z N))
          (actualSmallRoughRho (retainAt rows4 licensed4 e q chi omega common N)
            N (cap N) (w N) (z N) (L N))
          (rampAt b kappa width N outer)| ≤ (tolerance/8)*singularNormalization N := by
    obtain ⟨K,hK,n,hKPP⟩ := hPP width hw hwle common 3 (by norm_num)
    filter_upwards [eventually_logSaving_le_singularNormalization K hK.le 3 (by norm_num)
      (tolerance/8) (by linarith), eventually_ge_atTop n] with N hpay hN
    intro hEven outer
    have hraw : |primeProductSignedError 2 N N
        (actualSmallRoughModuli (retainAt rows4 licensed4 e q chi omega common N)
          N (cap N) (w N) (z N))
        (actualSmallRoughRho (retainAt rows4 licensed4 e q chi omega common N)
          N (cap N) (w N) (z N) (L N))
        (rampAt b kappa width N outer)| ≤ K*(N:ℝ)/(Real.log (N:ℝ))^(3:ℕ) := by
      rw [← Real.rpow_natCast (Real.log (N:ℝ)) (3:ℕ)]
      exact hKPP N hN hEven outer
    exact hraw.trans hpay.2
  filter_upwards [hEach true, hEach false, eventually_ge_atTop N0,
    hgate, hdensity] with N hnew hold hNN hg hd
  intro hEven
  have hN : 2 ≤ N := hN02.trans hNN
  have hNr : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hT : 0 < manuscriptHalfProductCutoff kappa N :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (zero_lt_one.trans hNr) _)
  obtain ⟨hL,hwL,hwz,hzcap,hz⟩ := hg
  have hbr := abs_sharp_primitive_le_actual_brackets rows4 licensed4 e q chi omega
    b (manuscriptHalfProductCutoff kappa N) width N (cap N) (w N) (z N) (L N)
    hNr hT hw hL hwL hwz hzcap
    (fun t ht hn => manuscript_outer_coprime hb hN hw hgap hz ht hn)
  dsimp only at hbr
  let D := |physicalDensitySum
    (actualSmallRoughModuli (commonPolicy rows4 licensed4 e q chi omega N false)
      N (cap N) (w N) (z N))
    (actualSmallRoughRho (commonPolicy rows4 licensed4 e q chi omega N false)
      N (cap N) (w N) (z N) (L N))| +
    |physicalDensitySum
    (actualSmallRoughModuli (oldPolicy rows4 licensed4 e q chi omega N false)
      N (cap N) (w N) (z N))
    (actualSmallRoughRho (oldPolicy rows4 licensed4 e q chi omega N false)
      N (cap N) (w N) (z N) (L N))|
  let G := (∑ t ∈ labelledPrimeTuples 2 N,
      smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff kappa N) width t) -
    (∑ t ∈ labelledPrimeTuples 2 N,
      smoothPhysicalPairInnerRamp b N (manuscriptHalfProductCutoff kappa N) width t)
  have hD0 : 0 ≤ D := by dsimp only [D]; positivity
  have hD : D ≤ C*singularSeries N/Real.log (N:ℝ) := by
    simpa only [D,retainAt,Bool.false_eq_true,if_true,if_false] using hd hEven
  have hG : G ≤ (tolerance/(2*C))*((N:ℝ)/Real.log (N:ℝ)) := hmass N hNN hEven
  have hpay : D*G ≤ (tolerance/2)*singularNormalization N := by
    calc
      D*G ≤ D*((tolerance/(2*C))*((N:ℝ)/Real.log (N:ℝ))) :=
        mul_le_mul_of_nonneg_left hG hD0
      _ ≤ (C*singularSeries N/Real.log (N:ℝ))*
          ((tolerance/(2*C))*((N:ℝ)/Real.log (N:ℝ))) :=
        mul_le_mul_of_nonneg_right hD
          (mul_nonneg hhalfC.le (div_nonneg (Nat.cast_nonneg N) (Real.log_pos hNr).le))
      _ = (tolerance/2)*singularNormalization N := by
        unfold singularNormalization
        field_simp [hC.ne',(Real.log_pos hNr).ne'] <;> ring
  have hnlo : |primeProductSignedError 2 N N
      (actualSmallRoughModuli (commonPolicy rows4 licensed4 e q chi omega N false)
        N (cap N) (w N) (z N))
      (actualSmallRoughRho (commonPolicy rows4 licensed4 e q chi omega N false)
        N (cap N) (w N) (z N) (L N))
      (smoothPhysicalPairInnerRamp b N (manuscriptHalfProductCutoff kappa N) width)| ≤
        (tolerance/8)*singularNormalization N := hnew hEven false
  have hnhi : |primeProductSignedError 2 N N
      (actualSmallRoughModuli (commonPolicy rows4 licensed4 e q chi omega N false)
        N (cap N) (w N) (z N))
      (actualSmallRoughRho (commonPolicy rows4 licensed4 e q chi omega N false)
        N (cap N) (w N) (z N) (L N))
      (smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff kappa N) width)| ≤
        (tolerance/8)*singularNormalization N := hnew hEven true
  have holo : |primeProductSignedError 2 N N
      (actualSmallRoughModuli (oldPolicy rows4 licensed4 e q chi omega N false)
        N (cap N) (w N) (z N))
      (actualSmallRoughRho (oldPolicy rows4 licensed4 e q chi omega N false)
        N (cap N) (w N) (z N) (L N))
      (smoothPhysicalPairInnerRamp b N (manuscriptHalfProductCutoff kappa N) width)| ≤
        (tolerance/8)*singularNormalization N := hold hEven false
  have hohi : |primeProductSignedError 2 N N
      (actualSmallRoughModuli (oldPolicy rows4 licensed4 e q chi omega N false)
        N (cap N) (w N) (z N))
      (actualSmallRoughRho (oldPolicy rows4 licensed4 e q chi omega N false)
        N (cap N) (w N) (z N) (L N))
      (smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff kappa N) width)| ≤
        (tolerance/8)*singularNormalization N := hold hEven true
  dsimp only [D,G] at hpay
  linarith only [hbr,hpay,hnlo,hnhi,holo,hohi]

end
end ImbalancedChen.P1HistoricalFifthChangedParentSharpMass

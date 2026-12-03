import ImbalancedChen.P3BAll16ComputedDyadicFactors
import ImbalancedChen.P5ZU1011OriginalW16ResidueUniform
import ImbalancedChen.ActualSelectedSubproductParameters

/-!
Original W capacity and monomial bounds for the three computed groups of a
certified F043 whole cell. The third group includes the original common beta.
-/

namespace ImbalancedChen.P5Z.OriginalNearCapRealEndpointGeometry
noncomputable section
open Classical
open scoped BigOperators
open U11Integral U1011OriginalSixteenPolicyBank
open U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenNearCapBoxProfiles

def endpointPadding (p : Policy) (B : Box) (eta : ℚ) : ℝ :=
  min ((delta p B eta : ℝ) / 32)
    (if p.val < 15 then (delta p B eta : ℝ) / 32 else
      ((25 / 128 : ℝ) - (B.hi 0 : ℝ)) / 2)

theorem endpointPadding_positive (p : Policy) (B : Box) (eta : ℚ)
    (hv : B.Valid) (hw : 0 < B.lo 3) (hc : wholeBoxEligibleTest p B = true)
    (heta : 0 < eta) :
    0 < endpointPadding p B eta ∧ endpointPadding p B eta ≤ (delta p B eta : ℝ) / 32 := by
  have hd : (0 : ℝ) < (delta p B eta : ℝ) := by
    exact_mod_cast (rational_parameters p B eta hv hw hc heta).2.2.1
  refine ⟨?_, min_le_left _ _⟩
  unfold endpointPadding
  apply lt_min (by positivity)
  by_cases hp : p.val < 15
  · simp only [if_pos hp]
    positivity
  · simp only [if_neg hp]
    have ht : WholeBoxEligible p B := of_decide_eq_true hc
    have hwallQ : B.hi 0 < (25 / 128 : ℚ) := by
      have h : wExtraPiece.upper B.lo B.hi < capLower p B ∧ B.hi 0 < (25 / 128 : ℚ) := by
        simpa only [if_neg hp] using ht.2.2
      exact h.2
    have hwall : (B.hi 0 : ℝ) < 25 / 128 := by
      simpa using (Rat.cast_lt (K := ℝ)).2 hwallQ
    linarith

private theorem masked_upper (P : Fin 4 → Prop) [DecidablePred P]
    (u v : LogFour) {h : ℝ} (hh : 0 ≤ h) (hu : ∀ i, u i ≤ v i + h) :
    (∑ i : Fin 4, if P i then u i else 0) ≤
      (∑ i : Fin 4, if P i then v i else 0) + 4 * h := by
  have hs : (∑ i : Fin 4, if P i then u i else 0) ≤
      ∑ i : Fin 4, ((if P i then v i else 0) + h) := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases hp : P i <;> simp only [hp, if_true, if_false] <;> linarith [hu i]
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using hs

private theorem masked_lower (P : Fin 4 → Prop) [DecidablePred P]
    (u v : LogFour) (hu : ∀ i, v i ≤ u i) :
    (∑ i : Fin 4, if P i then v i else 0) ≤
      (∑ i : Fin 4, if P i then u i else 0) := by
  apply Finset.sum_le_sum
  intro i hi
  by_cases hp : P i <;> simp only [hp, if_true, if_false] <;> linarith [hu i]

private theorem full_upper (u v : LogFour) {h : ℝ} (hh : 0 ≤ h)
    (hu : ∀ i, u i ≤ v i + h) (j : Fin 4) : fullSquare j u ≤ fullSquare j v + 6 * h := by
  have hs := masked_upper (fun i => i.val < j.val) u v hh hu
  unfold fullSquare
  linarith [hu j]

private theorem selected_upper (p : Policy) (u v : LogFour) {h : ℝ}
    (hh : 0 ≤ h) (hu : ∀ i, u i ≤ v i + h) (j : Fin 4) :
    selectedSquare p j u ≤ selectedSquare p j v + 10 * h := by
  have hs := masked_upper (Selected p) u v hh hu
  have hr := masked_upper (fun i => i.val < j.val ∧ ¬ Selected p i) u v hh hu
  unfold selectedSquare selectedMass
  linarith [hu j]

/-- All actual fixed-cell circuits retain strict reserves at real padded
upper endpoints. Rough cover inflation is separately paid from20delta;
the original physical residual is kept literally in the conclusion. -/
theorem actual_padded_endpoint_reserves (p : Policy) (B : Box) (eta : ℚ)
    (hv : B.Valid) (hw : 0 < B.lo 3) (hc : wholeBoxEligibleTest p B = true)
    (heta : 0 < eta) (u : LogFour)
    (hlo : ∀ i, (B.lo i : ℝ) ≤ u i)
    (hhi : ∀ i, u i ≤ (B.hi i : ℝ) + endpointPadding p B eta)
    {roughWidth : ℝ} (hrw : roughWidth ≤ (delta p B eta : ℝ)) :
    (nu p B eta : ℝ) + 60 * (delta p B eta : ℝ) < cap p u ∧
      (∀ j : Fin 4, fullSquare j u + 60 * (delta p B eta : ℝ) < (nu p B eta : ℝ)) ∧
      ((∑ i : Fin 4, u i) + (physicalResidual p B eta : ℝ) + roughWidth +
        16 * (delta p B eta : ℝ) < (nu p B eta : ℝ)) ∧
      (if p.val < 15 then ∀ j : Fin 4, ¬ Selected p j →
        selectedSquare p j u + 60 * (delta p B eta : ℝ) < (nu p B eta : ℝ)
      else (1 + u 0) / 2 + 60 * (delta p B eta : ℝ) < (nu p B eta : ℝ) ∧
        u 0 < (25 / 128 : ℝ)) := by
  let hi : LogFour := fun i => (B.hi i : ℝ)
  let lo : LogFour := fun i => (B.lo i : ℝ)
  have hhiB : hi ∈ B.region := ⟨fun i => (Rat.cast_le (K := ℝ)).2 (hv i), fun i => le_rfl⟩
  have hloB : lo ∈ B.region := ⟨fun i => le_rfl, fun i => (Rat.cast_le (K := ℝ)).2 (hv i)⟩
  have mh := whole_box_nearcap_margins p B eta hv hw hc heta hi hhiB
  have ml := whole_box_nearcap_margins p B eta hv hw hc heta lo hloB
  have hd : (0 : ℝ) < (delta p B eta : ℝ) := by
    exact_mod_cast (rational_parameters p B eta hv hw hc heta).2.2.1
  obtain ⟨hpad, hpadBound⟩ := endpointPadding_positive p B eta hv hw hc heta
  have hmassHi : selectedMass p u ≤ selectedMass p hi + 4 * endpointPadding p B eta :=
    masked_upper (Selected p) u hi hpad.le hhi
  have hmassLo : selectedMass p lo ≤ selectedMass p u := masked_lower (Selected p) u lo hlo
  have hcap : (nu p B eta : ℝ) + 60 * (delta p B eta : ℝ) < cap p u := by
    by_cases hp : p.val < 15
    · have hl := ml.2.2.1
      have hh := mh.2.2.1
      simp only [cap, if_pos hp] at hl hh ⊢
      have hla := hl.trans (min_le_left _ _)
      have hhc := hh.trans (min_le_right _ _)
      apply lt_min <;> linarith
    · have hh := mh.2.2.1
      simp only [cap, if_neg hp] at hh ⊢
      have hcoord := hhi 2
      change u 2 ≤ hi 2 + endpointPadding p B eta at hcoord
      linarith
  have hfull : ∀ j : Fin 4, fullSquare j u + 60 * (delta p B eta : ℝ) < (nu p B eta : ℝ) := by
    intro j
    have hs := full_upper u hi hpad.le hhi j
    linarith [mh.2.2.2.1 j]
  have hsum : (∑ i : Fin 4, u i) ≤ (Tplus B : ℝ) + 4 * endpointPadding p B eta := by
    have hs := masked_upper (fun _ : Fin 4 => True) u hi hpad.le hhi
    have ht : (Tplus B : ℝ) = ∑ i : Fin 4, hi i := by
      rw [Tplus_eq_sum, Rat.cast_sum]
    simpa only [if_true, ← ht] using hs
  have hR : (physicalResidual p B eta : ℝ) =
      (nu p B eta : ℝ) - (Tplus B : ℝ) - 20 * (delta p B eta : ℝ) := by
    simp [physicalResidual]
  refine ⟨hcap, hfull, by rw [hR]; linarith, ?_⟩
  by_cases hp : p.val < 15
  · simp only [if_pos hp] at mh ⊢
    intro j hj
    have hs := selected_upper p u hi hpad.le hhi j
    linarith [mh.2.2.2.2 j hj]
  · simp only [if_neg hp] at mh ⊢
    constructor
    · have hu := hhi 0
      change u 0 ≤ hi 0 + endpointPadding p B eta at hu
      linarith [mh.2.2.2.2.1]
    · have hwall := mh.2.2.2.2.2
      have hwallQ : (B.hi 0 : ℝ) < 25 / 128 := hwall
      have hpadWall : endpointPadding p B eta ≤ ((25 / 128 : ℝ) - (B.hi 0 : ℝ)) / 2 := by
        simpa only [endpointPadding, if_neg hp] using
          (min_le_right ((delta p B eta : ℝ) / 32)
            (((25 / 128 : ℝ) - (B.hi 0 : ℝ)) / 2))
      linarith [hhi 0]

theorem W_endpoint_initialization (B : Box) (eta : ℚ)
    (hv : B.Valid) (hw : 0 < B.lo 3) (hc : wholeBoxEligibleTest wPolicy B = true)
    (heta : 0 < eta) (u : LogFour)
    (hlo : ∀ i, (B.lo i : ℝ) ≤ u i)
    (hhi : ∀ i, u i ≤ (B.hi i : ℝ) + endpointPadding wPolicy B eta)
    (hu2 : 0 ≤ u 2) (hu10 : u 1 ≤ u 0)
    {kappa : ℝ} (_hk0 : 0 ≤ kappa) (hk : kappa ≤ (delta wPolicy B eta : ℝ) / 64) :
    (nu wPolicy B eta : ℝ) ≤ 153 / 256 ∧
      u 0 ≤ 2 * (nu wPolicy B eta : ℝ) - 1 - (delta wPolicy B eta : ℝ) ∧
      2 * u 1 ≤ 1 - (nu wPolicy B eta : ℝ) - 2 * (delta wPolicy B eta : ℝ) ∧
      u 2 < (51 / 32 : ℝ) - (8 / 3 : ℝ) * (nu wPolicy B eta : ℝ) ∧
      u 2 + (2 * (nu wPolicy B eta : ℝ) - 1) + (delta wPolicy B eta : ℝ) ≤
        actualSelectedSubproductUpper (1 + 3 * kappa) (nu wPolicy B eta : ℝ) ∧
      u 0 < (25 / 128 : ℝ) := by
  have hd : (0 : ℝ) < (delta wPolicy B eta : ℝ) := by
    exact_mod_cast (rational_parameters wPolicy B eta hv hw hc heta).2.2.1
  have hbase := actual_padded_endpoint_reserves wPolicy B eta hv hw hc heta u hlo hhi hd.le
  have hcap := hbase.1
  have hext := hbase.2.2.2
  have hp : ¬ wPolicy.val < 15 := by dsimp [wPolicy]; omega
  simp only [cap, if_neg hp] at hcap
  simp only [if_neg hp] at hext
  have hn : (nu wPolicy B eta : ℝ) ≤ 153 / 256 := by linarith
  refine ⟨hn, by linarith [hext.1], by linarith [hext.1], by linarith, ?_, hext.2⟩
  unfold actualSelectedSubproductUpper
  apply le_min <;> linarith

end
end ImbalancedChen.P5Z.OriginalNearCapRealEndpointGeometry

namespace ImbalancedChen.P5Z.OriginalWRealEndpointCapacities
noncomputable section
open Classical
open scoped BigOperators
open U11Integral U1011OriginalSixteenPolicyBank
open U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenNearCapBoxProfiles
open OriginalNearCapRealEndpointGeometry

def runCapacity (B : Box) (eta : ℚ) (N : ℕ) : ℝ :=
  (N : ℝ) ^ ((nu wPolicy B eta : ℝ) - 2 * (delta wPolicy B eta : ℝ))

/-- Exact real-capacity prerequisites for the ORIGINAL W algorithm.
The A interval is the full original [1,N^(1/3)], not a delta-tightened
interval. Late upper slots retain the moving-alpha member of the min. -/
theorem actual_W_real_capacity_inputs {N : ℕ} (hN : 1 < N)
    (B : Box) (eta : ℚ) (hv : B.Valid) (hw : 0 < B.lo 3)
    (hc : wholeBoxEligibleTest wPolicy B = true) (heta : 0 < eta)
    (u : LogFour) (hlo : ∀ i, (B.lo i : ℝ) ≤ u i)
    (hhi : ∀ i, u i ≤ (B.hi i : ℝ) + endpointPadding wPolicy B eta)
    (hu2 : 0 ≤ u 2) (hu10 : u 1 ≤ u 0)
    (A : ℝ) (hA : 1 ≤ A) (hAupper : A ≤ (N : ℝ) ^ (1 / 3 : ℝ))
    {kappa : ℝ} (hk0 : 0 ≤ kappa) (hk : kappa ≤ (delta wPolicy B eta : ℝ) / 64) :
    1 ≤ middleCapacity B eta N ∧ 1 ≤ rightCapacity B eta N A ∧
      A * middleCapacity B eta N * rightCapacity B eta N A = runCapacity B eta N ∧
      (N : ℝ) ^ u 0 ≤ middleCapacity B eta N ∧
      ((N : ℝ) ^ u 1) ^ 2 ≤ A * rightCapacity B eta N A ∧
      ∀ late : ℝ, late ≤ u 2 →
        middleCapacity B eta N * (N : ℝ) ^ late ≤
          (N : ℝ) ^ (actualSelectedSubproductUpper (1 + 3 * kappa)
            (nu wPolicy B eta : ℝ) - (delta wPolicy B eta : ℝ)) := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := zero_lt_one.trans hn
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hd : (0 : ℝ) < (delta wPolicy B eta : ℝ) := by
    exact_mod_cast (rational_parameters wPolicy B eta hv hw hc heta).2.2.1
  let hi : LogFour := fun i => (B.hi i : ℝ)
  have hhiB : hi ∈ B.region := ⟨fun i => (Rat.cast_le (K := ℝ)).2 (hv i), fun i => le_rfl⟩
  have hm := whole_box_nearcap_margins wPolicy B eta hv hw hc heta hi hhiB
  obtain ⟨hnu, hfirst, hsecond, hthird, hlate, hwall⟩ :=
    W_endpoint_initialization B eta hv hw hc heta u hlo hhi hu2 hu10 hk0 hk
  have hB : 1 ≤ middleCapacity B eta N :=
    Real.one_le_rpow hn.le (by linarith [hm.1])
  have hAP : A ≤ (N : ℝ) ^
      (1 - (nu wPolicy B eta : ℝ) - 2 * (delta wPolicy B eta : ℝ)) :=
    hAupper.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith [hm.2.1]))
  have hC : 1 ≤ rightCapacity B eta N A := by
    apply (le_div_iff₀ hAp).mpr
    simpa only [one_mul] using hAP
  have hAC : A * rightCapacity B eta N A =
      (N : ℝ) ^ (1 - (nu wPolicy B eta : ℝ) - 2 * (delta wPolicy B eta : ℝ)) := by
    dsimp [rightCapacity]
    field_simp [hAp.ne']
  refine ⟨hB, hC, ?_, ?_, ?_, ?_⟩
  · calc
      A * middleCapacity B eta N * rightCapacity B eta N A =
          middleCapacity B eta N * (A * rightCapacity B eta N A) := by ring
      _ = middleCapacity B eta N *
          (N : ℝ) ^ (1 - (nu wPolicy B eta : ℝ) - 2 * (delta wPolicy B eta : ℝ)) := by rw [hAC]
      _ = runCapacity B eta N := by
        dsimp [middleCapacity, runCapacity]
        rw [← Real.rpow_add hNp]
        congr 1
        ring
  · exact Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)
  · rw [hAC, ← Real.rpow_mul_natCast hNp.le]
    exact Real.rpow_le_rpow_of_exponent_le hn.le (by push_cast; linarith)
  · intro late hle
    dsimp [middleCapacity]
    rw [← Real.rpow_add hNp]
    exact Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)

end
end ImbalancedChen.P5Z.OriginalWRealEndpointCapacities

namespace ImbalancedChen.P5Z.ActualInnerWholeEndpointCapacity
noncomputable section
open Classical
open scoped BigOperators
open U11Integral U1011OriginalSixteenPolicyBank
open U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenNearCapBoxProfiles
open PresievedRoughSlotAffineGates PresievedRoughGateMeshReserve

def roughWidth (r m : ℕ) : ℝ := (r + 3 : ℝ) * logPrimeMeshStep 0 1 m

/-- The same ACTUAL inner cell gives nonnegative antitone rough upper
endpoints. Its positive mesh padding pays every original upper cube. -/
theorem actual_inner_endpoint_inputs {r m : ℕ} (ell : ℝ)
    {j : Grid r m} (hj : j ∈ innerCells r 0 1 ell m) :
    (∀ i, 0 ≤ logPrimeMeshHi 0 1 m j i) ∧
      Antitone (logPrimeMeshHi 0 1 m j) ∧
      (∀ i : Fin r, Even i.val →
        cube (logPrimeMeshHi 0 1 m j) i < ell + roughWidth r m) := by
  have hab : (0 : ℝ) < 1 := by norm_num
  have hstep : 0 < logPrimeMeshStep 0 1 m := logPrimeMeshStep_pos hab m
  have hlo : logPrimeMeshLo 0 1 m j ∈ cell 0 1 m j := by
    apply mem_logPrimeMeshCell.mpr
    intro i
    exact ⟨le_rfl, (logPrimeMeshLoHi_bounds hab m j i).2.1⟩
  obtain ⟨hregion, hanti⟩ := (roughRegion_dictionary ell _).mp ((Finset.mem_filter.mp hj).2 _ hlo)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact (logPrimeMeshLoHi_bounds hab m j i).1.trans
      (logPrimeMeshLoHi_bounds hab m j i).2.1.le
  · intro i k hik
    rw [logPrimeMeshHi_eq_lo_add_step, logPrimeMeshHi_eq_lo_add_step]
    exact add_le_add_left (hanti.antitone hik) _
  · intro i hi
    have hcount : ((Finset.univ.filter (fun k : Fin r => k.val < i.val)).card : ℝ) ≤ r := by
      have hn : (Finset.univ.filter (fun k : Fin r => k.val < i.val)).card ≤ r := by
        simpa only [Fintype.card_fin] using
          Finset.card_le_univ (Finset.univ.filter (fun k : Fin r => k.val < i.val))
      exact_mod_cast hn
    have hshift : cube (logPrimeMeshHi 0 1 m j) i =
        cube (logPrimeMeshLo 0 1 m j) i +
          (((Finset.univ.filter (fun k : Fin r => k.val < i.val)).card : ℝ) + 3) *
            logPrimeMeshStep 0 1 m := by
      unfold cube «prefix»
      simp_rw [logPrimeMeshHi_eq_lo_add_step]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hshift]
    have hcube := hregion.2 i hi
    have hpad := mul_le_mul_of_nonneg_right (add_le_add_right hcount 3) hstep.le
    dsimp only [roughWidth]
    linarith

end
end ImbalancedChen.P5Z.ActualInnerWholeEndpointCapacity

namespace ImbalancedChen.P5Z.PresievedRoughEndpointAllocation
noncomputable section
open Classical
open scoped BigOperators
open PresievedRoughSlotAffineGates
open MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
open MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation

def endpointWeight {r : ℕ} (N : ℕ) (u : Fin r → ℝ) (i : Fin r) : ℝ := (N : ℝ) ^ u i

theorem endpoint_cube_rpow {r N : ℕ} (hN : 1 < N) (u : Fin r → ℝ) (i : Fin r) :
    (N : ℝ) ^ cube u i =
      (∏ j : Fin r with j.val < i.val, endpointWeight N u j) * (endpointWeight N u i) ^ 3 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans hN)
  have h3 : (N : ℝ) ^ (3 * u i) = ((N : ℝ) ^ u i) ^ 3 := by
    simp only [← Real.rpow_mul_natCast hn.le, Nat.cast_ofNat, mul_comm]
  unfold endpointWeight
  rw [cube, Real.rpow_add hn, «prefix», Real.rpow_sum_of_pos hn, h3]

/-- The original affine odd-prefix tests, rather than an hFullSupport
assumption, certify the continuous endpoint vector for arbitrary rank. -/
theorem endpoints_original_admissible {r N : ℕ} (hN : 1 < N) (u : Fin r → ℝ) (ell : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hanti : Antitone u)
    (hcubes : ∀ i : Fin r, Even i.val → cube u i < ell) :
    Admissible true (endpointWeight N u) ((N : ℝ) ^ ell) (List.finRange r) := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hnpos : (0 : ℝ) < N := zero_lt_one.trans hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    simpa only [endpointWeight, Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hn.le (hu i)
  · intro i j hi hj hij
    have hir : i < r := by simpa using hi
    have hjr : j < r := by simpa using hj
    have he : u ⟨j, hjr⟩ ≤ u ⟨i, hir⟩ := hanti (show (⟨i, hir⟩ : Fin r) ≤ ⟨j, hjr⟩ from hij)
    simpa only [endpointWeight, List.getElem_finRange, Fin.cast_mk] using Real.rpow_le_rpow_of_exponent_le hn.le he
  · intro hlen
    have hr : 0 < r := by simpa using hlen
    let i : Fin r := ⟨0, hr⟩
    have hc : 3 * u i < ell := by simpa [cube, «prefix», i] using hcubes i (by simp [i])
    have h2 : 2 * u i < ell := by linarith [hu i]
    have hsq : (endpointWeight N u i) ^ 2 = (N : ℝ) ^ (2 * u i) := by
      unfold endpointWeight
      simp only [← Real.rpow_mul_natCast hnpos.le, Nat.cast_ofNat, mul_comm]
    have hsqrt : endpointWeight N u i < Real.sqrt ((N : ℝ) ^ ell) := by
      apply (Real.lt_sqrt (Real.rpow_nonneg hnpos.le _)).mpr
      change (endpointWeight N u i) ^ 2 < _
      rw [hsq]
      exact Real.rpow_lt_rpow_of_exponent_lt hn h2
    simpa only [List.getElem_finRange, Fin.cast_mk, i] using hsqrt
  · intro i hi hpar
    have hir : i < r := by simpa using hi
    let j : Fin r := ⟨i, hir⟩
    have hj : Even j.val := Nat.even_iff.mpr hpar
    have hc := Real.rpow_lt_rpow_of_exponent_lt hn (hcubes j hj)
    rw [endpoint_cube_rpow hN u j] at hc
    simpa only [List.map_take, ← List.ofFn_eq_map, List.prod_take_ofFn,
      List.getElem_finRange, Fin.cast_mk, j] using hc

theorem endpoints_original_dwell {r N : ℕ} (hN : 1 < N) (u : Fin r → ℝ) (ell : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hanti : Antitone u)
    (hcubes : ∀ i : Fin r, Even i.val → cube u i < ell) :
    PrefixSquareBound (endpointWeight N u) ((N : ℝ) ^ ell) (List.finRange r) :=
  (endpoints_original_admissible hN u ell hu hanti hcubes).prefixSquareBound

end
end ImbalancedChen.P5Z.PresievedRoughEndpointAllocation

namespace ImbalancedChen.P5Z.SelectedRealEndpointSupport
noncomputable section
open Classical
open scoped BigOperators
open U11Integral U1011OriginalSixteenPolicyBank
open PresievedRoughSlotAffineGates PresievedRoughEndpointAllocation
open MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation

theorem front_log_squares (u : Fin 4 → ℝ) (level : ℝ)
    (hg : ∀ j : Fin 4, fullSquare j u ≤ level) :
    ∀ i : ℕ, ∀ hi : i < front.length,
      (((front.take i).map u).sum + 2 * u front[i]) ≤ level := by
  have g0 := hg 0
  have g1 := hg 1
  have g2 := hg 2
  have g3 := hg 3
  intro i hi
  simp [front] at hi
  interval_cases i <;> simp_all [front, fullSquare, Fin.sum_univ_four, ← add_assoc]

theorem endpoint_list_product {α : Type*} {N : ℕ} (hN : 1 < N) (u : α → ℝ) (l : List α) :
    (l.map (fun i => (N : ℝ) ^ u i)).prod = (N : ℝ) ^ (l.map u).sum := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans hN)
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.prod_cons, List.sum_cons, Real.rpow_add hn, ih]

theorem log_squares_support {α : Type*} {N : ℕ} (hN : 1 < N) (u : α → ℝ) (l : List α) (level : ℝ)
    (hg : ∀ i : ℕ, ∀ hi : i < l.length, ((l.take i).map u).sum + 2 * u l[i] ≤ level) :
    PrefixSquareBound (fun i => (N : ℝ) ^ u i) ((N : ℝ) ^ level) l := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hnpos : (0 : ℝ) < N := zero_lt_one.trans hn
  intro i hi
  have hsq : ((N : ℝ) ^ u l[i]) ^ 2 = (N : ℝ) ^ (2 * u l[i]) := by
    simp only [← Real.rpow_mul_natCast hnpos.le, Nat.cast_ofNat, mul_comm]
  rw [endpoint_list_product hN, hsq, ← Real.rpow_add hnpos]
  exact Real.rpow_le_rpow_of_exponent_le hn.le (hg i hi)

private theorem mapped_support {α β : Type*} (f : α → β) (weight : β → ℝ)
    (l : List α) (D : ℝ) (h : PrefixSquareBound (fun i => weight (f i)) D l) :
    PrefixSquareBound weight D (l.map f) := by
  intro i hi
  have hs := h i (by simpa only [List.length_map] using hi)
  simpa only [← List.map_take, List.map_map, List.getElem_map, Function.comp_def] using hs

private theorem append_support {α : Type*} (weight : α → ℝ) (l t : List α) (D R : ℝ)
    (hl : PrefixSquareBound weight D l) (ht : PrefixSquareBound weight R t)
    (hpos : 0 ≤ (l.map weight).prod) (hbudget : (l.map weight).prod * R ≤ D) :
    PrefixSquareBound weight D (l ++ t) := by
  intro i hi
  by_cases hfront : i < l.length
  · have hs := hl i hfront
    have htake : (l ++ t).take i = l.take i := List.take_append_of_le_length (by omega)
    simpa only [htake, List.getElem_append_left hfront] using hs
  · let k := i - l.length
    have hk : k < t.length := by dsimp [k]; simp only [List.length_append] at hi; omega
    have hge : l.length ≤ i := Nat.le_of_not_lt hfront
    have htake : (l ++ t).take i = l ++ t.take k := by
      rw [List.take_append, List.take_of_length_le hge]
    rw [htake, List.getElem_append_right hge, List.map_append, List.prod_append]
    have h := mul_le_mul_of_nonneg_left (ht k hk) hpos
    rw [mul_assoc]
    exact h.trans hbudget

theorem original_full_endpoint_append_support {r N : ℕ} (hN : 1 < N)
    (u : Fin 4 → ℝ) (v : Fin r → ℝ) (level ell : ℝ)
    (hfull : ∀ j : Fin 4, fullSquare j u ≤ level)
    (hv0 : ∀ i, 0 ≤ v i) (hvanti : Antitone v)
    (hcubes : ∀ i : Fin r, Even i.val → cube v i < ell)
    (hbudget : (∑ i : Fin 4, u i) + ell ≤ level) :
    PrefixSquareBound (fun i => (N : ℝ) ^ exponent u v i) ((N : ℝ) ^ level) (wholeLabels r) := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hnpos : (0 : ℝ) < N := zero_lt_one.trans hn
  let weight := fun i : Fin 4 ⊕ Fin r => (N : ℝ) ^ exponent u v i
  have hr := endpoints_original_dwell hN v ell hv0 hvanti hcubes
  have ht : PrefixSquareBound weight ((N : ℝ) ^ ell) ((List.finRange r).map Sum.inr) :=
    mapped_support Sum.inr weight _ _ hr
  have hfront (l : List (Fin 4)) (D : ℝ)
      (hlog : ∀ i : ℕ, ∀ hi : i < l.length, ((l.take i).map u).sum + 2 * u l[i] ≤ D)
      (hb : (l.map u).sum + ell ≤ D) :
      PrefixSquareBound weight ((N : ℝ) ^ D) (l.map Sum.inl ++ (List.finRange r).map Sum.inr) := by
    have hl := mapped_support Sum.inl weight l ((N : ℝ) ^ D) (log_squares_support hN u l D hlog)
    apply append_support weight _ _ _ _ hl ht
    · apply List.prod_nonneg
      intro z hz
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
      exact Real.rpow_nonneg hnpos.le _
    · have heq : ((l.map Sum.inl).map weight).prod = (N : ℝ) ^ (l.map u).sum := by
        simpa only [List.map_map, Function.comp_def, weight, exponent, Sum.elim_inl] using endpoint_list_product hN u l
      rw [heq, ← Real.rpow_add hnpos]
      exact Real.rpow_le_rpow_of_exponent_le hn.le hb
  refine hfront front level (front_log_squares u level hfull) ?_
  simpa [front, Fin.sum_univ_four, ← add_assoc] using hbudget

end
end ImbalancedChen.P5Z.SelectedRealEndpointSupport

namespace ImbalancedChen.P5Z.OriginalWWholeRealAssignment
noncomputable section
open Classical
open scoped BigOperators
open U11Integral U1011OriginalSixteenPolicyBank
open U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenNearCapBoxProfiles

open OriginalNearCapRealEndpointGeometry OriginalWRealEndpointCapacities
open PresievedRoughSlotAffineGates SelectedRealEndpointSupport SelectedRealWholeAtomGroups
open Part3.ActualWThreeCapacityRun Part3.ActualWResidualCompletion
open MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
open U1011OriginalW16FactorMonomials U1011OriginalW16ResidueUniform

def endpointFactors {r : ℕ} (N : ℕ) (u : LogFour) (v : Fin r → ℝ) (B : Box) (eta : ℚ) (A : ℝ) :
    ℝ × ℝ × ℝ :=
  let g := out N u v B eta A
  (wp (weight N u v) g.left, wp (weight N u v) g.middle, wp (weight N u v) g.right)

theorem endpointFactors_positive {r N : ℕ} (hN : 1 < N) (u : LogFour)
    (v : Fin r → ℝ) (B : Box) (eta : ℚ) (A : ℝ) :
    0 < (endpointFactors N u v B eta A).1 ∧
      0 < (endpointFactors N u v B eta A).2.1 ∧ 0 < (endpointFactors N u v B eta A).2.2 := by
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans hN)
  have hp (l : List (Fin 4 ⊕ Fin r)) : 0 < wp (weight N u v) l := by
    apply List.prod_pos
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    exact Real.rpow_pos_of_pos hn0 _
  exact ⟨hp _, hp _, hp _⟩

theorem actual_W_whole_real_cases {r N : ℕ} (hN : 1 < N)
    (B : Box) (eta : ℚ) (hv : B.Valid) (hw : 0 < B.lo 3)
    (hc : wholeBoxEligibleTest wPolicy B = true) (heta : 0 < eta)
    (u : LogFour) (hlo : ∀ i, (B.lo i : ℝ) ≤ u i)
    (hhi : ∀ i, u i ≤ (B.hi i : ℝ) + endpointPadding wPolicy B eta)
    (hu2 : 0 ≤ u 2) (hu10 : u 1 ≤ u 0) (hu32 : u 3 ≤ u 2)
    (v : Fin r → ℝ) (hv0 : ∀ i, 0 ≤ v i) (hvanti : Antitone v)
    (hvlate : ∀ i, v i ≤ u 2) {roughWidth : ℝ}
    (hrw : roughWidth ≤ (delta wPolicy B eta : ℝ))
    (hcubes : ∀ i : Fin r, Even i.val → cube v i < (physicalResidual wPolicy B eta : ℝ) + roughWidth)
    (A : ℝ) (hA : 1 ≤ A) (hAupper : A ≤ (N : ℝ) ^ (1 / 3 : ℝ))
    {kappa : ℝ} (hk0 : 0 ≤ kappa) (hk : kappa ≤ (delta wPolicy B eta : ℝ) / 64) :
    let g := out N u v B eta A
    let w := weight N u v
    (Bounded w A (middleCapacity B eta N) (rightCapacity B eta N A) g ∨
        (middleCapacity B eta N < wp w g.middle ∧
          wp w g.middle ≤ (N : ℝ) ^ (actualSelectedSubproductUpper (1 + 3 * kappa)
            (nu wPolicy B eta : ℝ) - (delta wPolicy B eta : ℝ)) ∧
          wp w g.left ≤ A ∧
          wp w g.right ≤ runCapacity B eta N / (A * wp w g.middle))) := by
  let w := weight N u v
  let level : ℝ := (nu wPolicy B eta : ℝ) - 2 * (delta wPolicy B eta : ℝ)
  let U : ℝ := (N : ℝ) ^ (actualSelectedSubproductUpper (1 + 3 * kappa)
    (nu wPolicy B eta : ℝ) - (2 * (nu wPolicy B eta : ℝ) - 1) - (delta wPolicy B eta : ℝ))
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := zero_lt_one.trans hn
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hd : (0 : ℝ) < (delta wPolicy B eta : ℝ) := by
    exact_mod_cast (rational_parameters wPolicy B eta hv hw hc heta).2.2.1
  obtain ⟨hB, hC, hABC, hfirst, hsecond, hlate⟩ := actual_W_real_capacity_inputs hN B eta hv hw hc heta
    u hlo hhi hu2 hu10 A hA hAupper hk0 hk
  have hsquare : PrefixSquareBound w (A * rightCapacity B eta N A) [Sum.inl 1] := by
    intro i hi
    have hi0 : i = 0 := by simp only [List.length_singleton] at hi; omega
    subst i
    simpa only [w, weight, exponent, Sum.elim_inl, List.take_zero, List.map_nil,
      List.prod_nil, List.getElem_cons_zero, one_mul] using hsecond
  obtain ⟨hpart, hleft, hright⟩ := actualTwoCapacityGreedy_correct w hA hC [Sum.inl 1] hsquare
  have hinit : Bounded w A (middleCapacity B eta N) (rightCapacity B eta N A) (initial N u v A) := by
    exact ⟨hleft, by simpa [initial, wp, w, weight, exponent] using hfirst, hright⟩
  have hpositive : Positive w (initial N u v A) := by
    have hpos (l : List (Fin 4 ⊕ Fin r)) : 0 < wp w l :=
      List.prod_pos (fun a ha => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
        exact Real.rpow_pos_of_pos hn0 _)
    exact ⟨hpos _, hpos _, hpos _⟩
  have hseed : total w (initial N u v A) = wp w [Sum.inl 0, Sum.inl 1] := by
    have hprod := hpart.prod_eq w
    simpa [initial, total, wp, w, mul_assoc, mul_comm, mul_left_comm] using
      congrArg (fun z : ℝ => w (Sum.inl 0) * z) hprod
  have hres := actual_padded_endpoint_reserves wPolicy B eta hv hw hc heta u hlo hhi hrw
  have hfull : ∀ j : Fin 4, fullSquare j u ≤ level := fun j => by
    dsimp [level]
    linarith [hres.2.1 j]
  have hbudget : (∑ i : Fin 4, u i) + ((physicalResidual wPolicy B eta : ℝ) + roughWidth) ≤ level := by
    dsimp [level]
    linarith [hres.2.2.1]
  have hsfull := (original_full_endpoint_append_support hN u v level
    ((physicalResidual wPolicy B eta : ℝ) + roughWidth)
    hfull hv0 hvanti hcubes hbudget)
  have hword : [Sum.inl (0 : Fin 4), Sum.inl 1] ++ suffix r = wholeLabels r := by
    simp [suffix, wholeLabels, front]
  have hfullword : PrefixSquareBound w (runCapacity B eta N) ([Sum.inl 0, Sum.inl 1] ++ suffix r) := by
    rw [hword]
    change PrefixSquareBound (fun i => (N : ℝ) ^ exponent u v i) ((N : ℝ) ^ level) _
    exact hsfull
  have hslots : ∀ q ∈ suffix r, 0 < w q ∧ w q ≤ U := by
    intro q hq
    refine ⟨Real.rpow_pos_of_pos hn0 _, ?_⟩
    have hqlog : exponent u v q ≤ u 2 := by
      rcases List.mem_append.mp hq with hq | hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · rfl
        · exact hu32
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
        exact hvlate i
    have hl := hlate (exponent u v q) hqlog
    have hlogs := (Real.rpow_le_rpow_left_iff hn).mp (by
      simpa only [middleCapacity, ← Real.rpow_add hn0] using hl)
    exact Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)
  obtain ⟨_, _, hcases⟩ := complete_correct w hAp hinit hpositive hslots hseed hfullword
  rcases hcases with hbounded | ⟨hblo, hbhi, ha, hc'⟩
  · exact Or.inl hbounded
  · refine Or.inr ⟨hblo, hbhi.trans_eq ?_, ha, hc'⟩
    dsimp [middleCapacity, U]
    rw [← Real.rpow_add hn0]
    congr 1
    ring

/-- The SAME computed real W groups satisfy the three original numeric
monomials in BOTH real program branches. The tiny moving-alpha range is
paid by the genuine padded W cap; no critical lower bound is imposed on
a successful small middle product. -/
theorem actual_W_whole_real_monomials {r N : ℕ} (hN : 1 < N)
    (B : Box) (eta : ℚ) (hv : B.Valid) (hw : 0 < B.lo 3)
    (hc : wholeBoxEligibleTest wPolicy B = true) (heta : 0 < eta)
    (u : LogFour) (hlo : ∀ i, (B.lo i : ℝ) ≤ u i)
    (hhi : ∀ i, u i ≤ (B.hi i : ℝ) + endpointPadding wPolicy B eta)
    (hu2 : 0 ≤ u 2) (hu10 : u 1 ≤ u 0) (hu32 : u 3 ≤ u 2)
    (v : Fin r → ℝ) (hv0 : ∀ i, 0 ≤ v i) (hvanti : Antitone v)
    (hvlate : ∀ i, v i ≤ u 2) {roughWidth : ℝ}
    (hrw : roughWidth ≤ (delta wPolicy B eta : ℝ))
    (hcubes : ∀ i : Fin r, Even i.val → cube v i < (physicalResidual wPolicy B eta : ℝ) + roughWidth)
    (A : ℝ) (hA : 1 ≤ A) (hAupper : A ≤ (N : ℝ) ^ (1 / 3 : ℝ))
    {kappa : ℝ} (hk0 : 0 ≤ kappa) (hk : kappa ≤ (delta wPolicy B eta : ℝ) / 64) :
    let abc := endpointFactors N u v B eta A
    let d : ℝ := (delta wPolicy B eta : ℝ)
    abc.1 ≤ A ∧
      A ^ 2 * abc.2.1 * abc.2.2 ^ 2 ≤ (N : ℝ) ^ (1 - 4 * d) ∧
      (N : ℝ) ^ (7 * (1 + 3 * kappa) / 32) * A * abc.1 * abc.2.1 ^ 5 * abc.2.2 ^ 2 ≤
        (N : ℝ) ^ (2 - 15 * d / 4) ∧
      (A * abc.2.2 / abc.2.1) ^ (7 / 16 : ℝ) * A * abc.1 * abc.2.1 ^ 5 * abc.2.2 ^ 2 ≤
        (N : ℝ) ^ (2 - 39 * d / 8) := by
  let abc := endpointFactors N u v B eta A
  let d : ℝ := (delta wPolicy B eta : ℝ)
  let nu0 : ℝ := (nu wPolicy B eta : ℝ)
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hd : 0 < d := by
    exact (Rat.cast_pos (K := ℝ)).2 (rational_parameters wPolicy B eta hv hw hc heta).2.2.1
  obtain ⟨ha, hb, hcpos⟩ := endpointFactors_positive hN u v B eta A
  have hcases := actual_W_whole_real_cases hN B eta hv hw hc heta
    u hlo hhi hu2 hu10 hu32 v hv0 hvanti hvlate hrw hcubes A hA hAupper hk0 hk
  have hres := actual_padded_endpoint_reserves wPolicy B eta hv hw hc heta u hlo hhi hrw
  have hnures : nu0 + 60 * d ≤ 153 / 256 := by
    have hcap := hres.1
    change nu0 + 60 * d < 153 / 256 - (3 / 8 : ℝ) * u 2 at hcap
    linarith
  rcases hcases with hbounded | ⟨hlower, hupper, hleft, hright⟩
  · have hleft' : abc.1 ≤ A := hbounded.1
    have hmiddle' : abc.2.1 ≤ (N : ℝ) ^ (2 * nu0 - 1) := hbounded.2.1
    have hright' : abc.2.2 ≤ (N : ℝ) ^ (1 - nu0 - 2 * d) / A := hbounded.2.2
    have hbase := W_success_monomials hn hAp ha hb hcpos (by linarith : nu0 ≤ 153 / 256)
      hleft' hmiddle' hright'
    let d' : ℝ := 15 * d / 16
    have hright'' : abc.2.2 ≤ (N : ℝ) ^ (1 - nu0 - 2 * d') / A := hright'.trans
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn.le (by dsimp [d']; linarith)) hAp.le)
    have hsecond := W_success_second_residue hn (show 0 ≤ d' by dsimp [d']; positivity)
      (show kappa ≤ d' by dsimp [d']; linarith)
      hAp ha hb hcpos (show nu0 + 64 * d' ≤ 153 / 256 by dsimp [d']; linarith)
      hleft' hmiddle' hright''
    refine ⟨hleft', hbase.1, ?_, hbase.2.2⟩
    exact hsecond.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by dsimp [d']; linarith))
  · have hleft' : abc.1 ≤ A := hleft
    have hmiddle' : (N : ℝ) ^ (2 * nu0 - 1) ≤ abc.2.1 := hlower.le
    have hupper' : abc.2.1 ≤ (N : ℝ) ^ actualSelectedSubproductUpper (1 + 3 * kappa) nu0 :=
      hupper.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith))
    have hcap : A * abc.2.1 * abc.2.2 ≤ (N : ℝ) ^ (nu0 - 2 * d) := by
      change abc.2.2 ≤ runCapacity B eta N / (A * abc.2.1) at hright
      have h := (le_div_iff₀ (mul_pos hAp hb)).mp hright
      simpa only [runCapacity, nu0, d, mul_assoc, mul_comm, mul_left_comm] using h
    obtain ⟨h1, h2, h3⟩ := selectedPair_monomials hn hAp ha hb hcpos hcap hmiddle' hupper' hleft'
    exact ⟨hleft', h1, h2.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)), h3⟩

end
end ImbalancedChen.P5Z.OriginalWWholeRealAssignment

namespace ImbalancedChen.P5Z.ActualSmallBetaMonomialCost
noncomputable section


theorem third_factor_beta_cost {x epsilon alpha A a b c e eta1 eta2 eta3 : ℝ}
    (hx : 1 < x) (hA : 0 < A) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (heupper : e ≤ x ^ epsilon)
    (h1 : A ^ 2 * b * c ^ 2 ≤ x ^ (1 - eta1))
    (h2 : x ^ (7 * alpha / 32) * A * a * b ^ 5 * c ^ 2 ≤ x ^ (2 - eta2))
    (h3 : (A * c / b) ^ (7 / 16 : ℝ) * A * a * b ^ 5 * c ^ 2 ≤ x ^ (2 - eta3)) :
    A ^ 2 * b * (e * c) ^ 2 ≤ x ^ (1 - eta1 + 2 * epsilon) ∧
      x ^ (7 * alpha / 32) * A * a * b ^ 5 * (e * c) ^ 2 ≤ x ^ (2 - eta2 + 2 * epsilon) ∧
      (A * (e * c) / b) ^ (7 / 16 : ℝ) * A * a * b ^ 5 * (e * c) ^ 2 ≤
        x ^ (2 - eta3 + (39 / 16 : ℝ) * epsilon) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have he2 : e ^ 2 ≤ x ^ (2 * epsilon) := by
    have h := pow_le_pow_left₀ he.le heupper 2
    simpa only [← Real.rpow_mul_natCast hx0.le, Nat.cast_ofNat, mul_comm epsilon 2] using h
  have he39 : e ^ (39 / 16 : ℝ) ≤ x ^ ((39 / 16 : ℝ) * epsilon) := by
    have h := Real.rpow_le_rpow he.le heupper (by norm_num : (0 : ℝ) ≤ 39 / 16)
    simpa only [← Real.rpow_mul hx0.le, mul_comm epsilon (39 / 16 : ℝ)] using h
  have hsplit : e ^ (39 / 16 : ℝ) = e ^ (7 / 16 : ℝ) * e ^ 2 := by
    rw [show (39 / 16 : ℝ) = 7 / 16 + 2 by norm_num, Real.rpow_add he]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = e ^ 2 * (A ^ 2 * b * c ^ 2) := by ring
      _ ≤ x ^ (2 * epsilon) * x ^ (1 - eta1) :=
        mul_le_mul he2 h1 (by positivity) (Real.rpow_nonneg hx0.le _)
      _ = _ := by rw [← Real.rpow_add hx0]; congr 1; ring
  · calc
      _ = e ^ 2 * (x ^ (7 * alpha / 32) * A * a * b ^ 5 * c ^ 2) := by ring
      _ ≤ x ^ (2 * epsilon) * x ^ (2 - eta2) :=
        mul_le_mul he2 h2 (by positivity) (Real.rpow_nonneg hx0.le _)
      _ = _ := by rw [← Real.rpow_add hx0]; congr 1; ring
  · have hfactor :
        (A * (e * c) / b) ^ (7 / 16 : ℝ) * A * a * b ^ 5 * (e * c) ^ 2 =
        e ^ (39 / 16 : ℝ) * ((A * c / b) ^ (7 / 16 : ℝ) * A * a * b ^ 5 * c ^ 2) := by
      rw [show A * (e * c) / b = e * (A * c / b) by ring,
        Real.mul_rpow he.le (by positivity), hsplit]
      ring
    rw [hfactor]
    calc
      _ ≤ x ^ ((39 / 16 : ℝ) * epsilon) * x ^ (2 - eta3) :=
        mul_le_mul he39 h3 (by positivity) (Real.rpow_nonneg hx0.le _)
      _ = _ := by rw [← Real.rpow_add hx0]; congr 1; ring

end
end ImbalancedChen.P5Z.ActualSmallBetaMonomialCost

namespace ImbalancedChen.P5Z.ActualCommonFineWEndpointInputs
noncomputable section
open Classical
open scoped BigOperators
open U11Integral U1011OriginalSixteenPolicyBank
open U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenNearCapBoxProfiles

open Filter Topology ImbalancedChen
open OriginalNearCapRealEndpointGeometry
open PresievedRoughGateMeshReserve PresievedRoughSlotAffineGates
open All16MarkedCommonFineSource ActualInnerWholeEndpointCapacity

theorem eventually_W_owner_mesh_costs {n : ℕ} (R : ℕ) (c : CoarseGrid n)
    (eta : ℚ) (heta : 0 < eta)
    (htag : U1011OriginalSixteenStaticCellWinner.chosenTag
      (U1011OriginalFifteenNativeGridCells.gridBox n c) ≠ 0)
    (hW : U1011OriginalSixteenStaticNativeCompiler.boxPolicy
      (U1011OriginalFifteenNativeGridCells.gridBox n c) = wPolicy) :
    ∀ᶠ m : ℕ in atTop,
      logPrimeMeshStep 0 1 m ≤ endpointPadding wPolicy
        (U1011OriginalFifteenNativeGridCells.gridBox n c) eta ∧
      ∀ r ≤ R, roughWidth r m ≤ (delta wPolicy
        (U1011OriginalFifteenNativeGridCells.gridBox n c) eta : ℝ) := by
  let B := U1011OriginalFifteenNativeGridCells.gridBox n c
  have hv := U1011OriginalFifteenNativeGridCells.gridBox_valid n c
  have hw := U1011OriginalFifteenNativeGridCells.gridBox_lower_positive n c 3
  have hc := (U1011OriginalSixteenStaticNativeCompiler.boxPolicy_certificate B htag).2
  rw [hW] at hc
  have hd : (0 : ℝ) < (delta wPolicy B eta : ℝ) := by
    exact_mod_cast (rational_parameters wPolicy B eta hv hw hc heta).2.2.1
  have hp := (endpointPadding_positive wPolicy B eta hv hw hc heta).1
  have hlim : Tendsto (fun m => (R + 3 : ℝ) * logPrimeMeshStep 0 1 m)
      atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_logPrimeMeshStep 0 1).const_mul (R + 3 : ℝ)
  filter_upwards [(tendsto_logPrimeMeshStep 0 1).eventually (gt_mem_nhds hp),
    hlim.eventually (gt_mem_nhds hd)] with m hm1 hm2
  refine ⟨hm1.le, ?_⟩
  intro r hr
  have hrR : (r : ℝ) ≤ R := by exact_mod_cast hr
  exact (mul_le_mul_of_nonneg_right (by linarith : (r + 3 : ℝ) ≤ R + 3)
    (logPrimeMeshStep_pos (by norm_num : (0 : ℝ) < 1) m).le).trans hm2.le

/-- The finite set of actual coarse owners shares ONE fine-mesh
threshold. No separate N-dependent choice is made for each atom. -/
theorem eventually_all_W_owner_mesh_costs (n R : ℕ) (eta : ℚ) (heta : 0 < eta) :
    ∀ᶠ m : ℕ in atTop, ∀ c : CoarseGrid n,
      U1011OriginalSixteenStaticCellWinner.chosenTag
        (U1011OriginalFifteenNativeGridCells.gridBox n c) ≠ 0 →
      U1011OriginalSixteenStaticNativeCompiler.boxPolicy
        (U1011OriginalFifteenNativeGridCells.gridBox n c) = wPolicy →
      logPrimeMeshStep 0 1 m ≤ endpointPadding wPolicy
        (U1011OriginalFifteenNativeGridCells.gridBox n c) eta ∧
      ∀ r ≤ R, roughWidth r m ≤ (delta wPolicy
        (U1011OriginalFifteenNativeGridCells.gridBox n c) eta : ℝ) := by
  apply eventually_all.mpr
  intro c
  by_cases ht : U1011OriginalSixteenStaticCellWinner.chosenTag
      (U1011OriginalFifteenNativeGridCells.gridBox n c) = 0
  · exact Eventually.of_forall (fun m htag => (htag ht).elim)
  by_cases hW : U1011OriginalSixteenStaticNativeCompiler.boxPolicy
      (U1011OriginalFifteenNativeGridCells.gridBox n c) = wPolicy
  · filter_upwards [eventually_W_owner_mesh_costs R c eta heta ht hW] with m hm
    exact fun _ _ => hm
  · exact Eventually.of_forall (fun m _ hw => (hW hw).elim)

/-- These are the literal data of the independently defined original
owner and WholeCell. Fine endpoints are never replaced by prime values. -/
theorem actual_W_cell_endpoint_inputs {n m r : ℕ} {eta : ℚ} {rho : ℝ}
    {M : Set (ℝ × ℝ)} {c : CoarseGrid n} {a : Grid 4 m} {j : Grid r m}
    (h : WholeCell eta rho M c a j)
    (hW : U1011OriginalSixteenStaticNativeCompiler.boxPolicy
      (U1011OriginalFifteenNativeGridCells.gridBox n c) = wPolicy)
    (hmesh : logPrimeMeshStep 0 1 m ≤ endpointPadding wPolicy
      (U1011OriginalFifteenNativeGridCells.gridBox n c) eta) :
    let B := U1011OriginalFifteenNativeGridCells.gridBox n c
    let u := logPrimeMeshHi 0 1 m a
    let v := logPrimeMeshHi 0 1 m j
    wholeBoxEligibleTest wPolicy B = true ∧
      (∀ i, (B.lo i : ℝ) ≤ u i) ∧
      (∀ i, u i ≤ (B.hi i : ℝ) + endpointPadding wPolicy B eta) ∧
      0 ≤ u 2 ∧ u 1 ≤ u 0 ∧ u 3 ≤ u 2 ∧
      (∀ i, 0 ≤ v i) ∧ Antitone v ∧ (∀ i, v i ≤ u 2) ∧
      (∀ i : Fin r, Even i.val →
        cube v i < (physicalResidual wPolicy B eta : ℝ) + roughWidth r m) := by
  let B := U1011OriginalFifteenNativeGridCells.gridBox n c
  have hcert := (U1011OriginalSixteenStaticNativeCompiler.boxPolicy_certificate B h.tag).2
  rw [hW] at hcert
  have hlo : logPrimeMeshLo 0 1 m a ∈ cell 0 1 m a := by
    apply mem_logPrimeMeshCell.mpr
    intro i
    exact ⟨le_rfl, (logPrimeMeshLoHi_bounds (by norm_num : (0 : ℝ) < 1) m a i).2.1⟩
  have howner := U1011OriginalFifteenNativeGridCells.cell_subset_closed_box n c (h.owner hlo)
  have hanti := (h.«prefix» _ hlo).2.2.2.1
  have hell : cellEll n eta c = (physicalResidual wPolicy B eta : ℝ) := by
    simp only [cellEll, hW, B]
  obtain ⟨hv0, hvanti, hcubes⟩ := actual_inner_endpoint_inputs (cellEll n eta c) h.inner
  refine ⟨hcert, ?_, ?_, ?_, ?_, ?_, hv0, hvanti, ?_, ?_⟩
  · intro i
    exact (howner.1 i).trans
      (logPrimeMeshLoHi_bounds (by norm_num : (0 : ℝ) < 1) m a i).2.1.le
  · intro i
    rw [logPrimeMeshHi_eq_lo_add_step]
    exact add_le_add (howner.2 i) hmesh
  · exact (logPrimeMeshLoHi_bounds (by norm_num : (0 : ℝ) < 1) m a 2).1.trans
      (logPrimeMeshLoHi_bounds (by norm_num : (0 : ℝ) < 1) m a 2).2.1.le
  · rw [logPrimeMeshHi_eq_lo_add_step, logPrimeMeshHi_eq_lo_add_step]
    exact add_le_add_left (hanti (by norm_num : (0 : Fin 4) < 1)).le _
  · rw [logPrimeMeshHi_eq_lo_add_step, logPrimeMeshHi_eq_lo_add_step]
    exact add_le_add_left (hanti (by decide : (2 : Fin 4) < 3)).le _
  · intro i
    exact (h.residualUpper i).trans ((h.markedLower 2).trans
      (logPrimeMeshLoHi_bounds (by norm_num : (0 : ℝ) < 1) m a 2).2.1.le)
  · simpa only [hell] using hcubes

/-- The actual W owner licenses the same program's endpoint triple with
the ENTIRE beta support N^epsilon attached in group 3. This pays the
endpoint length needed by the normalized convolution, uniformly in e. -/
theorem actual_W_cell_beta_endpoint_monomials {n N m r : ℕ} (hN : 1 < N)
    {eta : ℚ} (heta : 0 < eta) {rho epsilon : ℝ} {M : Set (ℝ × ℝ)}
    {c : CoarseGrid n} {a : Grid 4 m} {j : Grid r m}
    (h : WholeCell eta rho M c a j)
    (hW : U1011OriginalSixteenStaticNativeCompiler.boxPolicy
      (U1011OriginalFifteenNativeGridCells.gridBox n c) = wPolicy)
    (hmesh : logPrimeMeshStep 0 1 m ≤ endpointPadding wPolicy
      (U1011OriginalFifteenNativeGridCells.gridBox n c) eta)
    (hwidth : roughWidth r m ≤ (delta wPolicy
      (U1011OriginalFifteenNativeGridCells.gridBox n c) eta : ℝ))
    (A : ℝ) (hA : 1 ≤ A) (hAupper : A ≤ (N : ℝ) ^ (1 / 3 : ℝ))
    {kappa : ℝ} (hk0 : 0 ≤ kappa)
    (hk : kappa ≤ (delta wPolicy (U1011OriginalFifteenNativeGridCells.gridBox n c) eta : ℝ) / 64)
    (hepsilon : epsilon ≤ (delta wPolicy
      (U1011OriginalFifteenNativeGridCells.gridBox n c) eta : ℝ) / 4) :
    let B := U1011OriginalFifteenNativeGridCells.gridBox n c
    let abc := OriginalWWholeRealAssignment.endpointFactors N
      (logPrimeMeshHi 0 1 m a) (logPrimeMeshHi 0 1 m j) B eta A
    let d : ℝ := (delta wPolicy B eta : ℝ)
    let C := (N : ℝ) ^ epsilon * abc.2.2
    abc.1 ≤ A ∧
      A ^ 2 * abc.2.1 * C ^ 2 ≤ (N : ℝ) ^ (1 - 3 * d) ∧
      (N : ℝ) ^ (7 * (1 + 3 * kappa) / 32) * A * abc.1 * abc.2.1 ^ 5 * C ^ 2 ≤
        (N : ℝ) ^ (2 - 3 * d) ∧
      (A * C / abc.2.1) ^ (7 / 16 : ℝ) * A * abc.1 * abc.2.1 ^ 5 * C ^ 2 ≤
        (N : ℝ) ^ (2 - 4 * d) := by
  let B := U1011OriginalFifteenNativeGridCells.gridBox n c
  have hv := U1011OriginalFifteenNativeGridCells.gridBox_valid n c
  have hw := U1011OriginalFifteenNativeGridCells.gridBox_lower_positive n c 3
  obtain ⟨hc, hlo, hhi, hu2, hu10, hu32, hv0, hvanti, hvlate, hcubes⟩ :=
    actual_W_cell_endpoint_inputs h hW hmesh
  obtain ⟨hleft, h1, h2, h3⟩ := OriginalWWholeRealAssignment.actual_W_whole_real_monomials
    hN B eta hv hw hc heta _ hlo hhi hu2 hu10 hu32 _ hv0 hvanti hvlate hwidth hcubes
    A hA hAupper hk0 hk
  obtain ⟨ha, hb, hcpos⟩ := OriginalWWholeRealAssignment.endpointFactors_positive
    hN (logPrimeMeshHi 0 1 m a) (logPrimeMeshHi 0 1 m j) B eta A
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := zero_lt_one.trans hn
  have hd : (0 : ℝ) < (delta wPolicy B eta : ℝ) := by
    exact_mod_cast (rational_parameters wPolicy B eta hv hw hc heta).2.2.1
  obtain ⟨h1', h2', h3'⟩ := ActualSmallBetaMonomialCost.third_factor_beta_cost hn
    (zero_lt_one.trans_le hA) ha hb hcpos (Real.rpow_pos_of_pos hn0 epsilon)
    (le_rfl : (N : ℝ) ^ epsilon ≤ (N : ℝ) ^ epsilon) h1 h2 h3
  exact ⟨hleft,
    h1'.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)),
    h2'.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)),
    h3'.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith))⟩

end
end ImbalancedChen.P5Z.ActualCommonFineWEndpointInputs

namespace ImbalancedChen.P5Z.All16ComputedWholeWordAssignment
noncomputable section
open Classical
open scoped BigOperators
open U11Integral U1011OriginalSixteenPolicyBank
open U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenNearCapBoxProfiles

open ImbalancedChen OriginalNearCapRealEndpointGeometry
open PresievedRoughGateMeshReserve All16MarkedCommonFineSource All16MarkedFineScalarBudget
open ActualCommonFineWEndpointInputs

theorem computed_W_endpoint_products {n N m r : ℕ} (eta : ℚ) (A : ℝ)
    (k : Key n m r)
    (hW : U1011OriginalSixteenStaticNativeCompiler.boxPolicy
      (U1011OriginalFifteenNativeGridCells.gridBox n k.1) = wPolicy) :
    let g := labelGroups n N m r eta A k
    (labelEndpoint N m g.1, labelEndpoint N m g.2.1, labelEndpoint N m g.2.2) =
      OriginalWWholeRealAssignment.endpointFactors N
        (logPrimeMeshHi 0 1 m k.2.1) (logPrimeMeshHi 0 1 m k.2.2)
        (U1011OriginalFifteenNativeGridCells.gridBox n k.1) eta A := by
  have hweight : ∀ i : Fin 4 ⊕ Fin r,
      labelUpper N m (occurrenceLabels k.2.1 k.2.2 i) =
        SelectedRealWholeAtomGroups.weight N
          (logPrimeMeshHi 0 1 m k.2.1) (logPrimeMeshHi 0 1 m k.2.2) i := by
    intro i
    cases i <;> rfl
  rw [labelGroups_of_W eta A k hW]
  simp only [labelEndpoint, List.map_map, Function.comp_def, hweight,
    OriginalWWholeRealAssignment.groups, OriginalWWholeRealAssignment.endpointFactors,
    Part3.ActualWThreeCapacityRun.wp]

/-- W capacities for the actual normalized marked Cartesian words.
The SOURCE scalar and coefficients are the G source objects consumed by
the independent H signed assembly; only their numerical licence is paid.
This is at original N scale and is not a local-scale or SW theorem. -/
theorem actual_computed_W_beta_monomials {n N m r : ℕ} (hN : 1 < N)
    {eta : ℚ} (heta : 0 < eta) {rho epsilon : ℝ} {M : Set (ℝ × ℝ)}
    (k : Key n m r) (h : WholeCell eta rho M k.1 k.2.1 k.2.2)
    (hW : U1011OriginalSixteenStaticNativeCompiler.boxPolicy
      (U1011OriginalFifteenNativeGridCells.gridBox n k.1) = wPolicy)
    (hmesh : logPrimeMeshStep 0 1 m ≤ endpointPadding wPolicy
      (U1011OriginalFifteenNativeGridCells.gridBox n k.1) eta)
    (hwidth : ActualInnerWholeEndpointCapacity.roughWidth r m ≤ (delta wPolicy
      (U1011OriginalFifteenNativeGridCells.gridBox n k.1) eta : ℝ))
    (A : ℝ) (hA : 1 ≤ A) (hAupper : A ≤ (N : ℝ) ^ (1 / 3 : ℝ))
    {kappa : ℝ} (hk0 : 0 ≤ kappa)
    (hk : kappa ≤ (delta wPolicy (U1011OriginalFifteenNativeGridCells.gridBox n k.1) eta : ℝ) / 64)
    (hepsilon : epsilon ≤ (delta wPolicy
      (U1011OriginalFifteenNativeGridCells.gridBox n k.1) eta : ℝ) / 4) :
    let g := labelGroups n N m r eta A k
    let a := labelEndpoint N m g.1
    let b := labelEndpoint N m g.2.1
    let C := (N : ℝ) ^ epsilon * labelEndpoint N m g.2.2
    let d : ℝ := (delta wPolicy (U1011OriginalFifteenNativeGridCells.gridBox n k.1) eta : ℝ)
    a ≤ A ∧ A ^ 2 * b * C ^ 2 ≤ (N : ℝ) ^ (1 - 3 * d) ∧
      (N : ℝ) ^ (7 * (1 + 3 * kappa) / 32) * A * a * b ^ 5 * C ^ 2 ≤
        (N : ℝ) ^ (2 - 3 * d) ∧
      (A * C / b) ^ (7 / 16 : ℝ) * A * a * b ^ 5 * C ^ 2 ≤
        (N : ℝ) ^ (2 - 4 * d) := by
  have hp := computed_W_endpoint_products (N := N) eta A k hW
  have h1 := congrArg (fun t : ℝ × ℝ × ℝ => t.1) hp
  have h2 := congrArg (fun t : ℝ × ℝ × ℝ => t.2.1) hp
  have h3 := congrArg (fun t : ℝ × ℝ × ℝ => t.2.2) hp
  dsimp only at h1 h2 h3 ⊢
  rw [h1, h2, h3]
  exact actual_W_cell_beta_endpoint_monomials hN heta h hW hmesh hwidth
    A hA hAupper hk0 hk hepsilon

end
end ImbalancedChen.P5Z.All16ComputedWholeWordAssignment

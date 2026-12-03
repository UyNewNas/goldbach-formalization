import ImbalancedChen.P3BActualSingletonFourier
import ImbalancedChen.P3BActualSingletonMediumMeshSum
import ImbalancedChen.P3BAll16ComputedWFourier
import ImbalancedChen.P3BActualMarkedBoundaryHarmonic

/-! Actual F043 row return on the adopted C cover. Both first-Medium
and no-Medium rows use the same original marked modulus restriction. -/

namespace ImbalancedChen.P5Z.OriginalJointPresievedCompiler
noncomputable section
open Classical Filter Finset Part3 MeasureTheory
open scoped BigOperators Topology
open P5Z.HBRightClosedDyadicRoles P5Z.ActualHBDyadicOccurrenceFamily
open ActualHBMediumBranchPartition All16MarkedCommonFineSource
open P5Z.ActualRoughHeathBrownWords
open OriginalCommonBetaActualParameters OriginalJointPresievedArithmeticSupport
open U1011OriginalFifteenMediumNumericGates Part3.M001.F041Drappeau20261203
open P3BActualNormalizedOccurrences P3BActualSmoothFourierInsertion
open ImbalancedChen.Certificates.PairedV2.FullMask
open private occurrenceScalarProduct_le_log from ImbalancedChen.P3BAll16ComputedWFourier
open private occupied_singleton_chart_bounds from ImbalancedChen.P3BActualSingletonOneLong
open private orderScalar_norm_le from ImbalancedChen.P3BActualBlockFibreDivisorMass
set_option autoImplicit false
set_option maxRecDepth 8000

theorem eventually_actual_singleton_marked_whole_mesh_fourier_log_saving
    (n R K J P : ℕ) (hK : 2 ≤ K) (hMesh : 0 < J) (eta : ℚ) (heta : 0 < eta)
    {nu eps : ℝ} (hnu : 0 < nu) (heps : 0 < eps) (he : eps < epsilonBudget n eta nu)
    {trim kap : ℝ} (hkap : 0 < kap) (hsmall : kap ≤ sigma n eta/200)
    (htrim : 0 < trim) (hreserve : trim < kap/(4*(1+kap)))
    (J₀ : ℕ) (hJ₀ : 2 ≤ J₀)
    {Mₛ Hₛ Eₛ : ℕ+ → Type} [∀ z, Countable (Mₛ z)] [∀ z, Countable (Hₛ z)]
    [∀ z, MeasurableSpace (Mₛ z)] [∀ z, MeasurableSingletonClass (Mₛ z)]
    [∀ z, MeasurableSpace (Hₛ z)] [∀ z, MeasurableSingletonClass (Hₛ z)]
    [∀ z, Fintype (Eₛ z)]
    (t : ∀ z, Mₛ z → ℝ) (khol : ∀ z, Hₛ z → ℕ)
    (RM : ∀ z, Bool → Mₛ z → ℤ → ℂ) (RH : ∀ z, Bool → Hₛ z → ℕ → ℂ)
    (lambda : ∀ z, Eₛ z → ℝ) (RE : ∀ z, Bool → Eₛ z → ℤ → ℂ)
    (hClassical : ClassicalInputs Mₛ Hₛ Eₛ t khol RM RH lambda RE J₀
      (min (1/4 : ℝ) (((sigma n eta/280)/8)/(44*(kap+120))))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (j : ℕ) (o : Fin 3) (row : List Block) (p : Fin 1 → Fin (N+1)),
      row ∈ blockWords N (2*(o.val+1)) →
      jointSingletonChartWeight 3 N trim j p ≠ 0 →
      blockCoefficient (singletonChartRoughness K j) ((2*(2:ℝ)^j)^(1/3:ℝ)) o.val (p 0).val row ≠ 0 →
      let m := ⌈Real.log (N : ℝ)^J⌉₊
      let M := P1E0E1.pairRegion
      let omega := nu*eps^2
      let rho := jointPresievedSigma n N eta ((N:ℝ)^omega) ((N:ℝ)^(nu*eps)) (nativeMask M N)
      let Q := (jointSupport n N eta ((N:ℝ)^omega) (nativeMask M N)).filter
        (fun q => q ∈ (certifiedWholeKeys n m R eta omega M).biUnion (rankedWholeModuli N eta omega))
      ‖finiteProductSignedError (Icc 1 (64*N)) Q N (fun q => (rho q : ℂ))
        (singletonFourierBlockMass K N trim j o row)‖ ≤ C*(N:ℝ)/Real.log (N:ℝ)^P := by
  by_cases hSel : (U1011OriginalSixteenCommonSmallParameters.selectedCells n).Nonempty
  swap
  · refine ⟨0,le_rfl,Eventually.of_forall ?_⟩
    intro N j o row p _ _ _ m M omega rho Q
    have hEmpty : Q = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨mark,hmark,_⟩ := mem_image.mp (mem_filter.mp hq).1
      have hmem := (mem_sigma.mp hmark).1
      exact hSel ⟨_,U1011OriginalSixteenCommonSmallParameters.owner_mem_selected (mem_filter.mp hmem).2⟩
    rw [hEmpty]
    simp [finiteProductSignedError]
  obtain ⟨cell,hcell⟩ := hSel
  let ζ := zeta n eta
  have hz : 0 < ζ := (analytic_choice_bounds n eta heta).1
  have hzp : 30*ζ < 1/20 := by
    let δ := U1011OriginalSixteenNearCapCommonSmallParameters.cellDelta n eta cell
    have hδ : δ ≤ 3/4096 := NearCapRationalParameters.delta_le_cap _ _ _
    have hκ' := U1011OriginalSixteenNearCapCommonSmallParameters.kappaMax_le_cell eta cell hcell
    have hδ' : (δ : ℝ) ≤ 3/4096 := by
      have h := (Rat.cast_le (K := ℝ)).2 hδ
      simpa only [Rat.cast_div, Rat.cast_ofNat] using h
    have hk' : (U1011OriginalSixteenNearCapCommonSmallParameters.kappaMax n eta : ℝ) ≤ (δ : ℝ)/64 := by
      exact_mod_cast hκ'
    dsimp only [ζ,zeta]
    linarith only [hk',hδ']
  have hTrim1 : trim < 1 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 4*(1+kap))).mp hreserve
    nlinarith
  have hNMed := eventually_actual_joint_singleton_noMedium_polylog_logAccuracy
    K (P+12) 8 hTrim1 hz hzp
  obtain ⟨V,hV,hMed⟩ := eventually_actual_singleton_medium_whole_mesh_polylog_log_saving
    n R K J 8 hK hMesh eta heta hnu heps he hkap hsmall htrim hreserve J₀ hJ₀
    t khol RM RH lambda RE hClassical ((P+13 : ℕ) : ℝ) (by positivity)
  let A := 12+2*(2+4*Real.pi)
  let D := A+6*V
  have hD : 0 ≤ D := by dsimp [D,A]; positivity
  obtain ⟨C,hC,hFourier⟩ := eventually_actual_singleton_block_fourier_log_saving K P D hD
  have hGrow : ∀ᶠ N : ℕ in atTop, 2*Real.exp 2 ≤ (N : ℝ)^(1-trim) :=
    ((tendsto_rpow_atTop (sub_pos.mpr hTrim1)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  refine ⟨C,hC,?_⟩
  filter_upwards [hNMed,hMed,hFourier,hGrow,eventually_one_le_nat_log,eventually_ge_atTop (2:ℕ)]
    with N hNoN hMedN hFN hGN hL hN
  intro j o row p hb hp hOcc m M omega rho Q
  let keys := certifiedWholeKeys n m R eta omega M
  let Qcell : RankedWholeKey n m → Finset ℕ := rankedWholeModuli N eta omega
  let keep (q : ℕ) := q ∈ keys.biUnion Qcell
  let S := Q.filter (fun q => (rho q : ℂ) ≠ 0)
  let B := Icc 1 (64*N)
  let L := Real.log (N : ℝ)
  let X := (2:ℝ)^j
  let z := singletonChartRoughness K j
  let y := (2*X)^(1/3:ℝ)
  let r (q : ℕ) := (rho q : ℂ)
  have hNp : 1 < N := by omega
  have hPos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨h₁,h₂⟩ := occupied_singleton_chart_bounds (by omega : 0 < N) hp
  have hj : 2 ≤ Real.log X := by
    have hcap : Real.exp 2 ≤ X := by linarith only [hGN,h₁]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hcap
  have hSat (q : ℕ) (hq : q ∈ S) := actual_joint_arithmetic_support hNp heta hnu heps he
    (nativeMask M N) (show rho q ≠ 0 from fun hz => (mem_filter.mp hq).2 (by rw [hz,Complex.ofReal_zero]))
  have hSq : S ⊆ Ioc 0 ⌊(N:ℝ)^(153/256:ℝ)⌋₊ := fun q hq =>
    mem_Ioc.mpr ⟨(hSat q hq).1,Nat.le_floor (hSat q hq).2.2.2.2.le⟩
  have hRho (q : ℕ) (hq : q ∈ S) : ‖r q‖ ≤ 1 := by
    simpa only [r,Complex.norm_real,Real.norm_eq_abs] using (hSat q hq).2.2.2.1
  have hCells (c : ℕ → ℂ) :
      finiteProductSignedError B Q N r c =
        ∑ key ∈ keys, finiteProductSignedError B (Qcell key) N r c := by
    let H (q : ℕ) := ∑ u ∈ B, c u*finiteProductKernel q N u
    have hCut := certified_wholeCells_partition_signed_error (n := n) (m := m) (R := R)
      hNp heta hnu heps he M keep H
    change (∑ q ∈ Q, r q*H q) =
      (∑ k ∈ keys, ∑ q ∈ (Qcell k).filter keep, r q*H q) +
        ∑ q ∈ Q \ keys.biUnion (fun k => (Qcell k).filter keep), r q*H q at hCut
    have hSame (k : RankedWholeKey n m) (hk : k ∈ keys) : (Qcell k).filter keep = Qcell k :=
      filter_true_of_mem (fun q hq => mem_biUnion.mpr ⟨k,hk,hq⟩)
    have hUnion : keys.biUnion (fun k => (Qcell k).filter keep) = keys.biUnion Qcell :=
      biUnion_congr rfl hSame
    have hRest : Q \ keys.biUnion Qcell = ∅ := by
      apply sdiff_eq_empty_iff_subset.mpr
      intro q hq
      exact (mem_filter.mp hq).2
    have hDouble : (∑ k ∈ keys, ∑ q ∈ (Qcell k).filter keep, r q*H q) =
        ∑ k ∈ keys, ∑ q ∈ Qcell k, r q*H q :=
      sum_congr rfl (fun k hk => by rw [hSame k hk])
    rw [hDouble,hUnion,hRest,sum_empty,add_zero] at hCut
    exact hCut
  have hScalar :
      ‖orderScalar o * (occurrenceScalarProduct (roles o.val) row : ℂ)‖ ≤ 6*L := by
    have hBank := (blockWords_spec N _ row hb).2
    have hScale : occurrenceScalarProduct (roles o.val) row ≤ 2*L := by
      simpa [roles,List.count_append,List.count_replicate,L] using
        occurrenceScalarProduct_le_log hN hL (roles o.val) row hBank
    have hSc := occurrenceScalarProduct_pos (roles o.val) row
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hSc]
    calc
      _ ≤ 3*(2*L) := mul_le_mul (orderScalar_norm_le o) hScale
        hSc.le (by norm_num)
      _ = _ := by ring
  have hSpec (c : ℕ → ℂ) :
      finiteProductSignedError B Q N r c = finiteProductSignedError B S N r c := by
    unfold finiteProductSignedError
    symm
    apply sum_subset (filter_subset _ _)
    intro q hq hn
    have hr : r q = 0 := by by_contra hh; exact hn (mem_filter.mpr ⟨hq,hh⟩)
    rw [hr,zero_mul]
  rw [hSpec]
  apply hFN trim j o row S r hj h₂ hSq hRho
  intro τ hτ
  let v := singletonRetainedMass z y τ o row
  change ‖finiteProductSignedError B S N r v‖ ≤ D*(N:ℝ)/L^(P+12)
  rw [← hSpec v]
  cases hm : firstMedium (originalLower X ζ) (originalUpper X ζ) row with
  | none =>
    have h := hNoN n eta heta nu eps hnu heps he (nativeMask M N) keep inferInstance j o row p τ hτ hp hOcc hm
    change ‖finiteProductSignedError B Q N r v‖ ≤ A*(N:ℝ)/L^(P+12) at h
    exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity : 0 ≤ 6*V)) hPos.le) (by positivity))
  | some position =>
    rw [hCells v]
    have h := hMedN j o row p τ position hτ hp hOcc hm M
    change ‖∑ key ∈ keys, finiteProductSignedError B (Qcell key) N r v‖ ≤
      ‖orderScalar o * (occurrenceScalarProduct (roles o.val) row : ℂ)‖ *
        (V*N/L^((P+13 : ℕ):ℝ)) at h
    rw [Real.rpow_natCast] at h
    calc
      _ ≤ (6*L)*(V*N/L^(P+13)) := h.trans
        (mul_le_mul_of_nonneg_right hScalar (by positivity))
      _ = (6*V)*(N:ℝ)/L^(P+12) := by rw [show P+13=P+12+1 by omega,pow_succ]; field_simp [hLpos.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by dsimp [A]; positivity)) hPos.le) (by positivity)

end
end ImbalancedChen.P5Z.OriginalJointPresievedCompiler

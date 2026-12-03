import ImbalancedChen.P3BAll16ActualPairedSmoothPP
import ImbalancedChen.P3BActualSingletonMediumMeshSum
import ImbalancedChen.P3BActualMarkedBoundaryHarmonic
import ImbalancedChen.P5zMarkedPrimeFamilyMultiplicity

/-! F043 for the actual P1 E0E1 marked moduli and the original smooth paired
source. Combine the exact certified-cell partition and its literal complement
without changing the physical sign or the coprime mean. -/

namespace ImbalancedChen.P5Z.ActualComputedWLocalScale

noncomputable section
open Classical Finset Filter MeasureTheory Part3 P4B
open scoped BigOperators Topology
open ImbalancedChen.Certificates.PairedV2.FullMask
open P4BLabelledPairDictionary (tuplePair)
open OriginalJointPresievedCompiler OriginalCommonBetaActualParameters
open OriginalJointPresievedArithmeticSupport
open All16MarkedCommonFineSource All16ComputedWholeWordAssignment
open U1011OriginalFifteenMediumNumericGates
open Part3.M001.F041Drappeau20261203
open private card_filter_modEq_le_prefix from ImbalancedChen.Part3RoughAuxiliarySW
open private mem_certifiedWholeKeys from ImbalancedChen.P3BAll16WholeCellPartition
open private certified_count from ImbalancedChen.P3BActualSingletonMediumMeshSum

private theorem paired_kernel_le_reciprocal_totient
    {b T width : ℝ} {N Y q : ℕ}
    (hN : 1 < N) (hwidth : 0 < width) (hY : Real.exp width * (N : ℝ) ≤ Y)
    (hq : 0 < q) (hqY : q ≤ Y) :
    let W := smoothPhysicalPairOuterRamp b N T width
    |∑ t ∈ labelledPrimeTuples 2 N, W t *
      ((if Nat.ModEq q (labelledProduct t) N then (1 : ℝ) else 0) -
        (if Nat.Coprime (labelledProduct t) q then (1 : ℝ) else 0) / q.totient)| ≤
      16 * (Y : ℝ) / q.totient := by
  intro W
  let S := (labelledPrimeTuples 2 N).filter (fun t => W t ≠ 0)
  let B := Ioc 0 Y
  let f := p5z_markedProductWeight S W
  let G (p : ℕ) := (if Nat.ModEq q p N then (1 : ℝ) else 0) -
    (if Nat.Coprime p q then (1 : ℝ) else 0) / q.totient
  have hY' : ∀ t ∈ S, labelledProduct t ∈ B := by
    intro t ht
    obtain ⟨hp, hw⟩ := mem_filter.mp ht
    have htPrime := (mem_filter.mp hp).2
    have hT := smoothPhysicalPairOuterRamp_nonzero_product_lt_exp_mul_N
      (by exact_mod_cast hN) hwidth hp hw
    rw [show labelledProduct t = (tuplePair t).1 * (tuplePair t).2 by
      simp [labelledProduct, tuplePair, Fin.prod_univ_two]]
    refine mem_Ioc.mpr ⟨?_, ?_⟩
    exact Nat.mul_pos (htPrime 0).pos (htPrime 1).pos
    exact_mod_cast hT.le.trans hY
  have hrewrite : (∑ t ∈ labelledPrimeTuples 2 N, W t * G (labelledProduct t)) =
      ∑ p ∈ B, f p * G p := by
    calc
      _ = ∑ t ∈ S, W t * G (labelledProduct t) := by
        symm
        apply sum_subset (filter_subset _ _)
        intro t ht hn
        have hz : W t = 0 := by
          by_contra hnW
          exact hn (mem_filter.mpr ⟨ht, hnW⟩)
        simp [hz]
      _ = _ := by
        rw [← sum_fiberwise_of_maps_to hY' (fun t => W t * G (labelledProduct t))]
        refine sum_congr rfl (fun p _ => ?_)
        rw [show f p = ∑ t ∈ S.filter (fun t => labelledProduct t = p), W t from rfl, sum_mul]
        exact sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]
  have hf (p : ℕ) : 0 ≤ f p ∧ f p ≤ 4 := by
    refine ⟨p5z_markedProductWeight_nonneg _ _ (fun t _ => (smoothPhysicalPairOuterRamp_bounds _ _ _ _ t).1) p, ?_⟩
    have h := p5z_markedProductWeight_le S (filter_subset _ _) W 1 zero_le_one
      (fun t _ => (smoothPhysicalPairOuterRamp_bounds _ _ _ _ t).2) p
    norm_num at h
    exact h
  change |∑ t ∈ labelledPrimeTuples 2 N, W t * G (labelledProduct t)| ≤ _
  rw [hrewrite]
  let A := ∑ p ∈ B.filter (fun p => Nat.ModEq q p N), f p
  let D := ∑ p ∈ B, (if Nat.Coprime p q then f p else 0) / (q.totient : ℝ)
  have heq : (∑ p ∈ B, f p * G p) = A - D := by
    dsimp only [A, D, G]
    simp only [mul_sub, ← mul_div_assoc, mul_ite, mul_one, mul_zero, sum_sub_distrib]
    rw [sum_filter]
  rw [heq]
  have hA0 : 0 ≤ A := sum_nonneg fun p _ => (hf p).1
  have hD0 : 0 ≤ D := sum_nonneg fun p _ =>
    div_nonneg (by split_ifs <;> first | exact (hf p).1 | rfl) (Nat.cast_nonneg _)
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hfrac : (1 : ℝ) ≤ (Y : ℝ) / q :=
    (le_div_iff₀ hqpos).mpr (by simpa only [one_mul] using (Nat.cast_le.mpr hqY))
  have hA : A ≤ 12 * (Y : ℝ) / q.totient := by
    have hcard := card_filter_modEq_le_prefix B Y q N (Subset.rfl) hq
    calc
      _ ≤ ∑ _ ∈ B.filter (fun p => Nat.ModEq q p N), (4 : ℝ) :=
        sum_le_sum fun p _ => (hf p).2
      _ = 4 * ((B.filter fun p => Nat.ModEq q p N).card : ℝ) := by simp; ring
      _ ≤ 4 * ((Y : ℝ) / q + 2) := mul_le_mul_of_nonneg_left hcard (by norm_num)
      _ ≤ 12 * (Y : ℝ) / q := by rw [mul_div_assoc]; linarith
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hφ (by exact_mod_cast Nat.totient_le q)
  have hD : D ≤ 4 * (Y : ℝ) / q.totient := by
    have hcard : B.card = Y := by simp [B]
    calc
      _ ≤ ∑ _ ∈ B, (4 : ℝ) / q.totient := by
        refine sum_le_sum fun p _ => div_le_div_of_nonneg_right ?_ hφ.le
        split_ifs <;> first | exact (hf p).2 | norm_num
      _ = _ := by simp [hcard]; ring
  exact (abs_sub _ _).trans (by
    rw [abs_of_nonneg hA0, abs_of_nonneg hD0]
    rw [mul_div_assoc] at hA hD ⊢
    linarith only [hA, hD])

/-- The original smooth paired signed PP for the literal P1 E0E1 mask.
The mesh order pays its certified-cell cardinality and the entire physical
complement is bounded on the same joint support and coefficient. -/
theorem eventually_actual_p1_signed_smooth_paired_PP
    (n K : ℕ) (hK : 2 ≤ K) (eta : ℚ) (heta : 0 < eta)
    {nu eps : ℝ} (hnu : 0 < nu) (heps : 0 < eps) (he : eps < epsilonBudget n eta nu)
    {b trim width kap alpha a : ℝ} (hb : 0 < b) (hwidth : 0 < width)
    (hkap : 0 < kap) (hsmall : kap ≤ sigma n eta / 200)
    (htrim : 0 < trim + width) (hreserve : trim + width < kap / (4 * (1 + kap)))
    (hshort : 18 * zeta n eta < a) (hgapExponent : a < alpha)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b trim - alpha)
    (J₀ : ℕ) (hJ : 2 ≤ J₀)
    {Mₛ Hₛ Eₛ : ℕ+ → Type} [∀ z, Countable (Mₛ z)] [∀ z, Countable (Hₛ z)]
    [∀ z, MeasurableSpace (Mₛ z)] [∀ z, MeasurableSingletonClass (Mₛ z)]
    [∀ z, MeasurableSpace (Hₛ z)] [∀ z, MeasurableSingletonClass (Hₛ z)]
    [∀ z, Fintype (Eₛ z)]
    (t : ∀ z, Mₛ z → ℝ) (khol : ∀ z, Hₛ z → ℕ)
    (RM : ∀ z, Bool → Mₛ z → ℤ → ℂ) (RH : ∀ z, Bool → Hₛ z → ℕ → ℂ)
    (lambda : ∀ z, Eₛ z → ℝ) (RE : ∀ z, Bool → Eₛ z → ℤ → ℂ)
    (hClassical : ClassicalInputs Mₛ Hₛ Eₛ t khol RM RH lambda RE J₀
      (min (1 / 4 : ℝ) (((sigma n eta / 280) / 8) / (44 * (kap + 120))))) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      let mask := P1E0E1.deletionMask (N : ℝ)
      let w := (N : ℝ) ^ (nu * eps ^ 2)
      let Q := jointSupport n N eta w mask
      let ρ := jointPresievedSigma n N eta w ((N : ℝ) ^ (nu * eps)) mask
      |primeProductSignedError 2 N N Q ρ
        (smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff trim N) width)| ≤
          C * N / Real.log N ^ A := by
  intro A hA
  let P := ⌈A⌉₊
  let ω := nu * eps ^ 2
  let R := ⌊(5 / 8 : ℝ) / ω⌋₊
  obtain ⟨J, hJmesh, D, hD, hBoundary⟩ :=
    eventually_actual_whole_cell_remainder_totient_log_saving n P eta heta hnu heps he
  obtain ⟨B, hB, m₀, hCells⟩ := eventually_whole_cell_paired_smooth_signedPP
    (P + J * (4 + R)) n R K hK eta heta hnu heps he hb hwidth hkap hsmall htrim hreserve
    hshort hgapExponent hgap J₀ hJ t khol RM RH lambda RE hClassical
  let F : ℝ := (R + 1 : ℝ) * (n + 1) ^ 4 * 3 ^ (4 + R)
  let c := Real.exp width + 1
  refine ⟨F * B + 16 * c * D, by dsimp [F, c]; positivity, ?_⟩
  have hLarge := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    ((m₀ : ℝ) + 1)
  filter_upwards [hBoundary, hCells, hLarge, eventually_gt_atTop (1 : ℕ)]
    with N hBoundaryN hCellsN hL hN
  intro mask w Q ρ
  let M := P1E0E1.pairRegion
  let L := Real.log (N : ℝ)
  change (m₀ : ℝ) + 1 ≤ L at hL
  let m := ⌈L ^ J⌉₊
  let keys := certifiedWholeKeys n m R eta ω M
  let Qcell := rankedWholeModuli (n := n) (m := m) N eta ω
  let Rest := Q \ keys.biUnion Qcell
  let W := smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff trim N) width
  let Y := ⌈Real.exp width * (N : ℝ)⌉₊
  let H (q : ℕ) := ∑ t ∈ labelledPrimeTuples 2 N, W t *
    ((if Nat.ModEq q (labelledProduct t) N then (1 : ℝ) else 0) -
      (if Nat.Coprime (labelledProduct t) q then (1 : ℝ) else 0) / (q.totient : ℝ))
  let E (S : Finset ℕ) := primeProductSignedError 2 N N S ρ W
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hL₁ : 1 ≤ L := by dsimp [L]; linarith
  have hLp : 0 < L := zero_lt_one.trans_le hL₁
  have hm₀ : m₀ ≤ m := by
    have hLJ : L ≤ L ^ J := by
      simpa only [pow_one] using pow_le_pow_right₀ hL₁ (show 1 ≤ J by omega)
    exact Nat.cast_le.mp ((show (m₀ : ℝ) ≤ L by dsimp [L]; linarith).trans
      (hLJ.trans (Nat.le_ceil _)))
  have hcount : (keys.card : ℝ) ≤ F * L ^ (J * (4 + R)) := by
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ L ^ J)
    have hm : (m : ℝ) + 1 ≤ 3 * L ^ J := by
      change (m : ℝ) < L ^ J + 1 at hceil
      have hj : 1 ≤ L ^ J := one_le_pow₀ hL₁
      linarith only [hceil, hj]
    calc
      _ ≤ (R + 1 : ℝ) * (n + 1) ^ 4 * ((m : ℝ) + 1) ^ (4 + R) := by
        exact_mod_cast certified_count n m R eta ω M
      _ ≤ (R + 1 : ℝ) * (n + 1) ^ 4 * (3 * L ^ J) ^ (4 + R) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm _) (by positivity)
      _ = _ := by dsimp only [F]; rw [mul_pow, ← pow_mul]; ring
  have hInterior : |∑ key ∈ keys, E (Qcell key)| ≤ F * B * (N : ℝ) / L ^ P := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ key ∈ keys, B * (N : ℝ) / L ^ (P + J * (4 + R)) := by
        refine sum_le_sum fun key hk => ?_
        obtain ⟨hr, hCell⟩ := mem_certifiedWholeKeys.mp hk
        exact hCellsN hm₀ hr key.2 hCell
      _ = (keys.card : ℝ) * (B * (N : ℝ) / L ^ (P + J * (4 + R))) := by simp
      _ ≤ (F * L ^ (J * (4 + R))) * (B * (N : ℝ) / L ^ (P + J * (4 + R))) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = _ := by rw [pow_add]; field_simp
  have hY : (Y : ℝ) ≤ c * N := by
    have hceil := Nat.ceil_lt_add_one (mul_nonneg (Real.exp_nonneg width) (Nat.cast_nonneg N))
    change (Y : ℝ) < Real.exp width * (N : ℝ) + 1 at hceil
    dsimp only [c]
    nlinarith only [hceil, hn]
  have hRest : |E Rest| ≤ 16 * c * D * (N : ℝ) / L ^ P := by
    change |∑ q ∈ Rest, ρ q * H q| ≤ _
    apply (abs_sum_le_sum_abs _ _).trans
    have hTerm (q : ℕ) : |ρ q * H q| ≤ 16 * c * (N : ℝ) * (|ρ q| / q.totient) := by
      by_cases hρ : ρ q = 0
      · simp [hρ]
      have hq := actual_joint_arithmetic_support hN heta hnu heps he (nativeMask M N) hρ
      have hqN : (q : ℝ) ≤ N := hq.2.2.2.2.le.trans (by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn.le
          (by norm_num : (153 / 256 : ℝ) ≤ 1))
      have hNY : (N : ℝ) ≤ Y :=
        (le_mul_of_one_le_left (Nat.cast_nonneg _) (Real.one_le_exp_iff.mpr hwidth.le)).trans
          (Nat.le_ceil _)
      have hkernel := paired_kernel_le_reciprocal_totient
        (b := b) (T := manuscriptHalfProductCutoff trim N) hN hwidth (Y := Y)
        (Nat.le_ceil _) hq.1 (Nat.cast_le.mp (hqN.trans hNY))
      rw [abs_mul]
      calc
        _ ≤ |ρ q| * (16 * (Y : ℝ) / q.totient) :=
          mul_le_mul_of_nonneg_left hkernel (abs_nonneg _)
        _ ≤ |ρ q| * (16 * (c * (N : ℝ)) / q.totient) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hY (by norm_num)) (Nat.cast_nonneg _)) (abs_nonneg _)
        _ = _ := by ring
    calc
      _ ≤ ∑ q ∈ Rest, 16 * c * (N : ℝ) * (|ρ q| / q.totient) := sum_le_sum fun q _ => hTerm q
      _ = 16 * c * (N : ℝ) * ∑ q ∈ Rest, |ρ q| / (q.totient : ℝ) := (mul_sum _ _ _).symm
      _ ≤ 16 * c * (N : ℝ) * (D / L ^ P) :=
        mul_le_mul_of_nonneg_left hBoundaryN (by dsimp [c]; positivity)
      _ = _ := by ring
  have hPartition : E Q = (∑ key ∈ keys, E (Qcell key)) + E Rest := by
    have h := certified_wholeCells_partition_signed_error (m := m) (R := R) hN heta
      hnu heps he M (fun _ => True) (fun q => (H q : ℂ))
    have hMask : nativeMask M N = mask := rfl
    dsimp only at h
    rw [hMask] at h
    have hreal := congrArg Complex.re h
    simpa only [Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, filter_true, E, primeProductSignedError,
      Q, ρ, w, ω, keys, Qcell, Rest, H] using hreal
  change |E Q| ≤ _
  rw [hPartition]
  have hPow : L ^ A ≤ L ^ P := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL₁ (Nat.le_ceil A)
  calc
    _ ≤ |∑ key ∈ keys, E (Qcell key)| + |E Rest| := abs_add_le _ _
    _ ≤ F * B * (N : ℝ) / L ^ P + 16 * c * D * (N : ℝ) / L ^ P := add_le_add hInterior hRest
    _ = (F * B + 16 * c * D) * (N : ℝ) / L ^ P := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by dsimp [F, c]; positivity) (by positivity) hPow

end
end ImbalancedChen.P5Z.ActualComputedWLocalScale

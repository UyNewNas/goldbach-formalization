import ImbalancedChen.P3BActualSingletonTwoLong
import ImbalancedChen.P3BActualMediumAtomSum

/-! The retained Medium mode of the original joint-presieved singleton,
at 1106 `coef:prime-product-insertion`. The first Medium occurrence
supplies alpha and the remaining occurrences supply beta at the same
frequency. The F041 consumer sees the original signed Q and rho. -/

namespace ImbalancedChen.P5Z.OriginalJointPresievedCompiler
noncomputable section
open Classical Filter Finset Part3
open scoped BigOperators ArithmeticFunction Topology
open P5Z.ActualRoughHeathBrownWords P5Z.HBRightClosedDyadicRoles
open P5Z.ActualHBDyadicOccurrenceFamily P5Z.ActualHBDyadicProductWindow
open P5Z.ActualHBMediumBranchPartition P5Z.OriginalHBMediumChartReserves
open P3BActualHBSelectedOccurrence P3BActualNormalizedOccurrences
open P3BActualMediumScale P3BActualMediumComplement P3BActualMediumKernel
open P3BActualMellinConvolution P3BActualMediumRoleProfile
open P3BActualMediumAuxiliarySW P3BActualComplementaryBlockBank
open P3BActualSmoothRoughCutoff P3BActualSmoothFourierInsertion P3BActualSmoothChartPartition
open private normalized_split from ImbalancedChen.P3BActualMediumAtomSum
open private lower_mul_rawProduct_erase from ImbalancedChen.P3BActualMediumScale
open private medium_is_nontrivial_dyadic from ImbalancedChen.P3BActualFirstMediumPosition
open private occupied_singleton_chart_bounds from ImbalancedChen.P3BActualSingletonOneLong
open private eventually_singleton_scale_growth from ImbalancedChen.P3BActualSingletonTwoLong
open private dyadicCutoff_lo dyadicCutoff_hi from ImbalancedChen.P3BActualSmoothChartPartition

set_option autoImplicit false

/-- Literal occurrence and its parameters in the original singleton row. -/
structure SingletonMediumRow (K N j : ℕ) (τ : ℝ) (o : Fin 3) (row : List Block) where
  length_eq : row.length = 2 * (o.val + 1)
  position : Fin row.length
  k : ℕ
  dyadic : row[position.val] = .dyadic k
  nontrivial : (1 : ℝ) < ((2 ^ k : ℕ) : ℝ)

namespace SingletonMediumRow
variable {K N j : ℕ} {τ : ℝ} {o : Fin 3} {row : List Block}
variable (s : SingletonMediumRow K N j τ o row)

private abbrev z (_ : SingletonMediumRow K N j τ o row) := singletonChartRoughness K j
private abbrev y (_ : SingletonMediumRow K N j τ o row) := (2 * (2 : ℝ)^j)^(1/3 : ℝ)
private abbrev remaining := row.eraseIdx s.position.val
private abbrev role := (roles o.val)[s.position.val]'(by rw [roles_length, ←s.length_eq]; exact s.position.isLt)
private abbrev U := ((2 ^ s.k : ℕ) : ℝ)

private def factors := normalizedOccurrenceFactors s.z s.y
  ((roles o.val).eraseIdx s.position.val) s.remaining

private def selected := mellinTwist τ (normalizedOccurrenceFactor s.z s.y s.role (.dyadic s.k))
private def complement := mellinTwist τ s.factors.prod

def scalar (_ : SingletonMediumRow K N j τ o row) : ℂ :=
  orderScalar o * (occurrenceScalarProduct (roles o.val) row : ℂ)

def ownerBank : Finset Block :=
  (complementaryBlockBank (s.remaining.map lower).prod s.remaining.length).filter
    (fun C => ∃ ps : List ℕ, List.Forall₂ Owns s.remaining ps ∧ Owns C ps.prod)

def atom (seed : MediumAtom) (C : Block) : MediumAtom :=
  let H := ((2 ^ (s.k + 1) : ℕ) : ℝ)
  { seed with
    U := s.U
    V := lower C
    residue := N
    intervalLo := s.U
    intervalHi := if s.role = .mobius then min H s.y else H
    alpha := fun n => roleCoefficient s.z s.U s.role n * (n : ℂ)^(Complex.I * (τ : ℂ))
    beta := ownedCoefficient C s.complement }

private theorem size_remaining : s.remaining.length ≤ 5 := by
  rw [List.length_eraseIdx_of_lt s.position.isLt, s.length_eq]
  have h := o.isLt
  omega

private theorem ownerBank_card : s.ownerBank.card ≤ 7 :=
  (card_filter_le _ _).trans ((complementaryBlockBank_card_le _ _).trans (by have := s.size_remaining; omega))

private theorem complement_witness (m : ℕ) (hm : s.complement m ≠ 0) :
    ∃ ps : List ℕ, List.Forall₂ Owns s.remaining ps ∧ ps.prod = m := by
  have hlen : (roles o.val).length = row.length := by rw [roles_length, s.length_eq]
  have hi : s.position.val < (roles o.val).length := by rw [hlen]; exact s.position.isLt
  apply normalizedOccurrenceFactors_nonzero_owned_word
  · rw [List.length_eraseIdx_of_lt hi, List.length_eraseIdx_of_lt s.position.isLt, hlen]
  · exact (mul_ne_zero_iff.mp hm).1

private theorem complement_owner_mem (m : ℕ) (hm : s.complement m ≠ 0) :
    owner m ∈ s.ownerBank := by
  obtain ⟨ps, hps, hprod⟩ := s.complement_witness m hm
  have hmpos : 0 < m := Nat.pos_of_ne_zero (fun h => hm (by simp [h]))
  apply mem_filter.mpr
  refine ⟨?_, ps, hps, ?_⟩
  · rw [← hprod]
    exact owner_mem_complementaryBlockBank_of_owns hps
  · rw [hprod]
    exact owner_owns hmpos

private theorem alphaCarrier (seed : MediumAtom) (C : Block) :
    (s.atom seed C).alphaCarrier = roleCarrier s.k s.y s.role := by
  change (attachRole seed K s.k (fun _ => j) s.y τ s.role).alphaCarrier = _
  exact attachRole_alphaCarrier _ _ _ _ _ _ _

private theorem betaCarrier_mem (seed : MediumAtom) {C : Block} {m : ℕ} (hm : Owns C m) :
    m ∈ (s.atom seed C).betaCarrier := by
  change m ∈ (attachMediumOwner seed N C τ τ s.factors.prod 1).betaCarrier
  exact owns_mem_attachMediumOwner_betaCarrier _ _ _ _ _ _ _ hm

private theorem selected_gate (seed : MediumAtom) (C : Block) (n : ℕ) :
    s.selected n = if n ∈ (s.atom seed C).alphaCarrier then (s.atom seed C).alpha n else 0 := by
  rw [s.alphaCarrier]
  simp only [selected, mellinTwist_apply, normalizedOccurrenceFactor_dyadic_apply _ _ _ _ _ s.nontrivial]
  split_ifs <;> simp [atom]

private theorem atom_mass (seed : MediumAtom) (C : Block) (m : ℕ) :
    mediumProductMass (s.atom seed C) m =
      ∑ d ∈ m.divisorsAntidiagonal, s.selected d.1 * ownedCoefficient C s.complement d.2 := by
  let D := s.atom seed C
  let S := (D.alphaCarrier ×ˢ D.betaCarrier).filter (fun p => p.1 * p.2 = m)
  have hS : S ⊆ m.divisorsAntidiagonal := by
    intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    obtain ⟨hα, hβ⟩ := mem_product.mp hp
    change p.1 ∈ (s.atom seed C).alphaCarrier at hα
    rw [s.alphaCarrier] at hα
    have hn : 0 < p.1 := (lower_pos _).trans_le (owns_bounds (mem_roleCarrier.mp hα).1).1
    have hb := (mem_Icc.mp hβ).1
    change Nat.ceil (lower C : ℝ) ≤ p.2 at hb
    rw [Nat.ceil_natCast] at hb
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨he, by
      rw [←he]
      exact (Nat.mul_pos hn ((lower_pos C).trans_le hb)).ne'⟩
  change finiteProductMass (D.alphaCarrier ×ˢ D.betaCarrier) (fun p => p.1 * p.2)
    (fun p => D.alpha p.1 * D.beta p.2) m = _
  unfold finiteProductMass
  rw [←sum_filter]
  calc
    _ = ∑ d ∈ S, s.selected d.1 * ownedCoefficient C s.complement d.2 := by
      apply sum_congr rfl
      intro d hd
      rw [s.selected_gate seed C, if_pos (mem_product.mp (mem_filter.mp hd).1).1]
      rfl
    _ = _ := by
      apply sum_subset hS
      intro d hd hnot
      by_contra hn
      obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hn
      have hα : d.1 ∈ D.alphaCarrier := by
        by_contra h
        exact ha (by rw [s.selected_gate seed C, if_neg h])
      have hC : Owns C d.2 := by
        by_contra h
        exact hb (if_neg h)
      exact hnot (mem_filter.mpr ⟨mem_product.mpr ⟨hα, s.betaCarrier_mem seed hC⟩,
        (Nat.mem_divisorsAntidiagonal.mp hd).1⟩)

private theorem mass_partition (seed : Block → MediumAtom) (m : ℕ) :
    singletonRetainedMass s.z s.y τ o row m =
      s.scalar * ∑ C ∈ s.ownerBank, mediumProductMass (s.atom (seed C) C) m := by
  have hlen : (roles o.val).length = row.length := by rw [roles_length, s.length_eq]
  have hsplit := normalized_split s.z s.y (roles o.val) row hlen s.position.val s.position.isLt
  rw [s.dyadic] at hsplit
  have hmode :
      singletonRetainedMass s.z s.y τ o row m = s.scalar * (s.selected * s.complement) m := by
    rw [singletonRetainedMass, blockCoefficient_eq_occurrenceProduct _ _ _ _ _ s.length_eq,
      occurrenceFactors_prod_apply_eq_scalar_mul, hsplit, scalar]
    rw [←mul_assoc, mul_assoc (orderScalar o), ←mul_assoc (orderScalar o), mul_assoc]
    change _ = (orderScalar o * (occurrenceScalarProduct (roles o.val) row : ℂ)) *
      (mellinTwist τ (normalizedOccurrenceFactor s.z s.y s.role (.dyadic s.k)) *
        mellinTwist τ s.factors.prod) m
    rw [←mellinTwist_mul, mellinTwist_apply, factors]
  rw [hmode]
  congr 1
  rw [ArithmeticFunction.mul_apply]
  simp_rw [s.atom_mass]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [←mul_sum, sum_ownedCoefficient_eq _ _ _ (s.complement_owner_mem d.2)]

private theorem complement_product_upper {ps : List ℕ} (hps : List.Forall₂ Owns s.remaining ps) :
    (ps.prod : ℝ) ≤ 32 * rawProduct s.remaining := by
  have hpow : (2 : ℕ)^s.remaining.length ≤ 32 :=
    (Nat.pow_le_pow_right (by norm_num) s.size_remaining).trans (by norm_num)
  have h := (owns_product_window hps).2.trans (Nat.mul_le_mul_right _ hpow)
  unfold rawProduct
  exact_mod_cast h

private theorem U_mul_remaining : s.U * rawProduct s.remaining = rawProduct row := by
  simpa only [s.dyadic, lower] using lower_mul_rawProduct_erase row s.position

private theorem product_support {p : ℕ} (hpN : p ≤ N)
    (hOcc : blockCoefficient s.z s.y o.val p row ≠ 0)
    (seed : MediumAtom) (C : Block) (n m : ℕ)
    (hn : n ∈ (s.atom seed C).alphaCarrier) (hne : (s.atom seed C).alpha n * (s.atom seed C).beta m ≠ 0) :
    n * m ∈ Icc 1 (64*N) := by
  have hz : 0 ≤ s.z := by change 0 ≤ singletonChartRoughness K j; unfold singletonChartRoughness roughChartCutoff; positivity
  have hD : rawProduct row ≤ (p : ℝ) := by
    unfold rawProduct
    exact_mod_cast (actual_block_product_window hz hOcc).2.1
  have hb : ownedCoefficient C s.complement m ≠ 0 := (mul_ne_zero_iff.mp hne).2
  have hc : s.complement m ≠ 0 := fun h => hb (by simp [ownedCoefficient, h])
  obtain ⟨ps, hps, hprod⟩ := s.complement_witness m hc
  rw [s.alphaCarrier] at hn
  have hnOwn := (mem_roleCarrier.mp hn).1
  have hnPos : 0 < n := (lower_pos _).trans_le (owns_bounds hnOwn).1
  have hmPos : 0 < m := Nat.pos_of_ne_zero (fun h => hc (by simp [h]))
  have hnUpper : (n : ℝ) ≤ 2 * s.U := by
    exact_mod_cast (owns_bounds hnOwn).2
  have hmUpper : (m : ℝ) ≤ 32 * rawProduct s.remaining :=
    hprod ▸ s.complement_product_upper hps
  have hCap : ((n * m : ℕ) : ℝ) ≤ 64 * (N : ℝ) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ (2 * s.U) * (32 * rawProduct s.remaining) :=
        mul_le_mul hnUpper hmUpper (Nat.cast_nonneg _) (by positivity)
      _ = 64 * rawProduct row := by rw [←s.U_mul_remaining]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hD.trans (by exact_mod_cast hpN)) (by norm_num)
  exact mem_Icc.mpr ⟨Nat.mul_pos hnPos hmPos, by exact_mod_cast hCap⟩

private theorem retained_error_eq {p : ℕ} (hpN : p ≤ N)
    (hOcc : blockCoefficient s.z s.y o.val p row ≠ 0)
    (seed : Block → MediumAtom) (Q : Finset ℕ) (rho : ℕ → ℂ) :
    finiteProductSignedError (Icc 1 (64*N)) Q N rho (singletonRetainedMass s.z s.y τ o row) =
      s.scalar * ∑ C ∈ s.ownerBank, ∑ q ∈ Q, rho q * (s.atom (seed C) C).discrepancy q := by
  let B := Icc 1 (64*N)
  have hAtom (C : Block) : finiteProductSignedError B Q N rho (mediumProductMass (s.atom (seed C) C)) =
      ∑ q ∈ Q, rho q * (s.atom (seed C) C).discrepancy q :=
    finiteProductSignedError_mediumProductMass _ _ _ _ _ rfl
      (fun n hn m _ hne => s.product_support hpN hOcc (seed C) C n m hn hne)
  simp_rw [←hAtom]
  let W (q m : ℕ) (C : Block) :=
    s.scalar * (rho q * (mediumProductMass (s.atom (seed C) C) m * finiteProductKernel q N m))
  unfold finiteProductSignedError
  calc
    _ = ∑ q ∈ Q, ∑ m ∈ B, ∑ C ∈ s.ownerBank, W q m C := by
      simp only [s.mass_partition seed, mul_sum, sum_mul, W]
      refine sum_congr rfl fun q _ => sum_congr rfl fun m _ => sum_congr rfl fun C _ => ?_
      ring
    _ = ∑ q ∈ Q, ∑ C ∈ s.ownerBank, ∑ m ∈ B, W q m C :=
      sum_congr rfl fun q _ => sum_comm
    _ = ∑ C ∈ s.ownerBank, ∑ q ∈ Q, ∑ m ∈ B, W q m C := sum_comm
    _ = _ := by simp only [W, mul_sum]

private theorem physical_scale (seed : MediumAtom) (C : Block)
    (hC : C ∈ s.ownerBank) {p : ℕ}
    (hOcc : blockCoefficient s.z s.y o.val p row ≠ 0) :
    (p : ℝ)/128 ≤ (s.atom seed C).scale ∧ (s.atom seed C).scale ≤ 32*p := by
  obtain ⟨ps, hps, hOwn⟩ := (mem_filter.mp hC).2
  have hz : 0 ≤ s.z := by
    change 0 ≤ singletonChartRoughness K j
    unfold singletonChartRoughness roughChartCutoff
    positivity
  obtain ⟨_, hD, hp⟩ := actual_block_six_slot_window hz (mem_range.mpr o.isLt) hOcc
  have hD' : rawProduct row ≤ (p : ℝ) := by unfold rawProduct; exact_mod_cast hD
  have hp' : (p : ℝ) ≤ 64 * rawProduct row := by unfold rawProduct; exact_mod_cast hp
  have hP := s.complement_product_upper hps
  obtain ⟨hV, h2V⟩ := owns_bounds hOwn
  have hV' : (lower C : ℝ) ≤ ps.prod := by exact_mod_cast hV
  have h2V' : (ps.prod : ℝ) ≤ 2 * (lower C : ℝ) := by exact_mod_cast h2V
  have hE : rawProduct s.remaining ≤ (ps.prod : ℝ) := by
    unfold rawProduct
    exact_mod_cast (owns_product_window hps).1
  have hLow := mul_le_mul_of_nonneg_left (hE.trans h2V') (show 0 ≤ s.U by positivity)
  have hHigh := mul_le_mul_of_nonneg_left (hV'.trans hP) (show 0 ≤ s.U by positivity)
  change (p : ℝ)/128 ≤ s.U*(lower C : ℝ) ∧ s.U*(lower C : ℝ) ≤ 32*p
  rw [show s.U * (2 * (lower C : ℝ)) = 2 * (s.U * (lower C : ℝ)) by ring,
    s.U_mul_remaining] at hLow
  rw [show s.U * (32 * rawProduct s.remaining) = 32 * (s.U * rawProduct s.remaining) by ring,
    s.U_mul_remaining] at hHigh
  constructor <;> linarith only [hp', hD', hLow, hHigh]

private theorem chart_scale (seed : MediumAtom) (C : Block) (hC : C ∈ s.ownerBank)
    {κ : ℝ} {t : Fin 1 → Fin (N+1)} (ht : jointSingletonChartWeight 3 N κ j t ≠ 0)
    (hOcc : blockCoefficient s.z s.y o.val (t 0).val row ≠ 0) :
    (2 : ℝ)^j/256 ≤ (s.atom seed C).scale ∧ (s.atom seed C).scale ≤ 64*(2 : ℝ)^j := by
  have hWin : originalDyadicWindow dyadicCutoff (j : ℤ) ((t 0).val : ℝ) ≠ 0 := by
    simpa only [originalDyadicChartWeight, Fin.prod_univ_one, zero_add] using (mul_ne_zero_iff.mp ht).2
  have hw := originalDyadicWindow_support dyadicCutoff (j : ℤ) ((t 0).val : ℝ)
    dyadicCutoff_lo dyadicCutoff_hi hWin
  rw [zpow_natCast] at hw
  have hpLo := (lt_div_iff₀ (by positivity)).mp hw.1
  have hpHi := (div_lt_iff₀ (by positivity)).mp hw.2
  obtain ⟨hl, hh⟩ := s.physical_scale seed C hC hOcc
  constructor <;> linarith only [hpLo, hpHi, hl, hh]

private def cutoffIndex (j : ℕ) : Fin 2 → ℕ := ![j-1,0]

private theorem cutoffIndex_scale {j : ℕ} (hj : 0 < j) :
    chartXplus (cutoffIndex j) = 2 * (2 : ℝ)^j := by
  unfold chartXplus cutoffIndex
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, mul_one]
  conv_rhs => rw [show j = (j-1)+1 by omega, pow_succ]
  ring

private theorem atom_eq_attachRole (seed : MediumAtom) (C : Block) (hj : 0 < j) :
    s.atom seed C =
      attachRole (attachMediumOwner seed N C τ τ s.factors.prod 1)
        K s.k (cutoffIndex j) s.y τ s.role := by
  have hcut : chartRoughness K (cutoffIndex j) = s.z := by
    simpa only [chartRoughness, singletonChartRoughness] using congrArg (roughChartCutoff K) (cutoffIndex_scale hj)
  simp only [atom, attachRole, attachMediumOwner, complement, mellinTwist_one, mul_one, hcut]

private theorem beta_bound (seed : MediumAtom) (C : Block) (m : ℕ) :
    ‖(s.atom seed C).beta m‖ ≤ (m.divisors.card : ℝ)^5 := by
  have hF : s.factors.length ≤ 5 := by
    rw [factors, normalizedOccurrenceFactors, List.length_zipWith]
    exact (Nat.min_le_right _ _).trans s.size_remaining
  have h := attachMediumOwner_beta_norm_le seed N C τ τ s.factors []
    (fun _ hf n => norm_le_one_of_mem_normalizedOccurrenceFactors _ _ _ _ hf n)
    (by simp) (B := 5) (m := m) (by simpa using hF)
  simpa only [atom, attachMediumOwner, List.prod_nil, mellinTwist_one, mul_one, complement] using h

end SingletonMediumRow

/-- Exact F043 Medium retained-mode reduction at the literal first Medium
position, on the same modulus carrier and coefficients as the consumer. -/
theorem eventually_actual_joint_singleton_medium_eq_atom_sum
    (K : ℕ) {κ ζ : ℝ} (hκ : κ < 1) (hζ : 0 < ζ) :
    ∀ᶠ N : ℕ in atTop, ∀ (j : ℕ) (o : Fin 3) (row : List Block)
      (t : Fin 1 → Fin (N+1)) (τ : ℝ) (i : ℕ),
      jointSingletonChartWeight 3 N κ j t ≠ 0 →
      let X := (2 : ℝ)^j
      let z := singletonChartRoughness K j
      let y := (2*X)^(1/3 : ℝ)
      blockCoefficient z y o.val (t 0).val row ≠ 0 →
      firstMedium (originalLower X ζ) (originalUpper X ζ) row = some i →
      ∃ s : SingletonMediumRow K N j τ o row, s.position.val = i ∧ s.ownerBank.card ≤ 7 ∧
        ∀ (seed : Block → MediumAtom) (Q : Finset ℕ) (rho : ℕ → ℂ),
          finiteProductSignedError (Icc 1 (64*N)) Q N rho (singletonRetainedMass z y τ o row) =
            s.scalar * ∑ C ∈ s.ownerBank, ∑ q ∈ Q, rho q * (s.atom (seed C) C).discrepancy q := by
  have hGrowth := eventually_singleton_scale_growth (D := 1) (d := 3*ζ)
    (sub_pos.mpr hκ) (by positivity) (by norm_num)
  filter_upwards [hGrowth, eventually_ge_atTop (1 : ℕ)] with N hGrowthN hN
  intro j o row t τ i ht X z y hOcc hFirst
  have hz : 0 ≤ z := by
    change 0 ≤ singletonChartRoughness K j
    unfold singletonChartRoughness roughChartCutoff
    positivity
  have hLen := (actual_block_product_window hz hOcc).1
  have hLo : 1 < originalLower X ζ :=
    hGrowthN X (occupied_singleton_chart_bounds (by omega) ht).1
  obtain ⟨hi, hMed, _⟩ := firstMedium_some hFirst
  obtain ⟨k, hk, hU⟩ := medium_is_nontrivial_dyadic hLo hMed
  let s : SingletonMediumRow K N j τ o row := ⟨hLen, ⟨i, hi⟩, k, hk, hU⟩
  exact ⟨s, rfl, s.ownerBank_card,
    fun seed Q rho => s.retained_error_eq (Nat.le_of_lt_succ (t 0).isLt) hOcc seed Q rho⟩

/-- An occupied original singleton atom, with its actual owner and
retained frequency. The seed supplies only the three modulus bands. -/
structure OccupiedSingletonMedium (K : ℕ) (κ ζ : ℝ) (freqPower : ℕ := 1) where
  N : ℕ
  j : ℕ
  o : Fin 3
  row : List Block
  t : Fin 1 → Fin (N+1)
  τ : ℝ
  retained : |τ| ≤ 2*Real.pi*(1+Real.log (N : ℝ)^freqPower)
  chart : jointSingletonChartWeight 3 N κ j t ≠ 0
  occupied : blockCoefficient (singletonChartRoughness K j) ((2*(2 : ℝ)^j)^(1/3 : ℝ))
    o.val (t 0).val row ≠ 0
  source : SingletonMediumRow K N j τ o row
  first : firstMedium (originalLower ((2 : ℝ)^j) ζ) (originalUpper ((2 : ℝ)^j) ζ) row =
    some source.position.val
  owner : Block
  owner_mem : owner ∈ source.ownerBank
  seed : MediumAtom

abbrev OccupiedSingletonMedium.atom {K freqPower : ℕ} {κ ζ : ℝ} (r : OccupiedSingletonMedium K κ ζ freqPower) :=
  r.source.atom r.seed r.owner

private theorem eventually_singleton_medium_local
    (K freqPower : ℕ) (hK : 2 ≤ K) {κ ζ kap : ℝ} (hζ : 0 < ζ) (hkap : 0 < kap)
    (hgap : 1/(1+kap) < 1-κ) :
    ∀ᶠ N : ℕ in atTop, ∀ r : OccupiedSingletonMedium K κ ζ freqPower, r.N = N →
      let d := r.atom
      0 < r.j ∧ Real.exp (Real.exp 3) ≤ d.scale ∧
      (1/32 : ℝ)*d.scale ≤ (N : ℝ) ∧ (N : ℝ) ≤ d.scale^(1+kap) ∧
      d.scale^(2*ζ) ≤ d.U ∧ d.U ≤ d.scale^(1/3+ζ/2) ∧
      d.scale ≤ (2 : ℝ)^(6*K+2)*chartXplus (SingletonMediumRow.cutoffIndex r.j) ∧
      |r.τ| ≤ Real.log d.scale ^ (freqPower+1) := by
  let a := 1-κ
  have ha : 0 < a := (by positivity : 0 < 1/(1+kap)).trans hgap
  let B := 1/3+ζ/4
  let F := 2*Real.pi*(1+(1+kap)^freqPower)
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hζ).eventually_ge_atTop ((64 : ℝ)^(3*ζ)))
  obtain ⟨T₁,hT₁⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < ζ/4 by positivity)).eventually_ge_atTop ((256 : ℝ)^B))
  obtain ⟨T₂,hT₂⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop (max 1 F))
  let T := max (Real.exp (Real.exp 3)) (max 2 (max T₀ (max T₁ T₂)))
  have hGrow : ∀ᶠ N : ℕ in atTop, 512*T ≤ (N : ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hGapGrow : ∀ᶠ N : ℕ in atTop, 512 ≤ (N : ℝ)^(a-1/(1+kap)) :=
    ((tendsto_rpow_atTop (sub_pos.mpr hgap)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hGrow, hGapGrow, eventually_ge_atTop (2 : ℕ)] with N hGrowN hGapN hN
  intro r hEq d
  subst N
  let x := d.scale
  let X := (2 : ℝ)^r.j
  have hNpos : (0 : ℝ) < r.N := by exact_mod_cast (show 0 < r.N by omega)
  obtain ⟨hxLo, hxHi⟩ := r.source.chart_scale r.seed r.owner r.owner_mem r.chart r.occupied
  change X/256 ≤ x at hxLo
  change x ≤ 64*X at hxHi
  have hChart : (r.N : ℝ)^a ≤ 2*X :=
    (occupied_singleton_chart_bounds (by omega) r.chart).1
  have hNx : (r.N : ℝ)^a/512 ≤ x := by linarith only [hChart,hxLo]
  have hxT : T ≤ x := by linarith only [hNx,hGrowN]
  have hx2 : 2 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hxT
  have hx : 0 < x := by linarith
  have hTx : Real.exp (Real.exp 3) ≤ x := (le_max_left _ _).trans hxT
  have hj : 0 < r.j := by
    by_contra! h
    have he : r.j = 0 := by omega
    have hT2 : 2 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
    have hh : (r.N : ℝ)^a ≤ 2 := by simpa [X, he] using hChart
    linarith only [hT2,hGrowN,hh]
  have hMove : (r.N : ℝ) ≤ x^(1+kap) := by
    have hMul := mul_le_mul_of_nonneg_right hGapN
      (Real.rpow_nonneg hNpos.le (1/(1+kap)))
    rw [←Real.rpow_add hNpos, show a-1/(1+kap)+1/(1+kap)=a by ring] at hMul
    have hpow : (r.N : ℝ)^(1/(1+kap)) ≤ x := by linarith only [hMul,hNx]
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _) hpow
      (by positivity : 0 ≤ 1+kap)
    rwa [←Real.rpow_mul hNpos.le, one_div_mul_cancel (by positivity : (1+kap) ≠ 0),
      Real.rpow_one] at h
  have hT₀x : T₀ ≤ x := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hxT
  have hT₁x : T₁ ≤ x :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hxT
  have hT₂x : T₂ ≤ x :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hxT
  have hMed := (firstMedium_some r.first).choose_spec.1
  rw [r.source.dyadic] at hMed
  have hUlo : X^(3*ζ) ≤ d.U := hMed.1
  have hUhi : d.U ≤ X^B := hMed.2
  have hlo : x^(2*ζ) ≤ d.U := by
    calc
      _ ≤ (x/64)^(3*ζ) := by
        rw [Real.div_rpow hx.le (by norm_num)]
        apply (le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr
        calc
          _ ≤ x^(2*ζ)*x^ζ := mul_le_mul_of_nonneg_left (hT₀ x hT₀x) (by positivity)
          _ = _ := by rw [←Real.rpow_add hx]; congr 1; ring
      _ ≤ X^(3*ζ) := Real.rpow_le_rpow (by positivity)
        (by linarith only [hxHi]) (by positivity)
      _ ≤ _ := hUlo
  have hhi : d.U ≤ x^(1/3+ζ/2) := by
    calc
      _ ≤ X^B := hUhi
      _ ≤ (256*x)^B := Real.rpow_le_rpow (by positivity) (by linarith only [hxLo]) hB.le
      _ = (256 : ℝ)^B*x^B := Real.mul_rpow (by norm_num) hx.le
      _ ≤ x^(ζ/4)*x^B := mul_le_mul_of_nonneg_right (hT₁ x hT₁x) (by positivity)
      _ = _ := by rw [←Real.rpow_add hx]; congr 1; dsimp [B]; ring
  have hCap : x ≤ (2 : ℝ)^(6*K+2)*chartXplus (SingletonMediumRow.cutoffIndex r.j) := by
    rw [SingletonMediumRow.cutoffIndex_scale hj]
    have hp : (32 : ℝ) ≤ (2 : ℝ)^(6*K+2) := by
      calc
        _ = (2 : ℝ)^(5 : ℕ) := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      _ ≤ 64*X := hxHi
      _ = 32*(2*X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)
  have hPhys := (r.source.physical_scale r.seed r.owner r.owner_mem r.occupied).2
  have hpN : ((r.t 0).val : ℝ) ≤ r.N := by exact_mod_cast Nat.le_of_lt_succ (r.t 0).isLt
  have hLog := hT₂ x hT₂x
  have hLog₁ := (le_max_left 1 F).trans hLog
  have hLnN := Real.log_le_log hNpos hMove
  rw [Real.log_rpow hx] at hLnN
  refine ⟨hj,hTx,?_,hMove,hlo,hhi,hCap,?_⟩
  · change (1/32 : ℝ)*x ≤ (r.N : ℝ)
    linarith only [hPhys,hpN]
  · have hlogN : 0 ≤ Real.log (r.N : ℝ) := Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ r.N by omega))
    have hp := pow_le_pow_left₀ hlogN hLnN freqPower
    rw [mul_pow] at hp
    have hl : 1 ≤ Real.log x ^ freqPower := one_le_pow₀ hLog₁
    calc
      _ ≤ 2*Real.pi*(1+Real.log (r.N : ℝ)^freqPower) := r.retained
      _ ≤ 2*Real.pi*(1+(1+kap)^freqPower*Real.log x^freqPower) :=
        mul_le_mul_of_nonneg_left (by linarith only [hp]) (by positivity)

      _ ≤ F*Real.log x^freqPower := by
        dsimp [F]
        nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hl)]
      _ ≤ Real.log x ^ (freqPower+1) := by
        rw [pow_succ, mul_comm F]
        exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hLog) (by positivity)

/-- The F041 source-side gates and one auxiliary SW family for the actual
original C singleton. The threshold is uniform in rows, owners, modes,
and all modulus fields. -/
theorem exists_actual_joint_singleton_medium_polylog_nonmodulus_licences
    (K freqPower : ℕ) (hK : 2 ≤ K) {κ ζ kap : ℝ} (hζ : 0 < ζ) (hkap : 0 < kap)
    (hgap : 1/(1+kap) < 1-κ) :
    ∃ N₀ : ℕ,
      let I := {r : OccupiedSingletonMedium K κ ζ freqPower // N₀ ≤ r.N}
      UniformAuxiliarySW (fun r : I => r.val.atom) 1 ∧
      ∀ r : I,
        let d := r.val.atom
        1 ≤ d.U ∧ 1 ≤ d.V ∧ Real.exp (Real.exp 1) < d.scale ∧
        (1/32 : ℝ)*d.scale ≤ (d.residue.natAbs : ℝ) ∧
        (d.residue.natAbs : ℝ) ≤ d.scale^(1+kap) ∧
        d.scale^(2*ζ) ≤ d.U ∧ d.U ≤ d.scale^(1/3+ζ/2) ∧
        (∀ n ∈ d.alphaCarrier, ‖d.alpha n‖ ≤ 1) ∧
        (∀ n ∈ d.alphaCarrier, d.alpha n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n →
          d.scale^(1/(Real.log (Real.log d.scale))^3) < (p : ℝ)) ∧
        ∀ m ∈ d.betaCarrier, ‖d.beta m‖ ≤ (m.divisors.card : ℝ)^5 := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_singleton_medium_local K freqPower hK hζ hkap hgap)
  let I := {r : OccupiedSingletonMedium K κ ζ freqPower // N₀ ≤ r.N}
  let base (r : I) := attachMediumOwner r.val.seed r.val.N r.val.owner r.val.τ r.val.τ r.val.source.factors.prod 1
  have he (r : I) := r.val.source.atom_eq_attachRole r.val.seed r.val.owner
    (hN₀ r.val.N r.property r.val rfl).1
  refine ⟨N₀, ?_, ?_⟩
  · change UniformAuxiliarySW (fun r : I => r.val.atom) 1
    simp_rw [OccupiedSingletonMedium.atom, he]
    apply uniformAuxiliarySW_of_attached_roles base K (fun r => r.val.source.k)
      (fun r => SingletonMediumRow.cutoffIndex r.val.j) (fun r => r.val.source.y)
      (fun r => r.val.τ) (fun r => r.val.source.role) (freqPower+1 : ℕ) 1 (by positivity)
    · exact fun r => r.val.source.nontrivial
    · exact fun r => lower_one_le r.val.owner
    · intro r _
      have h := (hN₀ r.val.N r.property r.val rfl).2.2.2.2.2.2.1
      simpa only [OccupiedSingletonMedium.atom, he r] using h
    · intro r _
      have h := (hN₀ r.val.N r.property r.val rfl).2.2.2.2.2.2.2
      simpa only [OccupiedSingletonMedium.atom, he r, Real.rpow_natCast] using h
  · intro r
    obtain ⟨_, hLarge, hLo, hHi, hULo, hUHi, hCap, _⟩ := hN₀ r.val.N r.property r.val rfl
    have hLg : Real.exp (Real.exp 1) < r.val.atom.scale :=
      (Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (by norm_num))).trans_le hLarge
    have hRes : (r.val.atom.residue.natAbs : ℝ) = (r.val.N : ℝ) := by
      change (((r.val.N : ℤ)).natAbs : ℝ) = (r.val.N : ℝ)
      rw [Int.natAbs_natCast]
    have hG := P3BActualMediumSlot.attachRole_actual_alpha_gates (base r) K r.val.source.k
      (SingletonMediumRow.cutoffIndex r.val.j) r.val.source.y r.val.τ r.val.source.role
      r.val.source.nontrivial (by simpa only [OccupiedSingletonMedium.atom, he r] using hLarge)
      (by simpa only [OccupiedSingletonMedium.atom, he r] using hCap)
    rw [←he r] at hG
    refine ⟨r.val.source.nontrivial.le, lower_one_le r.val.owner, hLg,
      ?_, ?_, hULo, hUHi, hG.1, hG.2, ?_⟩
    · rw [hRes]; exact hLo
    · rw [hRes]; exact hHi
    · exact fun m _ => r.val.source.beta_bound r.val.seed r.val.owner m

theorem exists_actual_joint_singleton_medium_nonmodulus_licences
    (K : ℕ) (hK : 2 ≤ K) {κ ζ kap : ℝ} (hζ : 0 < ζ) (hkap : 0 < kap)
    (hgap : 1/(1+kap) < 1-κ) :
    ∃ N₀ : ℕ,
      let I := {r : OccupiedSingletonMedium K κ ζ // N₀ ≤ r.N}
      UniformAuxiliarySW (fun r : I => r.val.atom) 1 ∧
      ∀ r : I,
        let d := r.val.atom
        1 ≤ d.U ∧ 1 ≤ d.V ∧ Real.exp (Real.exp 1) < d.scale ∧
        (1/32 : ℝ)*d.scale ≤ (d.residue.natAbs : ℝ) ∧
        (d.residue.natAbs : ℝ) ≤ d.scale^(1+kap) ∧
        d.scale^(2*ζ) ≤ d.U ∧ d.U ≤ d.scale^(1/3+ζ/2) ∧
        (∀ n ∈ d.alphaCarrier, ‖d.alpha n‖ ≤ 1) ∧
        (∀ n ∈ d.alphaCarrier, d.alpha n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n →
          d.scale^(1/(Real.log (Real.log d.scale))^3) < (p : ℝ)) ∧
        ∀ m ∈ d.betaCarrier, ‖d.beta m‖ ≤ (m.divisors.card : ℝ)^5 := by
  exact exists_actual_joint_singleton_medium_polylog_nonmodulus_licences K 1 hK hζ hkap hgap

end
end ImbalancedChen.P5Z.OriginalJointPresievedCompiler

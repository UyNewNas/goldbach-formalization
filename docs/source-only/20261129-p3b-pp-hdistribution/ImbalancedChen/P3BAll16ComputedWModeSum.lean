import ImbalancedChen.P3BAll16ComputedWMediumFamily
import ImbalancedChen.P3BActualMediumAtomSum

/-! The F043 W Medium return on the original physical marked moduli of
one retained paired HB mode. -/

namespace ImbalancedChen.P5Z.ActualComputedWLocalScale

open Classical Finset
open scoped BigOperators
open ImbalancedChen.Part3
open ImbalancedChen.P3BActualMediumFamily
open ImbalancedChen.P3BActualSmoothFourierInsertion
open ImbalancedChen.P3BActualSmoothNoMediumGeometry
open ImbalancedChen.P3BActualSmoothCarrierWidening
open HBRightClosedDyadicRoles
open U1011OriginalFifteenMediumNumericGates
open All16MarkedCommonFineSource All16ComputedWholeWordAssignment
open All16InnerCartesianDictionary All16FineMeshGateScalar
open OriginalJointPresievedCompiler OriginalCommonBetaActualParameters
open ActualInnerPerLabelGamma (gamma multiplicity multiplicity_eq_one_of_nodup)
open All16MarkedFineScalarBudget
open SameWholeAssignmentPerLabel (attachedGamma attachedSupport support)
open UniqueHalfOpenDyadicFactors

noncomputable section

private theorem sum_factor_eq_dyadic (S I : Finset ℕ) (f : ℕ → ℝ)
    (hs : ∀ q, f q ≠ 0 → q ∈ S)
    (hr : ∀ q, (∑ i ∈ I, piece f i q) = f q) (H : ℕ → ℂ) :
    (∑ q ∈ S, (f q : ℂ) * H q) =
      ∑ i ∈ I, ∑ q ∈ factorCarrier (length i), (piece f i q : ℂ) * H q := by
  calc
    _ = ∑ q ∈ S, ∑ i ∈ I, (piece f i q : ℂ) * H q := by
      refine sum_congr rfl fun q _ => ?_
      rw [← sum_mul, ← Complex.ofReal_sum, hr]
    _ = ∑ i ∈ I, ∑ q ∈ S, (piece f i q : ℂ) * H q := sum_comm
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      let C := factorCarrier (length i)
      calc
        _ = ∑ q ∈ S ∩ C, (piece f i q : ℂ) * H q := by
          symm
          apply sum_subset inter_subset_left
          intro q hq hq'
          have hz : piece f i q = 0 := by
            by_contra hn
            exact hq' (mem_inter.mpr ⟨hq, piece_support hn⟩)
          simp only [hz, Complex.ofReal_zero, zero_mul]
        _ = _ := by
          apply sum_subset inter_subset_right
          intro q hq hq'
          have hz : piece f i q = 0 := by
            by_contra hn
            exact hq' (mem_inter.mpr ⟨hs q (piece_nonzero hn).1, hq⟩)
          simp only [hz, Complex.ofReal_zero, zero_mul]

set_option maxHeartbeats 1200000 in
private theorem dyadic_tensor_sum
    (S₁ S₂ S₃ I₁ I₂ I₃ : Finset ℕ) (f₁ f₂ f₃ : ℕ → ℝ)
    (h₁ : ∀ q, f₁ q ≠ 0 → q ∈ S₁) (h₂ : ∀ q, f₂ q ≠ 0 → q ∈ S₂)
    (h₃ : ∀ q, f₃ q ≠ 0 → q ∈ S₃)
    (r₁ : ∀ q, (∑ i ∈ I₁, piece f₁ i q) = f₁ q)
    (r₂ : ∀ q, (∑ i ∈ I₂, piece f₂ i q) = f₂ q)
    (r₃ : ∀ q, (∑ i ∈ I₃, piece f₃ i q) = f₃ q) (H : ℕ → ℂ) :
    (∑ a ∈ S₁, ∑ b ∈ S₂, ∑ c ∈ S₃, (f₁ a : ℂ) * f₂ b * f₃ c * H (a * b * c)) =
      ∑ i ∈ I₁, ∑ j ∈ I₂, ∑ k ∈ I₃,
        ∑ a ∈ factorCarrier (length i), ∑ b ∈ factorCarrier (length j),
          ∑ c ∈ factorCarrier (length k),
            (piece f₁ i a : ℂ) * piece f₂ j b * piece f₃ k c * H (a * b * c) := by
  let C (i : ℕ) := factorCarrier (length i)
  let F (i j k a b c : ℕ) :=
    (piece f₁ i a : ℂ) * piece f₂ j b * piece f₃ k c * H (a * b * c)
  calc
    _ = ∑ i ∈ I₁, ∑ a ∈ C i, ∑ b ∈ S₂, ∑ c ∈ S₃,
        (piece f₁ i a : ℂ) * f₂ b * f₃ c * H (a * b * c) := by
      simpa only [C, mul_sum, mul_assoc] using
        sum_factor_eq_dyadic S₁ I₁ f₁ h₁ r₁
          (fun a => ∑ b ∈ S₂, ∑ c ∈ S₃, (f₂ b : ℂ) * f₃ c * H (a * b * c))
    _ = ∑ i ∈ I₁, ∑ a ∈ C i, ∑ j ∈ I₂, ∑ b ∈ C j, ∑ c ∈ S₃,
        (piece f₁ i a : ℂ) * piece f₂ j b * f₃ c * H (a * b * c) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
      simpa only [C, mul_sum, mul_assoc] using
        congrArg (fun z : ℂ => (piece f₁ i a : ℂ) * z)
          (sum_factor_eq_dyadic S₂ I₂ f₂ h₂ r₂
            (fun b => ∑ c ∈ S₃, (f₃ c : ℂ) * H (a * b * c)))
    _ = ∑ i ∈ I₁, ∑ a ∈ C i, ∑ j ∈ I₂, ∑ b ∈ C j, ∑ k ∈ I₃, ∑ c ∈ C k, F i j k a b c := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun a _ =>
        sum_congr rfl fun j _ => sum_congr rfl fun b _ => ?_
      simpa only [F, C, mul_sum, mul_assoc] using
        congrArg (fun z : ℂ => (piece f₁ i a : ℂ) * piece f₂ j b * z)
          (sum_factor_eq_dyadic S₃ I₃ f₃ h₃ r₃ (fun c => H (a * b * c)))
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      calc
        _ = ∑ a ∈ C i, ∑ k ∈ I₃, ∑ b ∈ C j, ∑ c ∈ C k, F i j k a b c :=
          sum_congr rfl fun a _ => sum_comm
        _ = _ := sum_comm

/-- Dyadic indices of the exact three computed factors for this owner atom. -/
def computedWIndices (d : MediumAtom) (n N m r : ℕ) (eta : ℚ)
    (betaLevel : ℝ) (key : Key n m r) : Finset (ℕ × ℕ × ℕ) :=
  let g := labelGroups n N m r eta (innerQuery d.scale d.U (zeta n eta)) key
  indices (labelEndpoint N m g.1) ×ˢ (
    indices (labelEndpoint N m g.2.1) ×ˢ
    indices ((N : ℝ) ^ betaLevel * labelEndpoint N m g.2.2))

/-- The owner atom tested on the original physical moduli. Each dyadic
factorization uses the actual query of this same owner atom. -/
theorem whole_cell_owner_discrepancy_eq_dyadic
    {n N m r : ℕ} (hN : 1 < N) {eta : ℚ} (heta : 0 < eta)
    {nu eps : ℝ} (hnu : 0 < nu) (heps : 0 < eps) (he : eps < epsilonBudget n eta nu)
    {M : Set (ℝ × ℝ)} (key : Key n m r)
    (h : WholeCell eta (nu * eps ^ 2) M key.1 key.2.1 key.2.2)
    (hω : nu * eps ^ 2 ≤ cellZeta n eta key.1) (d : MediumAtom) :
    let ω := nu * eps ^ 2
    let βLevel := nu * eps
    let Q := wholeCellModuli N eta ω key.1 key.2.1 key.2.2
    let ρ := jointPresievedSigma n N eta ((N : ℝ) ^ ω) ((N : ℝ) ^ βLevel) (nativeMask M N)
    (∑ q ∈ Q, (ρ q : ℂ) * d.discrepancy q) =
      Complex.ofReal ((-1 : ℝ) ^ r) *
        ∑ i ∈ computedWIndices d n N m r eta βLevel key,
          (withComputedWFactors d n N m r eta ω βLevel key i.1 i.2.1 i.2.2).signedError := by
  intro ω βLevel Q ρ
  let B := commonAlphabet N m
  let A := innerQuery d.scale d.U (zeta n eta)
  let g := labelGroups n N m r eta A key
  let w := (N : ℝ) ^ ω
  let L := (N : ℝ) ^ βLevel
  let cap := cellCap n N eta key.1
  let F₁ := gamma B g.1
  let F₂ := gamma B g.2.1
  let F₃ := attachedGamma B g.2.2 N cap r w L
  let S₁ := support B g.1
  let S₂ := support B g.2.1
  let S₃ := attachedSupport B g.2.2 N cap w
  let H := d.discrepancy
  have hp : (g.1 ++ g.2.1 ++ g.2.2).Perm (fullWord key.2.1 key.2.2) :=
    labelGroups_partition n N m r eta A key
  have hnd := hp.nodup_iff.mpr (full_word_nodup h)
  rw [List.append_assoc] at hnd
  obtain ⟨h₁, h₂₃, _⟩ := List.nodup_append.mp hnd
  obtain ⟨h₂, h₃, _⟩ := List.nodup_append.mp h₂₃
  have hm₁ := multiplicity_eq_one_of_nodup _ h₁
  have hm₂ := multiplicity_eq_one_of_nodup _ h₂
  have hm₃ := multiplicity_eq_one_of_nodup _ h₃
  have hmesh := inner_mesh_multiplicity_one _ h.inner
  have ht (G : ℕ → ℝ) :
      (∑ q ∈ Q, ρ q * G q) =
        (-1 : ℝ) ^ r * ∑ a ∈ S₁, ∑ b ∈ S₂, ∑ c ∈ S₃,
          F₁ a * F₂ b * F₃ c * G (a * b * c) := by
    have hh := (whole_cell_signed_modulus_tensor hN heta hnu heps he h hω
      g.1 g.2.1 g.2.2 hp.symm G).2
    simp only [hm₁, hm₂, hm₃, hmesh, Nat.cast_one, div_one, mul_one] at hh
    change (∑ q ∈ Q, ρ q * G q) = _ at hh
    simpa only [mul_sum, mul_assoc] using hh
  have hc : (∑ q ∈ Q, (ρ q : ℂ) * H q) =
      Complex.ofReal ((-1 : ℝ) ^ r) * ∑ a ∈ S₁, ∑ b ∈ S₂, ∑ c ∈ S₃,
        (F₁ a : ℂ) * F₂ b * F₃ c * H (a * b * c) := by
    apply Complex.ext
    · simp only [mul_assoc, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      simpa only [mul_assoc] using ht (fun q => (H q).re)
    · simp only [mul_assoc, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      simpa only [mul_assoc] using ht (fun q => (H q).im)
  obtain ⟨hF₁, hF₂, hF₃⟩ := whole_cell_computed_dyadic_factors hN
    (βLevel := βLevel) key h hω A
  have hs₁ (q : ℕ) (hq : F₁ q ≠ 0) : q ∈ S₁ :=
    gamma_nonzero_mem_support _ _ hq
  have hs₂ (q : ℕ) (hq : F₂ q ≠ 0) : q ∈ S₂ :=
    gamma_nonzero_mem_support _ _ hq
  have hs₃ (q : ℕ) (hq : F₃ q ≠ 0) : q ∈ S₃ := by
    by_contra hn
    exact hq (smallRoughRho_eq_zero_of_not_mem _ _ _ _ _ hn)
  rw [hc, dyadic_tensor_sum _ _ _ _ _ _ F₁ F₂ F₃ hs₁ hs₂ hs₃ hF₁.1 hF₂.1 hF₃.1 H]
  congr 1
  simp only [computedWIndices, sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rfl

/-- The original physical modulus sum of one retained Medium HB mode.
The original source scalar stays outside the owner sum, and each owner
uses the W assignment computed at its own complete scale. -/
theorem whole_cell_medium_mode_eq_dyadic
    {n m r K : ℕ} {eta : ℚ} (heta : 0 < eta)
    {nu eps : ℝ} (hnu : 0 < nu) (heps : 0 < eps) (he : eps < epsilonBudget n eta nu)
    {b trim width : ℝ} (hwidth : 0 < width)
    (s : Row K b trim width (zeta n eta)) (hN : 2 ≤ s.N)
    (hU : (1 : ℝ) < ((2 ^ s.k : ℕ) : ℝ))
    (hCaps : ∀ p₀ p₁ : List ℕ, List.Forall₂ Owns s.pair.1 p₀ →
      List.Forall₂ Owns s.pair.2 p₁ → p₀.prod ≤ s.N ∧ p₁.prod ≤ s.N)
    {M : Set (ℝ × ℝ)} (key : Key n m r)
    (h : WholeCell eta (nu * eps ^ 2) M key.1 key.2.1 key.2.2)
    (hω : nu * eps ^ 2 ≤ cellZeta n eta key.1) :
    let ω := nu * eps ^ 2
    let βLevel := nu * eps
    let Q := wholeCellModuli s.N eta ω key.1 key.2.1 key.2.2
    let ρ := jointPresievedSigma n s.N eta ((s.N : ℝ) ^ ω)
      ((s.N : ℝ) ^ βLevel) (nativeMask M s.N)
    finiteProductSignedError (widenedCarrier width s.N) Q s.N (fun q => (ρ q : ℂ))
      (modeBlockMass K s.N s.j s.order s.pair s.xi) =
        s.modeScalar * Complex.ofReal ((-1 : ℝ) ^ r) *
          ∑ owner ∈ s.ownerBank,
            ∑ i ∈ computedWIndices (s.ownerAtom owner) n s.N m r eta βLevel key,
              (withComputedWFactors (s.ownerAtom owner) n s.N m r eta ω βLevel
                key i.1 i.2.1 i.2.2).signedError := by
  intro ω βLevel Q ρ
  rw [s.mode_error_eq_sum_medium_discrepancies hN hwidth hU hCaps Q]
  have howner (C : Block) :
      (∑ q ∈ Q, (ρ q : ℂ) * (s.ownerAtom C).discrepancy q) =
        Complex.ofReal ((-1 : ℝ) ^ r) *
          ∑ i ∈ computedWIndices (s.ownerAtom C) n s.N m r eta βLevel key,
            (withComputedWFactors (s.ownerAtom C) n s.N m r eta ω βLevel
              key i.1 i.2.1 i.2.2).signedError :=
    whole_cell_owner_discrepancy_eq_dyadic (by omega) heta hnu heps he key h hω _
  simp_rw [howner, ← mul_sum, mul_assoc]

private theorem labelEndpoint_le_pow {N m : ℕ} (hN : 1 ≤ N)
    (word : List (Fin (m + 1))) : labelEndpoint N m word ≤ (N : ℝ) ^ word.length := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  induction word with
  | nil => simp [labelEndpoint]
  | cons i word ih =>
      have hu : labelUpper N m i ≤ (N : ℝ) := by
        have he := logPrimeMeshPoint_mono (by norm_num : (0 : ℝ) ≤ 1) m
          (show i.val + 1 ≤ m + 1 by omega)
        rw [logPrimeMeshPoint_last] at he
        simpa only [labelUpper, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 he
      have hn : 0 ≤ labelEndpoint N m word := by
        exact List.prod_nonneg fun y hy => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
          exact Real.rpow_nonneg (Nat.cast_nonneg N) _
      calc
        _ = labelUpper N m i * labelEndpoint N m word := by simp [labelEndpoint]
        _ ≤ (N : ℝ) * (N : ℝ) ^ word.length :=
          mul_le_mul hu ih hn (Nat.cast_nonneg N)
        _ = _ := by simp [pow_succ, mul_comm]

private theorem card_indices_le {Q D : ℝ} {N : ℕ}
    (hN : 1 < (N : ℝ)) (hlog : 1 ≤ Real.log N) (hD : 0 ≤ D)
    (hQ : Q ≤ (N : ℝ) ^ D) :
    ((indices Q).card : ℝ) ≤ (D / Real.log 2 + 1) * Real.log N := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog₂ : (Nat.log2 ⌊Q⌋₊ : ℝ) ≤ D / Real.log 2 * Real.log N := by
    by_cases hfloor : ⌊Q⌋₊ = 0
    · simp only [hfloor, Nat.log2_zero, Nat.cast_zero]
      exact mul_nonneg (div_nonneg hD h2.le) (by linarith)
    · have hQ0 : 0 ≤ Q := by
        by_contra! hn
        exact hfloor (Nat.floor_of_nonpos hn.le)
      calc
        _ ≤ Real.logb 2 (⌊Q⌋₊ : ℝ) := Real.log2_le_logb _
        _ ≤ Real.logb 2 ((N : ℝ) ^ D) := Real.logb_le_logb_of_le (by norm_num)
          (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hfloor)) ((Nat.floor_le hQ0).trans hQ)
        _ = _ := by rw [Real.logb_rpow_eq_mul_logb_of_pos (zero_lt_one.trans hN), Real.logb]; ring
  simp only [indices, card_range, Nat.cast_add, Nat.cast_one]
  rw [add_mul, one_mul]
  exact add_le_add hlog₂ hlog

private theorem computedWIndices_card {n N m r R : ℕ} {eta : ℚ}
    (hN : 1 < (N : ℝ)) (hlog : 1 ≤ Real.log N) (hr : r ≤ R)
    (d : MediumAtom) (βLevel : ℝ) (key : Key n m r) :
    ((computedWIndices d n N m r eta βLevel key).card : ℝ) ≤
      (((R : ℝ) + 4 + max βLevel 0) / Real.log 2 + 1) ^ 3 * Real.log N ^ 3 := by
  let g := labelGroups n N m r eta (innerQuery d.scale d.U (zeta n eta)) key
  let D : ℝ := (R : ℝ) + 4 + max βLevel 0
  let c := D / Real.log 2 + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hc : 0 ≤ c := by
    dsimp [c]
    exact add_nonneg (div_nonneg hD (Real.log_nonneg (by norm_num))) zero_le_one
  have hNnat : 1 ≤ N := by exact_mod_cast hN.le
  have hlen : g.1.length + g.2.1.length + g.2.2.length = 4 + r := by
    simpa only [List.length_append, fullWord, List.length_ofFn] using
      (labelGroups_partition n N m r eta (innerQuery d.scale d.U (zeta n eta)) key).length_eq
  have hend (word : List (Fin (m + 1))) (hw : word.length ≤ 4 + R) :
      labelEndpoint N m word ≤ (N : ℝ) ^ ((R : ℝ) + 4) := by
    refine (labelEndpoint_le_pow hNnat word).trans ?_
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hN.le
    have hh : (word.length : ℝ) ≤ ((4 + R : ℕ) : ℝ) := by exact_mod_cast hw
    push_cast at hh
    linarith only [hh]
  have hbd (z : ℝ) (hz : z ≤ (N : ℝ) ^ ((R : ℝ) + 4)) :
      ((indices z).card : ℝ) ≤ c * Real.log N :=
    card_indices_le hN hlog hD (hz.trans (Real.rpow_le_rpow_of_exponent_le hN.le
      (le_add_of_nonneg_right (le_max_right _ _))))
  have h₁ := hbd _ (hend g.1 (by omega))
  have h₂ := hbd _ (hend g.2.1 (by omega))
  have h₃ : ((indices ((N : ℝ) ^ βLevel * labelEndpoint N m g.2.2)).card : ℝ) ≤ c * Real.log N := by
    apply card_indices_le hN hlog hD
    have hh := mul_le_mul_of_nonneg_left (hend g.2.2 (by omega))
      (Real.rpow_nonneg (Nat.cast_nonneg N) βLevel)
    refine hh.trans ?_
    rw [← Real.rpow_add (zero_lt_one.trans hN)]
    apply Real.rpow_le_rpow_of_exponent_le hN.le
    dsimp only [D]
    linarith only [le_max_left βLevel 0]
  change ((indices (labelEndpoint N m g.1) ×ˢ (indices (labelEndpoint N m g.2.1) ×ˢ
    indices ((N : ℝ) ^ βLevel * labelEndpoint N m g.2.2))).card : ℝ) ≤ c ^ 3 * Real.log N ^ 3
  simp only [card_product, Nat.cast_mul]
  calc
    _ ≤ (c * Real.log N) * ((c * Real.log N) * (c * Real.log N)) :=
      mul_le_mul h₁ (mul_le_mul h₂ h₃ (Nat.cast_nonneg _) (mul_nonneg hc (by linarith)))
        (by positivity) (mul_nonneg hc (by linarith))
    _ = _ := by ring


open ImbalancedChen.P3BActualMediumScale
open ImbalancedChen.Part3.M001.F041Drappeau20261203
open MeasureTheory Filter
open U1011OriginalSixteenPolicyBank U1011OriginalSixteenNearCapBoxProfiles

/-- The complete physical marked modulus sum of a retained W Medium mode
has arbitrary logarithmic saving with its original source restoring scalar. -/
theorem exists_whole_cell_medium_mode_log_saving
    (n R K : ℕ) (hK : 2 ≤ K) (eta : ℚ) (heta : 0 < eta)
    {nu eps : ℝ} (hnu : 0 < nu) (heps : 0 < eps) (he : eps < epsilonBudget n eta nu)
    {b trim width kap : ℝ} (hwidth : 0 < width)
    (hkap : 0 < kap) (hsmall : kap ≤ sigma n eta / 200)
    (htrim : 0 < trim + width) (hreserve : trim + width < kap / (4 * (1 + kap)))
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
    ∀ A : ℝ, 0 < A → ∃ D : ℝ, 0 < D ∧ ∃ N0 m0 : ℕ, ∀
    (s : Row K b trim width (zeta n eta)), N0 ≤ s.N →
    (1 : ℝ) < ((2 ^ s.k : ℕ) : ℝ) →
    (∀ p₀ p₁ : List ℕ, List.Forall₂ Owns s.pair.1 p₀ →
      List.Forall₂ Owns s.pair.2 p₁ → p₀.prod ≤ s.N ∧ p₁.prod ≤ s.N) →
    ∀ {m r : ℕ}, m0 ≤ m → r ≤ R → ∀ {M : Set (ℝ × ℝ)} (key : Key n m r),
    WholeCell eta (nu * eps ^ 2) M key.1 key.2.1 key.2.2 →
    nu * eps ^ 2 ≤ cellZeta n eta key.1 →
    U1011OriginalSixteenStaticNativeCompiler.boxPolicy
      (U1011OriginalFifteenNativeGridCells.gridBox n key.1) = wPolicy →
    nu * eps ≤ (delta wPolicy (U1011OriginalFifteenNativeGridCells.gridBox n key.1) eta : ℝ) / 4 →
    let ω := nu * eps ^ 2
    let βLevel := nu * eps
    let Q := wholeCellModuli s.N eta ω key.1 key.2.1 key.2.2
    let ρ := jointPresievedSigma n s.N eta ((s.N : ℝ) ^ ω)
      ((s.N : ℝ) ^ βLevel) (nativeMask M s.N)
    ‖finiteProductSignedError (widenedCarrier width s.N) Q s.N (fun q => (ρ q : ℂ))
      (modeBlockMass K s.N s.j s.order s.pair s.xi)‖ ≤
        ‖s.modeScalar‖ * (D * s.N / Real.log s.N ^ A) := by
  intro A hA
  obtain ⟨Nw, m0, hsave⟩ := exists_actual_computed_W_medium_signed_saving n R K hK eta heta
    (b := b) hwidth hkap hsmall htrim hreserve J₀ hJ t khol RM RH lambda RE hClassical
  obtain ⟨B, hB, x0, hx0, hbound⟩ := hsave (A + 3) (by positivity)
  have hgap : 1 / (1 + kap) < 1 - trim - width := by
    have hmul := (lt_div_iff₀ (by positivity : 0 < 4 * (1 + kap))).mp hreserve
    apply (div_lt_iff₀ (by positivity : 0 < 1 + kap)).2
    nlinarith only [hmul, hkap]
  obtain ⟨Nm, hmove⟩ := Filter.eventually_atTop.mp
    (eventually_actual_medium_moving_residue K (b := b) hwidth hkap hgap)
  let N0 := max 2 (max Nw (max Nm (max ⌈x0 ^ (1 + kap)⌉₊ ⌈Real.exp 1⌉₊)))
  let C : ℝ := 2048 * Real.exp width
  let c : ℝ := ((R : ℝ) + 4 + max (nu * eps) 0) / Real.log 2 + 1
  have hc : 0 < c := by
    dsimp [c]
    exact add_pos_of_nonneg_of_pos (div_nonneg (by positivity) (Real.log_nonneg (by norm_num))) zero_lt_one
  let B' : ℝ := B * C * (1 + kap) ^ (A + 3)
  have hB' : 0 < B' := by dsimp [B', C]; positivity
  refine ⟨13 * c ^ 3 * B', by positivity, N0, m0, ?_⟩
  intro s hs hU hCaps m r hm hr M key hcell hω hW hβ ω βLevel Q ρ
  have hwN : Nw ≤ s.N := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have hmN : Nm ≤ s.N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hs))
  have hN2 : 2 ≤ s.N := (le_max_left _ _).trans hs
  have hN : 1 < (s.N : ℝ) := by exact_mod_cast (show 1 < s.N by omega)
  have hceil : ⌈x0 ^ (1 + kap)⌉₊ ≤ s.N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hs)))
  have hlogN : 1 ≤ Real.log s.N := by
    have hceil' : ⌈Real.exp 1⌉₊ ≤ s.N :=
      (le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hs)))
    have hexp := (Nat.le_ceil (Real.exp 1)).trans (Nat.cast_le.mpr hceil')
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
  have hone (owner : Block) (ho : owner ∈ s.ownerBank) (i : ℕ × ℕ × ℕ) :
      ‖(withComputedWFactors (s.ownerAtom owner) n s.N m r eta ω βLevel
        key i.1 i.2.1 i.2.2).signedError‖ ≤ B' * s.N / Real.log s.N ^ (A + 3) := by
    obtain ⟨v, hNv, hv⟩ := s.ownerAtom_in_family ho
    let d := withComputedWFactors v.atom n v.N m r eta ω βLevel key i.1 i.2.1 i.2.2
    have heq : withComputedWFactors (s.ownerAtom owner) n s.N m r eta ω βLevel key i.1 i.2.1 i.2.2 = d := by
      dsimp only [d]
      rw [hNv, hv]
    rw [heq]
    by_cases h₁ : ∃ q, d.gamma1 q ≠ 0
    · by_cases h₂ : ∃ q, d.gamma2 q ≠ 0
      · by_cases h₃ : ∃ q, d.gamma3 q ≠ 0
        · let row : ComputedWMediumRow n R K eta b trim width :=
            ⟨v, m, r, hr, ω, βLevel, M, key, hcell, hω, hW, hβ,
              i.1, i.2.1, i.2.2, h₁, h₂, h₃⟩
          have hmoving := hmove v.N (hNv.symm ▸ hmN) v.j v.order v.pair v.witness v.occupied
            v.i v.owner v.ps v.owns v.owner_owns
          dsimp only at hmoving
          rw [← v.atom_scale] at hmoving
          have hscaleN : (s.N : ℝ) ≤ d.scale ^ (1 + kap) := by
            change (s.N : ℝ) ≤ v.atom.scale ^ (1 + kap)
            rw [← hNv]
            exact hmoving.2.2
          have hx1 : 1 < d.scale :=
            (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans hmoving.1
          have hx₀ : x0 ≤ d.scale := by
            apply (Real.rpow_le_rpow_iff (zero_lt_one.trans hx0).le (zero_lt_one.trans hx1).le (by positivity : 0 < 1 + kap)).mp
            exact ((Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)).trans hscaleN
          have hd := hbound ⟨row, hNv.symm ▸ hwN, hm⟩ hx₀
          have hupper := occupied_medium_owner_scale_bounds K v.N (hNv.symm ▸ hN2) hwidth
            v.j v.order v.pair v.witness v.occupied v.i v.owner v.ps v.owns v.owner_owns
          have hscaleUpper : d.scale ≤ C * s.N := by
            change v.atom.scale ≤ _
            rw [v.atom_scale, ← hNv]
            exact hupper.2.2.2.1
          have hlogx : 0 < Real.log d.scale := Real.log_pos hx1
          have hlogs : Real.log s.N ≤ (1 + kap) * Real.log d.scale := by
            have hl := Real.log_le_log (zero_lt_one.trans hN) hscaleN
            rwa [Real.log_rpow (zero_lt_one.trans hx1)] at hl
          have hpows := Real.rpow_le_rpow (by linarith : 0 ≤ Real.log s.N) hlogs
            (by positivity : 0 ≤ A + 3)
          rw [Real.mul_rpow (by positivity : 0 ≤ 1 + kap) hlogx.le] at hpows
          calc
            _ ≤ B * d.scale / Real.log d.scale ^ (A + 3) := hd
            _ ≤ B * (C * s.N) / Real.log d.scale ^ (A + 3) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hscaleUpper hB.le) (by positivity)
            _ = B' * s.N / ((1 + kap) ^ (A + 3) * Real.log d.scale ^ (A + 3)) := by
              dsimp [B']
              rw [← mul_div_mul_left _ _ (Real.rpow_pos_of_pos (by positivity : 0 < 1 + kap) _).ne']
              ring
            _ ≤ _ := div_le_div_of_nonneg_left (by positivity)
              (Real.rpow_pos_of_pos (by linarith : 0 < Real.log s.N) _) hpows
        · push Not at h₃
          simpa only [MediumAtom.signedError, h₃, mul_zero, zero_mul, sum_const_zero, norm_zero]
            using (by positivity : 0 ≤ B' * s.N / Real.log s.N ^ (A + 3))
      · push Not at h₂
        simpa only [MediumAtom.signedError, h₂, mul_zero, zero_mul, sum_const_zero, norm_zero]
          using (by positivity : 0 ≤ B' * s.N / Real.log s.N ^ (A + 3))
    · push Not at h₁
      simpa only [MediumAtom.signedError, h₁, mul_zero, zero_mul, sum_const_zero, norm_zero]
        using (by positivity : 0 ≤ B' * s.N / Real.log s.N ^ (A + 3))
  have hOwner (owner : Block) (ho : owner ∈ s.ownerBank) :
      ‖∑ i ∈ computedWIndices (s.ownerAtom owner) n s.N m r eta βLevel key,
        (withComputedWFactors (s.ownerAtom owner) n s.N m r eta ω βLevel key i.1 i.2.1 i.2.2).signedError‖
        ≤ c ^ 3 * (B' * s.N / Real.log s.N ^ A) := by
    let I := computedWIndices (s.ownerAtom owner) n s.N m r eta βLevel key
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ ∈ I, B' * s.N / Real.log s.N ^ (A + 3) :=
        sum_le_sum fun i _ => hone owner ho i
      _ = (I.card : ℝ) * (B' * s.N / Real.log s.N ^ (A + 3)) := by simp
      _ ≤ (c ^ 3 * Real.log s.N ^ 3) * (B' * s.N / Real.log s.N ^ (A + 3)) :=
        mul_le_mul_of_nonneg_right (computedWIndices_card hN hlogN hr _ βLevel key) (by positivity)
      _ = _ := by
        rw [Real.rpow_add (by linarith : 0 < Real.log s.N), Real.rpow_ofNat]
        field_simp
  rw [whole_cell_medium_mode_eq_dyadic heta hnu heps he hwidth s hN2 hU hCaps key hcell hω]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_neg, abs_one,
    one_pow, mul_one]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ s.ownerBank, c ^ 3 * (B' * s.N / Real.log s.N ^ A) :=
      sum_le_sum fun owner ho => hOwner owner ho
    _ = (s.ownerBank.card : ℝ) * (c ^ 3 * (B' * s.N / Real.log s.N ^ A)) := by simp
    _ ≤ 13 * (c ^ 3 * (B' * s.N / Real.log s.N ^ A)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast s.ownerBank_card) (by positivity)
    _ = _ := by ring

end
end ImbalancedChen.P5Z.ActualComputedWLocalScale

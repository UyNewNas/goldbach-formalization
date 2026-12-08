import ImbalancedChen.P5OriginalWRealEndpointCapacities
import ImbalancedChen.P5SelectedRealWholeAtomGroups
import ImbalancedChen.P5ZU1011OriginalW16FactorMonomials

namespace ImbalancedChen.P5Z.OriginalWWholeAtomGroups
open U11Integral U1011OriginalSixteenPolicyBank
open U1011OriginalSixteenPolicyBank.BoxCertificates U1011OriginalSixteenNearCapBoxProfiles
open OriginalNearCapRealEndpointGeometry OriginalWRealEndpointCapacities
open SelectedRealEndpointSupport SelectedRealWholeAtomGroups
open Part3.ActualWThreeCapacityRun Part3.ActualWResidualCompletion
open U1011OriginalW16FactorMonomials
open PresievedRoughSlotAffineGates
open MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
noncomputable section

def seed (r : ℕ) : List (Fin 4 ⊕ Fin r) := [Sum.inl 0, Sum.inl 1]

def input (r : ℕ) : List (Fin 4 ⊕ Fin r) :=
  Sum.inl 2 :: Sum.inl 3 :: (List.finRange r).map Sum.inr

def initial {r : ℕ} (N : ℕ) (u : LogFour) (v : Fin r → ℝ) (A : ℝ) :
    Bins (Fin 4 ⊕ Fin r) :=
  if weight N u v (Sum.inl 1) ≤ A then
    ⟨[Sum.inl 1], [Sum.inl 0], []⟩
  else ⟨[], [Sum.inl 0], [Sum.inl 1]⟩

def groups {r : ℕ} (N : ℕ) (B : Box) (eta : ℚ)
    (u : LogFour) (v : Fin r → ℝ) (A : ℝ) : Bins (Fin 4 ⊕ Fin r) :=
  complete (weight N u v) A (middleCapacity B eta N) (rightCapacity B eta N A)
    (initial N u v A) (input r)

/-- W16: the original W run on fixed upper endpoints, not a separate run on each prime tuple. -/
theorem actual_W_whole_atom_monomials {r N : ℕ} (hN : 1 < N)
    (B : Box) (eta : ℚ) (hv : B.Valid) (hw : 0 < B.lo 3)
    (hc : wholeBoxEligibleTest wPolicy B = true) (heta : 0 < eta)
    (u : LogFour) (hlo : ∀ i, (B.lo i : ℝ) ≤ u i)
    (hhi : ∀ i, u i ≤ (B.hi i : ℝ) + endpointPadding wPolicy B eta)
    (hu2 : 0 ≤ u 2) (hu10 : u 1 ≤ u 0) (hu32 : u 3 ≤ u 2)
    (v : Fin r → ℝ) (hv0 : ∀ i, 0 ≤ v i) (hvanti : Antitone v)
    (hvlate : ∀ i, v i ≤ u 2)
    (roughWidth : ℝ) (hrw : roughWidth ≤ (delta wPolicy B eta : ℝ))
    (hcubes : ∀ i : Fin r, Even i.val → cube v i < (physicalResidual wPolicy B eta : ℝ) + roughWidth)
    (A : ℝ) (hA : 1 ≤ A) (hAupper : A ≤ (N : ℝ) ^ (1 / 3 : ℝ)) :
    let w := weight N u v
    let out := groups N B eta u v A
    let a := wp w out.left
    let b := wp w out.middle
    let c := wp w out.right
    let d := (delta wPolicy B eta : ℝ)
    Trace (initial N u v A) (input r) out ∧
    total w out = wp w (wholeLabels r) ∧
    0 < a ∧ 0 < b ∧ 0 < c ∧ a ≤ A ∧
    A ^ 2 * b * c ^ 2 ≤ (N : ℝ) ^ (1 - 4 * d) ∧
    (N : ℝ) ^ (7 / 32 : ℝ) * A * a * b ^ 5 * c ^ 2 ≤ (N : ℝ) ^ (2 - 4 * d) ∧
    (A * c / b) ^ (7 / 16 : ℝ) * A * a * b ^ 5 * c ^ 2 ≤
      (N : ℝ) ^ (2 - 39 * d / 8) := by
  dsimp only
  let w := weight N u v
  let m := middleCapacity B eta N
  let C := rightCapacity B eta N A
  let D := runCapacity B eta N
  let d := (delta wPolicy B eta : ℝ)
  let nu' := (nu wPolicy B eta : ℝ)
  have hn : 1 < (N : ℝ) := by exact_mod_cast hN
  have hn0 : 0 < (N : ℝ) := by linarith
  have hAp : 0 < A := by linarith
  have hd : 0 < d := by
    change (0 : ℝ) < (delta wPolicy B eta : ℝ)
    exact Rat.cast_pos.mpr (rational_parameters wPolicy B eta hv hw hc heta).2.2.1
  have hpos (i : Fin 4 ⊕ Fin r) : 0 < w i := Real.rpow_pos_of_pos hn0 _
  obtain ⟨hm, hC, hprod, h0, h1, hlate⟩ :=
    actual_W_real_capacity_inputs hN B eta hv hw hc heta u hlo hhi hu2 hu10 A hA hAupper
      (kappa := 0) (by norm_num) (by linarith)
  have hnu : nu' ≤ 153 / 256 := by
    exact (W_endpoint_initialization B eta hv hw hc heta u hlo hhi hu2 hu10
      (kappa := 0) (by norm_num) (by linarith)).1
  have h0' : w (Sum.inl 0) ≤ m := h0
  have h1' : w (Sum.inl 1) ^ 2 ≤ A * C := h1
  have hi : Bounded w A m C (initial N u v A) := by
    unfold initial
    split
    next ht => simpa [Bounded, wp, w, weight, exponent] using
      And.intro ht (And.intro h0' hC)
    next ht =>
      have h1C : w (Sum.inl 1) ≤ C := by
        by_contra! hbad
        have hlt : A < w (Sum.inl 1) := lt_of_not_ge ht
        have hh := mul_lt_mul hlt hbad.le (by linarith : 0 < C)
          (le_of_lt (hpos (Sum.inl 1)))
        nlinarith
      simpa [Bounded, wp] using And.intro hA (And.intro h0' h1C)
  have hip : Positive w (initial N u v A) := by
    unfold initial
    split <;> simp [Positive, wp, hpos]
  have hs : total w (initial N u v A) = wp w (seed r) := by
    unfold initial
    split <;> simp [total, wp, seed, mul_comm]
  obtain ⟨_, hpadded, hbudget, _⟩ :=
    actual_padded_endpoint_reserves wPolicy B eta hv hw hc heta u hlo hhi hrw
  have hf (j : Fin 4) : fullSquare j u ≤ nu' - 2*d := by
    have := hpadded j
    linarith
  have hsel (j : Fin 4) (_ : ¬ Selected wPolicy j) :
      selectedSquare wPolicy j u ≤ nu' - 2*d := by
    simpa [selectedSquare, selectedMass, Selected, wPolicy, fullSquare] using hf j
  have hbgt : (∑ i, u i) + ((physicalResidual wPolicy B eta : ℝ) + roughWidth) ≤ nu' - 2*d := by
    linarith
  have hfull : PrefixSquareBound w D (seed r ++ input r) := by
    have hh := (original_endpoint_append_support hN wPolicy u v (nu' - 2*d)
      ((physicalResidual wPolicy B eta : ℝ) + roughWidth) hf hsel hv0 hvanti hcubes hbgt).1
    change PrefixSquareBound (fun i => (N : ℝ) ^ exponent u v i) ((N : ℝ) ^ (nu' - 2*d)) (wholeLabels r)
    exact hh
  have hslots : ∀ q ∈ input r, 0 < w q ∧ w q ≤ (N : ℝ) ^ u 2 := by
    intro q hq
    refine ⟨hpos q, ?_⟩
    simp only [input, List.mem_cons, List.mem_map] at hq
    rcases hq with hq | hq | ⟨i, _, hq⟩
    · subst q
      exact le_rfl
    · subst q
      exact Real.rpow_le_rpow_of_exponent_le hn.le hu32
    · subst q
      exact Real.rpow_le_rpow_of_exponent_le hn.le (hvlate i)
  obtain ⟨ht, hp, hcases⟩ :=
    complete_correct w hAp hi hip hslots hs hfull
  have hpp := trace_positive w ht hip (fun q _ => hpos q)
  let out := groups N B eta u v A
  change Trace (initial N u v A) (input r) out ∧
    total w out = wp w (wholeLabels r) ∧
    0 < wp w out.left ∧ 0 < wp w out.middle ∧ 0 < wp w out.right ∧
    wp w out.left ≤ A ∧ _ 
  change Trace (initial N u v A) (input r) out at ht
  change total w out = wp w (seed r ++ input r) at hp
  change Positive w out at hpp
  have hword : seed r ++ input r = wholeLabels r := by rfl
  refine ⟨ht, hp.trans (congrArg (wp w) hword), hpp.1, hpp.2.1, hpp.2.2, ?_⟩
  rcases hcases with hsuc | ⟨hlow, hhigh, ha, hright⟩
  · change Bounded w A m C out at hsuc
    exact ⟨hsuc.1, W_success_monomials hn hAp hpp.1 hpp.2.1 hpp.2.2 hnu
      hsuc.1 hsuc.2.1 hsuc.2.2⟩
  · change m < wp w out.middle at hlow
    change wp w out.middle ≤ m * (N : ℝ) ^ u 2 at hhigh
    change wp w out.left ≤ A at ha
    change wp w out.right ≤ D / (A * wp w out.middle) at hright
    have hbu : wp w out.middle ≤ (N : ℝ) ^ actualSelectedSubproductUpper 1 nu' := by
      apply hhigh.trans
      have hh := hlate (u 2) le_rfl
      simp only [mul_zero, add_zero] at hh
      exact hh.trans (Real.rpow_le_rpow_of_exponent_le hn.le (sub_le_self _ hd.le))
    have hcap : A * wp w out.middle * wp w out.right ≤ (N : ℝ) ^ (nu' - 2*d) := by
      have hh := (le_div_iff₀ (mul_pos hAp hpp.2.1)).mp hright
      change _ ≤ (N : ℝ) ^ (nu' - 2*d) at hh
      nlinarith only [hh]
    refine ⟨ha, ?_⟩
    simpa only [mul_one] using
      (selectedPair_monomials (α := (1:ℝ)) hn hAp hpp.1 hpp.2.1 hpp.2.2 hcap hlow.le hbu ha)
end
end ImbalancedChen.P5Z.OriginalWWholeAtomGroups

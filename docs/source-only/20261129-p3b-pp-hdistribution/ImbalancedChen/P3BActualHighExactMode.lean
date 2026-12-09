import ImbalancedChen.P3BActualHighExactProduct
namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Filter Part3 Part3.M001
open scoped BigOperators Topology
open P3BActualMediumFamily P3BActualTaggedHighRank P3BActualTaggedGroupTensor
open P3BActualTaggedRegularMedium P3BActualTaggedRegularSum P3BActualTaggedUnitSlots
open P4AUpperTaggedParityCompiler («universe» label)
open P5Z.ActualCompactWeightedSlots P5Z.ActualComputedWLocalScale
open private ownerError_le_active_pool from ImbalancedChen.P3BActualTaggedLowConductor
open private conductor_log_power_le conductor_log_payment from ImbalancedChen.P3BActualTaggedConductorBudget

/-- The exact-product part of the original above-cutoff sum, with all
original signed cell weights and physical eligibility predicates unchanged. -/
def modeHighExactAbove {K : ℕ} {b trim width ζ : ℝ} (R D : ℕ)
    (s : Row K b trim width ζ) (cap : ℕ) (w z tau L : ℝ)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) : ℂ :=
  s.modeScalar * ∑ owner ∈ s.ownerBank,
    let d := s.ownerAtom owner
    ∑ key ∈ highCells keep tag s.N cap w z tau \
        physicalEligibleCells s.N cap w z tau L ζ d keep tag,
      ∑ a ∈ actualSmallRosserSupport s.N cap w,
        ∑ q ∈ «universe» s.N cap w z with label tag s.N tau q = key,
          signedSmall s.N cap w L (word key).length a *
            (if (s.N : ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧
              ∀ j, ¬unitSlotLegal s.N ζ d j (a*q)
              then (if D < a*q then highExactProduct R s.N (a*q) d else 0) else 0)

def modeHighOffProductAbove {K : ℕ} {b trim width ζ : ℝ} (R D : ℕ)
    (s : Row K b trim width ζ) (cap : ℕ) (w z tau L : ℝ)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) : ℂ :=
  modeHighRemainderAbove R D s cap w z tau L keep tag -
    modeHighExactAbove R D s cap w z tau L keep tag

theorem eventually_modeHighExactAbove_logAccuracy
    (P K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ : ℝ}
    (hwidth : 0 < width) (hζ : 0 < ζ) (hκ : 0 < κ)
    (hgap : 1/(1+κ) < 1-trim-width) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (s : Row K b trim width ζ), s.N = N →
      ∀ (R D cap : ℕ) (w z tau L : ℝ) (keep : List ℕ → Bool) (tag : ℕ → List Bool),
      (∀ q ∈ P4AUpperTaggedBetaAttachment.support N cap w z,
        P4AUpperTaggedBetaAttachment.rho keep tag N cap w z tau L q ≠ 0 →
        (q:ℝ) ≤ (N:ℝ)^(3/5:ℝ)) →
      ‖modeHighExactAbove R D s cap w z tau L keep tag‖ ≤
        C*(N:ℝ)/Real.log (N:ℝ)^P := by
  obtain ⟨N₀,_,hSrc⟩ := exists_actual_medium_family_nonmodulus_licences K hK
    (b := b) hwidth hκ hζ hgap
  obtain ⟨C,hC,hdiv⟩ := divisor_pow_subpower 12 (show 0 < (1/5:ℝ) by norm_num)
  refine ⟨36*13*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop (2:ℕ),
    eventually_one_le_nat_log,
    conductor_log_power_le (P+2) (show 0 < (1/5:ℝ) by norm_num)] with N hN₀ hN hl1 hpow
  intro s hs R D cap w z tau L keep tag hCap
  let l := Real.log (N:ℝ)
  let Q := P4AUpperTaggedBetaAttachment.support N cap w z
  let ρ := P4AUpperTaggedBetaAttachment.rho keep tag N cap w z tau L
  let S := Q.filter (fun q => ρ q ≠ 0)
  have hl : 0 < l := zero_lt_one.trans_le hl1
  have hNpos : 0 < N := by omega
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hNpos
  have hS : S ⊆ Icc 1 ⌊(N:ℝ)^(3/5:ℝ)⌋₊ := by
    intro q hq
    obtain ⟨hqQ,hρ⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero
      (P4AUpperTaggedBetaAttachment.support_squarefree N cap w z hqQ).ne_zero,
      Nat.le_floor (hCap q hqQ hρ)⟩
  have hcard : (S.card:ℝ) ≤ (N:ℝ)^(3/5:ℝ) := by
    have h := card_le_card hS
    rw [Nat.card_Icc] at h
    simp only [Nat.add_sub_cancel] at h
    exact (show (S.card:ℝ) ≤ (⌊(N:ℝ)^(3/5:ℝ)⌋₊:ℝ) by exact_mod_cast h).trans
      (Nat.floor_le (by positivity))
  have hOwner (owner) (ho : owner ∈ s.ownerBank) :
      (∑ q ∈ S, ‖if D < q then highExactProduct R N q (s.ownerAtom owner) else 0‖) ≤
        C*(N:ℝ)^(4/5:ℝ) := by
    obtain ⟨u,huN,hu⟩ := s.ownerAtom_in_family ho
    have huN' := huN.trans hs
    let i : {s : Row K b trim width ζ // N₀ ≤ s.N} := ⟨u,huN'.symm ▸ hN₀⟩
    obtain ⟨_,_,_,_,_,_,_,hAlpha,_,hBeta⟩ := hSrc i
    change ∀ n ∈ u.atom.alphaCarrier, ‖u.atom.alpha n‖ ≤ 1 at hAlpha
    change ∀ m ∈ u.atom.betaCarrier, ‖u.atom.beta m‖ ≤ (m.divisors.card:ℝ)^11 at hBeta
    rw [hu] at hAlpha hBeta
    calc
      _ ≤ ∑ _q ∈ S, C*(N:ℝ)^(1/5:ℝ) := by
        apply sum_le_sum
        intro q hq
        split_ifs
        · exact (highExactProduct_norm_le R N q _ hNpos
            (mem_Icc.mp (hS hq)).1 hAlpha hBeta).trans (hdiv N hNpos)
        · simpa using (show 0 ≤ C*(N:ℝ)^(1/5:ℝ) by positivity)
      _ = (S.card:ℝ)*(C*(N:ℝ)^(1/5:ℝ)) := by simp
      _ ≤ (N:ℝ)^(3/5:ℝ)*(C*(N:ℝ)^(1/5:ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by rw [← mul_left_comm C, ← Real.rpow_add hNr]; ring_nf
  have hPool :
      ‖modeHighExactAbove R D s cap w z tau L keep tag‖ ≤
        ‖s.modeScalar‖ * (13*(C*(N:ℝ)^(4/5:ℝ))) := by
    unfold modeHighExactAbove
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ owner ∈ s.ownerBank, C*(N:ℝ)^(4/5:ℝ) := by
        apply sum_le_sum
        intro owner ho
        rw [hs]
        exact (ownerError_le_active_pool N cap w z tau L ζ (s.ownerAtom owner)
          keep tag (fun q => if D < q then highExactProduct R N q (s.ownerAtom owner) else 0)).trans
            (hOwner owner ho)
      _ = (s.ownerBank.card:ℝ)*(C*(N:ℝ)^(4/5:ℝ)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast s.ownerBank_card) (by positivity)
  have hsc := modeScalar_norm_le_log_sq s (hs.symm ▸ hN) (hs.symm ▸ hl1)
  rw [hs] at hsc
  calc
    _ ≤ (36*l^2)*(13*(C*(N:ℝ)^(4/5:ℝ))) :=
      hPool.trans (mul_le_mul_of_nonneg_right hsc (by positivity))
    _ = (36*13*C)*(l^2*(N:ℝ)^(1-1/5:ℝ)) := by ring_nf
    _ ≤ _ := by
      have h := conductor_log_payment P 2 (N:ℝ) (1/5) hNr hl hpow
      exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 36*13*C)).trans_eq (by ring)
end
end ImbalancedChen.P3BActualTaggedSmoothRemainder

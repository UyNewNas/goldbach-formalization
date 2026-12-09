import ImbalancedChen.P3BActualHighNearProduct

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Filter Part3 Part3.M001 AnalyticNumberTheory.LargeSieve
open scoped BigOperators Topology
open P3BActualMediumFamily P3BActualTaggedHighRank P3BActualTaggedGroupTensor
open P3BActualTaggedRegularMedium P3BActualTaggedRegularSum P3BActualTaggedUnitSlots
open P4AUpperTaggedParityCompiler («universe» label)
open P5Z.ActualCompactWeightedSlots P5Z.ActualComputedWLocalScale
open private ownerError_le_active_pool from ImbalancedChen.P3BActualTaggedLowConductor
open private conductor_log_power_le conductor_log_payment from ImbalancedChen.P3BActualTaggedConductorBudget

def nearWidth (N : ℕ) : ℕ := ⌊(N:ℝ)^(9/10:ℝ)⌋₊

/-- Literal near-product slice of the remaining original Above sum. -/
def modeHighNearAbove {K : ℕ} {b trim width ζ : ℝ} (R D : ℕ)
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
              then (if D < a*q then highNearProduct R s.N (a*q) (nearWidth s.N) d else 0) else 0)

def modeHighFarProductAbove {K : ℕ} {b trim width ζ : ℝ} (R D : ℕ)
    (s : Row K b trim width ζ) (cap : ℕ) (w z tau L : ℝ)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) : ℂ :=
  modeHighOffProductAbove R D s cap w z tau L keep tag -
    modeHighNearAbove R D s cap w z tau L keep tag

private theorem nearWidth_lt (N : ℕ) (hN : 2 ≤ N) : nearWidth N < N := by
  have hNr : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have h := Real.rpow_lt_rpow_of_exponent_lt hNr (show (9/10:ℝ) < 1 by norm_num)
  rw [Real.rpow_one] at h
  exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(9/10:ℝ))).trans_lt h

private theorem nearProductSet_card_le (N : ℕ) (hN : 2 ≤ N) :
    ((nearProductSet N (nearWidth N)).card : ℝ) ≤ 3*(N:ℝ)^(9/10:ℝ) := by
  let W := nearWidth N
  have hw := nearWidth_lt N hN
  have hc : (nearProductSet N W).card ≤ 2*W+1 := by
    unfold nearProductSet
    have h := card_le_card (erase_subset N (Icc (N-W) (N+W)))
    rw [Nat.card_Icc] at h
    omega
  have hwr : (W:ℝ) ≤ (N:ℝ)^(9/10:ℝ) := Nat.floor_le (by positivity)
  have hp : 1 ≤ (N:ℝ)^(9/10:ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
  have hc' : ((nearProductSet N W).card:ℝ) ≤ 2*(W:ℝ)+1 := by exact_mod_cast hc
  linarith

/-- Near nonzero differences can be paid uniformly with the original
active modulus cap, without a new spectral or arithmetic input. -/
theorem eventually_modeHighNearAbove_logAccuracy
    (P K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ : ℝ}
    (hwidth : 0 < width) (hζ : 0 < ζ) (hκ : 0 < κ)
    (hgap : 1/(1+κ) < 1-trim-width) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (s : Row K b trim width ζ), s.N = N →
      ∀ (R D cap : ℕ) (w z tau L : ℝ) (keep : List ℕ → Bool) (tag : ℕ → List Bool),
      1 ≤ R →
      (∀ q ∈ P4AUpperTaggedBetaAttachment.support N cap w z,
        P4AUpperTaggedBetaAttachment.rho keep tag N cap w z tau L q ≠ 0 →
        (q:ℝ) ≤ (N:ℝ)^(3/5:ℝ)) →
      ‖modeHighNearAbove R D s cap w z tau L keep tag‖ ≤
        C*(N:ℝ)/Real.log (N:ℝ)^P := by
  obtain ⟨N₀,_,hSrc⟩ := exists_actual_medium_family_nonmodulus_licences K hK
    (b := b) hwidth hκ hζ hgap
  obtain ⟨C,hC,hdiv⟩ := divisor_pow_subpower 12 (show 0 < (1/100:ℝ) by norm_num)
  obtain ⟨B,hB,hdivB⟩ := divisor_pow_subpower 1 (show 0 < (1/100:ℝ) by norm_num)
  refine ⟨36*13*(96*C*B),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop (2:ℕ),
    eventually_one_le_nat_log,
    conductor_log_power_le (P+6) (show 0 < (2/25:ℝ) by norm_num)] with N hN₀ hN hl1 hpow
  intro s hs R D cap w z tau L keep tag hR hCap
  let l := Real.log (N:ℝ)
  let W := nearWidth N
  let Q := ⌊(N:ℝ)^(3/5:ℝ)⌋₊
  let S := (P4AUpperTaggedBetaAttachment.support N cap w z).filter
    (fun q => P4AUpperTaggedBetaAttachment.rho keep tag N cap w z tau L q ≠ 0)
  have hl : 0 < l := zero_lt_one.trans_le hl1
  have hNr : 0 < (N:ℝ) := by positivity
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hW := nearWidth_lt N hN
  have hS : S ⊆ Icc 1 Q := by
    intro q hq
    obtain ⟨hqQ,hρ⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero
      (P4AUpperTaggedBetaAttachment.support_squarefree N cap w z hqQ).ne_zero,
      Nat.le_floor (hCap q hqQ hρ)⟩
  have hQN : Q ≤ N := by
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(3/5:ℝ))).trans
      (Real.rpow_le_self_of_one_le hN1 (by norm_num : (3/5:ℝ) ≤ 1))
  have hH : conductorHarmonicFactor Q ≤ 2*l := by
    by_cases hq : Q = 0
    · simp [hq, conductorHarmonicFactor]
      positivity
    · have hQr : (0:ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero hq
      have h := conductorHarmonicFactor_le Q
      have hh := Real.log_le_log hQr (show (Q:ℝ) ≤ (N:ℝ) by exact_mod_cast hQN)
      dsimp only [l] at *
      linarith
  have hH4 : conductorHarmonicFactor Q^4 ≤ 16*l^4 := by
    calc
      _ ≤ (2*l)^4 := pow_le_pow_left₀ (conductorHarmonicFactor_nonneg Q) hH 4
      _ = _ := by ring
  have hterm (x : ℕ) (hx : x ∈ nearProductSet N W) :
      (x.divisors.card:ℝ)^12 *
        ((((N:ℤ)-(x:ℤ)).natAbs.divisors.card:ℝ) * conductorHarmonicFactor Q^4) ≤
      (32*C*B)*(N:ℝ)^(2/100:ℝ)*l^4 := by
    obtain ⟨hne,hI⟩ := mem_erase.mp hx
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hI
    have hxpos : 0 < x := by omega
    have hxN : x ≤ 2*N := by omega
    have hgpos : 0 < ((N:ℤ)-(x:ℤ)).natAbs :=
      Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hne)))
    have hgN : ((N:ℤ)-(x:ℤ)).natAbs ≤ N := by omega
    have hxp : (x:ℝ)^(1/100:ℝ) ≤ 2*(N:ℝ)^(1/100:ℝ) := by
      calc
        _ ≤ (2*(N:ℝ))^(1/100:ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hxN) (by norm_num)
        _ = (2:ℝ)^(1/100:ℝ)*(N:ℝ)^(1/100:ℝ) := by rw [Real.mul_rpow (by norm_num) hNr.le]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
    have hgp : (((N:ℤ)-(x:ℤ)).natAbs:ℝ)^(1/100:ℝ) ≤ (N:ℝ)^(1/100:ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hgN) (by norm_num)
    have hdx : (x.divisors.card:ℝ)^12 ≤ C*(2*(N:ℝ)^(1/100:ℝ)) :=
      (hdiv x hxpos).trans (mul_le_mul_of_nonneg_left hxp hC.le)
    have hdg : (((N:ℤ)-(x:ℤ)).natAbs.divisors.card:ℝ) ≤ B*(N:ℝ)^(1/100:ℝ) := by
      simpa only [pow_one] using (hdivB _ hgpos).trans
        (mul_le_mul_of_nonneg_left hgp hB.le)
    calc
      _ ≤ (C*(2*(N:ℝ)^(1/100:ℝ)))*(B*(N:ℝ)^(1/100:ℝ)*(16*l^4)) :=
        mul_le_mul hdx (mul_le_mul hdg hH4 (by positivity) (by positivity))
          (by positivity) (by positivity)
      _ = _ := by
        rw [show (2/100:ℝ)=1/100+1/100 by ring,Real.rpow_add hNr]
        ring
  have hOwner (owner) (ho : owner ∈ s.ownerBank) :
      (∑ q ∈ S, ‖if D < q then highNearProduct R N q W (s.ownerAtom owner) else 0‖) ≤
        (96*C*B)*(N:ℝ)^(23/25:ℝ)*l^4 := by
    obtain ⟨u,huN,hu⟩ := s.ownerAtom_in_family ho
    have huN' := huN.trans hs
    let i : {s : Row K b trim width ζ // N₀ ≤ s.N} := ⟨u,huN'.symm ▸ hN₀⟩
    obtain ⟨_,_,_,_,_,_,_,hAlpha,_,hBeta⟩ := hSrc i
    change ∀ n ∈ u.atom.alphaCarrier, ‖u.atom.alpha n‖ ≤ 1 at hAlpha
    change ∀ m ∈ u.atom.betaCarrier, ‖u.atom.beta m‖ ≤ (m.divisors.card:ℝ)^11 at hBeta
    rw [hu] at hAlpha hBeta
    calc
      _ ≤ ∑ q ∈ S, ‖highNearProduct R N q W (s.ownerAtom owner)‖ := by
        apply sum_le_sum
        intro q _
        split_ifs <;> simp
      _ ≤ ∑ q ∈ Icc 1 Q, ‖highNearProduct R N q W (s.ownerAtom owner)‖ :=
        sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => norm_nonneg _)
      _ ≤ ∑ x ∈ nearProductSet N W,
          (x.divisors.card:ℝ)^12 *
          ((((N:ℤ)-(x:ℤ)).natAbs.divisors.card:ℝ) * conductorHarmonicFactor Q^4) :=
        highNearProduct_pool_le R N Q W _ hR hW hAlpha hBeta
      _ ≤ ∑ _x ∈ nearProductSet N W, (32*C*B)*(N:ℝ)^(2/100:ℝ)*l^4 :=
        sum_le_sum hterm
      _ = ((nearProductSet N W).card:ℝ)*((32*C*B)*(N:ℝ)^(2/100:ℝ)*l^4) := by simp
      _ ≤ (3*(N:ℝ)^(9/10:ℝ))*((32*C*B)*(N:ℝ)^(2/100:ℝ)*l^4) :=
        mul_le_mul_of_nonneg_right (nearProductSet_card_le N hN) (by positivity)
      _ = _ := by
        rw [show (23/25:ℝ)=9/10+2/100 by ring,Real.rpow_add hNr]
        ring
  have hPool :
      ‖modeHighNearAbove R D s cap w z tau L keep tag‖ ≤
        ‖s.modeScalar‖ * (13*((96*C*B)*(N:ℝ)^(23/25:ℝ)*l^4)) := by
    unfold modeHighNearAbove
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ owner ∈ s.ownerBank, (96*C*B)*(N:ℝ)^(23/25:ℝ)*l^4 := by
        apply sum_le_sum
        intro owner ho
        rw [hs]
        exact (ownerError_le_active_pool N cap w z tau L ζ (s.ownerAtom owner)
          keep tag (fun q => if D < q then highNearProduct R N q W (s.ownerAtom owner) else 0)).trans
            (hOwner owner ho)
      _ = (s.ownerBank.card:ℝ)*((96*C*B)*(N:ℝ)^(23/25:ℝ)*l^4) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast s.ownerBank_card) (by positivity)
  have hsc := modeScalar_norm_le_log_sq s (hs.symm ▸ hN) (hs.symm ▸ hl1)
  rw [hs] at hsc
  calc
    _ ≤ (36*l^2)*(13*((96*C*B)*(N:ℝ)^(23/25:ℝ)*l^4)) :=
      hPool.trans (mul_le_mul_of_nonneg_right hsc (by positivity))
    _ = (36*13*(96*C*B))*(l^6*(N:ℝ)^(1-2/25:ℝ)) := by
      rw [show (1-2/25:ℝ)=23/25 by ring]
      ring
    _ ≤ _ := by
      have h := conductor_log_payment P 6 (N:ℝ) (2/25) hNr hl hpow
      exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 36*13*(96*C*B))).trans_eq (by ring)
end
end ImbalancedChen.P3BActualTaggedSmoothRemainder

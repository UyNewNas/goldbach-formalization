import ImbalancedChen.P3BActualFarBetaTruncation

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

open private carrier_subset_positive from ImbalancedChen.P3BActualTaggedConductorEnergy

def farBetaThreshold (P N : ℕ) : ℝ := Real.log (N:ℝ)^(farBetaMomentExponent+6+P)

def modeHighFarHighBetaAbove {K : ℕ} {b trim width ζ : ℝ} (R D P : ℕ)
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
              then (if D < a*q then highFarBetaProduct R s.N (a*q) (nearWidth s.N) d (farBetaThreshold P s.N) else 0) else 0)

def modeHighFarLowBetaAbove {K : ℕ} {b trim width ζ : ℝ} (R D P : ℕ)
    (s : Row K b trim width ζ) (cap : ℕ) (w z tau L : ℝ)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) : ℂ :=
  modeHighFarProductAbove R D s cap w z tau L keep tag -
    modeHighFarHighBetaAbove R D P s cap w z tau L keep tag

set_option maxHeartbeats 1000000 in
theorem eventually_modeHighFarHighBetaAbove_logAccuracy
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
      ‖modeHighFarHighBetaAbove R D P s cap w z tau L keep tag‖ ≤
        C*(N:ℝ)/Real.log (N:ℝ)^P := by
  obtain ⟨N₀,_,hSrc⟩ := exists_actual_medium_family_nonmodulus_licences K hK
    (b := b) hwidth hκ hζ hgap
  let A := 8192*Real.exp width
  let B := A+1
  let C := 2+Real.log B
  let E := farBetaMomentExponent
  have hA : 1 ≤ A := by
    dsimp [A]
    have h := Real.one_le_exp_iff.mpr hwidth.le
    linarith
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hC : 0 < C := by
    dsimp [C]
    linarith [Real.log_nonneg hB]
  let G := 48*B*C^E
  have hG : 0 < G := by dsimp only [G]; positivity
  refine ⟨36*13*G,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop (2:ℕ),
    eventually_one_le_nat_log] with N hN₀ hN hl1
  intro s hs R D cap w z tau L keep tag hR hCap
  let l := Real.log (N:ℝ)
  let Y := ⌈A*(N:ℝ)⌉₊
  let Q := ⌊(N:ℝ)^(3/5:ℝ)⌋₊
  let S := (P4AUpperTaggedBetaAttachment.support N cap w z).filter
    (fun q => P4AUpperTaggedBetaAttachment.rho keep tag N cap w z tau L q ≠ 0)
  have hl : 0 < l := zero_lt_one.trans_le hl1
  have hNr : 0 < (N:ℝ) := by positivity
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNY : N ≤ Y := by
    exact_mod_cast (le_mul_of_one_le_left hNr.le hA).trans (Nat.le_ceil (A*(N:ℝ)))
  have hY : 1 ≤ Y := (by omega : 1 ≤ N).trans hNY
  have hYr : (0:ℝ) < Y := by exact_mod_cast hY
  have hYcap : (Y:ℝ) ≤ B*(N:ℝ) := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ A*(N:ℝ))
    change (Y:ℝ) < A*(N:ℝ)+1 at h
    dsimp only [B]
    linarith
  have hLog : 1+Real.log (Y:ℝ) ≤ C*l := by
    have h := Real.log_le_log hYr hYcap
    rw [Real.log_mul (by positivity : B ≠ 0) hNr.ne'] at h
    have hC' := Real.log_nonneg hB
    have hh := mul_le_mul_of_nonneg_left hl1 (show 0 ≤ 1+Real.log B by linarith)
    dsimp only [C,l] at *
    nlinarith only [h,hh,hl1]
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
    · simp [hq,conductorHarmonicFactor]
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
  have hLp : (1+Real.log (Y:ℝ))^E ≤ C^E*l^E := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith [Real.log_nonneg (show 1 ≤ (Y:ℝ) by exact_mod_cast hY)]) hLog E
  have hT : 0 < farBetaThreshold P N := by unfold farBetaThreshold; positivity
  have hOwner (owner) (ho : owner ∈ s.ownerBank) :
      (∑ q ∈ S, ‖if D < q then highFarBetaProduct R N q (nearWidth N)
          (s.ownerAtom owner) (farBetaThreshold P N) else 0‖) ≤
        G*(N:ℝ)/l^(P+2) := by
    obtain ⟨u,huN,hu⟩ := s.ownerAtom_in_family ho
    have huN' := huN.trans hs
    let i : {s : Row K b trim width ζ // N₀ ≤ s.N} := ⟨u,huN'.symm ▸ hN₀⟩
    obtain ⟨hU,hV,_,hscale,_,_,_,hAlpha,_,hBeta⟩ := hSrc i
    change 1 ≤ u.atom.U at hU
    change 1 ≤ u.atom.V at hV
    change (1/(2048*Real.exp width))*u.atom.scale ≤ (u.atom.residue.natAbs:ℝ) at hscale
    rw [u.atom_residue,Int.natAbs_natCast,huN'] at hscale
    have hscale' : 4*u.atom.scale ≤ A*(N:ℝ) := by
      have hh : u.atom.scale ≤ (N:ℝ)*(2048*Real.exp width) := by
        rw [one_div,inv_mul_eq_div] at hscale
        exact (div_le_iff₀ (by positivity : 0 < 2048*Real.exp width)).mp hscale
      dsimp only [A]
      linarith [mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4)]
    change ∀ n ∈ u.atom.alphaCarrier, ‖u.atom.alpha n‖ ≤ 1 at hAlpha
    change ∀ m ∈ u.atom.betaCarrier, ‖u.atom.beta m‖ ≤ (m.divisors.card:ℝ)^11 at hBeta
    have hprod : farProductSet u.atom N (nearWidth N) ⊆ Icc 1 Y := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
      obtain ⟨hn,hm⟩ := mem_product.mp hp
      have hn' := carrier_subset_positive u.atom.U hU (mem_filter.mp hn).1
      have hm' := carrier_subset_positive u.atom.V hV hm
      refine mem_Icc.mpr ⟨Nat.mul_pos (mem_Ioc.mp hn').1 (mem_Ioc.mp hm').1,?_⟩
      have hncap : (p.1:ℝ) ≤ 2*u.atom.U := (by exact_mod_cast (mem_Ioc.mp hn').2 : (p.1:ℝ) ≤ (⌊2*u.atom.U⌋₊:ℝ)).trans (Nat.floor_le (by positivity))
      have hmcap : (p.2:ℝ) ≤ 2*u.atom.V := (by exact_mod_cast (mem_Ioc.mp hm').2 : (p.2:ℝ) ≤ (⌊2*u.atom.V⌋₊:ℝ)).trans (Nat.floor_le (by positivity))
      have hh := mul_le_mul hncap hmcap (Nat.cast_nonneg p.2) (by positivity : 0 ≤ 2*u.atom.U)
      have hh' : ((p.1*p.2:ℕ):ℝ) ≤ 4*u.atom.scale := by
        rw [Nat.cast_mul]
        exact hh.trans_eq (by unfold MediumAtom.scale; ring)
      exact_mod_cast hh'.trans (hscale'.trans (Nat.le_ceil _))
    rw [hu] at hAlpha hBeta hprod
    calc
      _ ≤ ∑ q ∈ S, ‖highFarBetaProduct R N q (nearWidth N) (s.ownerAtom owner) (farBetaThreshold P N)‖ := by
        apply sum_le_sum
        intro q _
        split_ifs <;> simp
      _ ≤ ∑ q ∈ Icc 1 Q, ‖highFarBetaProduct R N q (nearWidth N) (s.ownerAtom owner) (farBetaThreshold P N)‖ :=
        sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => norm_nonneg _)
      _ ≤ (3*(Y:ℝ)*(1+Real.log (Y:ℝ))^E*conductorHarmonicFactor Q^4)/farBetaThreshold P N :=
        highFarBetaProduct_pool_le R N Q (nearWidth N) Y _ _ hR hT hY hNY hprod hAlpha hBeta
      _ ≤ (3*(B*(N:ℝ))*(C^E*l^E)*(16*l^4))/farBetaThreshold P N := by
        apply div_le_div_of_nonneg_right _ hT.le
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hYcap (by norm_num)) hLp
          (by positivity) (by positivity)) hH4 (by positivity) (by positivity)
      _ = _ := by
        rw [show farBetaThreshold P N = l^(E+6+P) by rfl]
        rw [show E+6+P = E+4+(P+2) by omega, pow_add,pow_add]
        dsimp only [G]
        field_simp [hl.ne']
        ring
  have hPool :
      ‖modeHighFarHighBetaAbove R D P s cap w z tau L keep tag‖ ≤
        ‖s.modeScalar‖ * (13*(G*(N:ℝ)/l^(P+2))) := by
    unfold modeHighFarHighBetaAbove
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ owner ∈ s.ownerBank, G*(N:ℝ)/l^(P+2) := by
        apply sum_le_sum
        intro owner ho
        rw [hs]
        exact (ownerError_le_active_pool N cap w z tau L ζ (s.ownerAtom owner)
          keep tag (fun q => if D < q then highFarBetaProduct R N q (nearWidth N) (s.ownerAtom owner) (farBetaThreshold P N) else 0)).trans
            (hOwner owner ho)
      _ = (s.ownerBank.card:ℝ)*(G*(N:ℝ)/l^(P+2)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast s.ownerBank_card) (by positivity)
  have hsc := modeScalar_norm_le_log_sq s (hs.symm ▸ hN) (hs.symm ▸ hl1)
  rw [hs] at hsc
  calc
    _ ≤ (36*l^2)*(13*(G*(N:ℝ)/l^(P+2))) :=
      hPool.trans (mul_le_mul_of_nonneg_right hsc (by positivity))
    _ = _ := by
      change _ = (36*13*G)*(N:ℝ)/l^P
      rw [pow_add]
      field_simp [hl.ne']
end
end ImbalancedChen.P3BActualTaggedSmoothRemainder

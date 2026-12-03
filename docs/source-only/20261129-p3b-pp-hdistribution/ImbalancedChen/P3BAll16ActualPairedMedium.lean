import ImbalancedChen.P3BAll16ComputedSelectedEndpoints
import ImbalancedChen.P3BAll16ComputedWModeSum

/-! The retained paired Medium modes of F043 on the original physical
moduli of every certified ALL16 cell. The F040 source and the F041
classical inputs are unchanged. -/

namespace ImbalancedChen.P5Z.ActualComputedWLocalScale

noncomputable section

open Classical Filter Finset
open scoped BigOperators
open ImbalancedChen.Part3
open ImbalancedChen.P3BActualMediumFamily ImbalancedChen.P3BActualMediumScale
open ImbalancedChen.P3BActualSmoothFourierInsertion
open ImbalancedChen.P3BActualSmoothNoMediumGeometry
open ImbalancedChen.P3BActualSmoothCarrierWidening
open HBRightClosedDyadicRoles
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open All16ComputedWholeWordAssignment
open U1011OriginalFifteenMediumNumericGates UniqueHalfOpenDyadicFactors
open ActualCommonFineWEndpointInputs
open OriginalJointPresievedCompiler OriginalCommonBetaActualParameters
open ActualInnerPerLabelGamma (gamma)
open SameWholeAssignmentPerLabel (attachedGamma)
open private computedWIndices_card from ImbalancedChen.P3BAll16ComputedWModeSum

private structure PairedCellRow (n R K : ℕ) (eta : ℚ) (nu eps b trim width : ℝ) where
  source : Row K b trim width (zeta n eta)
  m : ℕ
  r : ℕ
  rank_le : r ≤ R
  mask : Set (ℝ × ℝ)
  key : Key n m r
  cell : WholeCell eta (nu * eps ^ 2) mask key.1 key.2.1 key.2.2
  i₁ : ℕ
  i₂ : ℕ
  i₃ : ℕ
  active₁ : ∃ q, (withComputedWFactors source.atom n source.N m r eta (nu * eps ^ 2) (nu * eps) key i₁ i₂ i₃).gamma1 q ≠ 0
  active₂ : ∃ q, (withComputedWFactors source.atom n source.N m r eta (nu * eps ^ 2) (nu * eps) key i₁ i₂ i₃).gamma2 q ≠ 0
  active₃ : ∃ q, (withComputedWFactors source.atom n source.N m r eta (nu * eps ^ 2) (nu * eps) key i₁ i₂ i₃).gamma3 q ≠ 0

private abbrev PairedCellRow.atom {n R K : ℕ} {eta : ℚ} {nu eps b trim width : ℝ}
    (w : PairedCellRow n R K eta nu eps b trim width) : MediumAtom :=
  withComputedWFactors w.source.atom n w.source.N w.m w.r eta (nu * eps ^ 2) (nu * eps)
    w.key w.i₁ w.i₂ w.i₃

/-- The original F040 source family and the exact ALL16 modulus coefficients
satisfy the two input predicates of the restricted Medium estimate with
one family threshold. The scalar normalization, the selected occurrence
and both source frequencies are those of the original F040 row. -/
private theorem paired_cell_family_gates
    (n R K : ℕ) (hK : 2 ≤ K) (eta : ℚ) (heta : 0 < eta)
    {nu eps : ℝ} (hnu : 0 < nu) (heps : 0 < eps) (he : eps < epsilonBudget n eta nu)
    {b trim width kap : ℝ} (hwidth : 0 < width)
    (hkap : 0 < kap) (hsmall : kap ≤ sigma n eta / 200)
    (htrim : 0 < trim + width) (hreserve : trim + width < kap / (4 * (1 + kap))) :
    ∃ N0 m0 : ℕ,
      let I := {w : PairedCellRow n R K eta nu eps b trim width //
        N0 ≤ w.source.N ∧ m0 ≤ w.m}
      UniformAuxiliarySW (fun i : I => i.val.atom) 1 ∧
        ∀ i : I, MediumAdmissible 11 (sigma n eta) kap
          (1 / (2048 * Real.exp width)) i.val.atom := by
  have hgap : 1 / (1 + kap) < 1 - trim - width := by
    have hmul := (lt_div_iff₀ (by positivity : 0 < 4 * (1 + kap))).mp hreserve
    apply (div_lt_iff₀ (by positivity : 0 < 1 + kap)).2
    nlinarith only [hmul, hkap]
  have hz := (analytic_choice_bounds n eta heta).1
  obtain ⟨Ns, hSW, hsrc⟩ := exists_actual_medium_family_nonmodulus_licences K hK
    (b := b) hwidth hkap hz hgap
  let C : ℝ := 2048 * Real.exp width
  have hC : 0 < C := by positivity
  obtain ⟨Nw, m0, hNw, hwin⟩ := exists_computed_all16_medium_numeric_threshold n R eta heta
    hnu heps he (c := 1 / 4096) (C := C) (by norm_num) hC hkap hsmall htrim hreserve
  refine ⟨max Ns Nw, m0, ?_, ?_⟩
  · intro A hA
    obtain ⟨D, hD, x0, hx0, hbound⟩ := hSW A hA
    refine ⟨D, hD, x0, hx0, ?_⟩
    intro i hi k q a hk hq ha
    exact hbound ⟨i.val.source, (le_max_left _ _).trans i.property.1⟩ hi k q a hk hq ha
  · intro i
    let w := i.val
    let s := w.source
    let x := s.atom.scale
    let U := s.atom.U
    let A := innerQuery x U (zeta n eta)
    have hN2 : 2 ≤ s.N := hNw.trans ((le_max_right _ _).trans i.property.1)
    have hN1 : 1 < s.N := by omega
    obtain ⟨hU, hV, hlarge, hlo, hhi, hUlo, hUhi, hα, hrough, hβ⟩ :=
      hsrc ⟨s, (le_max_left _ _).trans i.property.1⟩
    have hphys := occupied_medium_owner_scale_bounds K s.N hN2 hwidth
      s.j s.order s.pair s.witness s.occupied s.i s.owner s.ps s.owns s.owner_owns
    have hscaleLo : (1 / 4096 : ℝ) * (s.N : ℝ) ^ (1 - (trim + width)) ≤ x := by
      change _ ≤ s.atom.scale
      rw [s.atom_scale]
      simpa only [sub_add_eq_sub_sub, one_div, inv_mul_eq_div] using hphys.2.2.1
    have hscaleHi : x ≤ C * s.N := by
      change s.atom.scale ≤ _
      rw [s.atom_scale]
      exact hphys.2.2.2.1
    have hg := (hwin s.N ((le_max_right _ _).trans i.property.1) x
      hscaleLo hscaleHi).2.2.2 U hUlo hUhi i.property.2 w.rank_le w.key w.cell
    obtain ⟨hf₁, hf₂, hf₃⟩ := whole_cell_computed_dyadic_factors
      hN1 (βLevel := nu * eps) w.key w.cell hg.1 A
    obtain ⟨q₁, hq₁⟩ := w.active₁
    obtain ⟨q₂, hq₂⟩ := w.active₂
    obtain ⟨q₃, hq₃⟩ := w.active₃
    have ofReal_ne_zero {a : ℝ} (ha : (a : ℂ) ≠ 0) : a ≠ 0 := by
      intro hz
      exact ha (by rw [hz, Complex.ofReal_zero])
    have h₁ := ((hf₁.2.2 w.i₁ q₁).2 (ofReal_ne_zero hq₁)).2.2.2
    have h₂ := ((hf₂.2.2 w.i₂ q₂).2 (ofReal_ne_zero hq₂)).2.2.2
    have h₃ := ((hf₃.2.2 w.i₃ q₃).2 (ofReal_ne_zero hq₃)).2.2.2
    have hs := numeric_downward (zero_le_one.trans hU)
      (zero_le_one.trans (hf₁.2.1 w.i₁)) (zero_le_one.trans (hf₂.2.1 w.i₂))
      (zero_le_one.trans (hf₃.2.1 w.i₃)) h₁ h₂ h₃ hg.2
    have hres : w.atom.residue.natAbs = s.N := by
      change s.atom.residue.natAbs = _
      rw [s.atom_residue, Int.natAbs_natCast]
    refine ⟨hU, hV, hf₁.2.1 w.i₁, hf₂.2.1 w.i₂, hf₃.2.1 w.i₃, hlarge,
      hlo, hhi, hs.1, hs.2.1, ?_, ?_, hα, hrough, hβ, ?_, ?_, ?_⟩
    · rw [hres]
      exact hs.2.2.1
    · norm_num [NumericGates] at hs ⊢
      exact hs.2.2.2
    · intro q _
      have h := hf₁.2.2 w.i₁ q
      constructor
      · rw [PairedCellRow.atom, withComputedWFactors, Complex.norm_real, Real.norm_eq_abs]
        exact h.1
      · rw [hres]
        intro hq
        exact (h.2 (ofReal_ne_zero hq)).1
    · intro q _
      have h := hf₂.2.2 w.i₂ q
      constructor
      · rw [PairedCellRow.atom, withComputedWFactors, Complex.norm_real, Real.norm_eq_abs]
        exact h.1
      · rw [hres]
        intro hq
        exact (h.2 (ofReal_ne_zero hq)).1
    · intro q _
      have h := hf₃.2.2 w.i₃ q
      constructor
      · rw [PairedCellRow.atom, withComputedWFactors, Complex.norm_real, Real.norm_eq_abs]
        exact h.1
      · rw [hres]
        intro hq
        exact (h.2 (ofReal_ne_zero hq)).1

open ImbalancedChen.Part3.M001.F041Drappeau20261203
open MeasureTheory

/-- Local signed Medium saving for the actual marked paired blocks. The original F041
classical inputs are the only spectral premises. -/
private theorem paired_cell_medium_saving
    (n R K : ℕ) (hK : 2 ≤ K) (eta : ℚ) (heta : 0 < eta)
    {nu eps : ℝ} (hnu : 0 < nu) (heps : 0 < eps) (he : eps < epsilonBudget n eta nu)
    {b trim width kap : ℝ} (hwidth : 0 < width)
    (hkap : 0 < kap) (hsmall : kap ≤ sigma n eta / 200)
    (htrim : 0 < trim + width) (hreserve : trim + width < kap / (4 * (1 + kap)))
    (J₀ : ℕ) (hJ : 2 ≤ J₀)
    {M H E : ℕ+ → Type} [∀ z, Countable (M z)] [∀ z, Countable (H z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, MeasurableSpace (H z)] [∀ z, MeasurableSingletonClass (H z)]
    [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (khol : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (hClassical : ClassicalInputs M H E t khol RM RH lambda RE J₀
      (min (1 / 4 : ℝ) ((((sigma n eta) / 280) / 8) / (44 * (kap + 120))))) :
    ∃ N0 m0 : ℕ,
      let I := {w : PairedCellRow n R K eta nu eps b trim width //
        N0 ≤ w.source.N ∧ m0 ≤ w.m}
      RestrictedMediumTarget (fun i : I => i.val.atom) := by
  obtain ⟨N0, m0, hSW, hAdm⟩ := paired_cell_family_gates
    n R K hK eta heta hnu heps he (b := b) hwidth hkap hsmall htrim hreserve
  obtain ⟨_, _, hσ, hσmax⟩ := analytic_choice_bounds n eta heta
  refine ⟨N0, m0, ?_⟩
  exact f041RestrictedMedium_of_classical_spectral_inputs _ 11 1 J₀ hJ hσ hσmax
    (c₀ := 1 / (2048 * Real.exp width)) hkap.le (by linarith) (by positivity)
    hAdm hSW t khol RM RH lambda RE hClassical


/-- The complete physical marked modulus sum of a retained Medium mode in any certified marked cell
has arbitrary logarithmic saving with its original source restoring scalar. -/
theorem exists_whole_cell_paired_medium_mode_log_saving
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
    let ω := nu * eps ^ 2
    let βLevel := nu * eps
    let Q := wholeCellModuli s.N eta ω key.1 key.2.1 key.2.2
    let ρ := jointPresievedSigma n s.N eta ((s.N : ℝ) ^ ω)
      ((s.N : ℝ) ^ βLevel) (nativeMask M s.N)
    ‖finiteProductSignedError (widenedCarrier width s.N) Q s.N (fun q => (ρ q : ℂ))
      (modeBlockMass K s.N s.j s.order s.pair s.xi)‖ ≤
        ‖s.modeScalar‖ * (D * s.N / Real.log s.N ^ A) := by
  intro A hA
  obtain ⟨Nw, m0, hsave⟩ := paired_cell_medium_saving n R K hK eta heta hnu heps he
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
  intro s hs hU hCaps m r hm hr M key hcell ω βLevel Q ρ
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
        · let row : PairedCellRow n R K eta nu eps b trim width :=
            ⟨v, m, r, hr, M, key, hcell,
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
  have hω := all16_cell_cutoff_of_budget key hcell hnu heps he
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

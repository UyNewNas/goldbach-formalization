import ImbalancedChen.P3BAll16ComputedWNumeric
import ImbalancedChen.P3BActualMediumFamily
import ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn

/-!
The exact F040 paired HB source with the computed marked W modulus factors
of F043. Only the modulus lengths and the modulus coefficients are changed.
-/

namespace ImbalancedChen.P5Z.ActualComputedWLocalScale

noncomputable section

open Classical Filter
open ImbalancedChen.Part3
open ImbalancedChen.P3BActualMediumFamily ImbalancedChen.P3BActualMediumScale
open U1011OriginalSixteenPolicyBank
open U1011OriginalSixteenNearCapBoxProfiles
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open All16ComputedWholeWordAssignment
open U1011OriginalFifteenMediumNumericGates UniqueHalfOpenDyadicFactors
open ActualCommonFineWEndpointInputs
open ActualInnerPerLabelGamma (gamma)
open SameWholeAssignmentPerLabel (attachedGamma)

/-- Install the three computed W dyadic factors on the unmodified HB source. -/
def withComputedWFactors (d : MediumAtom) (n N m r : ℕ) (eta : ℚ)
    (rho epsilon : ℝ) (key : Key n m r) (i₁ i₂ i₃ : ℕ) : MediumAtom :=
  let A := innerQuery d.scale d.U (zeta n eta)
  let B := commonAlphabet N m
  let g := labelGroups n N m r eta A key
  { d with
    Q1 := length i₁
    Q2 := length i₂
    Q3 := length i₃
    gamma1 := fun q => (piece (gamma B g.1) i₁ q : ℂ)
    gamma2 := fun q => (piece (gamma B g.2.1) i₂ q : ℂ)
    gamma3 := fun q => (piece (attachedGamma B g.2.2 N (cellCap n N eta key.1) r
      ((N : ℝ) ^ rho) ((N : ℝ) ^ epsilon)) i₃ q : ℂ) }

/-- Each row has an occupied original source and a certified marked W cell.
Zero modulus blocks are omitted using witnesses for the three nonzero
coefficients. -/
structure ComputedWMediumRow (n R K : ℕ) (eta : ℚ) (b trim width : ℝ) where
  source : Row K b trim width (zeta n eta)
  m : ℕ
  r : ℕ
  rank_le : r ≤ R
  rho : ℝ
  epsilon : ℝ
  mask : Set (ℝ × ℝ)
  key : Key n m r
  cell : WholeCell eta rho mask key.1 key.2.1 key.2.2
  rho_le : rho ≤ cellZeta n eta key.1
  policy : U1011OriginalSixteenStaticNativeCompiler.boxPolicy
    (U1011OriginalFifteenNativeGridCells.gridBox n key.1) = wPolicy
  epsilon_le : epsilon ≤ (delta wPolicy
    (U1011OriginalFifteenNativeGridCells.gridBox n key.1) eta : ℝ) / 4
  i₁ : ℕ
  i₂ : ℕ
  i₃ : ℕ
  active₁ : ∃ q, (withComputedWFactors source.atom n source.N m r eta rho epsilon key i₁ i₂ i₃).gamma1 q ≠ 0
  active₂ : ∃ q, (withComputedWFactors source.atom n source.N m r eta rho epsilon key i₁ i₂ i₃).gamma2 q ≠ 0
  active₃ : ∃ q, (withComputedWFactors source.atom n source.N m r eta rho epsilon key i₁ i₂ i₃).gamma3 q ≠ 0

def ComputedWMediumRow.atom {n R K : ℕ} {eta : ℚ} {b trim width : ℝ}
    (w : ComputedWMediumRow n R K eta b trim width) : MediumAtom :=
  withComputedWFactors w.source.atom n w.source.N w.m w.r eta w.rho w.epsilon
    w.key w.i₁ w.i₂ w.i₃

/-- The original F040 source family and the exact W modulus coefficients
satisfy the two input predicates of the restricted Medium estimate with
one family threshold. The scalar normalization, the selected occurrence
and both source frequencies are those of the original F040 row. -/
theorem exists_actual_computed_W_medium_family
    (n R K : ℕ) (hK : 2 ≤ K) (eta : ℚ) (heta : 0 < eta)
    {b trim width kap : ℝ} (hwidth : 0 < width)
    (hkap : 0 < kap) (hsmall : kap ≤ sigma n eta / 200)
    (htrim : 0 < trim + width) (hreserve : trim + width < kap / (4 * (1 + kap))) :
    ∃ N0 m0 : ℕ,
      let I := {w : ComputedWMediumRow n R K eta b trim width //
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
  obtain ⟨Nw, hNw, hwin⟩ := exists_computed_W_medium_numeric_threshold n eta heta
    (c := 1 / 4096) (C := C) (by norm_num) hC hkap hsmall htrim hreserve
  obtain ⟨m0, hmesh⟩ := Filter.eventually_atTop.mp
    (eventually_all_W_owner_mesh_costs n R eta heta)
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
    obtain ⟨_, _, _, hUw⟩ := hwin s.N ((le_max_right _ _).trans i.property.1) x hscaleLo hscaleHi
    obtain ⟨_, _, hW⟩ := hUw U hUlo hUhi
    obtain ⟨hpad, hwidths⟩ := hmesh w.m i.property.2 w.key.1 w.cell.tag w.policy
    have hg := hW w.m w.r w.rho w.epsilon w.mask w.key w.cell w.policy hpad
      (hwidths w.r w.rank_le) w.epsilon_le
    obtain ⟨hf₁, hf₂, hf₃⟩ := whole_cell_computed_dyadic_factors
      hN1 (βLevel := w.epsilon) w.key w.cell w.rho_le A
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
      (zero_le_one.trans (hf₃.2.1 w.i₃)) h₁ h₂ h₃ hg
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
      · rw [ComputedWMediumRow.atom, withComputedWFactors, Complex.norm_real, Real.norm_eq_abs]
        exact h.1
      · rw [hres]
        intro hq
        exact (h.2 (ofReal_ne_zero hq)).1
    · intro q _
      have h := hf₂.2.2 w.i₂ q
      constructor
      · rw [ComputedWMediumRow.atom, withComputedWFactors, Complex.norm_real, Real.norm_eq_abs]
        exact h.1
      · rw [hres]
        intro hq
        exact (h.2 (ofReal_ne_zero hq)).1
    · intro q _
      have h := hf₃.2.2 w.i₃ q
      constructor
      · rw [ComputedWMediumRow.atom, withComputedWFactors, Complex.norm_real, Real.norm_eq_abs]
        exact h.1
      · rw [hres]
        intro hq
        exact (h.2 (ofReal_ne_zero hq)).1

open ImbalancedChen.Part3.M001.F041Drappeau20261203
open MeasureTheory

/-- Local signed Medium saving for the actual W blocks. The original F041
classical inputs are the only spectral premises. -/
theorem exists_actual_computed_W_medium_signed_saving
    (n R K : ℕ) (hK : 2 ≤ K) (eta : ℚ) (heta : 0 < eta)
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
      let I := {w : ComputedWMediumRow n R K eta b trim width //
        N0 ≤ w.source.N ∧ m0 ≤ w.m}
      RestrictedMediumTarget (fun i : I => i.val.atom) := by
  obtain ⟨N0, m0, hSW, hAdm⟩ := exists_actual_computed_W_medium_family
    n R K hK eta heta (b := b) hwidth hkap hsmall htrim hreserve
  obtain ⟨_, _, hσ, hσmax⟩ := analytic_choice_bounds n eta heta
  refine ⟨N0, m0, ?_⟩
  exact f041RestrictedMedium_of_classical_spectral_inputs _ 11 1 J₀ hJ hσ hσmax
    (c₀ := 1 / (2048 * Real.exp width)) hkap.le (by linarith) (by positivity)
    hAdm hSW t khol RM RH lambda RE hClassical

end
end ImbalancedChen.P5Z.ActualComputedWLocalScale

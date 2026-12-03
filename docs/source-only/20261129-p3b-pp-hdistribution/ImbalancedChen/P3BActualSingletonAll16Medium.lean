import ImbalancedChen.P3BActualSingletonMedium
import ImbalancedChen.P3BAll16ComputedSelectedEndpoints
import ImbalancedChen.P3BAll16ComputedWModeSum

/-! The F041 retained-mode estimate for the actual C singleton on each
certified original ALL16 cell, using its fixed computed factor words. -/

namespace ImbalancedChen.P5Z.OriginalJointPresievedCompiler
noncomputable section
open Classical Filter Finset Part3 MeasureTheory
open scoped BigOperators Topology
open HBRightClosedDyadicRoles ActualRoughHeathBrownWords ActualHBDyadicOccurrenceFamily
open ActualHBMediumBranchPartition
open All16MarkedCommonFineSource All16MarkedFineScalarBudget All16ComputedWholeWordAssignment
open ActualComputedWLocalScale U1011OriginalFifteenMediumNumericGates
open UniqueHalfOpenDyadicFactors OriginalCommonBetaActualParameters
open Part3.M001.F041Drappeau20261203 P3BActualSmoothFourierInsertion
open private occupied_singleton_chart_bounds from ImbalancedChen.P3BActualSingletonOneLong
open private SingletonMediumRow.chart_scale
  from ImbalancedChen.P3BActualSingletonMedium
open private computedWIndices_card from ImbalancedChen.P3BAll16ComputedWModeSum
set_option autoImplicit false

private def factoredSingleton (d : MediumAtom) (n N m r : ℕ) (eta : ℚ)
    (nu eps : ℝ) (key : Key n m r) (i : ℕ × ℕ × ℕ) : MediumAtom :=
  withComputedWFactors d n N m r eta (nu*eps^2) (nu*eps) key i.1 i.2.1 i.2.2

private structure SingletonCellAtom (n R K freqPower : ℕ) (eta : ℚ) (nu eps trim : ℝ) where
  source : OccupiedSingletonMedium K trim (zeta n eta) freqPower
  m : ℕ
  r : ℕ
  rank_le : r ≤ R
  mask : Set (ℝ × ℝ)
  key : Key n m r
  cell : WholeCell eta (nu*eps^2) mask key.1 key.2.1 key.2.2
  indices : ℕ × ℕ × ℕ
  active : let d := factoredSingleton source.atom n source.N m r eta nu eps key indices
    (∃ q, d.gamma1 q ≠ 0) ∧ (∃ q, d.gamma2 q ≠ 0) ∧ (∃ q, d.gamma3 q ≠ 0)

private abbrev SingletonCellAtom.atom {n R K freqPower : ℕ} {eta : ℚ} {nu eps trim : ℝ}
    (w : SingletonCellAtom n R K freqPower eta nu eps trim) : MediumAtom :=
  factoredSingleton w.source.atom n w.source.N w.m w.r eta nu eps w.key w.indices

private theorem existing_singleton_family_gates
    (n R K freqPower : ℕ) (hK : 2 ≤ K) (eta : ℚ) (heta : 0 < eta) {nu eps : ℝ}
    (hnu : 0 < nu) (heps : 0 < eps) (he : eps < epsilonBudget n eta nu)
    {trim kap : ℝ} (hkap : 0 < kap) (hsmall : kap ≤ sigma n eta/200)
    (htrim : 0 < trim) (hreserve : trim < kap/(4*(1+kap))) :
    ∃ N₀ m₀ : ℕ, 2 ≤ N₀ ∧
      let I := {r : SingletonCellAtom n R K freqPower eta nu eps trim // N₀ ≤ r.source.N ∧ m₀ ≤ r.m}
      UniformAuxiliarySW (fun r : I => r.val.atom) 1 ∧
      ∀ r : I, MediumAdmissible 5 (sigma n eta) kap (1/32) r.val.atom := by
  have hgap : 1/(1+kap) < 1-trim := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 4*(1+kap))).mp hreserve
    apply (div_lt_iff₀ (by positivity : 0 < 1+kap)).mpr
    nlinarith only [hh,hkap]
  obtain ⟨Ns,hSW,hsrc⟩ := exists_actual_joint_singleton_medium_polylog_nonmodulus_licences
    K freqPower hK (analytic_choice_bounds n eta heta).1 hkap hgap
  obtain ⟨Nb,m₀,hNb,hnum⟩ := exists_computed_all16_medium_numeric_threshold n R eta heta
    hnu heps he (c := 1/512) (C := 32) (by norm_num) (by norm_num) hkap hsmall htrim hreserve
  let N₀ := max Ns Nb
  let I := {r : SingletonCellAtom n R K freqPower eta nu eps trim // N₀ ≤ r.source.N ∧ m₀ ≤ r.m}
  refine ⟨N₀,m₀,hNb.trans (le_max_right _ _),?_,?_⟩
  · change UniformAuxiliarySW (fun r : I => r.val.atom) 1
    intro P hP
    obtain ⟨D,hD,x₀,hx₀,hBound⟩ := hSW P hP
    refine ⟨D,hD,x₀,hx₀,?_⟩
    intro r hi k q a hk hq ha
    exact hBound ⟨r.val.source,(le_max_left _ _).trans r.property.1⟩ hi k q a hk hq ha
  · intro r
    let w := r.val
    let s := w.source
    let d := w.atom
    let A := innerQuery d.scale d.U (zeta n eta)
    have hN2 : 2 ≤ s.N := hNb.trans ((le_max_right _ _).trans r.property.1)
    have hN1 : 1 < s.N := by omega
    obtain ⟨hU,hV,hLarge,hLo,hHi,hUlo,hUhi,hα,hRough,hβ⟩ :=
      hsrc ⟨s,(le_max_left _ _).trans r.property.1⟩
    have hres : (d.residue.natAbs : ℝ) = (s.N : ℝ) := by
      change (((s.N : ℤ)).natAbs : ℝ) = (s.N : ℝ)
      rw [Int.natAbs_natCast]
    have hchart := (occupied_singleton_chart_bounds (by omega : 0 < s.N) s.chart).1
    have hx := (SingletonMediumRow.chart_scale s.source s.seed s.owner s.owner_mem s.chart s.occupied).1
    have hxLo : (1/512 : ℝ)*(s.N : ℝ)^(1-trim) ≤ d.scale := by
      change _ ≤ s.atom.scale
      linarith only [hx,hchart]
    have hxHi : d.scale ≤ 32*s.N := by
      change s.atom.scale ≤ _
      change (1/32 : ℝ)*s.atom.scale ≤ (s.atom.residue.natAbs : ℝ) at hLo
      change (d.residue.natAbs : ℝ) = ↑s.N at hres
      have hh : s.atom.residue.natAbs = s.N := Int.natAbs_natCast s.N
      rw [hh] at hLo
      linarith only [hLo]
    have hBound := (hnum s.N ((le_max_right _ _).trans r.property.1)
      d.scale hxLo hxHi).2.2.2 d.U hUlo hUhi r.property.2 w.rank_le w.key w.cell
    obtain ⟨h₁,h₂,h₃⟩ := whole_cell_computed_dyadic_factors hN1
      (βLevel := nu*eps) w.key w.cell hBound.1 A
    obtain ⟨⟨q₁,hq₁⟩,⟨q₂,hq₂⟩,⟨q₃,hq₃⟩⟩ := w.active
    have ofReal_ne_zero {a : ℝ} (ha : (a : ℂ) ≠ 0) : a ≠ 0 := by
      intro hz
      exact ha (by rw [hz,Complex.ofReal_zero])
    have hp₁ := ((h₁.2.2 w.indices.1 q₁).2 (ofReal_ne_zero hq₁)).2.2.2
    have hp₂ := ((h₂.2.2 w.indices.2.1 q₂).2 (ofReal_ne_zero hq₂)).2.2.2
    have hp₃ := ((h₃.2.2 w.indices.2.2 q₃).2 (ofReal_ne_zero hq₃)).2.2.2
    have hs := numeric_downward (zero_le_one.trans hU)
      (zero_le_one.trans (h₁.2.1 w.indices.1)) (zero_le_one.trans (h₂.2.1 w.indices.2.1))
      (zero_le_one.trans (h₃.2.1 w.indices.2.2)) hp₁ hp₂ hp₃ hBound.2
    refine ⟨hU,hV,h₁.2.1 w.indices.1,h₂.2.1 w.indices.2.1,h₃.2.1 w.indices.2.2,
      hLarge,hLo,hHi,hs.1,hs.2.1,?_,?_,hα,hRough,hβ,?_,?_,?_⟩
    · change (d.residue.natAbs : ℝ)^(7/32 : ℝ)*d.U*d.Q1*d.Q2^5*d.Q3^2 < _
      rw [hres]
      exact hs.2.2.1
    · norm_num [NumericGates] at hs ⊢
      exact hs.2.2.2
    · intro q _
      have h := h₁.2.2 w.indices.1 q
      constructor
      · change ‖((_ : ℝ) : ℂ)‖ ≤ 1
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact h.1
      · rw [show w.atom.residue.natAbs = s.N from Int.natAbs_natCast s.N]
        intro hq
        exact (h.2 (ofReal_ne_zero hq)).1
    · intro q _
      have h := h₂.2.2 w.indices.2.1 q
      constructor
      · change ‖((_ : ℝ) : ℂ)‖ ≤ 1
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact h.1
      · rw [show w.atom.residue.natAbs = s.N from Int.natAbs_natCast s.N]
        intro hq
        exact (h.2 (ofReal_ne_zero hq)).1
    · intro q _
      have h := h₃.2.2 w.indices.2.2 q
      constructor
      · change ‖((_ : ℝ) : ℂ)‖ ≤ 1
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact h.1
      · rw [show w.atom.residue.natAbs = s.N from Int.natAbs_natCast s.N]
        intro hq
        exact (h.2 (ofReal_ne_zero hq)).1

/-- The F043 retained Medium mode on the actual marked modulus carrier
of every certified original C whole cell. The original restoring scalar
and signed coefficients stay in the estimate. -/
theorem exists_actual_joint_singleton_all16_medium_polylog_log_saving
    (n R K freqPower : ℕ) (hK : 2 ≤ K) (eta : ℚ) (heta : 0 < eta) {nu eps : ℝ}
    (hnu : 0 < nu) (heps : 0 < eps) (he : eps < epsilonBudget n eta nu)
    {trim kap : ℝ} (hkap : 0 < kap) (hsmall : kap ≤ sigma n eta/200)
    (htrim : 0 < trim) (hreserve : trim < kap/(4*(1+kap)))
    (J₀ : ℕ) (hJ : 2 ≤ J₀)
    {Mₛ Hₛ Eₛ : ℕ+ → Type} [∀ z, Countable (Mₛ z)] [∀ z, Countable (Hₛ z)]
    [∀ z, MeasurableSpace (Mₛ z)] [∀ z, MeasurableSingletonClass (Mₛ z)]
    [∀ z, MeasurableSpace (Hₛ z)] [∀ z, MeasurableSingletonClass (Hₛ z)]
    [∀ z, Fintype (Eₛ z)]
    (t : ∀ z, Mₛ z → ℝ) (khol : ∀ z, Hₛ z → ℕ)
    (RM : ∀ z, Bool → Mₛ z → ℤ → ℂ) (RH : ∀ z, Bool → Hₛ z → ℕ → ℂ)
    (lambda : ∀ z, Eₛ z → ℝ) (RE : ∀ z, Bool → Eₛ z → ℤ → ℂ)
    (hClassical : ClassicalInputs Mₛ Hₛ Eₛ t khol RM RH lambda RE J₀
      (min (1/4 : ℝ) (((sigma n eta/280)/8)/(44*(kap+120))))) :
    ∀ P : ℝ, 0 < P → ∃ D : ℝ, 0 < D ∧ ∃ N₀ m₀ : ℕ,
      ∀ (N j : ℕ) (o : Fin 3) (row : List Block)
        (p : Fin 1 → Fin (N+1)) (τ : ℝ) (position : ℕ),
      N₀ ≤ N → |τ| ≤ 2*Real.pi*(1+Real.log (N : ℝ)^freqPower) →
      jointSingletonChartWeight 3 N trim j p ≠ 0 →
      let X := (2 : ℝ)^j
      let z := singletonChartRoughness K j
      let y := (2*X)^(1/3 : ℝ)
      blockCoefficient z y o.val (p 0).val row ≠ 0 →
      firstMedium (originalLower X (zeta n eta)) (originalUpper X (zeta n eta)) row = some position →
      ∀ {m r : ℕ}, m₀ ≤ m → r ≤ R → ∀ {M : Set (ℝ × ℝ)} (key : Key n m r),
      WholeCell eta (nu*eps^2) M key.1 key.2.1 key.2.2 →
      let Q := wholeCellModuli N eta (nu*eps^2) key.1 key.2.1 key.2.2
      let rho := jointPresievedSigma n N eta ((N : ℝ)^(nu*eps^2)) ((N : ℝ)^(nu*eps)) (nativeMask M N)
      ‖finiteProductSignedError (Icc 1 (64*N)) Q N (fun q => (rho q : ℂ))
        (singletonRetainedMass z y τ o row)‖ ≤
      ‖orderScalar o * (P3BActualNormalizedOccurrences.occurrenceScalarProduct (roles o.val) row : ℂ)‖ *
        (D*N/Real.log (N : ℝ)^P) := by
  intro P hP
  obtain ⟨Ns,m₀,hNs,hSW,hAdmissible⟩ := existing_singleton_family_gates n R K freqPower hK eta heta
    hnu heps he hkap hsmall htrim hreserve
  obtain ⟨hz,_,hσ,hσmax⟩ := analytic_choice_bounds n eta heta
  let I := {r : SingletonCellAtom n R K freqPower eta nu eps trim // Ns ≤ r.source.N ∧ m₀ ≤ r.m}
  have hEstimate : RestrictedMediumTarget (fun i : I => i.val.atom) :=
    f041RestrictedMedium_of_classical_spectral_inputs _ 5 1 J₀ hJ hσ hσmax
      (c₀ := 1/32) hkap.le (by linarith) (by norm_num)
      hAdmissible hSW t khol RM RH lambda RE hClassical
  obtain ⟨B,hB,x₀,hx₀,hBound⟩ := hEstimate (P+3) (by positivity)
  have hTrim1 : trim < 1 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 4*(1+kap))).mp hreserve
    nlinarith
  obtain ⟨Ne,hNe⟩ := eventually_atTop.mp
    (eventually_actual_joint_singleton_medium_eq_atom_sum K hTrim1 hz)
  let N₀ := max Ns (max Ne (max ⌈x₀^(1+kap)⌉₊ ⌈Real.exp 1⌉₊))
  let C := ((R : ℝ)+4+max (nu*eps) 0)/Real.log 2+1
  have hC : 0 < C := by
    dsimp [C]
    exact add_pos_of_nonneg_of_pos (div_nonneg (by positivity) (Real.log_nonneg (by norm_num))) zero_lt_one
  let B' := B*32*(1+kap)^(P+3)
  have hB' : 0 < B' := by dsimp [B']; positivity
  refine ⟨7*C^3*B',by positivity,N₀,m₀,?_⟩
  intro N j o row p τ position hN hτ ht X z y hOcc hFirst m r hm hr M key hCell Q rho
  have hnS : Ns ≤ N := (le_max_left _ _).trans hN
  have hnE : Ne ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hn₂ : 2 ≤ N := hNs.trans hnS
  have hn₁ : 1 < N := by omega
  have hn : (1 : ℝ) < N := by exact_mod_cast hn₁
  have hnX : x₀^(1+kap) ≤ (N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))
  have hlog : 1 ≤ Real.log (N : ℝ) := by
    have hExp : Real.exp 1 ≤ (N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hExp
  obtain ⟨s,hposition,hcard,hEq⟩ := hNe N hnE j o row p τ position ht hOcc hFirst
  let seed : MediumAtom :=
    ⟨0,0,0,0,0,0,0,0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩
  have hω := all16_cell_cutoff_of_budget key hCell hnu heps he
  have hOne (owner : Block) (ho : owner ∈ s.ownerBank) (i : ℕ × ℕ × ℕ) :
      ‖(factoredSingleton (s.atom seed owner) n N m r eta nu eps key i).signedError‖ ≤
        B'*N/Real.log (N : ℝ)^(P+3) := by
    let d := factoredSingleton (s.atom seed owner) n N m r eta nu eps key i
    by_cases h₁ : ∃ q, d.gamma1 q ≠ 0
    · by_cases h₂ : ∃ q, d.gamma2 q ≠ 0
      · by_cases h₃ : ∃ q, d.gamma3 q ≠ 0
        · have hF : firstMedium (originalLower X (zeta n eta)) (originalUpper X (zeta n eta)) row =
              some s.position.val := hposition.symm ▸ hFirst
          let source : OccupiedSingletonMedium K trim (zeta n eta) freqPower :=
            ⟨N,j,o,row,p,τ,hτ,ht,hOcc,s,hF,owner,ho,seed⟩
          let atom : SingletonCellAtom n R K freqPower eta nu eps trim :=
            ⟨source,m,r,hr,M,key,hCell,i,⟨h₁,h₂,h₃⟩⟩
          let a : I := ⟨atom,hnS,hm⟩
          have had := hAdmissible a
          have hLarge : Real.exp (Real.exp 1) < d.scale := had.2.2.2.2.2.1
          have hx1 : 1 < d.scale := (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans hLarge
          have hres : (d.residue.natAbs : ℝ) = (N : ℝ) := by
            change (((N : ℤ)).natAbs : ℝ) = (N : ℝ)
            rw [Int.natAbs_natCast]
          have hLo : (1/32 : ℝ)*d.scale ≤ (N : ℝ) := by
            have hh : (1/32 : ℝ)*d.scale ≤ (d.residue.natAbs : ℝ) := had.2.2.2.2.2.2.1
            rwa [hres] at hh
          have hHi : (N : ℝ) ≤ d.scale^(1+kap) := by
            have hh : (d.residue.natAbs : ℝ) ≤ d.scale^(1+kap) := had.2.2.2.2.2.2.2.1
            rwa [hres] at hh
          have hx₀scale : x₀ ≤ d.scale :=
            (Real.rpow_le_rpow_iff (zero_le_one.trans hx₀.le) (zero_le_one.trans hx1.le)
              (by positivity : 0 < 1+kap)).mp (hnX.trans hHi)
          have hd := hBound a hx₀scale
          have hScale : d.scale ≤ 32*(N : ℝ) := by linarith only [hLo]
          have hlogx : 0 < Real.log d.scale := Real.log_pos hx1
          have hlogs := Real.log_le_log (zero_lt_one.trans hn) hHi
          rw [Real.log_rpow (zero_lt_one.trans hx1)] at hlogs
          have hpows := Real.rpow_le_rpow (by linarith : 0 ≤ Real.log (N : ℝ)) hlogs
            (by positivity : 0 ≤ P+3)
          rw [Real.mul_rpow (by positivity : 0 ≤ 1+kap) hlogx.le] at hpows
          calc
            _ ≤ B*d.scale/Real.log d.scale^(P+3) := hd
            _ ≤ B*(32*(N : ℝ))/Real.log d.scale^(P+3) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hScale hB.le) (by positivity)
            _ = B'*N/((1+kap)^(P+3)*Real.log d.scale^(P+3)) := by
              dsimp [B']
              rw [←mul_div_mul_left _ _ (Real.rpow_pos_of_pos (by positivity : 0 < 1+kap) _).ne']
              ring
            _ ≤ _ := div_le_div_of_nonneg_left (by positivity)
              (Real.rpow_pos_of_pos (by linarith : 0 < Real.log (N : ℝ)) _) hpows
        · push Not at h₃
          change ‖d.signedError‖ ≤ _
          simpa only [MediumAtom.signedError,h₃,mul_zero,zero_mul,sum_const_zero,norm_zero]
            using (by positivity : 0 ≤ B'*N/Real.log (N : ℝ)^(P+3))
      · push Not at h₂
        change ‖d.signedError‖ ≤ _
        simpa only [MediumAtom.signedError,h₂,mul_zero,zero_mul,sum_const_zero,norm_zero]
          using (by positivity : 0 ≤ B'*N/Real.log (N : ℝ)^(P+3))
    · push Not at h₁
      change ‖d.signedError‖ ≤ _
      simpa only [MediumAtom.signedError,h₁,mul_zero,zero_mul,sum_const_zero,norm_zero]
        using (by positivity : 0 ≤ B'*N/Real.log (N : ℝ)^(P+3))
  have hOwner (owner : Block) (ho : owner ∈ s.ownerBank) :
      ‖∑ q ∈ Q, (rho q : ℂ)*(s.atom seed owner).discrepancy q‖ ≤
        C^3*(B'*N/Real.log (N : ℝ)^P) := by
    let d := s.atom seed owner
    let J := computedWIndices d n N m r eta (nu*eps) key
    change ‖∑ q ∈ Q, (rho q : ℂ)*d.discrepancy q‖ ≤ _
    rw [whole_cell_owner_discrepancy_eq_dyadic hn₁ heta hnu heps he key hCell hω d]
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ ∈ J, B'*N/Real.log (N : ℝ)^(P+3) := sum_le_sum fun i _ => hOne owner ho i
      _ = (J.card : ℝ)*(B'*N/Real.log (N : ℝ)^(P+3)) := by simp
      _ ≤ (C^3*Real.log (N : ℝ)^3)*(B'*N/Real.log (N : ℝ)^(P+3)) :=
        mul_le_mul_of_nonneg_right (computedWIndices_card hn hlog hr d (nu*eps) key) (by positivity)
      _ = _ := by
        rw [Real.rpow_add (by linarith : 0 < Real.log (N : ℝ)),Real.rpow_ofNat]
        field_simp
  rw [hEq (fun _ => seed) Q (fun q => (rho q : ℂ)),norm_mul]
  change ‖s.scalar‖ * _ ≤ ‖s.scalar‖ * _
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ s.ownerBank, C^3*(B'*N/Real.log (N : ℝ)^P) := sum_le_sum fun owner ho => hOwner owner ho
    _ = (s.ownerBank.card : ℝ)*(C^3*(B'*N/Real.log (N : ℝ)^P)) := by simp
    _ ≤ 7*(C^3*(B'*N/Real.log (N : ℝ)^P)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

theorem exists_actual_joint_singleton_all16_medium_log_saving
    (n R K : ℕ) (hK : 2 ≤ K) (eta : ℚ) (heta : 0 < eta) {nu eps : ℝ}
    (hnu : 0 < nu) (heps : 0 < eps) (he : eps < epsilonBudget n eta nu)
    {trim kap : ℝ} (hkap : 0 < kap) (hsmall : kap ≤ sigma n eta/200)
    (htrim : 0 < trim) (hreserve : trim < kap/(4*(1+kap)))
    (J₀ : ℕ) (hJ : 2 ≤ J₀)
    {Mₛ Hₛ Eₛ : ℕ+ → Type} [∀ z, Countable (Mₛ z)] [∀ z, Countable (Hₛ z)]
    [∀ z, MeasurableSpace (Mₛ z)] [∀ z, MeasurableSingletonClass (Mₛ z)]
    [∀ z, MeasurableSpace (Hₛ z)] [∀ z, MeasurableSingletonClass (Hₛ z)]
    [∀ z, Fintype (Eₛ z)]
    (t : ∀ z, Mₛ z → ℝ) (khol : ∀ z, Hₛ z → ℕ)
    (RM : ∀ z, Bool → Mₛ z → ℤ → ℂ) (RH : ∀ z, Bool → Hₛ z → ℕ → ℂ)
    (lambda : ∀ z, Eₛ z → ℝ) (RE : ∀ z, Bool → Eₛ z → ℤ → ℂ)
    (hClassical : ClassicalInputs Mₛ Hₛ Eₛ t khol RM RH lambda RE J₀
      (min (1/4 : ℝ) (((sigma n eta/280)/8)/(44*(kap+120))))) :
    ∀ P : ℝ, 0 < P → ∃ D : ℝ, 0 < D ∧ ∃ N₀ m₀ : ℕ,
      ∀ (N j : ℕ) (o : Fin 3) (row : List Block)
        (p : Fin 1 → Fin (N+1)) (τ : ℝ) (position : ℕ),
      N₀ ≤ N → |τ| ≤ 2*Real.pi*(1+Real.log (N : ℝ)) →
      jointSingletonChartWeight 3 N trim j p ≠ 0 →
      let X := (2 : ℝ)^j
      let z := singletonChartRoughness K j
      let y := (2*X)^(1/3 : ℝ)
      blockCoefficient z y o.val (p 0).val row ≠ 0 →
      firstMedium (originalLower X (zeta n eta)) (originalUpper X (zeta n eta)) row = some position →
      ∀ {m r : ℕ}, m₀ ≤ m → r ≤ R → ∀ {M : Set (ℝ × ℝ)} (key : Key n m r),
      WholeCell eta (nu*eps^2) M key.1 key.2.1 key.2.2 →
      let Q := wholeCellModuli N eta (nu*eps^2) key.1 key.2.1 key.2.2
      let rho := jointPresievedSigma n N eta ((N : ℝ)^(nu*eps^2)) ((N : ℝ)^(nu*eps)) (nativeMask M N)
      ‖finiteProductSignedError (Icc 1 (64*N)) Q N (fun q => (rho q : ℂ))
        (singletonRetainedMass z y τ o row)‖ ≤
      ‖orderScalar o * (P3BActualNormalizedOccurrences.occurrenceScalarProduct (roles o.val) row : ℂ)‖ *
        (D*N/Real.log (N : ℝ)^P) := by
  simpa only [pow_one] using exists_actual_joint_singleton_all16_medium_polylog_log_saving n R K 1 hK eta heta hnu heps he
    hkap hsmall htrim hreserve J₀ hJ t khol RM RH lambda RE hClassical

end
end ImbalancedChen.P5Z.OriginalJointPresievedCompiler

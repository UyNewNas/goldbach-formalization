import ImbalancedChen.P3BAll16ActualPairedSmoothPP
import ImbalancedChen.P3BActualAttachedCoarseCap

/-! F043 on the part of the original compact upper coefficient with
physical modulus at most `N^(21/100)`. The actual occupied paired
Medium row uses one nontrivial dyadic modulus factor. -/

namespace ImbalancedChen.P5Z.ActualComputedWLocalScale

noncomputable section
open Classical Filter Finset
open scoped BigOperators
open Part3 P3BActualMediumFamily P3BActualMediumScale
open P3BActualSmoothFourierInsertion P3BActualSmoothNoMediumGeometry
open P3BActualSmoothCarrierWidening P3BActualAttachedCoarseCap
open HBRightClosedDyadicRoles
open U1011OriginalFifteenMediumNumericGates UniqueHalfOpenDyadicFactors
open ActualCommonFineWEndpointInputs
open Part3.M001.F041Drappeau20261203 MeasureTheory
open private sum_factor_eq_dyadic card_indices_le from ImbalancedChen.P3BAll16ComputedWModeSum

/-- The original active physical moduli below the one-factor threshold. -/
def compactShortModuli (e h epsilon : ℝ) (m N : ℕ) (cap : ℕ → ℕ) : Finset ℕ :=
  (activeModuli e h epsilon m N cap).filter (fun q => (q : ℝ) ≤ (N : ℝ) ^ (21 / 100 : ℝ))

private def shortCoefficient (Q : ℕ → Finset ℕ) (rho : ℕ → ℕ → ℝ)
    (N q : ℕ) : ℝ := if q ∈ Q N then rho N q else 0

private def withSecondFactor (d : MediumAtom) (f : ℕ → ℝ) (i : ℕ) : MediumAtom :=
  { d with
    Q1 := 1
    Q2 := length i
    Q3 := 1
    gamma1 := fun q => if q = 1 then 1 else 0
    gamma2 := fun q => (piece f i q : ℂ)
    gamma3 := fun q => if q = 1 then 1 else 0 }

private theorem withSecondFactor_error (d : MediumAtom) (f : ℕ → ℝ) (i : ℕ) :
    (withSecondFactor d f i).signedError =
      ∑ q ∈ factorCarrier (length i), (piece f i q : ℂ) * d.discrepancy q := by
  have h : factorCarrier 1 = {1, 2} := by norm_num [factorCarrier]; decide
  change (∑ q1 ∈ factorCarrier 1, ∑ q2 ∈ factorCarrier (length i),
    ∑ q3 ∈ factorCarrier 1, (if q1 = 1 then (1 : ℂ) else 0) * (piece f i q2 : ℂ) *
      (if q3 = 1 then 1 else 0) * d.discrepancy (q1 * q2 * q3)) = _
  simp [h]

private structure ShortRow (K : ℕ) (v b trim width : ℝ)
    (Q : ℕ → Finset ℕ) (rho : ℕ → ℕ → ℝ) where
  source : Row K b trim width v
  i : ℕ
  active : ∃ q, piece (shortCoefficient Q rho source.N) i q ≠ 0

private abbrev ShortRow.atom {K : ℕ} {v b trim width : ℝ}
    {Q : ℕ → Finset ℕ} {rho : ℕ → ℕ → ℝ}
    (w : ShortRow K v b trim width Q rho) : MediumAtom :=
  withSecondFactor w.source.atom (shortCoefficient Q rho w.source.N) w.i

private theorem short_numeric {x U Q v s kap : ℝ} {N : ℕ}
    (hx : 1 < x) (hv : 0 < v) (hvmax : v ≤ 1/1000)
    (hs : s = v/2000) (hkap : kap ≤ s/200)
    (hUlo : x^(2*v) ≤ U) (hUhi : U ≤ x^(1/3+v/2))
    (hQ : 1 ≤ Q) (hQN : Q ≤ (N : ℝ)^(21/100 : ℝ))
    (hNx : (N : ℝ) ≤ x^(1+kap)) :
    NumericGates N x U 1 Q 1 s := by
  have hxp := zero_lt_one.trans hx
  have hu : 0 ≤ U := (Real.rpow_nonneg hxp.le _).trans hUlo
  have hq : 0 ≤ Q := zero_le_one.trans hQ
  have hUb : U ≤ x^(7/20 : ℝ) := hUhi.trans
    (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith))
  have hNb : (N : ℝ) ≤ x^(101/100 : ℝ) := hNx.trans
    (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith))
  have hQb : Q ≤ x^(11/50 : ℝ) := hQN.trans (calc
    _ ≤ (x^(101/100 : ℝ))^(21/100 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg N) hNb (by norm_num)
    _ ≤ _ := by
      rw [← Real.rpow_mul hxp.le]
      exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num))
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      _ < x^(2*v-s) := Real.one_lt_rpow hx (by linarith)
      _ = x^(2*v)*x^(-s) := by rw [← Real.rpow_add hxp, sub_eq_add_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_right hUlo (Real.rpow_nonneg hxp.le _)
  · norm_num
    calc
      _ ≤ (x^(7/20 : ℝ))^2*x^(11/50 : ℝ) :=
        mul_le_mul (pow_le_pow_left₀ hu hUb 2) hQb hq (by positivity)
      _ = x^(23/25 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hxp.le,
          ← Real.rpow_add hxp]; norm_num
      _ < _ := Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)
  · norm_num
    calc
      _ ≤ (x^(101/100 : ℝ))^(7/32 : ℝ)*x^(7/20 : ℝ)*(x^(11/50 : ℝ))^5 :=
        mul_le_mul (mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg N) hNb (by norm_num)) hUb hu
          (by positivity)) (pow_le_pow_left₀ hq hQb 5) (by positivity) (by positivity)
      _ = x^(5347/3200 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hxp.le, ← Real.rpow_mul hxp.le,
          ← Real.rpow_add hxp, ← Real.rpow_add hxp]
        norm_num
      _ < _ := Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)
  · norm_num
    calc
      _ ≤ (x^(7/20 : ℝ))^(23/16 : ℝ)*(x^(11/50 : ℝ))^(73/16 : ℝ) :=
        mul_le_mul (Real.rpow_le_rpow hu hUb (by norm_num))
          (Real.rpow_le_rpow hq hQb (by norm_num)) (by positivity) (by positivity)
      _ = x^(2411/1600 : ℝ) := by
        rw [← Real.rpow_mul hxp.le, ← Real.rpow_mul hxp.le, ← Real.rpow_add hxp]
        norm_num
      _ < _ := Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)

private theorem short_family
    (K : ℕ) (hK : 2 ≤ K) {v b trim width kap : ℝ}
    (hv : 0 < v) (hvmax : v ≤ 1/1000) (hwidth : 0 < width)
    (hkap : 0 < kap) (hsmall : kap ≤ (v/2000)/200)
    (hreserve : trim + width < kap / (4 * (1 + kap)))
    (Q : ℕ → Finset ℕ) (rho : ℕ → ℕ → ℝ)
    (hQshort : ∀ N, 2 ≤ N → ∀ q ∈ Q N, 0 < q ∧ q.Coprime N ∧ |rho N q| ≤ 1 ∧
      (q : ℝ) ≤ (N : ℝ)^(21/100 : ℝ))
    (J₀ : ℕ) (hJ : 2 ≤ J₀)
    {M H E : ℕ+ → Type} [∀ z, Countable (M z)] [∀ z, Countable (H z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, MeasurableSpace (H z)] [∀ z, MeasurableSingletonClass (H z)]
    [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (khol : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (hClassical : ClassicalInputs M H E t khol RM RH lambda RE J₀
      (min (1 / 4 : ℝ) (((((v/2000)) / 280) / 8) / (44 * (kap + 120))))) :
    ∃ N₀ : ℕ,
      let I := {w : ShortRow K v b trim width Q rho // N₀ ≤ w.source.N}
      RestrictedMediumTarget (fun i : I => i.val.atom) := by
  have hgap : 1 / (1 + kap) < 1 - trim - width := by
    have hmul := (lt_div_iff₀ (by positivity : 0 < 4 * (1 + kap))).mp hreserve
    apply (div_lt_iff₀ (by positivity : 0 < 1 + kap)).2
    nlinarith only [hmul, hkap]
  obtain ⟨Ns, hSW, hsrc⟩ := exists_actual_medium_family_nonmodulus_licences K hK
    (b := b) hwidth hkap hv hgap
  let N₀ := max 2 Ns
  let I := {w : ShortRow K v b trim width Q rho // N₀ ≤ w.source.N}
  have hSW' : UniformAuxiliarySW (fun i : I => i.val.atom) 1 := by
    intro A hA
    obtain ⟨D, hD, x₀, hx₀, hBound⟩ := hSW A hA
    refine ⟨D, hD, x₀, hx₀, ?_⟩
    intro i hi k q a hk hq ha
    exact hBound ⟨i.val.source, (le_max_right _ _).trans i.property⟩ hi k q a hk hq ha
  have hAdm (i : I) :
      MediumAdmissible 11 (v/2000) kap (1 / (2048 * Real.exp width)) i.val.atom := by
    let w := i.val
    let s := w.source
    let f := shortCoefficient Q rho s.N
    have hN2 : 2 ≤ s.N := (le_max_left _ _).trans i.property
    obtain ⟨hU, hV, hx, hLo, hHi, hUlo, hUhi, hα, hrough, hβ⟩ :=
      hsrc ⟨s, (le_max_right _ _).trans i.property⟩
    have hres : s.atom.residue.natAbs = s.N := by rw [s.atom_residue, Int.natAbs_natCast]
    have hQle : length w.i ≤ (s.N : ℝ) ^ (21/100 : ℝ) := by
      obtain ⟨q, hq⟩ := w.active
      have hf := (piece_nonzero hq).1
      have hmem : q ∈ Q s.N := by
        by_contra hnot
        exact hf (if_neg hnot)
      exact active_length_le hq (hQshort _ hN2 q hmem).2.2.2
    have hx1 : 1 < s.atom.scale :=
      (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans hx
    have hNum := short_numeric hx1 hv hvmax rfl hsmall hUlo hUhi (length_one_le w.i)
      hQle (by simpa only [hres] using hHi)
    have hArt (q : ℕ) (hq : f q ≠ 0) :
        |f q| ≤ 1 ∧ q.Coprime s.N := by
      have hm : q ∈ Q s.N := by
        by_contra hnot
        exact hq (if_neg hnot)
      have hh := hQshort s.N hN2 q hm
      exact ⟨by simpa only [f, shortCoefficient, if_pos hm] using hh.2.2.1, hh.2.1⟩
    have hUnit (q : ℕ) : |f q| ≤ 1 := by
      by_cases hq : f q = 0
      · simp [hq]
      · exact (hArt q hq).1
    refine ⟨hU, hV, le_rfl, length_one_le w.i, le_rfl, hx, hLo, hHi,
      hNum.1, hNum.2.1, ?_, ?_, hα, hrough, hβ, ?_, ?_, ?_⟩
    · rw [show w.atom.residue.natAbs = s.N from hres]
      exact hNum.2.2.1
    · norm_num [ShortRow.atom, withSecondFactor, NumericGates] at hNum ⊢
      exact hNum.2.2.2
    · intro q _
      change ‖(if q = 1 then 1 else 0 : ℂ)‖ ≤ 1 ∧ _
      by_cases hq : q = 1 <;> simp [hq, ShortRow.atom, withSecondFactor]
    · intro q _
      change ‖(piece f w.i q : ℂ)‖ ≤ 1 ∧
        ((piece f w.i q : ℂ) ≠ 0 → Nat.Coprime q s.atom.residue.natAbs)
      rw [Complex.norm_real, Real.norm_eq_abs, hres]
      refine ⟨piece_unit _ hUnit _ _, fun hn => ?_⟩
      apply piece_coprime f s.N (fun q hq => (hArt q hq).2)
      exact_mod_cast hn
    · intro q _
      change ‖(if q = 1 then 1 else 0 : ℂ)‖ ≤ 1 ∧ _
      by_cases hq : q = 1 <;> simp [hq, ShortRow.atom, withSecondFactor]
  refine ⟨N₀, ?_⟩
  exact f041RestrictedMedium_of_classical_spectral_inputs _ 11 1 J₀ hJ
    (by positivity : 0 < v/2000) (by linarith : v/2000 < 1/100)
    (c₀ := 1 / (2048 * Real.exp width)) hkap.le (by linarith) (by positivity)
    hAdm hSW' t khol RM RH lambda RE hClassical


private theorem short_medium_modes
    (K : ℕ) (hK : 2 ≤ K)
    {v b trim width kap : ℝ} (hv : 0 < v) (hvmax : v ≤ 1/1000) (hwidth : 0 < width)
    (hkap : 0 < kap) (hsmall : kap ≤ (v/2000)/200)
    (hreserve : trim + width < kap / (4 * (1 + kap)))
    (Q : ℕ → Finset ℕ) (rho : ℕ → ℕ → ℝ)
    (hQshort : ∀ N, 2 ≤ N → ∀ q ∈ Q N, 0 < q ∧ q.Coprime N ∧ |rho N q| ≤ 1 ∧
      (q : ℝ) ≤ (N : ℝ)^(21/100 : ℝ))
    (J₀ : ℕ) (hJ : 2 ≤ J₀)
    {Mₛ Hₛ Eₛ : ℕ+ → Type} [∀ z, Countable (Mₛ z)] [∀ z, Countable (Hₛ z)]
    [∀ z, MeasurableSpace (Mₛ z)] [∀ z, MeasurableSingletonClass (Mₛ z)]
    [∀ z, MeasurableSpace (Hₛ z)] [∀ z, MeasurableSingletonClass (Hₛ z)]
    [∀ z, Fintype (Eₛ z)]
    (t : ∀ z, Mₛ z → ℝ) (khol : ∀ z, Hₛ z → ℕ)
    (RM : ∀ z, Bool → Mₛ z → ℤ → ℂ) (RH : ∀ z, Bool → Hₛ z → ℕ → ℂ)
    (lambda : ∀ z, Eₛ z → ℝ) (RE : ∀ z, Bool → Eₛ z → ℤ → ℂ)
    (hClassical : ClassicalInputs Mₛ Hₛ Eₛ t khol RM RH lambda RE J₀
      (min (1 / 4 : ℝ) ((((v/2000) / 280) / 8) / (44 * (kap + 120))))) :
    ∀ A : ℝ, 0 < A → ∃ D : ℝ, 0 < D ∧ ∃ N0 : ℕ, ∀
    (s : Row K b trim width v), N0 ≤ s.N →
    (1 : ℝ) < ((2 ^ s.k : ℕ) : ℝ) →
    (∀ p₀ p₁ : List ℕ, List.Forall₂ Owns s.pair.1 p₀ →
      List.Forall₂ Owns s.pair.2 p₁ → p₀.prod ≤ s.N ∧ p₁.prod ≤ s.N) →
    let QN := Q s.N
    let ρ := rho s.N
    ‖finiteProductSignedError (widenedCarrier width s.N) QN s.N (fun q => (ρ q : ℂ))
      (modeBlockMass K s.N s.j s.order s.pair s.xi)‖ ≤
        ‖s.modeScalar‖ * (D * s.N / Real.log s.N ^ A) := by
  intro A hA
  obtain ⟨Nw, hsave⟩ := short_family K hK hv hvmax (b := b)
    hwidth hkap hsmall hreserve Q rho hQshort J₀ hJ t khol RM RH lambda RE hClassical
  obtain ⟨B, hB, x0, hx0, hbound⟩ := hsave (A + 1) (by positivity)
  have hgap : 1 / (1 + kap) < 1 - trim - width := by
    have hmul := (lt_div_iff₀ (by positivity : 0 < 4 * (1 + kap))).mp hreserve
    apply (div_lt_iff₀ (by positivity : 0 < 1 + kap)).2
    nlinarith only [hmul, hkap]
  obtain ⟨Nm, hmove⟩ := Filter.eventually_atTop.mp
    (eventually_actual_medium_moving_residue K (b := b) hwidth hkap hgap)
  let N0 := max 2 (max Nw (max Nm (max ⌈x0 ^ (1 + kap)⌉₊ ⌈Real.exp 1⌉₊)))
  let C : ℝ := 2048 * Real.exp width
  let c : ℝ := (21 / 100) / Real.log 2 + 1
  have hc : 0 < c := by dsimp [c]; positivity
  let B' : ℝ := B * C * (1 + kap) ^ (A + 1)
  have hB' : 0 < B' := by dsimp [B', C]; positivity
  refine ⟨13 * c * B', by positivity, N0, ?_⟩
  intro s hs hU hCaps QN ρ
  let f := shortCoefficient Q rho s.N
  let I := indices ((s.N : ℝ)^(21/100 : ℝ))
  have hSupport (q : ℕ) (hq : f q ≠ 0) : q ∈ QN := by
    by_contra hn
    exact hq (if_neg hn)
  have hwN : Nw ≤ s.N := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have hmN : Nm ≤ s.N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hs))
  have hN2 : 2 ≤ s.N := (le_max_left _ _).trans hs
  have hCut (q : ℕ) (hq : f q ≠ 0) : (q : ℝ) ≤ (s.N : ℝ)^(21/100 : ℝ) :=
    (hQshort s.N hN2 q (hSupport q hq)).2.2.2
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
  have hf0 : f 0 = 0 := by
    by_contra hn
    exact (lt_irrefl 0) (hQshort s.N hN2 0 (hSupport 0 hn)).1
  have hone (owner : Block) (ho : owner ∈ s.ownerBank) (i : ℕ) :
      ‖(withSecondFactor (s.ownerAtom owner) f i).signedError‖ ≤ B' * s.N / Real.log s.N ^ (A + 1) := by
    obtain ⟨vrow, hNv, hvrow⟩ := s.ownerAtom_in_family ho
    let d := withSecondFactor vrow.atom (shortCoefficient Q rho vrow.N) i
    have heq : withSecondFactor (s.ownerAtom owner) f i = d := by
      dsimp only [d, f]
      rw [hNv, hvrow]
    rw [heq]
    by_cases hActive : ∃ q, piece (shortCoefficient Q rho vrow.N) i q ≠ 0
    · let row : ShortRow K v b trim width Q rho := ⟨vrow, i, hActive⟩
      have hmoving := hmove vrow.N (hNv.symm ▸ hmN) vrow.j vrow.order vrow.pair vrow.witness vrow.occupied
        vrow.i vrow.owner vrow.ps vrow.owns vrow.owner_owns
      dsimp only at hmoving
      rw [← vrow.atom_scale] at hmoving
      have hscaleN : (s.N : ℝ) ≤ d.scale ^ (1 + kap) := by
        change (s.N : ℝ) ≤ vrow.atom.scale ^ (1 + kap)
        rw [← hNv]
        exact hmoving.2.2
      have hx1 : 1 < d.scale :=
        (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans hmoving.1
      have hx₀ : x0 ≤ d.scale := by
        apply (Real.rpow_le_rpow_iff (zero_lt_one.trans hx0).le (zero_lt_one.trans hx1).le (by positivity : 0 < 1 + kap)).mp
        exact ((Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)).trans hscaleN
      have hd := hbound ⟨row, hNv.symm ▸ hwN⟩ hx₀
      have hupper := occupied_medium_owner_scale_bounds K vrow.N (hNv.symm ▸ hN2) hwidth
        vrow.j vrow.order vrow.pair vrow.witness vrow.occupied vrow.i vrow.owner vrow.ps vrow.owns vrow.owner_owns
      have hscaleUpper : d.scale ≤ C * s.N := by
        change vrow.atom.scale ≤ _
        rw [vrow.atom_scale, ← hNv]
        exact hupper.2.2.2.1
      have hlogx : 0 < Real.log d.scale := Real.log_pos hx1
      have hlogs : Real.log s.N ≤ (1 + kap) * Real.log d.scale := by
        have hl := Real.log_le_log (zero_lt_one.trans hN) hscaleN
        rwa [Real.log_rpow (zero_lt_one.trans hx1)] at hl
      have hpows := Real.rpow_le_rpow (by linarith : 0 ≤ Real.log s.N) hlogs
        (by positivity : 0 ≤ A + 1)
      rw [Real.mul_rpow (by positivity : 0 ≤ 1 + kap) hlogx.le] at hpows
      calc
        _ ≤ B * d.scale / Real.log d.scale ^ (A + 1) := hd
        _ ≤ B * (C * s.N) / Real.log d.scale ^ (A + 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hscaleUpper hB.le) (by positivity)
        _ = B' * s.N / ((1 + kap) ^ (A + 1) * Real.log d.scale ^ (A + 1)) := by
          dsimp [B']
          rw [← mul_div_mul_left _ _ (Real.rpow_pos_of_pos (by positivity : 0 < 1 + kap) _).ne']
          ring
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity)
          (Real.rpow_pos_of_pos (by linarith : 0 < Real.log s.N) _) hpows
    · rw [withSecondFactor_error]
      push Not at hActive
      simp only [hActive, Complex.ofReal_zero, zero_mul, sum_const_zero, norm_zero]
      positivity
  have hOwner (owner : Block) (ho : owner ∈ s.ownerBank) :
      ‖∑ q ∈ QN, (ρ q : ℂ) * (s.ownerAtom owner).discrepancy q‖ ≤ c * (B' * s.N / Real.log s.N ^ A) := by
    have hEq : (∑ q ∈ QN, (ρ q : ℂ) * (s.ownerAtom owner).discrepancy q) =
        ∑ q ∈ QN, (f q : ℂ) * (s.ownerAtom owner).discrepancy q := by
      refine sum_congr rfl fun q hq => ?_
      simp only [f, shortCoefficient, show q ∈ Q s.N from hq, if_pos, ρ]
    rw [hEq, sum_factor_eq_dyadic QN I f hSupport (reconstruct f _ hf0 hCut)]
    simp_rw [← withSecondFactor_error]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ ∈ I, B' * s.N / Real.log s.N ^ (A + 1) :=
        sum_le_sum fun i _ => hone owner ho i
      _ = (I.card : ℝ) * (B' * s.N / Real.log s.N ^ (A + 1)) := by simp
      _ ≤ (c * Real.log s.N) * (B' * s.N / Real.log s.N ^ (A + 1)) :=
        mul_le_mul_of_nonneg_right
          (card_indices_le hN hlogN (by norm_num : (0 : ℝ) ≤ 21/100) le_rfl) (by positivity)
      _ = _ := by
        rw [Real.rpow_add (by linarith : 0 < Real.log s.N), Real.rpow_one]
        field_simp
  rw [s.mode_error_eq_sum_medium_discrepancies hN2 hwidth hU hCaps QN, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ s.ownerBank, c * (B' * s.N / Real.log s.N ^ A) :=
      sum_le_sum fun owner ho => hOwner owner ho
    _ = (s.ownerBank.card : ℝ) * (c * (B' * s.N / Real.log s.N ^ A)) := by simp
    _ ≤ 13 * (c * (B' * s.N / Real.log s.N ^ A)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast s.ownerBank_card) (by positivity)
    _ = _ := by ring


open scoped Topology
open P4B
open P3BActualSmoothBlockOrders P3BActualMediumSlot P3BActualNoMediumRetainedModes
open P3BActualSmoothChartPartition P3BActualSmoothProjectedCharts P3BActualSmoothReciprocalLogJets
open ActualHBMediumBranchPartition
open private blockPairMass_eq_zero_of_unoccupied from ImbalancedChen.P3BActualRetainedModeChartBudget
open private eventually_paired_block_of_retained_modes projected_order_of_paired_blocks
  eventually_paired_smooth_of_projected_orders from ImbalancedChen.P3BAll16ActualPairedSmoothPP

/-- The signed discrepancy on the actual paired source for positive,
coprime, one-bounded modulus weights below the one-factor threshold.
The identical coefficient enters the count and coprime mean. -/
theorem eventually_short_moduli_occupied_retained_modes
    (P K : ℕ) (hK : 2 ≤ K)
    {v b trim width kap alpha a : ℝ} (hv : 0 < v) (hvmax : v ≤ 1/1000)
    (hb : 0 < b) (hwidth : 0 < width)
    (hkap : 0 < kap) (hsmall : kap ≤ (v/2000)/200)
    (hreserve : trim + width < kap / (4 * (1 + kap)))
    (hshort : 18 * v < a) (hgapExponent : a < alpha)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b trim - alpha)
    (Q : ℕ → Finset ℕ) (rho : ℕ → ℕ → ℝ)
    (hQshort : ∀ N, 2 ≤ N → ∀ q ∈ Q N, 0 < q ∧ q.Coprime N ∧ |rho N q| ≤ 1 ∧
      (q : ℝ) ≤ (N : ℝ)^(21/100 : ℝ))
    (J₀ : ℕ) (hJ : 2 ≤ J₀)
    {Mₛ Hₛ Eₛ : ℕ+ → Type} [∀ z, Countable (Mₛ z)] [∀ z, Countable (Hₛ z)]
    [∀ z, MeasurableSpace (Mₛ z)] [∀ z, MeasurableSingletonClass (Mₛ z)]
    [∀ z, MeasurableSpace (Hₛ z)] [∀ z, MeasurableSingletonClass (Hₛ z)]
    [∀ z, Fintype (Eₛ z)]
    (t : ∀ z, Mₛ z → ℝ) (khol : ∀ z, Hₛ z → ℕ)
    (RM : ∀ z, Bool → Mₛ z → ℤ → ℂ) (RH : ∀ z, Bool → Hₛ z → ℕ → ℂ)
    (lambda : ∀ z, Eₛ z → ℝ) (RE : ∀ z, Bool → Eₛ z → ℤ → ℂ)
    (hClassical : ClassicalInputs Mₛ Hₛ Eₛ t khol RM RH lambda RE J₀
      (min (1 / 4 : ℝ) ((((v/2000) / 280) / 8) / (44 * (kap + 120))))) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      let QN := Q N
      let ρ := rho N
      ∀ (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) (pair : List Block × List Block),
        pair ∈ blockPairBank N order →
        (∃ t : Fin 2 → Fin (N + 1), blockPairWeight K b trim width N j order pair t ≠ 0) →
        ∀ xi : EuclideanSpace ℝ (Fin 2), ‖xi‖ ≤ 1 + Real.log (N : ℝ) →
          ‖finiteProductSignedError (widenedCarrier width N) QN N (fun q => (ρ q : ℂ))
            (modeBlockMass K N j order pair xi)‖ ≤ D * N / Real.log N ^ P := by
  obtain ⟨D, hD, Nv, hmode⟩ := short_medium_modes K hK hv hvmax (b := b)
    hwidth hkap hsmall hreserve Q rho hQshort J₀ hJ t khol RM RH lambda RE hClassical
    ((P + 2 : ℕ) : ℝ) (by positivity)
  have hscaleGap : 1 / (1 + kap) < 1 - trim - width := by
    have hmul := (lt_div_iff₀ (by positivity : 0 < 4 * (1 + kap))).mp hreserve
    apply (div_lt_iff₀ (by positivity : 0 < 1 + kap)).2
    nlinarith only [hmul, hkap]
  have ha : 0 < a := by linarith
  have hgapA : 2 * width ≤ P4BOuterRampRoughness.baseline b trim - a := by linarith
  refine ⟨36 * D + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop Nv, eventually_ge_atTop (2 : ℕ), eventually_one_le_nat_log,
    eventually_occupied_medium_mode_error_eq_atom_sum K hb hwidth hv hshort hgapExponent hgap,
    eventually_owned_group_products_le_target K hb hwidth ha hgapA,
    eventually_actual_medium_owner_local_window K hK (b := b) hwidth hkap hv hscaleGap,
    eventually_occupied_noMedium_retainedMode_logAccuracy_of_modulus_support
      K P hb hwidth hv hshort hgapExponent hgap (by linarith)] with
    N hNv hN hlog hRows hCaps hWin hLong
  intro QN ρ j order pair hbank hocc xi hxi
  obtain ⟨witness, hw⟩ := hocc
  cases hbranch : firstMedium (originalLower (completeChartScale j) v)
      (originalUpper (completeChartScale j) v) (pair.1 ++ pair.2) with
  | none =>
    have hArt (q : ℕ) (hq : q ∈ QN) := hQshort N hN q hq
    have hQ : QN ⊆ Ioc 0 ⌊(N : ℝ) ^ (3/5 : ℝ)⌋₊ := by
      intro q hq
      exact mem_Ioc.mpr ⟨(hArt q hq).1, Nat.le_floor ((hArt q hq).2.2.2.trans
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)))⟩
    have hbound := hLong QN (fun q => (ρ q : ℂ)) hQ
      (fun q hq => (hArt q hq).2.1.symm)
      (fun q hq => by simpa only [ρ,Complex.norm_real,Real.norm_eq_abs] using (hArt q hq).2.2.1)
      j order pair hbank ⟨witness, hw⟩ hbranch xi hxi
    apply hbound.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ 36 * D + 1 by linarith only [hD]) (Nat.cast_nonneg N)
  | some pos =>
    let seed : MediumAtom :=
      ⟨1, 1, 1, 1, 1, N, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
    obtain ⟨s, hsn, hsj, hso, hsp, hsxi, _, _, _, _⟩ :=
      hRows j order pair witness hbank hw pos hbranch xi hxi seed
    have hsN : 2 ≤ s.N := hsn.symm ▸ hN
    rw [← hsn] at hWin hCaps
    have hMed := (firstMedium_some s.first).choose_spec.1
    have hLocal := hWin s.j s.order s.pair s.witness s.occupied s.i s.owner s.ps
      s.owns s.owner_owns hMed s.xi s.retained
    dsimp only at hLocal
    rw [s.dyadic] at hLocal
    have hBound := hmode s (hsn.symm ▸ hNv) hLocal.1
      (hCaps s.j s.order s.pair s.witness s.occupied)
    have hslog : 1 ≤ Real.log s.N := hsn.symm ▸ hlog
    have hScalar := modeScalar_norm_le_log_sq s hsN hslog
    dsimp only at hBound
    rw [hsn, hsj, hso, hsp, hsxi, Real.rpow_natCast] at hBound
    rw [hsn] at hScalar
    calc
      _ ≤ ‖s.modeScalar‖ * (D * (N : ℝ) / Real.log N ^ (P + 2)) := hBound
      _ ≤ (36 * Real.log N ^ 2) * (D * (N : ℝ) / Real.log N ^ (P + 2)) :=
        mul_le_mul_of_nonneg_right hScalar (by positivity)
      _ = 36 * D * (N : ℝ) / Real.log N ^ P := by rw [pow_add]; field_simp
      _ ≤ _ := by gcongr; linarith

/-- The occupied retained modes on a fixed subcarrier of the original
low physical compact moduli. This permits removing the moduli already
paid by the rough-rank-two estimate without altering their coefficient. -/
theorem eventually_compact_short_subset_occupied_retained_modes
    (P K : ℕ) (hK : 2 ≤ K)
    {v b trim width kap alpha a : ℝ} (hv : 0 < v) (hvmax : v ≤ 1/1000)
    (hb : 0 < b) (hwidth : 0 < width)
    (hkap : 0 < kap) (hsmall : kap ≤ (v/2000)/200)
    (hreserve : trim + width < kap / (4 * (1 + kap)))
    (hshort : 18 * v < a) (hgapExponent : a < alpha)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b trim - alpha)
    {e h epsilon : ℝ} (he₀ : 0 ≤ e) (he : e ≤ 1/384) (hepsilon : epsilon ≤ e)
    (mesh : ℕ) (cap : ℕ → ℕ)
    (Q : ℕ → Finset ℕ) (hQshort : ∀ N, Q N ⊆ compactShortModuli e h epsilon mesh N cap)
    (J₀ : ℕ) (hJ : 2 ≤ J₀)
    {Mₛ Hₛ Eₛ : ℕ+ → Type} [∀ z, Countable (Mₛ z)] [∀ z, Countable (Hₛ z)]
    [∀ z, MeasurableSpace (Mₛ z)] [∀ z, MeasurableSingletonClass (Mₛ z)]
    [∀ z, MeasurableSpace (Hₛ z)] [∀ z, MeasurableSingletonClass (Hₛ z)]
    [∀ z, Fintype (Eₛ z)]
    (t : ∀ z, Mₛ z → ℝ) (khol : ∀ z, Hₛ z → ℕ)
    (RM : ∀ z, Bool → Mₛ z → ℤ → ℂ) (RH : ∀ z, Bool → Hₛ z → ℕ → ℂ)
    (lambda : ∀ z, Eₛ z → ℝ) (RE : ∀ z, Bool → Eₛ z → ℤ → ℂ)
    (hClassical : ClassicalInputs Mₛ Hₛ Eₛ t khol RM RH lambda RE J₀
      (min (1 / 4 : ℝ) ((((v/2000) / 280) / 8) / (44 * (kap + 120))))) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      let QN := Q N
      let ρ := attachedUpperCoefficient 1 thirdPrefixRho epsilon
        (fun M => actualExtendedThirdCompactUpperPolicy e h mesh M false) cap N
      ∀ (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) (pair : List Block × List Block),
        pair ∈ blockPairBank N order →
        (∃ t : Fin 2 → Fin (N + 1), blockPairWeight K b trim width N j order pair t ≠ 0) →
        ∀ xi : EuclideanSpace ℝ (Fin 2), ‖xi‖ ≤ 1 + Real.log (N : ℝ) →
          ‖finiteProductSignedError (widenedCarrier width N) QN N (fun q => (ρ q : ℂ))
            (modeBlockMass K N j order pair xi)‖ ≤ D * N / Real.log N ^ P := by
  let rho (N : ℕ) := attachedUpperCoefficient 1 thirdPrefixRho epsilon
    (fun M => actualExtendedThirdCompactUpperPolicy e h mesh M false) cap N
  have hQ (N : ℕ) (hN : 2 ≤ N) (q : ℕ) (hq : q ∈ Q N) :
      0 < q ∧ q.Coprime N ∧ |rho N q| ≤ 1 ∧ (q : ℝ) ≤ (N : ℝ)^(21/100 : ℝ) := by
    obtain ⟨ha,hcut⟩ := mem_filter.mp (hQshort N hq)
    have hg := activeModuli_geometry e h epsilon mesh N cap hN he₀ he hepsilon ha
    exact ⟨hg.1,hg.2.2.1,by simpa only [rho,Complex.norm_real,Real.norm_eq_abs] using hg.2.2.2.1,hcut⟩
  exact eventually_short_moduli_occupied_retained_modes P K hK hv hvmax hb hwidth hkap hsmall
    hreserve hshort hgapExponent hgap Q rho hQ J₀ hJ t khol RM RH lambda RE hClassical

/-- The low physical moduli of the actual compact upper coefficient pay
the occupied retained modes in both Heath--Brown branches. -/
theorem eventually_compact_short_occupied_retained_modes
    (P K : ℕ) (hK : 2 ≤ K)
    {v b trim width kap alpha a : ℝ} (hv : 0 < v) (hvmax : v ≤ 1/1000)
    (hb : 0 < b) (hwidth : 0 < width)
    (hkap : 0 < kap) (hsmall : kap ≤ (v/2000)/200)
    (hreserve : trim + width < kap / (4 * (1 + kap)))
    (hshort : 18 * v < a) (hgapExponent : a < alpha)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b trim - alpha)
    {e h epsilon : ℝ} (he₀ : 0 ≤ e) (he : e ≤ 1/384) (hepsilon : epsilon ≤ e)
    (mesh : ℕ) (cap : ℕ → ℕ) (J₀ : ℕ) (hJ : 2 ≤ J₀)
    {Mₛ Hₛ Eₛ : ℕ+ → Type} [∀ z, Countable (Mₛ z)] [∀ z, Countable (Hₛ z)]
    [∀ z, MeasurableSpace (Mₛ z)] [∀ z, MeasurableSingletonClass (Mₛ z)]
    [∀ z, MeasurableSpace (Hₛ z)] [∀ z, MeasurableSingletonClass (Hₛ z)]
    [∀ z, Fintype (Eₛ z)]
    (t : ∀ z, Mₛ z → ℝ) (khol : ∀ z, Hₛ z → ℕ)
    (RM : ∀ z, Bool → Mₛ z → ℤ → ℂ) (RH : ∀ z, Bool → Hₛ z → ℕ → ℂ)
    (lambda : ∀ z, Eₛ z → ℝ) (RE : ∀ z, Bool → Eₛ z → ℤ → ℂ)
    (hClassical : ClassicalInputs Mₛ Hₛ Eₛ t khol RM RH lambda RE J₀
      (min (1 / 4 : ℝ) ((((v/2000) / 280) / 8) / (44 * (kap + 120))))) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      let Q := compactShortModuli e h epsilon mesh N cap
      let ρ := attachedUpperCoefficient 1 thirdPrefixRho epsilon
        (fun M => actualExtendedThirdCompactUpperPolicy e h mesh M false) cap N
      ∀ (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) (pair : List Block × List Block),
        pair ∈ blockPairBank N order →
        (∃ t : Fin 2 → Fin (N + 1), blockPairWeight K b trim width N j order pair t ≠ 0) →
        ∀ xi : EuclideanSpace ℝ (Fin 2), ‖xi‖ ≤ 1 + Real.log (N : ℝ) →
          ‖finiteProductSignedError (widenedCarrier width N) Q N (fun q => (ρ q : ℂ))
            (modeBlockMass K N j order pair xi)‖ ≤ D * N / Real.log N ^ P := by
  exact eventually_compact_short_subset_occupied_retained_modes P K hK
    hv hvmax hb hwidth hkap hsmall hreserve hshort hgapExponent hgap he₀ he hepsilon
    mesh cap (fun N => compactShortModuli e h epsilon mesh N cap) (fun _ => Subset.rfl)
    J₀ hJ t khol RM RH lambda RE hClassical

/-- The original smooth paired PP restricted to the low physical moduli
of the compact upper coefficient. Both HB branches use the same restriction
and preserve the actual coefficient on it. -/
theorem eventually_compact_short_smooth_signedPP
    (K : ℕ) (hK : 2 ≤ K)
    {v b trim width kap alpha a : ℝ} (hv : 0 < v) (hvmax : v ≤ 1/1000)
    (hb : 0 < b) (hwidth : 0 < width)
    (hkap : 0 < kap) (hsmall : kap ≤ (v/2000)/200)
    (hreserve : trim + width < kap / (4 * (1 + kap)))
    (hshort : 18 * v < a) (hgapExponent : a < alpha)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b trim - alpha)
    {e h epsilon : ℝ} (he₀ : 0 ≤ e) (he : e ≤ 1/384) (hepsilon : epsilon ≤ e)
    (mesh : ℕ) (cap : ℕ → ℕ) (J₀ : ℕ) (hJ : 2 ≤ J₀)
    {Mₛ Hₛ Eₛ : ℕ+ → Type} [∀ z, Countable (Mₛ z)] [∀ z, Countable (Hₛ z)]
    [∀ z, MeasurableSpace (Mₛ z)] [∀ z, MeasurableSingletonClass (Mₛ z)]
    [∀ z, MeasurableSpace (Hₛ z)] [∀ z, MeasurableSingletonClass (Hₛ z)]
    [∀ z, Fintype (Eₛ z)]
    (t : ∀ z, Mₛ z → ℝ) (khol : ∀ z, Hₛ z → ℕ)
    (RM : ∀ z, Bool → Mₛ z → ℤ → ℂ) (RH : ∀ z, Bool → Hₛ z → ℕ → ℂ)
    (lambda : ∀ z, Eₛ z → ℝ) (RE : ∀ z, Bool → Eₛ z → ℤ → ℂ)
    (hClassical : ClassicalInputs Mₛ Hₛ Eₛ t khol RM RH lambda RE J₀
      (min (1 / 4 : ℝ) ((((v/2000) / 280) / 8) / (44 * (kap + 120))))) :
    ∀ A : ℝ, 0 < A → ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      let Q := compactShortModuli e h epsilon mesh N cap
      let ρ := attachedUpperCoefficient 1 thirdPrefixRho epsilon
        (fun M => actualExtendedThirdCompactUpperPolicy e h mesh M false) cap N
      |primeProductSignedError 2 N N Q ρ
        (smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff trim N) width)| ≤
        D * N / Real.log N ^ A := by
  intro A _hA
  let P := ⌈A⌉₊
  have ha : 0 < a := by linarith
  have hgapA : 2 * width ≤ P4BOuterRampRoughness.baseline b trim - a := by linarith
  obtain ⟨D, hD, hModes⟩ := eventually_compact_short_occupied_retained_modes (P + 14) K hK (h := h)
    hv hvmax hb hwidth hkap hsmall hreserve hshort hgapExponent hgap he₀ he hepsilon
    mesh cap J₀ hJ t khol RM RH lambda RE hClassical
  obtain ⟨E, hE, hFourier⟩ := eventually_paired_block_of_retained_modes
    (P + 14) K b trim width hwidth (θ := 21 / 100) (by norm_num) (by norm_num) hD.le
  have hC : 0 ≤ (1 / Real.log 2 + 2) ^ 12 * E := by positivity
  obtain ⟨C, hCpos, hReturn⟩ := eventually_paired_smooth_of_projected_orders P K
    hb ha hwidth hgapA (K := 1) (theta := 21 / 100) zero_lt_one (by norm_num) (by norm_num) hC
  refine ⟨C, hCpos, ?_⟩
  filter_upwards [hReturn, hModes, hFourier, eventually_one_le_nat_log, eventually_ge_atTop (2 : ℕ),
    eventually_active_chart_logScale_ge_two hb ha hwidth hgapA] with
    N hReturnN hModeN hFourierN hlog hN hPlateau
  intro Q ρ
  have hArt (q : ℕ) (hq : q ∈ Q) :=
    activeModuli_geometry e h epsilon mesh N cap hN he₀ he hepsilon (mem_filter.mp hq).1
  have hQ : Q ⊆ Ioc 0 ⌊(N : ℝ)^(21/100 : ℝ)⌋₊ :=
    fun q hq => mem_Ioc.mpr ⟨(hArt q hq).1, Nat.le_floor (mem_filter.mp hq).2⟩
  calc
    _ ≤ C * (N : ℝ) / Real.log N ^ P := by
      apply hReturnN Q ρ
      · exact fun q hq _ => ⟨(hArt q hq).1, by simpa only [one_mul] using (mem_filter.mp hq).2⟩
      · intro q hq _
        simpa only [Complex.norm_real, Real.norm_eq_abs] using (hArt q hq).2.2.2.1
      · dsimp only
        intro j _ order
        apply projected_order_of_paired_blocks (P + 2) K b trim width N j order _ Q (fun q => (ρ q : ℂ)) hE hlog
        intro pair hpair
        by_cases hOcc : ∃ p, blockPairWeight K b trim width N j order pair p ≠ 0
        · obtain ⟨p, hp⟩ := hOcc
          have hchart : chartWeight b trim width N j p ≠ 0 := by
            intro hz
            apply hp
            simp only [blockPairWeight, hz, Complex.ofReal_zero, zero_mul]
          exact hFourierN j (hPlateau j p hchart).2 order pair Q (fun q => (ρ q : ℂ)) hQ
            (fun q hq => (hArt q hq).2.2.2.1) (hModeN j order pair hpair ⟨p, hp⟩)
        · rw [blockPairMass_eq_zero_of_unoccupied K b trim width N j order pair hOcc]
          simp only [finiteProductSignedError, Pi.zero_apply, zero_mul, sum_const_zero, mul_zero, norm_zero]
          positivity
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlog (Nat.le_ceil A)


end
end ImbalancedChen.P5Z.ActualComputedWLocalScale

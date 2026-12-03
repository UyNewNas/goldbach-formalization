import ImbalancedChen.P3BActualTaggedHighRank

/-! F043 on the unpaid tagged upper moduli with small complete product
of the modulus and the actual F040 selected Medium length. -/
namespace ImbalancedChen.P3BActualTaggedSmallProduct

noncomputable section
open Classical Filter Finset Part3 P3BActualMediumFamily
open P3BActualTaggedRankTwo P5Z.ActualCompactWordMediumReturn
open P5Z.U1011OriginalFifteenMediumNumericGates
open P5Z.ActualComputedWLocalScale (modeScalar_norm_le_log_sq)
open Part3.M001.F041Drappeau20261203 MeasureTheory
open scoped BigOperators Topology
open private factorTest from ImbalancedChen.P3BActualCompactWordMediumReturn
open private Row.atom_product_mem_widened from ImbalancedChen.P3BActualMediumAtomSum

/-- The part of the literal F043 remainder that can be put entirely in
the third modulus slot for this actual Medium atom. -/
def smallProductModuli (N cap : ℕ) (w z ζ : ℝ) (d : MediumAtom) : Finset ℕ :=
  (P4AUpperTaggedBetaAttachment.support N cap w z \ paidModuli N cap w z).filter
    fun q => (q : ℝ) * d.U ≤ d.scale ^ (1/2 - ζ)

private theorem third_slot_gates {N : ℕ} {x U E ζ κ : ℝ}
    (hN : 2 ≤ N) (hx : 1 < x) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκmax : κ ≤ (ζ / 2000) / 200)
    (hU : 1 ≤ U) (hUlo : x^(2*ζ) ≤ U)
    (hE : 1 ≤ E) (hUE : U*E ≤ x^(1/2 - ζ)) (hNx : (N:ℝ) ≤ x^(1+κ)) :
    NumericGates N x U 1 1 E (ζ/2000) := by
  have hx' := zero_lt_one.trans hx
  have hU' := zero_lt_one.trans_le hU
  have hE' := zero_lt_one.trans_le hE
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog := Real.log_pos hx
  have hlogU := Real.log_nonneg hU
  have hlogE := Real.log_nonneg hE
  have hsum := Real.log_le_log (mul_pos hU' hE') hUE
  rw [Real.log_mul hU'.ne' hE'.ne', Real.log_rpow hx'] at hsum
  have hζlog := mul_pos hζ hlog
  have hrate := Real.log_le_log hN' hNx
  rw [Real.log_rpow hx'] at hrate
  have hslog : (ζ/2000)*Real.log x ≤ Real.log x/10000 := by
    have h := mul_le_mul_of_nonneg_right (show ζ/2000 ≤ (1:ℝ)/10000 by linarith) hlog.le
    linarith
  have hklog : κ*Real.log x ≤ Real.log x/100 := by
    have h := mul_le_mul_of_nonneg_right (show κ ≤ (1:ℝ)/100 by linarith) hlog.le
    linarith
  simp only [NumericGates, mul_one, one_pow, Real.one_rpow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      1 < x^(2*ζ - ζ/2000) := Real.one_lt_rpow hx (by linarith)
      _ = x^(2*ζ)*x^(-(ζ/2000)) := by rw [sub_eq_add_neg, Real.rpow_add hx']
      _ ≤ U*x^(-(ζ/2000)) := mul_le_mul_of_nonneg_right hUlo (by positivity)
  · apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_rpow hx']
    push_cast
    nlinarith only [hsum, hζlog]
  · apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hU'.ne', Real.log_rpow hN', Real.log_pow,
      Real.log_rpow hx']
    push_cast
    nlinarith only [hrate, hklog, hsum, hlogU, hslog, hζlog, hlog]
  · apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hU', Real.log_rpow hE',
      Real.log_rpow hx']
    nlinarith only [hsum, hlogU, hslog, hζlog, hlog]

/-- The actual retained F040 mode scalar and the sum over its owners,
restricted to their unpaid upper-tagged moduli with qU ≤ x^(1/2 - ζ).
The complete discrepancy in the F041 return is unchanged. -/
theorem eventually_tagged_smallProduct_occupied_medium_modes
    (K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ ω ell : ℝ}
    (hwidth : 0 < width) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hκmax : κ ≤ (ζ/2000)/200)
    (hgap : 1/(1+κ) < 1-trim-width)
    (hω : 0 < ω) (hell : ell ≤ 1/1000)
    (cap : ℕ → ℕ) (tau : ℝ) (keep : ℕ → List ℕ → Bool) (tag : ℕ → ℕ → List Bool)
    (J : ℕ) (hJ : 2 ≤ J)
    {M H E : ℕ+ → Type} [∀ z, Countable (M z)] [∀ z, Countable (H z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, MeasurableSpace (H z)] [∀ z, MeasurableSingletonClass (H z)]
    [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (khol : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (inputs : ClassicalInputs M H E t khol RM RH lambda RE J
      (min (1/4 : ℝ) ((((ζ/2000)/280)/8)/(44*(κ+120))))) (A : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      let w := (N : ℝ)^ω
      let z := (N : ℝ)^(19/96 : ℝ)
      let L := (N : ℝ)^ell
      let ρ := P4AUpperTaggedBetaAttachment.rho (keep N) (tag N) N (cap N) w z tau L
      ∀ s : Row K b trim width ζ, s.N = N →
        ‖s.modeScalar * ∑ owner ∈ s.ownerBank,
          ∑ q ∈ smallProductModuli N (cap N) w z ζ (s.ownerAtom owner),
            (ρ q : ℂ) * (s.ownerAtom owner).discrepancy q‖ ≤ D*N / Real.log N ^ A := by
  obtain ⟨D, hD, hSave⟩ := eventually_actual_squarefree_tensor_saving K hK (b := b)
    hwidth hζ hζmax hκ hκmax hgap hω J hJ t khol RM RH lambda RE inputs (A+2)
  obtain ⟨Ns, _, hSrc⟩ := exists_actual_medium_family_nonmodulus_licences K hK (b := b)
    hwidth hκ hζ hgap
  let C : ℝ := 2048*Real.exp width
  have hC : 0 < C := by dsimp [C]; positivity
  have hpow := eventually_const_mul_rpow_le_rpow (C^(1/2 - ζ))
    (show 1/2 - ζ < (1/2 : ℝ) by linarith)
  refine ⟨36*13*D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_ge_atTop Ns,
    eventually_one_le_nat_log, hSave, hpow] with N hN hNs hlog hSave hpow
  intro w z L ρ s hs
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hN0 := zero_lt_one.trans hN1
  let err (owner : P5Z.HBRightClosedDyadicRoles.Block) : ℂ :=
    ∑ q ∈ smallProductModuli N (cap N) w z ζ (s.ownerAtom owner),
      (ρ q : ℂ) * (s.ownerAtom owner).discrepancy q
  have howner (owner) (ho : owner ∈ s.ownerBank) : ‖err owner‖ ≤ D*N / Real.log N ^ (A+2) := by
    obtain ⟨v, hvN, hv⟩ := s.ownerAtom_in_family ho
    have hvN' := hvN.trans hs
    obtain ⟨hU, _, hxLarge, hxlow, hNx, hUlo, hUhi, _, _, _⟩ :=
      hSrc ⟨v, hvN'.symm ▸ hNs⟩
    have hx : 1 < v.atom.scale := (Real.one_lt_exp_iff.mpr (Real.exp_pos _)).trans hxLarge
    have hres : v.atom.residue.natAbs = N := by rw [v.atom_residue, Int.natAbs_natCast, hvN']
    change (1/C)*v.atom.scale ≤ (v.atom.residue.natAbs:ℝ) at hxlow
    change (v.atom.residue.natAbs:ℝ) ≤ v.atom.scale^(1+κ) at hNx
    rw [hres] at hxlow hNx
    have hxN : v.atom.scale ≤ C*N := by
      have h := (div_le_iff₀ hC).mp (show v.atom.scale / C ≤ (N:ℝ) by
        simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hxlow)
      simpa only [mul_comm] using h
    let E₃ := v.atom.scale^(1/2 - ζ)/v.atom.U
    have hE₃ : 1 ≤ E₃ := (le_div_iff₀ (zero_lt_one.trans_le hU)).mpr (by
      simpa only [one_mul] using hUhi.trans (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)))
    have hUE : v.atom.U*E₃ = v.atom.scale^(1/2 - ζ) := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ (zero_lt_one.trans_le hU).ne'
    have hEN : E₃ < N := by
      calc
        _ ≤ v.atom.scale^(1/2 - ζ) := div_le_self (by positivity) hU
        _ ≤ (C*N)^(1/2 - ζ) := Real.rpow_le_rpow (by positivity) hxN (by linarith)
        _ = C^(1/2 - ζ) * (N:ℝ)^(1/2 - ζ) := Real.mul_rpow hC.le hN0.le
        _ ≤ (N:ℝ)^(1/2:ℝ) := hpow
        _ < N := by
          simpa only [Real.rpow_one] using
            Real.rpow_lt_rpow_of_exponent_lt hN1 (by norm_num : (1/2:ℝ) < 1)
    let B := smallProductModuli N (cap N) w z ζ v.atom
    let u (a : ℕ) : ℂ := if a = 1 then 1 else 0
    let f (q : ℕ) : ℂ := if q ∈ B then (ρ q : ℂ) else 0
    have hu (q : ℕ) : ‖u q‖ ≤ 1 := by unfold u; split_ifs <;> simp
    have huu (q : ℕ) (hq : u q ≠ 0) :
        q ∈ ({1} : Finset ℕ) ∧ 0 < q ∧ q.Coprime N ∧ (q : ℝ) ≤ 1 := by
      have h : q = 1 := by_contra fun hn => hq (if_neg hn)
      simp [h]
    have hf (q : ℕ) : ‖f q‖ ≤ 1 := by
      unfold f
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact P4AUpperTaggedBetaAttachment.rho_abs_le_one _ _ _ _ _ _ _ _ _
      · simp
    have hfB (q : ℕ) (hq : f q ≠ 0) : q ∈ B := by_contra fun hn => hq (if_neg hn)
    have hff (q : ℕ) (hq : f q ≠ 0) :
        q ∈ B ∧ 0 < q ∧ q.Coprime N ∧ (q : ℝ) ≤ E₃ := by
      have hmem := hfB q hq
      obtain ⟨hrem, hsize⟩ := mem_filter.mp hmem
      have hqQ := (mem_sdiff.mp hrem).1
      exact ⟨hmem,
        Nat.pos_of_ne_zero (P4AUpperTaggedBetaAttachment.support_squarefree _ _ _ _ hqQ).ne_zero,
        P4AUpperTaggedBetaAttachment.support_coprime_target _ _ _ _ hqQ,
        (le_div_iff₀ (zero_lt_one.trans_le hU)).mpr hsize⟩
    have hSource (n : ℕ) (hn : n ∈ v.atom.alphaCarrier) (m : ℕ) (hm : m ∈ v.atom.betaCarrier)
        (hne : v.atom.alpha n * v.atom.beta m ≠ 0) :
        n*m ∈ Icc 1 ⌈4096 * (Real.exp width * (N : ℝ))⌉₊ := by
      rw [hv] at hn hm hne
      rw [← hs]
      exact Row.atom_product_mem_widened s (hs.symm ▸ hN) hwidth owner n m hn hm hne
    have hprod (a b c : ℕ) (h : u a * u b * f c ≠ 0) :
        a*b*c ∈ Icc 1 N ∧ ∃ t d : ℕ, a*b*c = t*d ∧ Squarefree t ∧
          ∀ p : ℕ, p.Prime → p ∣ d → (N : ℝ)^ω ≤ (p : ℝ) := by
      obtain ⟨⟨ha, hb⟩, hc⟩ := mul_ne_zero_iff.mp h |>.imp_left mul_ne_zero_iff.mp
      have ha' := mem_singleton.mp (huu a ha).1
      have hb' := mem_singleton.mp (huu b hb).1
      rw [ha', hb', one_mul, one_mul]
      have hq := (mem_sdiff.mp (mem_filter.mp (hfB c hc)).1)
      have hrho : ρ c ≠ 0 := fun hz =>
        hc (by simp only [f, if_pos (hfB c hc), hz, Complex.ofReal_zero])
      obtain ⟨a', ha', d', hd', hEq, _, _⟩ :=
        nonpaid_active_factors hN hell (keep N) (tag N) hq.1 hrho hq.2
      refine ⟨mem_Icc.mpr ⟨(hff c hc).2.1, ?_⟩, a', d', hEq,
        actualSmallRosserSupport_squarefree _ _ _ ha', ?_⟩
      · exact_mod_cast ((hff c hc).2.2.2.trans hEN.le)
      · intro p hp hdvd
        have hr := P2LowerFiniteCellRounding.universe_rough _ _ _ _ hd'
        exact hr.2 p (hp.mem_primeFactors hdvd hr.1)
    have hnum := third_slot_gates hN hx hζ hζmax hκmax hU hUlo hE₃ hUE.le hNx
    have hBound := hSave v hvN' hSource {1} {1} B u u f 1 1 E₃ le_rfl le_rfl hE₃
      (by simpa only [one_mul] using hEN) hnum (fun q => ⟨hu q, hu q, hf q⟩)
      huu huu hff hprod
    have hEq : factorTest {1} {1} B u u f v.atom = err owner := by
      unfold factorTest err
      rw [sum_singleton, sum_singleton]
      rw [← hv]
      apply sum_congr rfl
      intro q hq
      have hsf := P4AUpperTaggedBetaAttachment.support_squarefree _ _ _ _
        (mem_sdiff.mp (mem_filter.mp hq).1).1
      simp [u, f, B, hq, hsf]
    rwa [hEq] at hBound
  have hsum : ‖∑ owner ∈ s.ownerBank, err owner‖ ≤ 13*(D*N / Real.log N ^ (A+2)) := by
    calc
      _ ≤ ∑ _owner ∈ s.ownerBank, D*N / Real.log N ^ (A+2) :=
        (norm_sum_le _ _).trans (sum_le_sum howner)
      _ = (s.ownerBank.card : ℝ)*(D*N / Real.log N ^ (A+2)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast s.ownerBank_card) (by positivity)
  have hsc := modeScalar_norm_le_log_sq s (hs.symm ▸ hN) (hs.symm ▸ hlog)
  rw [hs] at hsc
  change ‖s.modeScalar * ∑ owner ∈ s.ownerBank, err owner‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ (36*Real.log N ^ 2) * (13*(D*N / Real.log N ^ (A+2))) :=
      mul_le_mul hsc hsum (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; field_simp

end
end ImbalancedChen.P3BActualTaggedSmallProduct

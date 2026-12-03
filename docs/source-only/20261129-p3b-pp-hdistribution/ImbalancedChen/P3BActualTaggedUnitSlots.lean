import ImbalancedChen.P3BActualTaggedSmallProduct

/-! F043: the part of the unpaid tagged coefficient that fits into
one of the three original F041 modulus slots. -/
namespace ImbalancedChen.P3BActualTaggedUnitSlots

noncomputable section
open Classical Filter Finset Part3 P3BActualMediumFamily
open P3BActualTaggedRankTwo P5Z.ActualCompactWordMediumReturn
open P5Z.U1011OriginalFifteenMediumNumericGates
open P5Z.ActualComputedWLocalScale (modeScalar_norm_le_log_sq)
open Part3.M001.F041Drappeau20261203 MeasureTheory
open scoped BigOperators Topology
open private factorTest from ImbalancedChen.P3BActualCompactWordMediumReturn
open private Row.atom_product_mem_widened from ImbalancedChen.P3BActualMediumAtomSum

private def endAt (j i : Fin 3) (q : ℕ) : ℝ := if i = j then q else 1

private theorem endAt_prod (j : Fin 3) (q : ℕ) :
    endAt j 0 q * endAt j 1 q * endAt j 2 q = q := by
  fin_cases j <;> simp [endAt, Fin.ext_iff]

/-- The full set of candidate placements with the physical q as one
endpoint and units in the other two slots. -/
def unitSlotLegal (N : ℕ) (ζ : ℝ) (d : MediumAtom) (j : Fin 3) (q : ℕ) : Prop :=
  NumericGates N d.scale d.U (endAt j 0 q) (endAt j 1 q) (endAt j 2 q) (ζ/2000)

def unitSlotModuli (N cap : ℕ) (w z ζ : ℝ) (d : MediumAtom) : Finset ℕ :=
  (P4AUpperTaggedBetaAttachment.support N cap w z \ paidModuli N cap w z).filter
    fun q => ∃ j, unitSlotLegal N ζ d j q

private def slot (N : ℕ) (ζ : ℝ) (d : MediumAtom) (q : ℕ) : Fin 3 :=
  if h : ∃ j, unitSlotLegal N ζ d j q then Classical.choose h else 0

private theorem slot_legal {N q : ℕ} {ζ : ℝ} {d : MediumAtom}
    (h : ∃ j, unitSlotLegal N ζ d j q) : unitSlotLegal N ζ d (slot N ζ d q) q := by
  simpa only [slot, dif_pos h] using Classical.choose_spec h

private theorem endpoint_le_sqrt {N q : ℕ} {ζ : ℝ} {d : MediumAtom} {j : Fin 3}
    (hN : 2 ≤ N) (hq : 0 < q) (hx : 1 < d.scale) (hU : 1 ≤ d.U)
    (hUhi : d.U ≤ d.scale^(1/3+ζ/2)) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (h : unitSlotLegal N ζ d j q) : (q : ℝ) ≤ d.scale^(1/2:ℝ) := by
  have hx0 := zero_lt_one.trans hx
  have hxp := Real.log_pos hx
  have hU0 := zero_lt_one.trans_le hU
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hlnN : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlnU := Real.log_nonneg hU
  have hs := mul_pos (show 0 < ζ/2000 by positivity) hxp
  fin_cases j
  · have h1 : (q:ℝ) < d.U * d.scale ^ (-(ζ/2000)) := by
      simpa [endAt, Fin.ext_iff] using h.1
    calc
      _ ≤ d.U * d.scale ^ (-(ζ/2000)) := h1.le
      _ ≤ d.U * 1 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos hx.le (by linarith)) hU0.le
      _ ≤ d.scale^(1/2:ℝ) := by
        rw [mul_one]
        exact hUhi.trans (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith))
  · have h3 : (N:ℝ)^(7/32:ℝ)*d.U*(q:ℝ)^5 < d.scale^(2-15*(ζ/2000)) := by
      simpa [endAt, Fin.ext_iff] using h.2.2.1
    have hlog := Real.log_lt_log (by positivity) h3
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hU0.ne', Real.log_rpow hN0, Real.log_pow,
      Real.log_rpow hx0] at hlog
    push_cast at hlog
    exact Real.le_rpow_of_log_le hx0 (by nlinarith only [hlog, hlnN, hlnU, hs, hxp])
  · have h2 : d.U^2*(q:ℝ)^2 < d.scale^(1-8*(ζ/2000)) := by
      simpa [endAt, Fin.ext_iff] using h.2.1
    have hlog := Real.log_lt_log (by positivity) h2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_rpow hx0] at hlog
    push_cast at hlog
    exact Real.le_rpow_of_log_le hx0 (by nlinarith only [hlog, hlnU, hs])

private def carriers (j i : Fin 3) (S : Finset ℕ) : Finset ℕ :=
  if i = j then S else {1}

private def weight (j i : Fin 3) (S : Finset ℕ) (ρ : ℕ → ℝ) (q : ℕ) : ℂ :=
  if i = j then (if q ∈ S then (ρ q : ℂ) else 0) else if q = 1 then 1 else 0

private theorem test_eq (j : Fin 3) (S : Finset ℕ) (ρ : ℕ → ℝ) (d : MediumAtom)
    (hs : ∀ q ∈ S, Squarefree q) :
    factorTest (carriers j 0 S) (carriers j 1 S) (carriers j 2 S)
      (weight j 0 S ρ) (weight j 1 S ρ) (weight j 2 S ρ) d =
        ∑ q ∈ S, (ρ q : ℂ) * d.discrepancy q := by
  fin_cases j <;> simp [factorTest, carriers, weight] <;>
    exact sum_congr rfl (fun q hq => by simp only [if_pos (hs q hq), if_pos hq])

private theorem weight_product {j : Fin 3} {S : Finset ℕ} {ρ : ℕ → ℝ} {a b c : ℕ}
    (hh : weight j 0 S ρ a * weight j 1 S ρ b * weight j 2 S ρ c ≠ 0) :
    a*b*c ∈ S ∧ ρ (a*b*c) ≠ 0 := by
  obtain ⟨⟨ha, hb⟩, hc⟩ := mul_ne_zero_iff.mp hh |>.imp_left mul_ne_zero_iff.mp
  fin_cases j
  · have hb' : b = 1 := by_contra fun h => hb (by simp [weight, h])
    have hc' : c = 1 := by_contra fun h => hc (by simp [weight, h])
    have ha' : a ∈ S := by_contra fun h => ha (by simp [weight, h])
    exact by simpa [hb', hc', ha'] using (show ρ a ≠ 0 by simpa [weight, ha'] using ha)
  · have ha' : a = 1 := by_contra fun h => ha (by simp [weight, h])
    have hc' : c = 1 := by_contra fun h => hc (by simp [weight, h])
    have hb' : b ∈ S := by_contra fun h => hb (by simp [weight, h])
    exact by simpa [ha', hc', hb'] using (show ρ b ≠ 0 by simpa [weight, hb'] using hb)
  · have ha' : a = 1 := by_contra fun h => ha (by simp [weight, h])
    have hb' : b = 1 := by_contra fun h => hb (by simp [weight, h])
    have hc' : c ∈ S := by_contra fun h => hc (by simp [weight, h])
    exact by simpa [ha', hb', hc'] using (show ρ c ≠ 0 by simpa [weight, hc'] using hc)

/-- Uniform signed saving on all unpaid moduli that fit entirely in
one original modulus slot. For each actual owner and slot the largest
admitted modulus supplies its verified endpoint. -/
theorem eventually_tagged_unitSlot_occupied_medium_modes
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
          ∑ q ∈ unitSlotModuli N (cap N) w z ζ (s.ownerAtom owner),
            (ρ q : ℂ) * (s.ownerAtom owner).discrepancy q‖ ≤ D*N / Real.log N ^ A := by
  obtain ⟨D, hD, hSave⟩ := eventually_actual_squarefree_tensor_saving K hK (b := b)
    hwidth hζ hζmax hκ hκmax hgap hω J hJ t khol RM RH lambda RE inputs (A+2)
  obtain ⟨Ns, _, hSrc⟩ := exists_actual_medium_family_nonmodulus_licences K hK (b := b)
    hwidth hκ hζ hgap
  let C : ℝ := 2048*Real.exp width
  have hC : 0 < C := by dsimp [C]; positivity
  have hpow := eventually_const_mul_rpow_le_rpow (C^(1/2:ℝ))
    (show (1/2 : ℝ) < 3/4 by norm_num)
  refine ⟨36*13*(3*D), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_ge_atTop Ns,
    eventually_one_le_nat_log, hSave, hpow] with N hN hNs hlog hSave hpow
  intro w z L ρ s hs
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 := zero_lt_one.trans hN1
  let err (owner : P5Z.HBRightClosedDyadicRoles.Block) : ℂ :=
    ∑ q ∈ unitSlotModuli N (cap N) w z ζ (s.ownerAtom owner),
      (ρ q : ℂ) * (s.ownerAtom owner).discrepancy q
  have howner (owner) (ho : owner ∈ s.ownerBank) : ‖err owner‖ ≤ (3*D)*N / Real.log N ^ (A+2) := by
    obtain ⟨v, hvN, hv⟩ := s.ownerAtom_in_family ho
    have hvN' := hvN.trans hs
    obtain ⟨hU, _, hxLarge, hxlow, _, _, hUhi, _, _, _⟩ := hSrc ⟨v, hvN'.symm ▸ hNs⟩
    have hx : 1 < v.atom.scale := (Real.one_lt_exp_iff.mpr (Real.exp_pos _)).trans hxLarge
    have hres : v.atom.residue.natAbs = N := by rw [v.atom_residue, Int.natAbs_natCast, hvN']
    change (1/C)*v.atom.scale ≤ (v.atom.residue.natAbs:ℝ) at hxlow
    rw [hres] at hxlow
    have hxN : v.atom.scale ≤ C*N := by
      have h := (div_le_iff₀ hC).mp (show v.atom.scale / C ≤ (N:ℝ) by
        simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hxlow)
      simpa only [mul_comm] using h
    let B := unitSlotModuli N (cap N) w z ζ v.atom
    let S (j : Fin 3) := B.filter fun q => slot N ζ v.atom q = j
    have hrem (q : ℕ) (h : q ∈ B) :=
      mem_sdiff.mp (mem_filter.mp h).1
    have hsf (q : ℕ) (h : q ∈ B) : Squarefree q :=
      P4AUpperTaggedBetaAttachment.support_squarefree _ _ _ _ (hrem q h).1
    have hSource (n : ℕ) (hn : n ∈ v.atom.alphaCarrier) (m : ℕ) (hm : m ∈ v.atom.betaCarrier)
        (hne : v.atom.alpha n * v.atom.beta m ≠ 0) :
        n*m ∈ Icc 1 ⌈4096 * (Real.exp width * (N : ℝ))⌉₊ := by
      rw [hv] at hn hm hne
      rw [← hs]
      exact Row.atom_product_mem_widened s (hs.symm ▸ hN) hwidth owner n m hn hm hne
    have hFor (j : Fin 3) :
        ‖∑ q ∈ S j, (ρ q : ℂ) * v.atom.discrepancy q‖ ≤ D*N / Real.log N ^ (A+2) := by
      by_cases hS : (S j).Nonempty
      swap
      · rw [not_nonempty_iff_eq_empty.mp hS, sum_empty, norm_zero]
        positivity
      let m := (S j).max' hS
      have hm := (S j).max'_mem hS
      have hmB := (mem_filter.mp hm).1
      have hmg := slot_legal (mem_filter.mp hmB).2
      rw [(mem_filter.mp hm).2] at hmg
      have hm0 := Nat.pos_of_ne_zero (hsf m hmB).ne_zero
      have hmN : (m:ℝ) < N := by
        calc
          _ ≤ v.atom.scale^(1/2:ℝ) := endpoint_le_sqrt hN hm0 hx hU hUhi hζ hζmax hmg
          _ ≤ (C*N)^(1/2:ℝ) := Real.rpow_le_rpow (by positivity) hxN (by norm_num)
          _ = C^(1/2:ℝ) * (N:ℝ)^(1/2:ℝ) := Real.mul_rpow hC.le hN0.le
          _ ≤ (N:ℝ)^(3/4:ℝ) := hpow
          _ < N := by
            simpa only [Real.rpow_one] using
              Real.rpow_lt_rpow_of_exponent_lt hN1 (by norm_num : (3/4:ℝ) < 1)
      let F (i : Fin 3) := weight j i (S j) ρ
      let P (i : Fin 3) := carriers j i (S j)
      let E (i : Fin 3) := endAt j i m
      have hEn (i : Fin 3) : 1 ≤ E i := by
        by_cases hi : i = j
        · simpa only [E, endAt, if_pos hi] using (show (1:ℝ) ≤ m by exact_mod_cast hm0)
        · simp only [E, endAt, if_neg hi, le_rfl]
      have hEN : E 0 * E 1 * E 2 < N := by
        simpa only [E, endAt_prod] using hmN
      have hNorm (i : Fin 3) (q : ℕ) : ‖F i q‖ ≤ 1 := by
        unfold F weight
        split_ifs
        · rw [Complex.norm_real, Real.norm_eq_abs]
          exact P4AUpperTaggedBetaAttachment.rho_abs_le_one _ _ _ _ _ _ _ _ _
        all_goals simp
      have hF (i : Fin 3) (q : ℕ) (h : F i q ≠ 0) :
          q ∈ P i ∧ 0 < q ∧ q.Coprime N ∧ (q : ℝ) ≤ E i := by
        by_cases hij : i = j
        · have hq : q ∈ S j := by_contra fun hq => h (by simp [F, weight, hij, hq])
          have hqB := (mem_filter.mp hq).1
          simp only [P, E, carriers, endAt, if_pos hij]
          exact ⟨hq, Nat.pos_of_ne_zero (hsf q hqB).ne_zero,
            P4AUpperTaggedBetaAttachment.support_coprime_target _ _ _ _ (hrem q hqB).1,
            by exact_mod_cast (S j).le_max' q hq⟩
        · have hq : q = 1 := by_contra fun hq => h (by simp [F, weight, hij, hq])
          simp [P, E, carriers, endAt, hij, hq]
      have hprod (a b c : ℕ) (h : F 0 a * F 1 b * F 2 c ≠ 0) :
          a*b*c ∈ Icc 1 N ∧ ∃ t d : ℕ, a*b*c = t*d ∧ Squarefree t ∧
            ∀ p : ℕ, p.Prime → p ∣ d → (N : ℝ)^ω ≤ (p : ℝ) := by
        obtain ⟨hq, hρ⟩ := weight_product h
        have hqB := (mem_filter.mp hq).1
        obtain ⟨a', ha', d', hd', heq, _, _⟩ :=
          nonpaid_active_factors hN hell (keep N) (tag N) (hrem _ hqB).1 hρ (hrem _ hqB).2
        refine ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero (hsf _ hqB).ne_zero, ?_⟩, a', d', heq,
          actualSmallRosserSupport_squarefree _ _ _ ha', ?_⟩
        · exact_mod_cast ((Nat.cast_le.mpr ((S j).le_max' (a*b*c) hq)).trans hmN.le)
        · intro p hp hdvd
          have hr := P2LowerFiniteCellRounding.universe_rough _ _ _ _ hd'
          exact hr.2 p (hp.mem_primeFactors hdvd hr.1)
      have hbnd := hSave v hvN' hSource (P 0) (P 1) (P 2) (F 0) (F 1) (F 2)
        (E 0) (E 1) (E 2) (hEn 0) (hEn 1) (hEn 2) hEN hmg
        (fun q => ⟨hNorm 0 q, hNorm 1 q, hNorm 2 q⟩)
        (hF 0) (hF 1) (hF 2) hprod
      rw [test_eq j (S j) ρ v.atom (fun q hq => hsf q (mem_filter.mp hq).1)] at hbnd
      exact hbnd
    have heq : err owner = ∑ j : Fin 3, ∑ q ∈ S j, (ρ q : ℂ) * v.atom.discrepancy q := by
      unfold err
      rw [← hv]
      exact (sum_fiberwise_of_maps_to (s := B) (t := univ) (g := slot N ζ v.atom)
        (fun _ _ => mem_univ _) (fun q => (ρ q : ℂ) * v.atom.discrepancy q)).symm
    rw [heq]
    calc
      _ ≤ ∑ _j : Fin 3, D*N / Real.log N ^ (A+2) :=
        (norm_sum_le _ _).trans (sum_le_sum fun j _ => hFor j)
      _ = _ := by simp; ring
  have hsum : ‖∑ owner ∈ s.ownerBank, err owner‖ ≤ 13*((3*D)*N / Real.log N ^ (A+2)) := by
    calc
      _ ≤ ∑ _owner ∈ s.ownerBank, (3*D)*N / Real.log N ^ (A+2) :=
        (norm_sum_le _ _).trans (sum_le_sum howner)
      _ = (s.ownerBank.card : ℝ)*((3*D)*N / Real.log N ^ (A+2)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast s.ownerBank_card) (by positivity)
  have hsc := modeScalar_norm_le_log_sq s (hs.symm ▸ hN) (hs.symm ▸ hlog)
  rw [hs] at hsc
  change ‖s.modeScalar * ∑ owner ∈ s.ownerBank, err owner‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ (36*Real.log N ^ 2) * (13*((3*D)*N / Real.log N ^ (A+2))) :=
      mul_le_mul hsc hsum (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; field_simp

end
end ImbalancedChen.P3BActualTaggedUnitSlots

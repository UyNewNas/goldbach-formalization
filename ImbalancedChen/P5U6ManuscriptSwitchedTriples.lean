import ImbalancedChen.P5U6ManuscriptSwitchedMass
import ImbalancedChen.P2SeedOmegaSwitchedGlobalCap

/-! The seven original three-prime switched boxes at each actual W2 seed. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Finset Filter Wu2008DoubleSieve LiLiuPrereqBuchstab
open scoped Classical BigOperators
open P2EnhancedTwentyOneManuscriptWords (manuscriptBox edge manuscriptTuples)
open P2EnhancedTwentyOneSameQWeighted (cutoff)
open P2SeedOmegaLiteralFibre (a0 a1 a2 a3 omegaCap)
open P2SeedOmegaSwitchedGlobalCap

/-- The original log coordinates in the order of the actual selected primes. -/
def manuscriptWSeedSwitchTriplePoint (U : ℝ) (l : List ℕ) (k : Fin 3) : ℝ :=
  Real.log (l.getD k.val 0 : ℝ) / Real.log U

private theorem switch_triple_length {a₀ a₁ a₂ a₃ a₄ : ℝ} (j : Fin 7) {l : List ℕ}
    (hl : l ∈ manuscriptTuples a₀ a₁ a₂ a₃ a₄ (9 + j.val)) : l.length = 3 := by
  rw [(manuscript_switch_tuple_mem hl).1]
  fin_cases j <;> decide

private theorem switch_edge_rpow (Q : ℝ) (b : ℕ) (i : ℕ) :
    edge (cutoff Q b (227 / 50)) (cutoff Q b (353 / 100)) (cutoff Q b (29 / 10))
      (cutoff Q b (61 / 25)) (cutoff Q b (11 / 5)) i =
      (Q / (b : ℝ)) ^ edge a0 a1 a2 a3 P2SeedOmegaLiteralFibre.b i := by
  unfold edge
  split_ifs <;> norm_num [cutoff, a0, a1, a2, a3, P2SeedOmegaLiteralFibre.b]

private theorem switch_triple_log_bands {Q : ℝ} {b : ℕ} (j : Fin 7) {l : List ℕ}
    (hl : l ∈ manuscriptTuples (cutoff Q b (227 / 50)) (cutoff Q b (353 / 100))
      (cutoff Q b (29 / 10)) (cutoff Q b (61 / 25)) (cutoff Q b (11 / 5)) (9 + j.val))
    (hU : 1 < Q / (b : ℝ)) (k : Fin 3) :
    let U := Q / (b : ℝ)
    let x := manuscriptWSeedSwitchTriplePoint U l
    let lo : Fin 3 → ℝ := ![lowerU j, lowerV j, lowerW j]
    let hi : Fin 3 → ℝ := ![upperU j, upperV j, upperW j]
    lo k ≤ x k ∧ x k ≤ hi k := by
  let U := Q / (b : ℝ)
  let z := cutoff Q b
  let x := manuscriptWSeedSwitchTriplePoint U l
  let lo : Fin 3 → ℝ := ![lowerU j, lowerV j, lowerW j]
  let hi : Fin 3 → ℝ := ![upperU j, upperV j, upperW j]
  let box := manuscriptBox (9 + j.val)
  have hlen := switch_triple_length j hl
  have hidx : k.val < l.length := by rw [hlen]; exact k.isLt
  have hbands := (Finset.mem_filter.mp hl).2
  have hbox : k.val < box.length := by rw [← hbands.length_eq]; exact hidx
  have hband := hbands.get hidx hbox
  have hClosed : ¬ 9 + j.val ≤ 8 := by omega
  rw [if_neg hClosed] at hband
  let d := box.get ⟨k.val, hbox⟩
  let p := l.get ⟨k.val, hidx⟩
  change edge (z (227 / 50)) (z (353 / 100)) (z (29 / 10)) (z (61 / 25)) (z (11 / 5))
    d.1 ≤ (p : ℝ) ∧ (p : ℝ) ≤
      edge (z (227 / 50)) (z (353 / 100)) (z (29 / 10)) (z (61 / 25)) (z (11 / 5)) (d.2 + 1) at hband
  have heLo : edge a0 a1 a2 a3 P2SeedOmegaLiteralFibre.b d.1 = lo k := by
    fin_cases j <;> fin_cases k <;> rfl
  have heHi : edge a0 a1 a2 a3 P2SeedOmegaLiteralFibre.b (d.2 + 1) = hi k := by
    fin_cases j <;> fin_cases k <;> rfl
  dsimp only [z] at hband
  rw [switch_edge_rpow, switch_edge_rpow, heLo, heHi] at hband
  have hp : (0 : ℝ) < p := by
    exact_mod_cast ((manuscript_switch_tuple_mem hl).2.2 p (List.get_mem _ _)).1.pos
  have hU0 := zero_lt_one.trans hU
  have hlogU := Real.log_pos hU
  have hlog₁ := Real.log_le_log (Real.rpow_pos_of_pos hU0 _) hband.1
  have hlog₂ := Real.log_le_log hp hband.2
  rw [Real.log_rpow hU0] at hlog₁ hlog₂
  change lo k ≤ x k ∧ x k ≤ hi k
  dsimp only [x, manuscriptWSeedSwitchTriplePoint]
  rw [List.getD_eq_get l 0 ⟨k.val, hidx⟩]
  exact ⟨(le_div_iff₀ hlogU).mpr hlog₁, (div_le_iff₀ hlogU).mpr hlog₂⟩

/-- The actual selected triples occupy exactly the required closed bands
for use of the original seven-term scalar envelope. -/
theorem switch_triple_mem_original {Q : ℝ} {b : ℕ} (j : Fin 7) {l : List ℕ}
    (hl : l ∈ manuscriptTuples (cutoff Q b (227 / 50)) (cutoff Q b (353 / 100))
      (cutoff Q b (29 / 10)) (cutoff Q b (61 / 25)) (cutoff Q b (11 / 5)) (9 + j.val))
    (hU : 1 < Q / (b : ℝ)) :
    let x := manuscriptWSeedSwitchTriplePoint (Q / (b : ℝ)) l
    OriginalTriple j (x 0) (x 1) (x 2) := by
  let U := Q / (b : ℝ)
  let x := manuscriptWSeedSwitchTriplePoint U l
  have hlen := switch_triple_length j hl
  have hbounds := switch_triple_log_bands j hl hU
  have horder (k m : Fin 3) (hkm : k < m) : x k ≤ x m := by
    let i₁ : Fin l.length := Fin.cast hlen.symm k
    let i₂ : Fin l.length := Fin.cast hlen.symm m
    have h12 : i₁ < i₂ := hkm
    have hs := (manuscript_switch_tuple_mem hl).2.1.rel_get_of_lt h12
    have hp : (0 : ℝ) < l.get i₁ := by
      exact_mod_cast ((manuscript_switch_tuple_mem hl).2.2 _ (List.get_mem _ _)).1.pos
    change Real.log (l.getD k.val 0 : ℝ) / Real.log U ≤ Real.log (l.getD m.val 0 : ℝ) / Real.log U
    rw [show l.getD k.val 0 = l.get i₁ from List.getD_eq_get l 0 i₁,
      show l.getD m.val 0 = l.get i₂ from List.getD_eq_get l 0 i₂]
    exact div_le_div_of_nonneg_right (Real.log_le_log hp (by exact_mod_cast hs.le)) (Real.log_pos hU).le
  exact ⟨hbounds 0, hbounds 1, hbounds 2, horder 0 1 (by decide), horder 1 2 (by decide)⟩

theorem manuscriptWSeed_switch_triple_mem_original {N q : ℕ} (j : Fin 7) {t : ℕ × ℕ}
    {l : List ℕ} (hl : l ∈ manuscriptWSeedSwitchTuples N t q (9 + j.val))
    (hU : 1 < manuscriptPrimeLevel N t / ((t.1 * t.2 * q : ℕ) : ℝ)) :
    let x := manuscriptWSeedSwitchTriplePoint (manuscriptPrimeLevel N t / ((t.1 * t.2 * q : ℕ) : ℝ)) l
    OriginalTriple j (x 0) (x 1) (x 2) :=
  switch_triple_mem_original j hl hU

/-- The physical cofactor argument and its prefactor are the same
ones used by the frozen triple kernel. The closed rough gate is
automatic in these seven boxes by their original corner minima. -/
theorem switch_triple_rough_geometry {N b : ℕ} {Q : ℝ} (hN : 1 < N) (hb : 0 < b)
    (hU : 1 < Q / (b : ℝ)) (j : Fin 7) {l : List ℕ}
    (hl : l ∈ manuscriptTuples (cutoff Q b (227 / 50)) (cutoff Q b (353 / 100))
      (cutoff Q b (29 / 10)) (cutoff Q b (61 / 25)) (cutoff Q b (11 / 5)) (9 + j.val))
    (ha : 2 ≤ Real.log ((N : ℝ) / (b : ℝ)) / Real.log (Q / b)) :
    let U := Q / (b : ℝ)
    let x := manuscriptWSeedSwitchTriplePoint U l
    let alpha := Real.log ((N : ℝ) / (b : ℝ)) / Real.log U
    let X := (N : ℝ) / ((b * l.prod : ℕ) : ℝ)
    let z := (l.getD (l.length - 2) 0 : ℝ)
    z ≤ X ∧ Real.log X / Real.log z = actualArgument alpha (x 0) (x 1) (x 2) ∧
      X / Real.log z = ((N : ℝ) / (b : ℝ) / Real.log U) * (1 / ((l.prod : ℝ) * x 1)) := by
  let U := Q / (b : ℝ)
  let x := manuscriptWSeedSwitchTriplePoint U l
  let alpha := Real.log ((N : ℝ) / (b : ℝ)) / Real.log U
  let X := (N : ℝ) / ((b * l.prod : ℕ) : ℝ)
  let z := (l.getD (l.length - 2) 0 : ℝ)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogU : 0 < Real.log U := Real.log_pos hU
  have hx := switch_triple_mem_original j hl hU
  have hlen := switch_triple_length j hl
  have hslots := (manuscript_switch_tuple_mem hl).2.2
  have hl0 : (0 : ℝ) < l.prod := by exact_mod_cast List.prod_pos (fun p hp => (hslots p hp).1.pos)
  have hzlog : Real.log z = x 1 * Real.log U := by
    change Real.log (l.getD (l.length - 2) 0 : ℝ) =
      (Real.log (l.getD 1 0 : ℝ) / Real.log U) * Real.log U
    rw [hlen, show 3 - 2 = (1 : ℕ) by decide, div_mul_cancel₀ _ hlogU.ne']
  have hx₁ : 0 < x 1 := (original_minima_properties j).2.2.trans_le hx.2.1.1
  have hzLogPos : 0 < Real.log z := hzlog ▸ mul_pos hx₁ hlogU
  have hz0 : 0 < z := by
    have hz1 := (Real.log_pos_iff (by dsimp [z]; positivity)).mp hzLogPos
    linarith
  have hX0 : 0 < X := by
    dsimp only [X]
    rw [Nat.cast_mul]
    exact div_pos hn0 (mul_pos hb0 hl0)
  have hlogProd : Real.log (l.prod : ℝ) = (x 0 + x 1 + x 2) * Real.log U := by
    clear hx hx₁ hzlog hzLogPos hz0 hX0 ha
    obtain ⟨p₀, p₁, p₂, rfl⟩ := List.length_eq_three.mp hlen
    have h₀ : (0 : ℝ) < p₀ := by exact_mod_cast (hslots p₀ (by simp)).1.pos
    have h₁ : (0 : ℝ) < p₁ := by exact_mod_cast (hslots p₁ (by simp)).1.pos
    have h₂ : (0 : ℝ) < p₂ := by exact_mod_cast (hslots p₂ (by simp)).1.pos
    simp only [List.prod_cons, List.prod_nil, mul_one, Nat.cast_mul, x, manuscriptWSeedSwitchTriplePoint]
    rw [Real.log_mul h₀.ne' (mul_ne_zero h₁.ne' h₂.ne'), Real.log_mul h₁.ne' h₂.ne']
    change Real.log (p₀ : ℝ) + (Real.log (p₁ : ℝ) + Real.log (p₂ : ℝ)) =
      (Real.log (p₀ : ℝ) / Real.log U + Real.log (p₁ : ℝ) / Real.log U +
        Real.log (p₂ : ℝ) / Real.log U) * Real.log U
    field_simp [hlogU.ne']
    ring
  have hlogX : Real.log X = (alpha - x 0 - x 1 - x 2) * Real.log U := by
    dsimp only [X]
    rw [Nat.cast_mul, ← div_div, Real.log_div (div_pos hn0 hb0).ne' hl0.ne', hlogProd]
    have halpha : alpha * Real.log U = Real.log ((N : ℝ) / b) := div_mul_cancel₀ _ hlogU.ne'
    rw [← halpha]
    ring
  have harg : Real.log X / Real.log z = actualArgument alpha (x 0) (x 1) (x 2) := by
    rw [hlogX, hzlog, actualArgument]
    exact mul_div_mul_right _ _ hlogU.ne'
  have hmin := (original_minima_properties j).1.trans (original_argument_minimum j ha hx)
  have hgate : z ≤ X := (Real.log_le_log_iff hz0 hX0).mp
    ((le_div_iff₀ hzLogPos).mp (harg.symm ▸ hmin) |>.trans_eq' (one_mul _))
  refine ⟨hgate, harg, ?_⟩
  change X / Real.log z = ((N : ℝ) / (b : ℝ) / Real.log U) * (1 / ((l.prod : ℝ) * x 1))
  rw [hzlog]
  simp only [X, Nat.cast_mul]
  ring

theorem manuscriptWSeed_switch_triple_rough_geometry {N q : ℕ} (hN : 1 < N)
    (j : Fin 7) {E : ℕ × ℕ → Prop} {t : ℕ × ℕ}
    (ht : t ∈ manuscriptRows N E) (hq : q ∈ manuscriptWSeedPrimes N t)
    {l : List ℕ} (hl : l ∈ manuscriptWSeedSwitchTuples N t q (9 + j.val)) :
    let U := manuscriptPrimeLevel N t / ((t.1 * t.2 * q : ℕ) : ℝ)
    let x := manuscriptWSeedSwitchTriplePoint U l
    let alpha := Real.log ((N : ℝ) / ((t.1 * t.2 * q : ℕ) : ℝ)) / Real.log U
    let X := (N : ℝ) / ((t.1 * t.2 * q * l.prod : ℕ) : ℝ)
    let z := (l.getD (l.length - 2) 0 : ℝ)
    z ≤ X ∧ Real.log X / Real.log z = actualArgument alpha (x 0) (x 1) (x 2) ∧
      X / Real.log z = ((N : ℝ) / ((t.1 * t.2 * q : ℕ) : ℝ) / Real.log U) *
        (1 / ((l.prod : ℝ) * x 1)) := by
  obtain ⟨hb, hU, _, _, _, _⟩ := manuscriptWSeed_comparison_admitted hN ht hq
  exact switch_triple_rough_geometry hN hb hU j hl (manuscriptWSeed_parent_rough_geometry hN ht hq).2

theorem switch_triple_bulk_atom_le {N b : ℕ} {Q : ℝ} (hN : 1 < N) (hb : 0 < b)
    (hU : 1 < Q / (b : ℝ)) (j : Fin 7) {l : List ℕ}
    (hl : l ∈ manuscriptTuples (cutoff Q b (227 / 50)) (cutoff Q b (353 / 100))
      (cutoff Q b (29 / 10)) (cutoff Q b (61 / 25)) (cutoff Q b (11 / 5)) (9 + j.val))
    (ha : 2 ≤ Real.log ((N : ℝ) / (b : ℝ)) / Real.log (Q / b)) (r mass : ℝ) :
    let U := Q / (b : ℝ)
    let X := (N : ℝ) / ((b * l.prod : ℕ) : ℝ)
    let z := (l.getD (l.length - 2) 0 : ℝ)
    mass ≤ (if z ≤ X then (buchstab (Real.log X / Real.log z) + r) * X / Real.log z else 0) →
      mass ≤ (omegaCap + r) * ((N : ℝ) / b / Real.log U) *
        (1 / ((l.prod : ℝ) * manuscriptWSeedSwitchTriplePoint U l 1)) := by
  intro U X z hbulk'
  let x := manuscriptWSeedSwitchTriplePoint U l
  let alpha := Real.log ((N : ℝ) / (b : ℝ)) / Real.log U
  obtain ⟨hg, harg, hprefactor⟩ := switch_triple_rough_geometry hN hb hU j hl ha
  have hx := switch_triple_mem_original j hl hU
  have hcap := actual_omega_cap_on_original_triples j ha hx
  rw [if_pos hg, harg] at hbulk'
  have hx₁ : 0 < x 1 := (original_minima_properties j).2.2.trans_le hx.2.1.1
  calc
    _ ≤ (buchstab (actualArgument alpha (x 0) (x 1) (x 2)) + r) * X / Real.log z := hbulk'
    _ = (buchstab (actualArgument alpha (x 0) (x 1) (x 2)) + r) * (X / Real.log z) := by ring
    _ ≤ (omegaCap + r) * (X / Real.log z) := by
      apply mul_le_mul_of_nonneg_right (add_le_add hcap le_rfl)
      rw [hprefactor]
      exact mul_nonneg (div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Real.log_pos hU).le) (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) hx₁.le))
    _ = _ := by
      change (omegaCap + r) * (X / Real.log z) =
        ((omegaCap + r) * ((N : ℝ) / b / Real.log U)) * (1 / ((l.prod : ℝ) * x 1))
      rw [hprefactor, mul_assoc]

/-- All seven true nonunit counts use the original scalar cap, with the
middle slot retained in the finite reciprocal-prime sum. -/
theorem eventually_manuscriptWSeed_switch_triple_bulk_le (tau : ℝ) (htau : 0 < tau) :
    ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop, ∀ t ∈ manuscriptRows N E,
      ∀ q ∈ manuscriptWSeedPrimes N t, ∀ j : Fin 7,
      let b := t.1 * t.2 * q
      let U := manuscriptPrimeLevel N t / (b : ℝ)
      (∑ l ∈ manuscriptWSeedSwitchTuples N t q (9 + j.val),
        (((manuscriptWSeedSwitchCofactors N t q l).erase 1).card : ℝ)) ≤
      ((omegaCap + tau) * ((N : ℝ) / b / Real.log U)) *
        ∑ l ∈ manuscriptWSeedSwitchTuples N t q (9 + j.val),
          1 / ((l.prod : ℝ) * manuscriptWSeedSwitchTriplePoint U l 1) := by
  filter_upwards [eventually_manuscriptWSeed_switch_nonunit_mass_le tau htau,
    eventually_ge_atTop (2 : ℕ)] with N hbulk hN
  intro E t ht q hq j
  have hN1 : 1 < N := by omega
  have hi : 9 + j.val ∈ Finset.Icc 9 21 := by
    have hj := j.isLt
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let b := t.1 * t.2 * q
  let U := manuscriptPrimeLevel N t / (b : ℝ)
  let L := manuscriptWSeedSwitchTuples N t q (9 + j.val)
  change _ ≤ ((omegaCap + tau) * ((N : ℝ) / b / Real.log U)) *
    ∑ l ∈ L, 1 / ((l.prod : ℝ) * manuscriptWSeedSwitchTriplePoint U l 1)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l hl
  obtain ⟨hb, hU, _, _, _, _⟩ := manuscriptWSeed_comparison_admitted hN1 ht hq
  exact switch_triple_bulk_atom_le hN1 hb hU j hl (manuscriptWSeed_parent_rough_geometry hN1 ht hq).2
    tau _ (hbulk E t ht q hq _ hi l hl)

end

end ImbalancedChen.P5U6CausalLevelGeometry

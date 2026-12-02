import ImbalancedChen.P2EnhancedSingletonSignedAP
import ImbalancedChen.P2EnhancedNativeLowerAtomSupport

/-!
Full and selected-complement square support for the signed coefficient of
each active native singleton atom. The physical coefficient stays at Q
when the old prefix is certified at a larger covering level D.
-/

namespace ImbalancedChen.P2EnhancedSingletonSignedAP

noncomputable section

open Finset Wu2008DoubleSieve P2EnhancedTwentyOneSameQWeighted
open P2EnhancedSelectedSortedDwellMerge P2EnhancedPrimeAtomSortedMerge
open P2EnhancedNativeLowerAtomSupport
open scoped Classical

private theorem insertion_squares {Q s0 t : ℝ} {d p : ℕ}
    (hR : 1 < Q / (d : ℝ)) (ht : 2 ≤ t) (ht0 : t ≤ s0)
    (hgate : 2 ≤ s0 * (1 - 1 / t)) (hp : p.Prime)
    (hupper : (p : ℝ) < cutoff Q d t) :
    (p : ℝ) ^ 2 ≤ Q / (d : ℝ) ∧
      cutoff Q d s0 ^ 2 ≤ Q / ((d * p : ℕ) : ℝ) := by
  let R := Q / (d : ℝ)
  have hR0 : 0 < R := zero_lt_one.trans hR
  have htpos : 0 < t := by linarith
  have hspos : 0 < s0 := by linarith
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpow (v : ℝ) : (R ^ (1 / v)) ^ (2 : ℕ) = R ^ (2 / v) := by
    rw [← Real.rpow_mul_natCast hR0.le]
    congr 1
    push_cast
    ring
  change (p : ℝ) < R ^ (1 / t) at hupper
  constructor
  · calc
      (p : ℝ) ^ 2 ≤ (R ^ (1 / t)) ^ (2 : ℕ) := pow_le_pow_left₀ hp0.le hupper.le 2
      _ = R ^ (2 / t) := hpow t
      _ ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR.le
        ((div_le_iff₀ htpos).mpr (by simpa using ht))
      _ = R := Real.rpow_one R
  · have hExp : 1 / t + 2 / s0 ≤ 1 := by
      linarith [(div_le_iff₀ hspos).mpr (by simpa only [mul_comm] using hgate)]
    have hchild : Q / ((d * p : ℕ) : ℝ) = R / (p : ℝ) := by
      rw [Nat.cast_mul, div_div]
    rw [hchild, le_div_iff₀ hp0]
    change (R ^ (1 / s0)) ^ (2 : ℕ) * (p : ℝ) ≤ R
    calc
      _ ≤ (R ^ (1 / s0)) ^ (2 : ℕ) * R ^ (1 / t) := by
        exact mul_le_mul_of_nonneg_left hupper.le (sq_nonneg _)
      _ = R ^ (1 / t + 2 / s0) := by rw [hpow, Real.rpow_add hR0, mul_comm]
      _ ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR.le hExp
      _ = R := Real.rpow_one R

/-- The inserted prime and native lower tail preserve the old square tests
at their covering level, including the case of the original physical level. -/
theorem activeAtom_full_and_selected {ι : Type*} {N cap : ℕ} {Q D s0 : ℝ} {t : Fin 3 → ℝ}
    {E : Finset ι} {B : ι → ℕ} {a : SingletonAtom ι}
    (ha : a ∈ singletonAtoms N cap Q s0 t E B) (hQD : Q ≤ D)
    (old : List ℕ) (S : ℕ → Prop) (hB : old.prod = B a.1) (hBsf : Squarefree (B a.1))
    (hR : 1 < Q / (B a.1 : ℝ)) (ht : 2 ≤ t a.2.1) (ht0 : t a.2.1 ≤ s0)
    (hgate : 2 ≤ s0 * (1 - 1 / t a.2.1))
    (holdPrime : ∀ p ∈ old, p.Prime) (holdSort : old.Pairwise (· ≥ ·))
    (holdWell : actualDwellSupport D old) (hgates : RemainingSquares D old S)
    (hselected : ∀ p, S p → p ∈ old) :
    let m := fullModulus B a
    let v := m.primeFactorsList.reverse
    actualDwellSupport D v ∧ Squarefree m ∧ v.Pairwise (· > ·) ∧
      selected v S = selected old S ∧
      actualDwellSupport (D / ((selected old S).prod : ℝ)) (remaining v S) ∧
      (remaining v S).prod = (remaining old S).prod * (a.2.2.1 * a.2.2.2) := by
  obtain ⟨j, i, p, k⟩ := a
  obtain ⟨_, h⟩ := mem_sigma.mp ha
  obtain ⟨_, h⟩ := mem_sigma.mp h
  obtain ⟨hp, h⟩ := mem_sigma.mp h
  obtain ⟨hk, hactive⟩ := mem_filter.mp h
  obtain ⟨hpp, hpc, _, hpy⟩ := mem_primeWindow.mp hp
  obtain ⟨hhead, hlevel⟩ := insertion_squares hR ht ht0 hgate hpp hpy
  have htail := actual_minus_residual_well hactive hlevel
  have hksf := actualSmallRosserSupport_squarefree _ _ _ hk
  have hkc := actualSmallRosserSupport_coprime_target _ _ _ hk
  have hcBp : (B j).Coprime p := (hpc.of_dvd_right (dvd_mul_right _ _)).symm
  have hcBpk : (B j * p).Coprime k := (hkc.of_dvd_right (dvd_mul_right _ _)).symm
  obtain ⟨hcBk, hcpk⟩ := Nat.coprime_mul_iff_left.mp hcBpk
  have hpk : (B j).Coprime (p * k) := Nat.coprime_mul_iff_right.mpr ⟨hcBp, hcBk⟩
  let tail := k.primeFactorsList.reverse
  have hresWell : actualDwellSupport (Q / (B j : ℝ)) (p :: tail) := by
    intro l hl
    cases l with
    | zero => simpa only [List.take_zero, List.map_nil, List.prod_nil,
        List.getElem_cons_zero, one_mul] using hhead
    | succ l =>
      have hlt : l < tail.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hl
      have hscale : (p : ℝ) * (Q / ((B j * p : ℕ) : ℝ)) = Q / (B j : ℝ) := by
        rw [Nat.cast_mul, ← div_div]
        field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast hpp.ne_zero]
      simp only [List.take_succ_cons, List.map_cons, List.prod_cons,
        List.getElem_cons_succ, mul_assoc]
      rw [← hscale]
      exact mul_le_mul_of_nonneg_left (htail l hlt) (Nat.cast_nonneg p)
  have hresProd : (p :: tail).prod = p * k := by
    simp only [tail, List.prod_cons, List.prod_reverse, Nat.prod_primeFactorsList hksf.ne_zero]
  have hresPrime : ∀ q ∈ p :: tail, q.Prime := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hpp
    · exact Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp hq)
  have hresSf : Squarefree (p * k) := (Nat.squarefree_mul hcpk).mpr ⟨hpp.squarefree, hksf⟩
  have hresCover : actualDwellSupport (D / (B j : ℝ)) (p :: tail) := by
    intro l hl
    exact (hresWell l hl).trans (div_le_div_of_nonneg_right hQD (Nat.cast_nonneg _))
  simpa only [fullModulus, Nat.mul_assoc] using
    prime_atom_full_and_selected old (p :: tail) S hB hresProd hBsf hresSf hpk
      holdPrime hresPrime holdSort holdWell hgates hselected hresCover

end
end ImbalancedChen.P2EnhancedSingletonSignedAP

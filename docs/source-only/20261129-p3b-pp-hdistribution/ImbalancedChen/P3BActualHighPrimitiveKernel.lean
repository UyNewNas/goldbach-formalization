import ImbalancedChen.P3BActualHighExactMode
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3 Part3.M001 AnalyticNumberTheory.LargeSieve
open scoped BigOperators
open private bdh_orthogonal from ImbalancedChen.P3BM001BDHCharacters

private theorem sum_nonprincipal_complex {q : ℕ} (hq : 0 < q)
    (F : (d : ℕ) → PrimitiveCharacter d → ℂ) :
    (∑ χ ∈ nonprincipalCharacters q, F χ.conductor (conductorPrimitiveCharacter χ)) =
      ∑ d ∈ nonprincipalConductors q, ∑ ψ : PrimitiveCharacter d, F d ψ := by
  apply Complex.ext
  · simp_rw [Complex.re_sum]
    exact sum_nonprincipal_by_conductor hq (fun d ψ => (F d ψ).re)
  · simp_rw [Complex.im_sum]
    exact sum_nonprincipal_by_conductor hq (fun d ψ => (F d ψ).im)

/-- Include the unit-level primitive term literally. -/
def primitiveProductKernel (N x d : ℕ) : ℂ :=
  if d = 1 then 1 else
    ∑ ψ : PrimitiveCharacter d, ψ.1 (N : ZMod d) * star (ψ.1 (x : ZMod d))

private theorem conductor_value_nat {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℕ) (hn : n.Coprime q) :
    χ (n : ZMod q) = (conductorPrimitiveCharacter χ).1 (n : ZMod χ.conductor) := by
  calc
    _ = (DirichletCharacter.changeLevel χ.conductor_dvd_level
        (conductorPrimitiveCharacter χ).1) (n : ZMod q) :=
      congrArg (fun c : DirichletCharacter ℂ q => c (n : ZMod q))
        (changeLevel_conductorPrimitiveCharacter χ).symm
    _ = _ := by
      simpa only [Int.cast_natCast] using
        (DirichletCharacter.changeLevel_eq_cast_of_dvd' (conductorPrimitiveCharacter χ).1
          χ.conductor_dvd_level (a := (n:ℤ)) (Nat.isCoprime_iff_coprime.mpr hn))

private theorem primitiveProductKernel_divisor_sum (N x q : ℕ) (hq : 0 < q)
    (hN : N.Coprime q) (hx : x.Coprime q) :
    (∑ d ∈ q.divisors, primitiveProductKernel N x d) =
      if Nat.ModEq q x N then (q.totient : ℂ) else 0 := by
  let F := fun d (ψ : PrimitiveCharacter d) => ψ.1 (N : ZMod d) * star (ψ.1 (x : ZMod d))
  let G := fun χ : DirichletCharacter ℂ q => χ (N : ZMod q) * star (χ (x : ZMod q))
  have hnon : (∑ χ ∈ nonprincipalCharacters q, G χ) =
      ∑ d ∈ nonprincipalConductors q, ∑ ψ : PrimitiveCharacter d, F d ψ := by
    calc
      _ = ∑ χ ∈ nonprincipalCharacters q, F χ.conductor (conductorPrimitiveCharacter χ) := by
        apply sum_congr rfl
        intro χ _
        unfold G F
        rw [conductor_value_nat χ N hN, conductor_value_nat χ x hx]
      _ = _ := sum_nonprincipal_complex hq F
  have hOne : G 1 = 1 := by
    unfold G
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime N q).mpr hN),
      MulChar.one_apply ((ZMod.isUnit_iff_coprime x q).mpr hx), star_one, mul_one]
  have hAll : (∑ χ : DirichletCharacter ℂ q, G χ) =
      if Nat.ModEq q x N then (q.totient : ℂ) else 0 := by
    have h := bdh_orthogonal hq x N
    calc
      _ = if x.Coprime q ∧ N.Coprime q ∧ Nat.ModEq q x N then (q.totient : ℂ) else 0 := by
        simpa only [G, mul_comm] using h
      _ = _ := by
        by_cases hh : Nat.ModEq q x N
        · rw [if_pos ⟨hx,hN,hh⟩, if_pos hh]
        · rw [if_neg (fun hc => hh hc.2.2), if_neg hh]
  have hErase := sum_erase_add (univ : Finset (DirichletCharacter ℂ q)) G (mem_univ 1)
  change (∑ χ ∈ nonprincipalCharacters q, G χ) + G 1 = _ at hErase
  rw [hnon, hOne, hAll] at hErase
  have h1 : 1 ∈ q.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hq.ne'⟩
  have hS : q.divisors.erase 1 = nonprincipalConductors q := by
    ext d
    simp only [mem_erase, nonprincipalConductors, mem_filter]
    constructor
    · rintro ⟨hne, hd⟩
      exact ⟨hd, by have := Nat.pos_of_mem_divisors hd; omega⟩
    · rintro ⟨hd, hge⟩
      exact ⟨by omega, hd⟩
  rw [← sum_erase_add _ (primitiveProductKernel N x) h1, hS]
  simp only [primitiveProductKernel, if_true]
  have hh : (∑ d ∈ nonprincipalConductors q,
        if d = 1 then (1:ℂ) else ∑ ψ : PrimitiveCharacter d, F d ψ) =
      ∑ d ∈ nonprincipalConductors q, ∑ ψ : PrimitiveCharacter d, F d ψ := by
    apply sum_congr rfl
    intro d hd
    exact if_neg (by have := (mem_filter.mp hd).2; omega)
  rw [hh]
  exact hErase

/-- Exact primitive kernel via Möbius inversion on divisors of the original
physical level, with both original unit masks preserved. -/
theorem primitiveProductKernel_eq_moebius (N x q d : ℕ)
    (hN : N.Coprime q) (hx : x.Coprime q) (hd : 0 < d) (hdq : d ∣ q) :
    primitiveProductKernel N x d =
      ∑ e ∈ d.divisors,
        (ArithmeticFunction.moebius (d/e) : ℂ) *
          (if Nat.ModEq e x N then (e.totient : ℂ) else 0) := by
  let S : Set ℕ := {n | n ∣ q}
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
      (f := primitiveProductKernel N x)
      (g := fun n => if Nat.ModEq n x N then (n.totient : ℂ) else 0)
      S (fun m n hmn hn => hmn.trans hn)).mp
      (fun n hn hnq => primitiveProductKernel_divisor_sum N x n hn
        (hN.of_dvd_right hnq) (hx.of_dvd_right hnq)) d hd hdq
  rw [←h]
  exact Nat.sum_divisorsAntidiagonal'
    (fun a e => (ArithmeticFunction.moebius a : ℂ) *
      (if Nat.ModEq e x N then (e.totient : ℂ) else 0))

/-- Preserve the high conductor cutoff before any absolute value. -/
theorem highProductKernel_eq_primitive_sum (R N q x : ℕ)
    (hR : 1 ≤ R) (hq : 0 < q) (hN : N.Coprime q) (hx : x.Coprime q) :
    highProductKernel R N q x =
      (∑ d ∈ q.divisors with R < d, primitiveProductKernel N x d) /
        (q.totient : ℂ) := by
  unfold highProductKernel
  congr 1
  change (∑ χ ∈ (nonprincipalCharacters q).filter (fun χ => R < χ.conductor),
      χ (N : ZMod q) * star (χ (x : ZMod q))) = _
  rw [sum_filter]
  let F := fun d (ψ : PrimitiveCharacter d) =>
    if R < d then ψ.1 (N : ZMod d) * star (ψ.1 (x : ZMod d)) else 0
  calc
    _ = ∑ χ ∈ nonprincipalCharacters q, F χ.conductor (conductorPrimitiveCharacter χ) := by
      apply sum_congr rfl
      intro χ _
      dsimp only [F]
      rw [conductor_value_nat χ N hN, conductor_value_nat χ x hx]
    _ = ∑ d ∈ nonprincipalConductors q, ∑ ψ : PrimitiveCharacter d, F d ψ :=
      sum_nonprincipal_complex hq F
    _ = _ := by
      have hS : (nonprincipalConductors q).filter (fun d => R < d) =
          q.divisors.filter (fun d => R < d) := by
        ext d
        simp only [nonprincipalConductors, mem_filter]
        constructor
        · rintro ⟨⟨hd,_⟩,hRd⟩
          exact ⟨hd,hRd⟩
        · rintro ⟨hd,hRd⟩
          exact ⟨⟨hd,by omega⟩,hRd⟩
      rw [←hS, sum_filter]
      apply sum_congr rfl
      intro d hd
      have hd1 : d ≠ 1 := by have := (mem_filter.mp hd).2; omega
      simp only [F, primitiveProductKernel, if_neg hd1]
      split_ifs <;> simp

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder

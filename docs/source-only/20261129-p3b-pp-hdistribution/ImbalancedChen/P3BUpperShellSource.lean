import ImbalancedChen.P3BLocalizedSmoothBoundary
import ImbalancedChen.RealHalfProductSource
import Mathlib.Tactic

/-!
# Localized upper-product wall as a genuine real-source shell

The already-paid localized order and badness walls are removed first.
On the remaining wall-3 core, the prime factors satisfy the original
ordered bad-semiprime inequalities, while the physical product lies in

  N ≤ r*q < exp(width)*N.

Thus complete product maps injectively into the exact source shell
`realHalfProductSource b Y 0 \ realHalfProductSource b (N-1) 0` for
any integer Y above the physical outer endpoint. This file is finite
geometry and unique factorization only; it asserts no shell asymptotic.
-/

namespace ImbalancedChen.P3BUpperShell

noncomputable section

open scoped BigOperators
open ImbalancedChen.Part3
open ImbalancedChen.P4B
open ImbalancedChen.P4BLabelledPairDictionary
open ImbalancedChen.P4BLabelledLogGeometry
open ImbalancedChen.P3BLocalizedSmoothBoundary

/-- The physical wall-3 transition after removing the already-paid
localized order wall 0 and badness wall 1. -/
def localizedUpperShellCore (b : ℝ) (N : ℕ) (T width : ℝ) :
    Finset (Fin 2 → Fin (N + 1)) :=
  (localizedPhysicalStrip b N T width (3 : Fin 4) \
      localizedPhysicalStrip b N T width (0 : Fin 4)) \
    localizedPhysicalStrip b N T width (1 : Fin 4)

private theorem local_upper_shell_data
    {b T width : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {t : Fin 2 → Fin (N + 1)}
    (ht : t ∈ localizedUpperShellCore b N T width) :
    t ∈ labelledPrimeTuples 2 N ∧
      (tuplePair t).1 ≤ (tuplePair t).2 ∧
      ((tuplePair t).2 : ℝ) ^ b < ((tuplePair t).1 : ℝ) ∧
      N ≤ labelledProduct t := by
  rcases Finset.mem_sdiff.mp ht with ⟨ht30, ht1⟩
  rcases Finset.mem_sdiff.mp ht30 with ⟨ht3, ht0⟩
  have htPrime : t ∈ labelledPrimeTuples 2 N :=
    (Finset.mem_filter.mp ht3).1
  have hp : ∀ i : Fin 2, Nat.Prime (t i).val :=
    (Finset.mem_filter.mp htPrime).2
  obtain ⟨hr, hq⟩ := labelled_prime_pair_pos htPrime
  have hN1 : (1 : ℝ) < N := by
    exact_mod_cast (show 1 < N by omega)
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans hN1
  have hsupport : ∀ j : Fin 4,
      -width < physicalPairMargins b N T t j :=
    (Finset.mem_filter.mp ht3).2.2
  have hmargin0 : 0 < physicalPairMargins b N T t (0 : Fin 4) := by
    by_contra hn
    apply ht0
    exact Finset.mem_filter.mpr
      ⟨htPrime, ⟨⟨hsupport 0, le_of_not_gt hn⟩, hsupport⟩⟩
  have hmargin1 : 0 < physicalPairMargins b N T t (1 : Fin 4) := by
    by_contra hn
    apply ht1
    exact Finset.mem_filter.mpr
      ⟨htPrime, ⟨⟨hsupport 1, le_of_not_gt hn⟩, hsupport⟩⟩
  have horderLog : logPoint N t 0 < logPoint N t 1 := by
    rw [physicalPairMargins_eq_original_of_ne_upper b T N t
      (by decide : (0 : Fin 4) ≠ 3)] at hmargin0
    change 0 < logPoint N t 1 - logPoint N t 0 at hmargin0
    linarith only [hmargin0]
  have horder : (tuplePair t).1 ≤ (tuplePair t).2 :=
    (order_iff_normalized_logs hN1 hr hq).mpr horderLog.le
  have hbadLog : b * logPoint N t 1 < logPoint N t 0 := by
    rw [physicalPairMargins_eq_original_of_ne_upper b T N t
      (by decide : (1 : Fin 4) ≠ 3)] at hmargin1
    change 0 < logPoint N t 0 - b * logPoint N t 1 at hmargin1
    linarith only [hmargin1]
  have hpow : ((tuplePair t).2 : ℝ) ^ b < ((tuplePair t).1 : ℝ) :=
    (power_iff_normalized_logs b hN1 hr hq).mpr hbadLog
  have hwall3 := (Finset.mem_filter.mp ht3).2.1.2
  rw [physicalPairMargins_upper_eq_log_gap b T hN1 t] at hwall3
  have hlogProd : Real.log (N : ℝ) ≤
      Real.log ((((tuplePair t).1 * (tuplePair t).2 : ℕ) : ℝ)) := by
    rw [Nat.cast_mul, Real.log_mul hr.ne' hq.ne']
    linarith only [hwall3]
  have hlogProd' : Real.log (N : ℝ) ≤
      Real.log (((tuplePair t).1 : ℝ) * ((tuplePair t).2 : ℝ)) := by
    simpa only [Nat.cast_mul] using hlogProd
  have hprodReal : (N : ℝ) ≤
      ((tuplePair t).1 : ℝ) * ((tuplePair t).2 : ℝ) :=
    (Real.log_le_log_iff hNpos (mul_pos hr hq)).mp hlogProd'
  have hprod : N ≤ labelledProduct t := by
    rw [labelledProduct_eq_pairProduct]
    exact_mod_cast hprodReal
  exact ⟨htPrime, horder, hpow, hprod⟩

/-- A core upper-wall tuple belongs to the actual real bad-semiprime
source above N-1 and below any licensed physical integer cap Y. -/
theorem local_upper_shell_mem_source_shell
    {b T width : ℝ} {N Y : ℕ}
    (hN : 2 ≤ N) (hwidth : 0 < width)
    (hY : Real.exp width * (N : ℝ) ≤ (Y : ℝ))
    {t : Fin 2 → Fin (N + 1)}
    (ht : t ∈ localizedUpperShellCore b N T width) :
    labelledProduct t ∈
      realHalfProductSource b Y 0 \
        realHalfProductSource b (N - 1) 0 := by
  rcases Finset.mem_sdiff.mp ht with ⟨ht30, _ht1⟩
  rcases Finset.mem_sdiff.mp ht30 with ⟨ht3, _ht0⟩
  rcases local_upper_shell_data hN ht with ⟨htPrime, horder, hpow, hprodN⟩
  have hp : ∀ i : Fin 2, Nat.Prime (t i).val :=
    (Finset.mem_filter.mp htPrime).2
  have hN1 : (1 : ℝ) < N := by
    exact_mod_cast (show 1 < N by omega)
  have hshell := localizedPhysicalStrip_product_lt_exp_mul_N
    hN1 hwidth ht3
  have hprodY : labelledProduct t ≤ Y := by
    have hreal : (labelledProduct t : ℝ) < (Y : ℝ) := by
      calc
        (labelledProduct t : ℝ) =
            (((tuplePair t).1 * (tuplePair t).2 : ℕ) : ℝ) := by
              rw [labelledProduct_eq_pairProduct]
        _ < Real.exp width * (N : ℝ) := hshell
        _ ≤ (Y : ℝ) := hY
    exact_mod_cast hreal.le
  have hmemY : labelledProduct t ∈ realHalfProductSource b Y 0 := by
    apply mem_realHalfProductSource.mpr
    refine ⟨hprodY, by positivity, ?_⟩
    exact ⟨(tuplePair t).1, (tuplePair t).2,
      hp 0, hp 1, labelledProduct_eq_pairProduct t, horder, hpow⟩
  have hnotInner : labelledProduct t ∉
      realHalfProductSource b (N - 1) 0 := by
    intro hmem
    have hle := (mem_realHalfProductSource.mp hmem).1
    omega
  exact Finset.mem_sdiff.mpr ⟨hmemY, hnotInner⟩

/-- Complete product is injective on the core shell because removing
wall 0 restores the original prime-factor order. -/
theorem local_upper_shell_product_injective
    {b T width : ℝ} {N : ℕ} (hN : 2 ≤ N) :
    Set.InjOn labelledProduct
      (localizedUpperShellCore b N T width : Set (Fin 2 → Fin (N + 1))) := by
  intro t ht u hu heq
  rcases local_upper_shell_data hN ht with ⟨htPrime, htOrder, _htPow, _⟩
  rcases local_upper_shell_data hN hu with ⟨huPrime, huOrder, _huPow, _⟩
  have hpt : ∀ i : Fin 2, Nat.Prime (t i).val :=
    (Finset.mem_filter.mp htPrime).2
  have hpu : ∀ i : Fin 2, Nat.Prime (u i).val :=
    (Finset.mem_filter.mp huPrime).2
  have hprod : (tuplePair t).1 * (tuplePair t).2 =
      (tuplePair u).1 * (tuplePair u).2 := by
    simpa only [labelledProduct_eq_pairProduct] using heq
  obtain ⟨h0, h1⟩ := ordered_prime_factors_unique
    (hpt 0) (hpt 1) (hpu 0) (hpu 1)
    htOrder huOrder hprod
  exact tuplePair_injective N (Prod.ext h0 h1)

/-- Finite upper-shell contract used by the subsequent source-mass
asymptotic: no multiplicity loss, no expanded N² carrier, and the inner
endpoint N-1 removes the physical closed boundary N exactly. -/
theorem local_upper_shell_card_le_source_shell
    {b T width : ℝ} {N Y : ℕ}
    (hN : 2 ≤ N) (hwidth : 0 < width)
    (hY : Real.exp width * (N : ℝ) ≤ (Y : ℝ)) :
    (localizedUpperShellCore b N T width).card ≤
      (realHalfProductSource b Y 0 \
        realHalfProductSource b (N - 1) 0).card := by
  classical
  apply Finset.card_le_card_of_injOn labelledProduct
  · intro t ht
    exact local_upper_shell_mem_source_shell hN hwidth hY ht
  · exact local_upper_shell_product_injective hN

end
end ImbalancedChen.P3BUpperShell

#print axioms ImbalancedChen.P3BUpperShell.local_upper_shell_mem_source_shell
#print axioms ImbalancedChen.P3BUpperShell.local_upper_shell_card_le_source_shell
import ImbalancedChen.P5LiteralHeathBrownOccurrenceWords
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean

/-! The divisor function counts the literal ordered factor tuples used by the HB words. -/

open scoped BigOperators ArithmeticFunction

namespace ImbalancedChen.P3BActualHBFactorTupleCard

open P5Z.LiteralHeathBrownOccurrenceWords
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem factorTupleFibres_disjoint (r n : ℕ) :
    Set.PairwiseDisjoint (n.divisorsAntidiagonal : Set (ℕ × ℕ))
      (fun d => (factorTuples r d.2).image (List.cons d.1)) := by
  intro d _ e _ hde
  apply Finset.disjoint_left.mpr
  intro ps hdp hep
  obtain ⟨xs, hxs, hx⟩ := Finset.mem_image.mp hdp
  obtain ⟨ys, hys, hy⟩ := Finset.mem_image.mp hep
  have hc := List.cons.inj (hx.trans hy.symm)
  have hsecond := (factorTuples_spec r d.2 xs hxs).2.1.symm.trans
    ((congrArg List.prod hc.2).trans (factorTuples_spec r e.2 ys hys).2.1)
  exact hde (Prod.ext hc.1 hsecond)

theorem card_factorTuples_eq_fouvryTau (r n : ℕ) :
    (factorTuples r n).card = fouvryTau r n := by
  classical
  induction r generalizing n with
  | zero =>
      by_cases hn : n = 1 <;> simp [factorTuples, fouvryTau, ArithmeticFunction.one_apply, hn]
  | succ r ih =>
      rw [factorTuples, Finset.card_biUnion (factorTupleFibres_disjoint r n), fouvryTau_succ]
      have hcard (d : ℕ × ℕ) :
          ((factorTuples r d.2).image (List.cons d.1)).card = fouvryTau r d.2 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih]
      simp only [hcard]
      exact Nat.sum_divisorsAntidiagonal' (fun _ e => fouvryTau r e)

end ImbalancedChen.P3BActualHBFactorTupleCard

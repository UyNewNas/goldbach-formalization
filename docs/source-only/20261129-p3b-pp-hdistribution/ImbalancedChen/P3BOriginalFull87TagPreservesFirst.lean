import ImbalancedChen.P3BOriginalFull87HistoricalFirst

/-! The original Full87 tag retains the larger-prime decision in the exact
rank-two interface. The two B predicates are written with their unchanged
definition bodies, so this finite first-prefix proof uses the A imports. -/

namespace ImbalancedChen.P3BOriginalFull87FirstPrefix

noncomputable section
open P5OriginalCommonRefinedConstructor (OriginalData common3)
open P4AOriginalFull87HistoryCore (width)
open P1Full87ActualCompilerReads (keep tag)

/-- The original Full87 tag supplies the literal preservesFirst proposition. -/
theorem tag_preservesFirst
    (r n : ℕ) (d : OriginalData) (m N cap : ℕ) (w z : ℝ) :
    ∀ p q p' q' : ℕ, q < p → q' < p' →
      p ∈ roughPrimeUniverse N cap w z → q ∈ roughPrimeUniverse N cap w z →
      p' ∈ roughPrimeUniverse N cap w z → q' ∈ roughPrimeUniverse N cap w z →
      tag (width r) n d m N (p*q) = tag (width r) n d m N (p'*q') →
        keep (width r) n d m N [p] = keep (width r) n d m N [p'] := by
  classical
  intro p q p' q' hqp hq'p' hp hq hp' hq' ht
  have factors (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (hba : b < a) :
      (a*b).primeFactorsList = [b,a] := by
    have hperm : (a*b).primeFactorsList.Perm [b,a] := by
      simpa only [Nat.primeFactorsList_prime hb, Nat.primeFactorsList_prime ha,
        List.cons_append, List.nil_append, Nat.mul_comm] using
        Nat.perm_primeFactorsList_mul hb.ne_zero ha.ne_zero
    exact hperm.eq_of_pairwise
      (fun _ _ _ _ hab hba => Nat.le_antisymm hab hba)
      (Nat.primeFactorsList_sorted (a*b)).pairwise
      (List.pairwise_pair.mpr hba.le)
  have hpq := factors p q (mem_roughPrimeUniverse_prime hp)
    (mem_roughPrimeUniverse_prime hq) hqp
  have hp'q' := factors p' q' (mem_roughPrimeUniverse_prime hp')
    (mem_roughPrimeUniverse_prime hq') hq'p'
  have hancestor : rosserAncestor 1 (p*q).primeFactorsList = [p] := by
    rw [hpq]
    rfl
  have hancestor' : rosserAncestor 1 (p'*q').primeFactorsList = [p'] := by
    rw [hp'q']
    rfl
  have hcommon : common3 d N false [p] = common3 d N false [p'] := by
    have h := (P1Full87ActualCompilerReads.early_agree d N (p*q) (p'*q') 1
      (by decide) (by simp [hpq]) (by simp [hp'q'])
      (P1Full87ActualCompilerReads.read_tag ht).2
      (by simp [hancestor, evenListLength])).1
    simpa only [hancestor, hancestor'] using h
  have common_first (u : ℕ) :
      common3 d N false [u] = true ↔
        ordinaryRosserPrefixAdmissible false
          ((N : ℝ)^HistoricalThirdCoarse.initial (d.e : ℝ)) [u] ∧
        HistoricalThirdCoarse.firstStop (d.e : ℝ) d.m N [u] := by
    rw [P5OriginalCommonRefinedPreservation.common3_through_two
      d (N : ℝ) false [u] (by simp)]
    change HistoricalThirdCoarse.policy (d.e : ℝ) d.chi d.m d.omega
      (N : ℝ) false [u] = true ↔ _
    rw [HistoricalThirdCoarse.policy_through_two
      (d.e : ℝ) d.chi d.m d.omega (N : ℝ) false [u] (by simp)]
    simp [HistoricalThirdCoarse.initialPolicy, oddFirstExitPolicy]
  have hkeep : (keep (width r) n d m N [p] = true) ↔
      (keep (width r) n d m N [p'] = true) := by
    rw [keep_singleton_iff_historicalFirstTests r n d m N p,
      keep_singleton_iff_historicalFirstTests r n d m N p',
      ← common_first p, ← common_first p', hcommon]
  cases hleft : keep (width r) n d m N [p] <;>
    cases hright : keep (width r) n d m N [p'] <;> simp_all

end
end ImbalancedChen.P3BOriginalFull87FirstPrefix

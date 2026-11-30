import ImbalancedChen.P2HistoricSieveCertifiedPrefix

open ImbalancedChen.P2HistoricSieveTableSemantics ImbalancedChen.P2HistoricSieveCertifiedPrefix

private def checkedFirst (i : ℕ) : HistoricNode :=
  if i = 32769 then update 16384 32769 (fun _ => initial) else initial

private theorem checkedFirst_step (i : ℕ) (_ : 0 < i) (hi : i ≤ 32769) :
    checkedFirst i = update 16384 i checkedFirst := by
  by_cases h : i = 32769
  · subst i
    decide +kernel
  · have hl : i ≤ 2 * 16384 := by omega
    simp only [checkedFirst, if_neg h, update, if_pos hl]

example : point 16384 8 65537 32768 = ⟨18445899684568170663, 18446181166703050922⟩ := by
  rw [← prefixPoint_eq_point (n := 32769) (by decide) (by decide) checkedFirst
    (by decide +kernel) checkedFirst_step (by decide) (by decide +kernel)]
  decide +kernel

#print axioms table_matches_prefix
#print axioms prefixPoint_eq_point

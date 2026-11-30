import ImbalancedChen.P5OriginalU5HistoricalCorrection

open ImbalancedChen.Certificates.P2HistoricQ80DefectLookup
open ImbalancedChen.Part5OriginalUpsilon5CausalDictionary
open ImbalancedChen.P5OriginalU5HistoricalCorrection

example : bankLowerNumerators = List.ofFn adoptedH248Numerators :=
  bankLowerNumerators_eq_adopted

example (i : Fin 200) : bankLowerTable (i.val : ℤ) = adoptedH248Numerators i :=
  bankLowerTable_eq_adopted i

example (x : I80) {s : ℝ} (hs : x.Contains s) (hguard : ¬ lookupGuard x true) :
    0 ≤ ((bankDefectLookup x).decodeLo : ℝ) ∧
      ((bankDefectLookup x).decodeLo : ℝ) ≤ adoptedH248Floor s :=
  ⟨bankDefectLookup_decodeLo_nonneg x, bankDefectLookup_le_adoptedFloor x hs hguard⟩

example (x : I80) {s : ℝ} (hs : s ∈ Set.Icc (2 : ℝ) 5) (hcontains : x.Contains s) :
    ((bankDefectLookup x).decodeLo : ℝ) ≤ adoptedH248Floor s :=
  bankDefectLookup_le_adoptedFloor_on_domain x hs hcontains

example : bankDefectLookup (I80.raw (2 * (Q : ℤ))) = I80.raw 0 :=
  bankDefectLookup_exact_s2

#print axioms bankLowerNumerators_eq_adopted
#print axioms bankDefectLookup_le_adoptedFloor
#print axioms bankDefectLookup_decodeLo_nonneg

import ImbalancedChen.P3BActualCompactSelectedWordMedium

namespace ImbalancedChen.P5Z.ActualCompactSelectedWordMedium

open Part3.ActualWThreeCapacityRun Part3.ActualWResidualCompletion

/-- The two nonconsecutive masks run the same fixed-label program already
used for the original pair slots. -/
example (D A : ℝ) (yz : Bool) (upper : ℕ → ℕ) (p : Fin 3 → ℕ) (tail : List ℕ) :
    let out := selectedSlots (fun l => (upper l : ℝ)) D A (if yz then .yz else .xz) p tail
    (out.left, out.middle, out.right) = actualFrozenSelectedPairSlots D A yz upper p tail := by
  cases yz <;>
    simp only [selectedSlots, Selection.front, Selection.complement, Bool.false_eq_true,
      if_false, if_true, wp, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, List.nil_append, List.cons_append, actualFrozenSelectedPairSlots,
      actualSelectedPairProduct, Nat.cast_mul] <;>
    split_ifs <;> rfl

end ImbalancedChen.P5Z.ActualCompactSelectedWordMedium

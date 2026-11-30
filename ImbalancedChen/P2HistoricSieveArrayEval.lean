import ImbalancedChen.P2HistoricSieveTableSemantics

/-! Exact array evaluation of the original Q80 historical sieve.
Each node is computed by the original update; all reads, including
out-of-range reads, have exactly the original persistent-state semantics. -/
namespace ImbalancedChen.P2HistoricSieveArrayEval

open P2HistoricSieveTableSemantics
open Certificates.P2HistoricQ80DefectLookup (I80)

def nodeAt (xs : Array HistoricNode) (i : ℕ) : HistoricNode :=
  xs[i]?.getD initial

def arrayState (g k : ℕ) : Array HistoricNode :=
  (List.range k).foldl
    (fun xs j => xs.push (update g (j + 1) (nodeAt xs))) #[initial]

private theorem arrayState_succ (g k : ℕ) :
    arrayState g (k + 1) =
      (arrayState g k).push (update g (k + 1) (nodeAt (arrayState g k))) := by
  simp [arrayState, List.range_succ, List.foldl_append]

theorem arrayState_size (g k : ℕ) : (arrayState g k).size = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [arrayState_succ, Array.size_push, ih]

theorem arrayState_get_eq_state (g k i : ℕ) :
    nodeAt (arrayState g k) i = state g k i := by
  induction k generalizing i with
  | zero =>
    cases i <;> simp [nodeAt, arrayState, state]
  | succ k ih =>
    have he : nodeAt (arrayState g k) = state g k := funext ih
    change nodeAt (arrayState g (k + 1)) i =
      (if i = k + 1 then update g (k + 1) (state g k) else state g k i)
    rw [arrayState_succ, he]
    unfold nodeAt
    rw [Array.getElem?_push, arrayState_size]
    by_cases hi : i = k + 1
    · simp [hi]
    · simpa only [if_neg hi, nodeAt] using ih i

def pointWithArray (g maximum : ℕ) (xs : Array HistoricNode) (a b : ℤ) : I80 :=
  if a ≤ 2 * b then ⟨0, 0⟩ else
  if a > (maximum : ℤ) * b then
    ⟨(nodeAt xs (maximum * g)).ll / (maximum : ℤ),
      ceilDiv (nodeAt xs (maximum * g)).hh (maximum : ℤ)⟩ else
  let p := numerator g a b (fun i => (nodeAt xs i).ll)
    (fun i => (nodeAt xs i).lh)
  ⟨p.lo * b / a, ceilDiv (p.hi * b) a⟩

theorem pointWithArray_eq_point (g maximum : ℕ) (a b : ℤ) :
    pointWithArray g maximum (arrayState g (maximum * g)) a b =
      point g maximum a b := by
  have he (i : ℕ) : nodeAt (arrayState g (maximum * g)) i = table g maximum i :=
    arrayState_get_eq_state g (maximum * g) i
  simp only [pointWithArray, point, he]

def sfWithArray (g maximum : ℕ) (xs : Array HistoricNode) (q : ℚ) : I80 :=
  pointWithArray g maximum xs q.num (q.den : ℤ)

theorem sfWithArray_eq_sf (g maximum : ℕ) (q : ℚ) :
    sfWithArray g maximum (arrayState g (maximum * g)) q = sf g maximum q :=
  pointWithArray_eq_point g maximum q.num (q.den : ℤ)

end ImbalancedChen.P2HistoricSieveArrayEval

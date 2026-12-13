import ImbalancedChen.F082V4Transition
import Mathlib.Data.Fintype.Fin

/-! Arithmetic certificate bridge only. No analytic action license is assumed.
All cached rows and cells must be checked against the same preceding table. -/
namespace ImbalancedChen.F082V4
abbrev Row := List (Fin 200) × ℤ

def rowsOf (old : Table) (bank : List Action) : List Row :=
  bank.map fun a => (a.targets, candidate old a)

def retainRow (i : Fin 200) (acc : ℤ) (row : Row) : ℤ :=
  if i ∈ row.1 then max acc row.2 else acc

def merge (base : Table) (rows : List Row) : Table :=
  fun b i => if b then rows.foldl (retainRow i) (base true i) else base false i

theorem fold_rows (old : Table) (i : Fin 200) (bank : List Action) (acc : ℤ) :
    (rowsOf old bank).foldl (retainRow i) acc = bank.foldl (retain old i) acc := by
  induction bank generalizing acc with
  | nil => rfl
  | cons a tail ih =>
    change (rowsOf old tail).foldl (retainRow i) (retain old i acc a) =
      tail.foldl (retain old i) (retain old i acc a)
    exact ih _

theorem step_eq_merge (logs : Fin 200 → ℕ) (bank : List Action) (old : Table) :
    step logs bank old = merge (baseCell logs old) (rowsOf old bank) := by
  funext b i
  cases b
  · rfl
  · exact (fold_rows old i bank (baseCell logs old true i)).symm

theorem checked_step (logs : Fin 200 → ℕ) (bank : List Action)
    (old base next : Table) (rows : List Row)
    (hr : rowsOf old bank = rows)
    (hb : ∀ b i, baseCell logs old b i = base b i)
    (hm : ∀ b i, merge base rows b i = next b i) :
    step logs bank old = next := by
  have hbase : baseCell logs old = base := funext fun b => funext (hb b)
  rw [step_eq_merge, hbase, hr]
  exact funext fun b => funext (hm b)

#print axioms checked_step
end ImbalancedChen.F082V4

import Mathlib.Tactic.NormNum
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic

/-! F082, literal integer transition from numerical-appendix.tex:303–374.
This is an arithmetic interpreter, not a certificate for the actual 106
actions, the analytic licensing of their weights, or the actual plateau. -/
namespace ImbalancedChen.F082V4
abbrev Table := Bool → Fin 200 → ℤ
def Q : ℤ := 2^80
structure Action where
  base : ℤ
  divisor : ℤ
  points : List (Fin 200 × ℕ)
  lowerWeights : List (Fin 200 × ℕ)
  upperWeights : List (Fin 200 × ℕ)
  targets : List (Fin 200)
  deriving Repr

def seed : Table := fun upper i =>
  if upper && i.val < 60 then Q*2327 / 100000 else 0

def candidate (old : Table) (a : Action) : ℤ :=
  a.base + (((a.points.map fun (j,m) => (m : ℤ)*old true j).sum +
    (a.lowerWeights.map fun (j,w) => (w : ℤ)*old false j / Q).sum +
    (a.upperWeights.map fun (j,v) => (v : ℤ)*old true j / Q).sum) / a.divisor)

def suffix (logs : Fin 200 → ℕ) (old : Table) (upper : Bool) (k : ℕ) : ℤ :=
  ((List.finRange 200).filter fun j => k ≤ j.val).map
    (fun j => old upper j * (logs j : ℤ) / Q) |>.sum

def baseCell (logs : Fin 200 → ℕ) (old : Table) (upper : Bool) (i : Fin 200) : ℤ :=
  if 50 ≤ i.val then
    max (old upper i) (if upper then suffix logs old false (max 50 (i.val-49))
      else suffix logs old true (i.val-49))
  else old upper i

def retain (old : Table) (i : Fin 200) (acc : ℤ) (a : Action) : ℤ :=
  if i ∈ a.targets then max acc (candidate old a) else acc

def step (logs : Fin 200 → ℕ) (bank : List Action) (old : Table) : Table :=
  fun upper i => if upper then bank.foldl (retain old i) (baseCell logs old true i)
    else baseCell logs old false i

theorem baseCell_retains (logs : Fin 200 → ℕ) (old : Table) (upper : Bool) (i : Fin 200) :
    old upper i ≤ baseCell logs old upper i := by
  unfold baseCell
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem fold_retains (old : Table) (i : Fin 200) (bank : List Action) (acc : ℤ) :
    acc ≤ bank.foldl (retain old i) acc := by
  induction bank generalizing acc with
  | nil => exact le_rfl
  | cons a tail ih =>
    have h : acc ≤ retain old i acc a := by
      unfold retain
      split
      · exact le_max_left _ _
      · exact le_rfl
    exact h.trans (ih (retain old i acc a))

theorem step_retains (logs : Fin 200 → ℕ) (bank : List Action) (old : Table)
    (upper : Bool) (i : Fin 200) : old upper i ≤ step logs bank old upper i := by
  cases upper
  · exact baseCell_retains logs old false i
  · exact (baseCell_retains logs old true i).trans
      (fold_retains old i bank (baseCell logs old true i))

def iterate (logs : Fin 200 → ℕ) (bank : List Action) : ℕ → Table
  | 0 => seed
  | n+1 => step logs bank (iterate logs bank n)

/-- The finite fixed-point shortcut requires equality of all 400 entries
of two consecutive actual tables, not merely agreement at one consumer. -/
theorem plateau_from (logs : Fin 200 → ℕ) (bank : List Action) (n : ℕ)
    (h : iterate logs bank (n+1) = iterate logs bank n) (k : ℕ) :
    iterate logs bank (n+k) = iterate logs bank n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change step logs bank (iterate logs bank (n+k)) = iterate logs bank n
    rw [ih]
    exact h

theorem depths_from153 (logs : Fin 200 → ℕ) (bank : List Action)
    (h : ∀ b i, iterate logs bank 154 b i = iterate logs bank 153 b i) :
    iterate logs bank 248 = iterate logs bank 153 ∧
    iterate logs bank 312 = iterate logs bank 153 ∧
    iterate logs bank 430 = iterate logs bank 153 := by
  have he : iterate logs bank 154 = iterate logs bank 153 := by
    funext b i
    exact h b i
  exact ⟨plateau_from logs bank 153 he 95,
    plateau_from logs bank 153 he 159, plateau_from logs bank 153 he 277⟩

#print axioms step_retains
#print axioms plateau_from
#print axioms depths_from153
end ImbalancedChen.F082V4

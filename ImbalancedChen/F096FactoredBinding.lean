import ImbalancedChen.F096FactoredData
import ImbalancedChen.F096FullFibreQ80
import ImbalancedChen.P1AdoptedE0E1ActualSupport

/-!
SOURCE_ONLY until replay. Bind the factorized certificate to the original
grid, original E0 labels, and the historical directed log interpreter.
The finite equality checks are not assumptions about real logarithms.
-/
namespace ImbalancedChen.F096FactoredBinding

open ImbalancedChen.Certificates
open PairedV2 PairedV2.FullMask
open P2OriginalQ80PairedLogPayload
open P2HistoricQ80DefectLookup P2HistoricLogPointInterpreter

abbrev D := Fin 186

def tFactor (i : D) : I80 :=
  (I80.point (manuscriptK/8)).mul
    (logI (tUpper (326+i.val) / tLower (326+i.val)))

def uFactor (j : Fin 191) : I80 :=
  let l := uLower (321+j.val)
  let r := uUpper (321+j.val)
  let f := (I80.point (1/manuscriptA)).mul (logI (r/l))
  let g := (I80.point (1/r)).mul ((I80.point 2).add (logI (r/manuscriptA)))
  let h := (I80.point (1/l)).mul ((I80.point 2).add (logI (l/manuscriptA)))
  (f.add g).sub h

theorem first_identity (i : D) :
    F096FactoredData.first i = firstU i := rfl

theorem e0_identity (i : D) :
    F096FactoredData.e0first i = P1E0E1.e0FirstU i := rfl

/-- The actual source grid and the original strip labeling remain literal. -/
theorem row_label_identity (r : Row) :
    F096FactoredData.e0first r.1 ≤ F096FactoredData.first r.1+r.2.val ↔
      P1E0E1.IsE0 r := by
  rw [first_identity,e0_identity]
  rfl

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- The 186 lower t factors are checked separately, including interval order. -/
theorem t_checks (i : D) :
    (F096FactoredData.tLowerNum i : ℤ) = (tFactor i).lo ∧
    (tFactor i).lo ≤ (tFactor i).hi := by
  fin_cases i <;> decide +kernel

/-- The 191 lower u factors are checked separately, including interval order. -/
theorem u_checks (j : Fin 191) :
    (F096FactoredData.uLowerNum j : ℤ) = (uFactor j).lo ∧
    (uFactor j).lo ≤ (uFactor j).hi := by
  fin_cases j <;> decide +kernel

theorem row_u_bounds (r : Row) :
    321 ≤ (indices r).2 ∧ (indices r).2 < 512 := by
  have h := firstU_bounds r.1
  have hj := r.2.isLt
  dsimp [indices]
  omega

def uIndex (r : Row) : Fin 191 :=
  ⟨(indices r).2-321, by have h := row_u_bounds r; omega⟩

theorem uIndex_value (r : Row) :
    321+(uIndex r).val = (indices r).2 := by
  have h := row_u_bounds r
  dsimp [uIndex]
  omega

theorem fullQ80_eq_factors (r : Row) :
    F096FullFibreQ80.fullQ80
      (tLower (indices r).1) (tUpper (indices r).1)
      (uLower (indices r).2) (uUpper (indices r).2) =
      (tFactor r.1).mul (uFactor (uIndex r)) := by
  unfold F096FullFibreQ80.fullQ80 tFactor uFactor
  rw [uIndex_value]
  rfl

/-- Reuse the existing exact four-corner rounding formula. Positive lower
factors and ordered intervals justify using the lower-lower corner. -/
theorem positive_mul_lo (x y : I80)
    (hx : 0≤x.lo) (hy : 0≤y.lo)
    (hxo : x.lo≤x.hi) (hyo : y.lo≤y.hi) :
    (x.mul y).lo = x.lo*y.lo/(P2HistoricQ80DefectLookup.Q : ℤ) := by
  rw [I80.mul_lo_integer]
  have hd : 0≤(P2HistoricQ80DefectLookup.Q : ℤ) := by
    exact_mod_cast Nat.zero_le P2HistoricQ80DefectLookup.Q
  have h1 := Int.ediv_le_ediv_of_le hd (mul_le_mul_of_nonneg_left hyo hx)
  have h2 := Int.ediv_le_ediv_of_le hd (mul_le_mul_of_nonneg_right hxo hy)
  have h3 := Int.ediv_le_ediv_of_le hd
    (mul_le_mul hxo hyo hy (hx.trans hxo))
  rw [min_eq_left h1, min_eq_left (le_min h2 h3)]

/-- Every actual row receives precisely the certified lower numerator
from the factored integer payload; no stored endpoint is trusted. -/
theorem row_lower_identity (r : Row) :
    (F096FactoredData.rowLower r.1 (indices r).2 : ℤ) =
      (F096FullFibreQ80.fullQ80
        (tLower (indices r).1) (tUpper (indices r).1)
        (uLower (indices r).2) (uUpper (indices r).2)).lo := by
  rw [fullQ80_eq_factors]
  have ht := t_checks r.1
  have hu := u_checks (uIndex r)
  have ht0 : 0 ≤ (tFactor r.1).lo := by rw [←ht.1]; positivity
  have hu0 : 0 ≤ (uFactor (uIndex r)).lo := by rw [←hu.1]; positivity
  rw [positive_mul_lo _ _ ht0 hu0 ht.2 hu.2, ←ht.1, ←hu.1]
  unfold F096FactoredData.rowLower
  have hj : (indices r).2-321<191 := (uIndex r).isLt
  rw [dif_pos hj]
  change ((F096FactoredData.tLowerNum r.1 *
    F096FactoredData.uLowerNum (uIndex r) / F096FactoredData.Q : ℕ) : ℤ) = _
  simp only [Int.natCast_ediv, Int.natCast_mul]
  rfl

end ImbalancedChen.F096FactoredBinding

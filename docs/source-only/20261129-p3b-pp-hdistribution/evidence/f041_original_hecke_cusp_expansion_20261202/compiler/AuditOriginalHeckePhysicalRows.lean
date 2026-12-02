import ImbalancedChen.Part3OriginalHeckePhysicalRow
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 2500000

open UpperHalfPlane ImbalancedChen.Part3
open Gamma0ActualCuspsSourceOnly (cuspOneMatrix)
open OriginalHolomorphicPoincare20261112 OriginalHeckeCosetRows20261112
open OriginalHeckeRowSlash20261112 OriginalHeckePhysicalRow20261112
open OriginalHeckeCuspSeries20261112
open scoped MatrixGroups UpperHalfPlane ModularForm

#print axioms OriginalHeckeRowSlash20261112.heckeP_rows
#print axioms OriginalHeckeRowSlash20261112.rows_norm_summable
#print axioms OriginalHeckeRowSlash20261112.heckeP_row_hasSum
#print axioms OriginalHeckeRowSlash20261112.heckeP_automorphic
#print axioms OriginalHeckeRowSlash20261112.zero_seed
#print axioms OriginalHeckePhysicalRow20261112.physical_row
#print axioms OriginalHeckePhysicalRow20261112.term_lift

example (N m : ℕ) {s : ℝ} (hs : 0 < s) (w : ℍ) :
    HasSum (fun v : Row N cuspOneMatrix => (heckeSeed m s ∣[(2 : ℤ)] matrix v) w)
      ((heckeP N 1 m s ∣[(2 : ℤ)] cuspOneMatrix) w) :=
  heckeP_row_hasSum N 1 m Nat.one_pos hs cuspOneMatrix w

example (m : ℕ) (M : SL(2, ℤ)) (C : ℕ+) (hC : M 1 0 = (C : ℤ)) (w : ℍ) :
    (heckeSeed m 0 ∣[(2 : ℤ)] M) w = term 2 m C (M 1 1) (⟨0, le_rfl, zero_le_one⟩, w) :=
  physical_row 1 m M C hC (⟨0, le_rfl, zero_le_one⟩, w)

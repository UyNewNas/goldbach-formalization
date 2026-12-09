import ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Leaf
import ImbalancedChen.P4AOriginalCompactBlock443Consumer

/-! One finite certificate interface for the fixed original ref443 block.
An actual certificate must contain exactly its 187 original bounds and
must pass every original geometry/chain guard and every Local256 integer
charge comparison. This module proves checker soundness and its actual
F031 consumer; it does not claim that such a concrete certificate has
already been checked. The 11103-term residual is conditional on that check. -/
namespace ImbalancedChen.P4AOriginalCompactLocal256Block443

noncomputable section
open Set MeasureTheory
open P2OriginalCompactPrimitive2DLeaf
  (ZPiece leafGuard diag zmax chain leafRegion)
open P2OriginalCompactPrimitive2DSoundness
open P4AOriginalCompactIntegerPartition
open P4AOriginalCompactConcretePartition
open P4AOriginalCompactBlock443Consumer
open OriginalThirdCompactPartitionSourceOnly
open OriginalThirdFiniteReserveSourceOnly

structure LeafCertificate where
  bounds : Bounds
  pieces : List ZPiece
  upper : ℤ

def certificateCheck (c : LeafCertificate) : Bool :=
  decide (leafGuard (toRect c.bounds) ∧ diag (toRect c.bounds)=false ∧
    (zmax (toRect c.bounds)>1/100 →
      chain (toRect c.bounds) (1/100) (zmax (toRect c.bounds)) c.pieces) ∧
    P2OriginalCompactPrimitive2DLocal256Leaf.boxCharge (toRect c.bounds) c.pieces≤c.upper)

def batchCheck (cs : List LeafCertificate) : Bool := cs.all certificateCheck

def upperSum (cs : List LeafCertificate) : ℤ := (cs.map (fun c => c.upper)).sum

theorem certificate_sound (c : LeafCertificate) (hc : certificateCheck c=true) :
    (∫ t in leafRegion (toRect c.bounds),compactKernel t)≤q80 c.upper := by
  have h := of_decide_eq_true hc
  have hb := P2OriginalCompactPrimitive2DLocal256Leaf.box_sound
    (toRect c.bounds) c.pieces h.1 h.2.1 h.2.2.1
  apply hb.trans
  unfold q80
  exact div_le_div_of_nonneg_right (by exact_mod_cast h.2.2.2) (by positivity)

theorem batch_integrals_le (cs : List LeafCertificate) (hc : batchCheck cs=true) :
    (cs.map (fun c => ∫ t in leafRegion (toRect c.bounds),compactKernel t)).sum≤
      q80 (upperSum cs) := by
  induction cs with
  | nil => simp [upperSum,q80]
  | cons c cs ih =>
    have h : certificateCheck c=true ∧ batchCheck cs=true := by
      simpa only [batchCheck,List.all_cons,Bool.and_eq_true] using hc
    have h1 := certificate_sound c h.1
    have h2 := ih h.2
    have he : q80 (upperSum (c::cs))=q80 c.upper+q80 (upperSum cs) := by
      simp only [upperSum,List.map_cons,List.sum_cons,q80,Int.cast_add,add_div]
    rw [List.map_cons,List.sum_cons,he]
    exact _root_.add_le_add h1 h2

/-- Original source identity and one batch verdict feed the actual block.
There is no hypothesis asserting a real integral upper bound. -/
theorem block443_integral_le_of_checked_batch (cs : List LeafCertificate)
    (hrows : cs.map LeafCertificate.bounds=rows_443)
    (hc : batchCheck cs=true) :
    (∫ t in leafRegion (toRect bounds_443),compactKernel t)≤q80 (upperSum cs) := by
  rw [block443Integral_eq_rows,←hrows,List.map_map]
  exact batch_integrals_le cs hc

/-- Concrete target budget for the preserved 187 leaves and 1162 z-pieces.
The finite batch and its sum remain explicit, uninstantiated obligations. -/
theorem originalCompactThird_le_local256_block443_of_checked_batch
    (cs : List LeafCertificate)
    (hrows : cs.map LeafCertificate.bounds=rows_443)
    (hc : batchCheck cs=true)
    (hsum : upperSum cs=632924802644710812745) :
    originalCompactThirdCorrection≤q80 635650607036049850119+
      (block443RemainderRows.map
        (fun b => ∫ t in leafRegion (toRect b),compactKernel t)).sum := by
  have hb := block443_integral_le_of_checked_batch cs hrows hc
  rw [hsum] at hb
  exact originalCompactThird_le_prefix18_block443_add_remainder
    632924802644710812745 hb

end
end ImbalancedChen.P4AOriginalCompactLocal256Block443

#print axioms ImbalancedChen.P4AOriginalCompactLocal256Block443.batch_integrals_le
#print axioms ImbalancedChen.P4AOriginalCompactLocal256Block443.originalCompactThird_le_local256_block443_of_checked_batch

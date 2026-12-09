import ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Outer
import ImbalancedChen.P2OriginalCompactPrimitive2DLeaf
import Batteries.Tactic.OpenPrivate

/-! Off-diagonal Local256 leaf consumer for the original ref443 batch.
The original rational z-chain, cap witnesses, core dispatch and single
outer ceiling are preserved. The diagonal half is not reimplemented. -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Leaf

noncomputable section
open Set MeasureTheory
open P2OriginalCompactPrimitive2DCap
open P2OriginalCompactPrimitive2DCore (lower upperPoint)
open P2OriginalCompactPrimitive2DOuter (logX logY roundedBoxCharge outer_rounding_sound)
open P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactPrimitive2DLeaf
  (withZ zmax zcore diag core ZPiece leafGuard chain slab leafRegion leaf_eq_slab)
open P2OriginalCompactPrimitive2DLocal256Outer (pieceCharge pieceCharge_nonneg piece_physical_sound)
open OriginalThirdCompactPartitionSourceOnly

open private slab_null slab_split rect_pos rect_width q80_add from
  ImbalancedChen.P2OriginalCompactPrimitive2DLeaf

def innerTotal (R : Rect) (l : ℚ) : List ZPiece → ℤ
  | [] => 0
  | p::ps => pieceCharge (withZ R l p.stop) p.plane (core R p.stop)+
      innerTotal R p.stop ps

def boxCharge (R : Rect) (ps : List ZPiece) : ℤ :=
  if zmax R≤1/100 then 0
  else roundedBoxCharge R (diag R) (innerTotal R (1/100) ps)

private theorem total_nonneg (R : Rect) (l : ℚ) (ps : List ZPiece) :
    0≤innerTotal R l ps := by
  induction ps generalizing l with
  | nil => exact le_rfl
  | cons p ps ih => exact add_nonneg (pieceCharge_nonneg _ _ _) (ih _)

private theorem subpiece_sound (R : Rect) (l : ℚ) (p : ZPiece)
    (hg : leafGuard R) (hl : 1/100≤l) (hwidth : l<p.stop)
    (hc : check (withZ R l p.stop) p.plane p.witness=true) :
    (∫ t in slab R l p.stop,compactKernel t) ≤
      4*logX R*logY R*q80 (pieceCharge (withZ R l p.stop) p.plane (core R p.stop)) := by
  have hco : core R p.stop=true →
      (R.x1:ℝ)+(R.y1:ℝ)+3*(p.stop:ℝ)≤thirdPrefixTheta := by
    intro hh
    have hk : p.stop≤zcore R := of_decide_eq_true hh
    have h2 := hk.trans ((min_le_right R.y0 _).trans (min_le_left _ _))
    have hR : (p.stop:ℝ)≤(((299/500-R.x1-R.y1)/3:ℚ):ℝ) := by exact_mod_cast h2
    push_cast at hR
    unfold thirdPrefixTheta
    linarith only [hR]
  exact piece_physical_sound (withZ R l p.stop) p.plane p.witness (core R p.stop)
    hc (rect_pos R l _ hg hl) (rect_width R l _ hg hwidth) hco
    hg.2.2.2.2.2.2.1 hg.2.2.2.2.2.2.2

/-- Exact original z-adjacency is consumed once for the entire leaf. -/
theorem chain_integral_sound (R : Rect) (l h : ℚ) (ps : List ZPiece)
    (hg : leafGuard R) (hl : 1/100≤l) (hchain : chain R l h ps) :
    (∫ t in slab R l h,compactKernel t) ≤
      4*logX R*logY R*q80 (innerTotal R l ps) := by
  induction ps generalizing l with
  | nil =>
    have he : l=h := hchain
    rw [slab_null R l h he.ge]
    simp [innerTotal,q80]
  | cons p ps ih =>
    obtain ⟨hwidth,hend,_,hc,_,htail⟩ := hchain
    have h1 := subpiece_sound R l p hg hl hwidth hc
    have h2 := ih p.stop (hl.trans hwidth.le) htail
    rw [slab_split R l p.stop h hwidth.le hend]
    change _≤_ * q80 (pieceCharge (withZ R l p.stop) p.plane (core R p.stop)+innerTotal R p.stop ps)
    rw [q80_add,mul_add]
    exact _root_.add_le_add h1 h2

/-- The new fixed numerical interpreter now bounds the actual full leaf.
The original finite guard and z-chain are still required; coefficient four
is selected by the explicit off-diagonal check. -/
theorem box_sound (R : Rect) (ps : List ZPiece)
    (hg : leafGuard R) (hd : diag R=false)
    (hc : zmax R>1/100 → chain R (1/100) (zmax R) ps) :
    (∫ t in leafRegion R,compactKernel t)≤q80 (boxCharge R ps) := by
  rw [leaf_eq_slab]
  by_cases he : zmax R≤1/100
  · rw [slab_null R _ _ he,boxCharge,if_pos he]
    simp [q80]
  · have hh : 1/100<zmax R := lt_of_not_ge he
    have hb := chain_integral_sound R (1/100) (zmax R) ps hg le_rfl (hc hh)
    have hr := outer_rounding_sound (withZ R (1/100) (zmax R)) (diag R)
      (innerTotal R (1/100) ps) (rect_pos R _ _ hg le_rfl)
      (rect_width R _ _ hg hh) (total_nonneg R _ ps)
    change (if diag R then (2:ℝ) else 4)*logX R*logY R*q80 (innerTotal R (1/100) ps)≤
      q80 (roundedBoxCharge R (diag R) (innerTotal R (1/100) ps)) at hr
    rw [boxCharge,if_neg he]
    simp only [hd,Bool.false_eq_true,if_false] at hr ⊢
    exact hb.trans hr

end
end ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Leaf

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Leaf.box_sound

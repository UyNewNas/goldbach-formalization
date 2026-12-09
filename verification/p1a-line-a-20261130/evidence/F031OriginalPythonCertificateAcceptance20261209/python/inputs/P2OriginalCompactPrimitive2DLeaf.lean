import ImbalancedChen.P2OriginalCompactPrimitive2DFringeOuter

/-! Original compact box: contiguous rational z pieces, the exact core
dispatch, and ONE outer ceil after summing all Q80 inner charges.
No replacement quadrature or new integral estimate. -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DLeaf
noncomputable section
open Set MeasureTheory
open P2OriginalCompactPrimitive2DCap
open P2OriginalCompactPrimitive2DCore
open P2OriginalCompactPrimitive2DFringe
open P2OriginalCompactPrimitive2DLogMoments
open P2OriginalCompactPrimitive2DOuter
open P2OriginalCompactPrimitive2DFringeOuter
open P2OriginalCompactPrimitive2DSoundness
open OriginalThirdCompactPartitionSourceOnly
open OriginalThirdBoxMomentsSourceOnly

def withZ (R : Rect) (l h : ℚ) : Rect :=
  ⟨R.x0,R.x1,R.y0,R.y1,l,h⟩

def zmax (R : Rect) : ℚ := min R.y1 ((299/500-R.x0-R.y0)/3)
def zcore (R : Rect) : ℚ := min R.y0 (min ((299/500-R.x1-R.y1)/3) (zmax R))
def diag (R : Rect) : Bool := decide (R.x0=R.y0 ∧ R.x1=R.y1)
def core (R : Rect) (h : ℚ) : Bool := decide (h≤zcore R)

structure ZPiece where
  stop : ℚ
  plane : Plane
  witness : Witness

def leafGuard (R : Rect) : Prop :=
  0<R.x0 ∧ R.x0<R.x1 ∧ 0<R.y0 ∧ R.y0<R.y1 ∧ R.x1≤19/96 ∧
    (diag R=true ∨ R.y1≤R.x0) ∧ logGuard R.x0 R.x1 ∧ logGuard R.y0 R.y1

instance (R : Rect) : Decidable (leafGuard R) := by
  unfold leafGuard logGuard
  infer_instance

/-- Exact adjacency and coverage. Each new piece starts at the previous
endpoint, and the empty suffix must end precisely at zmax. -/
def chain (R : Rect) (l h : ℚ) : List ZPiece → Prop
  | [] => l=h
  | p::ps => l<p.stop ∧ p.stop≤h ∧
      (p.stop≤zcore R ∨ zcore R≤l) ∧
      check (withZ R l p.stop) p.plane p.witness=true ∧
      (diag R=true → p.witness=.above → p.plane.b=p.plane.c) ∧
      chain R p.stop h ps

instance (R : Rect) (l h : ℚ) (ps : List ZPiece) : Decidable (chain R l h ps) := by
  induction ps generalizing l with
  | nil => unfold chain; infer_instance
  | cons p ps ih =>
    let _ := ih p.stop
    unfold chain
    infer_instance

def innerTotal (R : Rect) (l : ℚ) : List ZPiece → ℤ
  | [] => 0
  | p::ps => pieceCharge (withZ R l p.stop) p.plane (core R p.stop) +
      innerTotal R p.stop ps

def boxCharge (R : Rect) (ps : List ZPiece) : ℤ :=
  if zmax R≤1/100 then 0
  else roundedBoxCharge R (diag R) (innerTotal R (1/100) ps)

def slab (R : Rect) (l h : ℚ) : Set BoxPoint :=
  compactRegion ∩ Icc (lower (withZ R l h)) (upperPoint (withZ R l h))

def leafRegion (R : Rect) : Set BoxPoint :=
  compactRegion ∩ {t | t 0∈Icc (R.x0:ℝ) (R.x1:ℝ) ∧
    t 1∈Icc (R.y0:ℝ) (R.y1:ℝ)}

private theorem mem_slab (R : Rect) (l h : ℚ) (t : BoxPoint) :
    t∈slab R l h ↔ t∈leafRegion R ∧ t 2∈Icc (l:ℝ) (h:ℝ) := by
  constructor
  · rintro ⟨ht,hb⟩
    exact ⟨⟨ht,⟨⟨hb.1 0,hb.2 0⟩,⟨hb.1 1,hb.2 1⟩⟩⟩,⟨hb.1 2,hb.2 2⟩⟩
  · rintro ⟨⟨ht,hx,hy⟩,hz⟩
    refine ⟨ht,?_,?_⟩
    · intro i
      fin_cases i
      · exact hx.1
      · exact hy.1
      · exact hz.1
    · intro i
      fin_cases i
      · exact hx.2
      · exact hy.2
      · exact hz.2

/-- The omitted part above the source zmax is empty on the original compact
domain. The source's lower cutoff is already present in compactRegion. -/
theorem leaf_eq_slab (R : Rect) : leafRegion R=slab R (1/100) (zmax R) := by
  ext t
  rw [mem_slab]
  refine ⟨fun ht=>⟨ht,?_⟩,And.left⟩
  have hcut : (1:ℝ)/100≤t 2 := ht.1.2
  have hzy : t 2≤t 1 := ht.1.1.1.2.2.1
  have hsum : t 0+t 1+3*t 2≤thirdPrefixTheta := by
    have h := ht.1.1.2
    change t 0+t 1+3*t 2≤thirdPrefixTheta-2*0 at h
    linarith only [h]
  have hx : (R.x0:ℝ)≤t 0 := ht.2.1.1
  have hy : (R.y0:ℝ)≤t 1 := ht.2.2.1
  have hyt : t 1≤(R.y1:ℝ) := ht.2.2.2
  constructor
  · norm_num at ⊢
    exact hcut
  · unfold zmax
    push_cast
    apply le_min (hzy.trans hyt)
    unfold thirdPrefixTheta at hsum
    linarith only [hsum,hx,hy]

private theorem slab_null (R : Rect) (l h : ℚ) (hlh : h≤l) :
    (∫ t in slab R l h, compactKernel t)=0 := by
  have hn : volume (slab R l h)=0 := by
    apply measure_mono_null _ (coordinate_face_volume_zero 2 (l:ℝ))
    intro t ht
    have hz := ((mem_slab R l h t).1 ht).2
    exact le_antisymm (hz.2.trans (by exact_mod_cast hlh)) hz.1
  exact setIntegral_measure_zero _ hn

private theorem slab_split (R : Rect) (l k h : ℚ) (hl : l≤k) (hh : k≤h) :
    (∫ t in slab R l h, compactKernel t)=
      (∫ t in slab R l k, compactKernel t)+(∫ t in slab R k h, compactKernel t) := by
  have hs : MeasurableSet (slab R l h) := measurableSet_compactRegion.inter measurableSet_Icc
  have hsplit := compact_integral_closed_split hs (show slab R l h⊆compactRegion from inter_subset_left) 2 (k:ℝ)
  have hlR : (l:ℝ)≤(k:ℝ) := by exact_mod_cast hl
  have hhR : (k:ℝ)≤(h:ℝ) := by exact_mod_cast hh
  have heL : slab R l h ∩ {t : BoxPoint | t 2≤(k:ℝ)}=slab R l k := by
    ext t
    simp only [mem_inter_iff,mem_slab,mem_Icc,mem_ofPred_eq]
    constructor
    · rintro ⟨⟨ht,hlo,_⟩,hk⟩
      exact ⟨ht,hlo,hk⟩
    · rintro ⟨ht,hlo,hk⟩
      exact ⟨⟨ht,hlo,hk.trans hhR⟩,hk⟩
  have heR : slab R l h ∩ {t : BoxPoint | (k:ℝ)≤t 2}=slab R k h := by
    ext t
    simp only [mem_inter_iff,mem_slab,mem_Icc,mem_ofPred_eq]
    constructor
    · rintro ⟨⟨ht,_,hhi⟩,hk⟩
      exact ⟨ht,hk,hhi⟩
    · rintro ⟨ht,hk,hhi⟩
      exact ⟨⟨ht,hlR.trans hk,hhi⟩,hk⟩
  rwa [heL,heR] at hsplit

private theorem rect_pos (R : Rect) (l h : ℚ)
    (hg : leafGuard R) (hl : 1/100≤l) :
    ∀i,0<lower (withZ R l h) i := by
  have hx : (0:ℝ)<(R.x0:ℝ) := by exact_mod_cast hg.1
  have hy : (0:ℝ)<(R.y0:ℝ) := by exact_mod_cast hg.2.2.1
  have hz : (0:ℚ)<l := lt_of_lt_of_le (by norm_num) hl
  have hz' : (0:ℝ)<(l:ℝ) := by exact_mod_cast hz
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz'

private theorem rect_width (R : Rect) (l h : ℚ) (hg : leafGuard R) (hlh : l<h) :
    ∀i,lower (withZ R l h) i<upperPoint (withZ R l h) i := by
  have hx : (R.x0:ℝ)<(R.x1:ℝ) := by exact_mod_cast hg.2.1
  have hy : (R.y0:ℝ)<(R.y1:ℝ) := by exact_mod_cast hg.2.2.2.1
  have hz : (l:ℝ)<(h:ℝ) := by exact_mod_cast hlh
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

private theorem q80_add (a b : ℤ) : q80 (a+b)=q80 a+q80 b := by
  unfold q80
  push_cast
  ring

private theorem piece_nonneg (R : Rect) (p : Plane) (c : Bool) :
    0≤pieceCharge R p c := by
  cases c
  · unfold pieceCharge fringeCharge
    simp only [Bool.false_eq_true,if_false]
    apply le_min
    · exact le_max_left _ _
    · unfold P2OriginalCompactPrimitive2DPaired.pairedUpper
      split
      · exact le_max_left _ _
      · dsimp only
        split
        · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
        · exact le_max_left _ _
  · unfold pieceCharge actualCoreCharge coreCharge
    simp only [if_true]
    exact le_max_left _ _

private theorem total_nonneg (R : Rect) (l : ℚ) (ps : List ZPiece) :
    0 ≤ innerTotal R l ps := by
  induction ps generalizing l with
  | nil => exact le_rfl
  | cons p ps ih =>
    exact add_nonneg (piece_nonneg _ _ _) (ih _)

/-- A single actual subpiece consumes the established four-branch physical
theorem. All its geometry comes from the original cell and zcore. -/
private theorem subpiece_sound (R : Rect) (l : ℚ) (p : ZPiece)
    (hg : leafGuard R) (hl : 1/100≤l) (hwidth : l<p.stop)
    (hc : check (withZ R l p.stop) p.plane p.witness=true)
    (ha : diag R=true → p.witness=.above → p.plane.b=p.plane.c) :
    (∫ t in slab R l p.stop,compactKernel t)≤
      (if diag R then (2:ℝ) else 4)*logX R*logY R*
        q80 (pieceCharge (withZ R l p.stop) p.plane (core R p.stop)) := by
  have h := piece_physical_sound (withZ R l p.stop) p.plane p.witness
    (diag R) (core R p.stop) hc (rect_pos R l _ hg hl) (rect_width R l _ hg hwidth)
  have hcut : (1:ℝ)/100≤(l:ℝ) := by
    have h : ((1/100:ℚ):ℝ)≤(l:ℝ) := by exact_mod_cast hl
    norm_num at h
    exact h
  have hrho : (R.x1:ℝ)≤thirdPrefixRho := by
    unfold thirdPrefixRho
    have hh : (R.x1:ℝ)≤((19/96:ℚ):ℝ) := by exact_mod_cast hg.2.2.2.2.1
    norm_num at hh
    exact hh
  have hd : diag R=true → R.x0=R.y0 ∧ R.x1=R.y1 ∧ (p.witness=.above → p.plane.b=p.plane.c) := by
    intro hd
    have hd' : R.x0=R.y0 ∧ R.x1=R.y1 := of_decide_eq_true hd
    exact ⟨hd'.1,hd'.2,ha hd⟩
  have hf : diag R=false → (R.y1:ℝ)≤(R.x0:ℝ) := by
    intro hh
    rcases hg.2.2.2.2.2.1 with he | he
    · simp [hh] at he
    · exact_mod_cast he
  have hco : core R p.stop=true →
      (p.stop:ℝ)≤(R.y0:ℝ) ∧ (R.x1:ℝ)+(R.y1:ℝ)+3*(p.stop:ℝ)≤thirdPrefixTheta := by
    intro hh
    have hk : p.stop≤zcore R := of_decide_eq_true hh
    have h1 := hk.trans (min_le_left R.y0 _)
    have h2 := hk.trans ((min_le_right R.y0 _).trans (min_le_left _ _))
    have h2' : p.stop≤(299/500-R.x1-R.y1)/3 := h2
    have hR : (p.stop:ℝ)≤(((299/500-R.x1-R.y1)/3:ℚ):ℝ) := by exact_mod_cast h2'
    push_cast at hR
    unfold thirdPrefixTheta
    exact ⟨by exact_mod_cast h1, by linarith only [hR]⟩
  exact h hcut hrho hd hf hco hg.2.2.2.2.2.2.1 hg.2.2.2.2.2.2.2

/-- Complete z-chain integral, using the already accepted closed-split
identity. The chain forces exact end coverage and no overlapping interiors. -/
theorem chain_integral_sound (R : Rect) (l h : ℚ) (ps : List ZPiece)
    (hg : leafGuard R) (hl : 1/100≤l) (hchain : chain R l h ps) :
    (∫ t in slab R l h,compactKernel t)≤
      (if diag R then (2:ℝ) else 4)*logX R*logY R*q80 (innerTotal R l ps) := by
  induction ps generalizing l with
  | nil =>
    have he : l=h := hchain
    rw [slab_null R l h he.ge]
    simp [innerTotal,q80]
  | cons p ps ih =>
    obtain ⟨hwidth,hend,_,hc,ha,htail⟩ := hchain
    have h1 := subpiece_sound R l p hg hl hwidth hc ha
    have h2 := ih p.stop (hl.trans hwidth.le) htail
    rw [slab_split R l p.stop h hwidth.le hend]
    change _≤_ * q80 (pieceCharge (withZ R l p.stop) p.plane (core R p.stop)+innerTotal R p.stop ps)
    rw [q80_add,mul_add]
    exact add_le_add h1 h2

/-- Actual full leaf integral with the exact original empty-box branch,
z coverage, and once-only outer ceil. Concrete chains/guards remain
finite data obligations. -/
theorem box_sound (R : Rect) (ps : List ZPiece)
    (hg : leafGuard R)
    (hc : zmax R>1/100 → chain R (1/100) (zmax R) ps) :
    (∫ t in leafRegion R,compactKernel t)≤q80 (boxCharge R ps) := by
  rw [leaf_eq_slab]
  by_cases he : zmax R≤1/100
  · rw [slab_null R _ _ he]
    rw [boxCharge,if_pos he]
    simp [q80]
  · have hh : 1/100<zmax R := lt_of_not_ge he
    have hb := chain_integral_sound R (1/100) (zmax R) ps hg le_rfl (hc hh)
    have hr := outer_rounding_sound (withZ R (1/100) (zmax R)) (diag R)
      (innerTotal R (1/100) ps) (rect_pos R _ _ hg le_rfl)
      (rect_width R _ _ hg hh) (total_nonneg R _ ps)
    change (if diag R then (2:ℝ) else 4)*logX R*logY R*q80 (innerTotal R (1/100) ps)≤q80 (roundedBoxCharge R (diag R) (innerTotal R (1/100) ps)) at hr
    rw [boxCharge,if_neg he]
    exact hb.trans hr

end
end ImbalancedChen.P2OriginalCompactPrimitive2DLeaf

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLeaf.leaf_eq_slab
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLeaf.chain_integral_sound
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLeaf.box_sound

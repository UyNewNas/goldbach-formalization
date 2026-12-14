import ImbalancedChen.F043V4AtlasCarrier

/-!
F043.11.rev1. SOURCE CANDIDATE.
Exact all-rank reordering of fullEval: the order and block words of
ALL original groups are chosen before any factor tuple.  The original
order-three scalars, per-chart cutoff and psi stay in the equality.
Use the original two-rectangle append bijection recursively; no
permutation quotient or arbitrary finite test bank is inserted.
-/
namespace ImbalancedChen.P5Z.F043V4AtlasSkeleton
noncomputable section
open Classical
open scoped BigOperators
open ImbalancedChen
open PerGroupIntegerHBAtlasPushforward (Row hbCap hbCutoff)
open ExactOriginalSmoothDyadicPartition (R psi)
open HBRightClosedDyadicRoles (Block)
open ActualHBDyadicOccurrenceFamily (blockWords)
open ActualRoughHeathBrownWords (roles roughTupleWeight)
open ActualHBPostModulusLogCutoff (completeProduct)
open OrderedFactorTupleRectangleReindex
open P4BUpperPairOrderedRowGeometry (leftPart rightPart leftPart_append
  rightPart_append sum_rectangle_append)
open AllGroupOrderedRectangleReindex (fullEval)
open P4BOriginalHighRankComplementBlocks (fibre complement)
open HBRightClosedDyadicRoles (owner)

/-- No arithmetic factor value belongs to the skeleton. -/
structure Shape where
  chart : ℕ
  order : ℕ
  blocks : List Block

def dim : List Shape → ℕ
  | [] => 0
  | s::ss => 2*(s.order+1)+dim ss

def blockVec : (ss : List Shape) → Fin (dim ss) → Block
  | [] => Fin.elim0
  | s::ss => Fin.append (blockVector (2*(s.order+1)) s.blocks) (blockVec ss)

/-- Inverse positional dictionary, by the original ordered lengths.
Every occurrence, including a unit, is written back to its own Row. -/
def rows : (ss : List Shape) → (Fin (dim ss) → ℕ) → List Row
  | [], _ => []
  | s::ss, n =>
    {order := s.order, blocks := s.blocks,
      factors := List.ofFn (leftPart (a:=2*(s.order+1)) (d:=dim ss) n)} ::
      rows ss (rightPart (a:=2*(s.order+1)) (d:=dim ss) n)

def weight (chi : ℝ → ℝ) (Z : ℝ) :
    (ss : List Shape) → (Fin (dim ss) → ℕ) → ℂ
  | [], _ => 1
  | s::ss, n =>
    let u := leftPart (a:=2*(s.order+1)) (d:=dim ss) n
    let v := rightPart (a:=2*(s.order+1)) (d:=dim ss) n
    roughTupleWeight Z (hbCutoff s.chart) (roles s.order) (List.ofFn u) *
      (psi chi ((completeProduct u:ℝ)/R s.chart) * weight chi Z ss v)

def rectEval (chi : ℝ → ℝ) (Z : ℝ) (ss : List Shape) (F : List Row → ℂ) : ℂ :=
  ∑ n∈rectangle (blockVec ss), weight chi Z ss n * F (rows ss n)

/-- The outer sum is the literal fixed order/block bank, carrying
the original signed binomial scalars.  It never reads a factor tuple. -/
def shapeSum : List ℕ → (List Shape → ℂ) → ℂ
  | [], F => F []
  | cj::js, F =>
    ∑ j∈Finset.range 3, SmoothChartHBDyadicPartition.scalar j *
      ∑ bs∈blockWords (hbCap cj) (2*(j+1)),
        shapeSum js (fun ss => F ({chart:=cj,order:=j,blocks:=bs}::ss))

theorem shapeSum_congr : ∀ (js : List ℕ) (F G : List Shape → ℂ),
    (∀ ss,F ss=G ss) → shapeSum js F=shapeSum js G := by
  intro js F G h
  exact congrArg (shapeSum js) (funext h)

theorem shapeSum_mul (a : ℂ) : ∀ (js : List ℕ) (F : List Shape → ℂ),
    shapeSum js (fun ss => a*F ss)=a*shapeSum js F := by
  intro js
  induction js with
  | nil => intro F; rfl
  | cons cj js ih =>
    intro F
    simp only [shapeSum]
    simp_rw [ih]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.mul_sum]
    ring

/-- Finite sum interchanges do not require any absolute convergence
or discarded zero coefficients. -/
theorem shapeSum_sum {ι : Type*} (S : Finset ι) :
    ∀ (js : List ℕ) (H : ι → List Shape → ℂ),
      shapeSum js (fun ss => ∑ i∈S,H i ss) =
        ∑ i∈S,shapeSum js (H i) := by
  intro js
  induction js with
  | nil => intro H; rfl
  | cons cj js ih =>
    intro H
    simp only [shapeSum]
    simp_rw [ih]
    simp_rw [Finset.mul_sum]
    calc
      _ = ∑ j∈Finset.range 3, ∑ i∈S,
          ∑ bs∈blockWords (hbCap cj) (2*(j+1)),
            SmoothChartHBDyadicPartition.scalar j *
              shapeSum js (fun ss => H i ({chart:=cj,order:=j,blocks:=bs}::ss)) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm

theorem rectEval_nil (chi : ℝ → ℝ) (Z : ℝ) (F : List Row → ℂ) :
    rectEval chi Z [] F=F [] := by
  have hrect : rectangle (blockVec []) = {fun i : Fin 0 => Fin.elim0 i} := by
    ext n
    constructor
    · intro hn
      apply Finset.mem_singleton.mpr
      funext i
      exact Fin.elim0 i
    · intro hn
      exact (mem_rectangle _ _).mpr (fun i => Fin.elim0 i)
  rw [rectEval,hrect]
  simp [weight,rows]

/-- Split the full concatenated rectangle at the actual first row.
This is the original positional sum_rectangle_append, not a grouping
by numeric products. -/
theorem rectEval_cons (chi : ℝ → ℝ) (Z : ℝ) (s : Shape)
    (ss : List Shape) (F : List Row → ℂ) :
    rectEval chi Z (s::ss) F =
      ∑ u∈rectangle (blockVector (2*(s.order+1)) s.blocks),
        roughTupleWeight Z (hbCutoff s.chart) (roles s.order) (List.ofFn u) *
        (psi chi ((completeProduct u:ℝ)/R s.chart) *
          rectEval chi Z ss (fun rs =>
            F ({order:=s.order,blocks:=s.blocks,factors:=List.ofFn u}::rs))) := by
  unfold rectEval
  rw [blockVec,← sum_rectangle_append
    (blockVector (2*(s.order+1)) s.blocks) (blockVec ss)
    (fun n => weight chi Z (s::ss) n * F (rows (s::ss) n))]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  simp only [weight,rows,leftPart_append,rightPart_append]
  ring

/-- Main finite identity for the ACTUAL fullEval. All original
signed order coefficients stay outside the occurrence rectangle.
The arbitrary test is unchanged on the literal reconstructed Row list. -/
theorem fullEval_eq_shapeSum (chi : ℝ → ℝ) (Z : ℝ) :
    ∀ (js : List ℕ) (F : List Row → ℂ),
      fullEval chi Z js F =
        shapeSum js (fun ss => rectEval chi Z ss F) := by
  intro js
  induction js with
  | nil => intro F; simpa only [fullEval,shapeSum] using (rectEval_nil chi Z F).symm
  | cons cj js ih =>
    intro F
    simp only [fullEval,shapeSum]
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    apply Finset.sum_congr rfl
    intro bs hbs
    let s : Shape := {chart:=cj,order:=j,blocks:=bs}
    let S := rectangle (blockVector (2*(j+1)) bs)
    let a := fun u : Fin (2*(j+1)) → ℕ =>
      roughTupleWeight Z (hbCutoff cj) (roles j) (List.ofFn u)
    let b := fun u : Fin (2*(j+1)) → ℕ =>
      psi chi ((completeProduct u:ℝ)/R cj)
    let test := fun u : Fin (2*(j+1)) → ℕ => fun rs : List Row =>
      F ({order:=j,blocks:=bs,factors:=List.ofFn u}::rs)
    change (∑ u∈S,a u*(b u*fullEval chi Z js (test u))) =
      shapeSum js (fun ss => rectEval chi Z (s::ss) F)
    calc
      _ = ∑ u∈S,(a u*b u)*shapeSum js (fun ss => rectEval chi Z ss (test u)) := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [ih]
        ring
      _ = ∑ u∈S,shapeSum js (fun ss => (a u*b u)*rectEval chi Z ss (test u)) := by
        apply Finset.sum_congr rfl
        intro u hu
        exact (shapeSum_mul (a u*b u) js _).symm
      _ = shapeSum js (fun ss => ∑ u∈S,(a u*b u)*rectEval chi Z ss (test u)) :=
        (shapeSum_sum S js _).symm
      _ = _ := by
        apply shapeSum_congr
        intro ss
        rw [rectEval_cons]
        apply Finset.sum_congr rfl
        intro u hu
        dsimp only [s,a,b,test]
        ring

/-- Exact partition using the actual complement owner image. This
requires no scale cap, no live witness and no mode-specific pruning.
The independent cap/cardinality estimate remains separate. -/
theorem rectangle_complement_partition {t : ℕ} (bs : Fin t → Block)
    (i : Fin t) (H : (Fin t → ℕ) → ℂ) :
    (∑ C∈(rectangle bs).image (fun y => owner (complement i y)),
      ∑ y∈fibre bs i C,H y) = ∑ y∈rectangle bs,H y := by
  unfold fibre
  exact Finset.sum_fiberwise_of_maps_to
    (s:=rectangle bs) (t:=(rectangle bs).image (fun y => owner (complement i y)))
    (g:=fun y => owner (complement i y))
    (fun y hy => Finset.mem_image_of_mem _ hy) H

theorem rectEval_eq_complement_fibres (chi : ℝ → ℝ) (Z : ℝ)
    (ss : List Shape) (i : Fin (dim ss)) (F : List Row → ℂ) :
    rectEval chi Z ss F =
      ∑ C∈(rectangle (blockVec ss)).image (fun y => owner (complement i y)),
        ∑ y∈fibre (blockVec ss) i C,weight chi Z ss y*F (rows ss y) :=
  (rectangle_complement_partition (blockVec ss) i _).symm

/-- The branch decision uses only the original block word, and
therefore is independent of every factor integer and every mode. -/
theorem rows_flatBlocks : ∀ (ss : List Shape) (y : Fin (dim ss) → ℕ),
    (rows ss y).flatMap Row.blocks = ss.flatMap Shape.blocks := by
  intro ss
  induction ss with
  | nil => intro y; rfl
  | cons s ss ih =>
    intro y
    simp only [rows,List.flatMap_cons]
    rw [ih]

theorem rectEval_medium (chi : ℝ → ℝ) (Z lo hi : ℝ)
    (ss : List Shape) (F : List Row → ℂ) :
    rectEval chi Z ss (PerGroupIntegerHBAtlasPushforward.mediumValue lo hi F) =
      if ActualHBMediumBranchPartition.firstMedium lo hi
          (ss.flatMap Shape.blocks)=none then 0 else rectEval chi Z ss F := by
  unfold rectEval
  by_cases hm : ActualHBMediumBranchPartition.firstMedium lo hi
      (ss.flatMap Shape.blocks)=none
  · rw [if_pos hm]
    apply Finset.sum_eq_zero
    intro y hy
    simp [PerGroupIntegerHBAtlasPushforward.mediumValue,rows_flatBlocks,hm]
  · rw [if_neg hm]
    apply Finset.sum_congr rfl
    intro y hy
    simp [PerGroupIntegerHBAtlasPushforward.mediumValue,rows_flatBlocks,hm]

/-- The exact original medium branch is selected before the entire
full rectangle is summed, not by a reselected numerical factor. -/
theorem fullEval_medium_eq_shapeSum (chi : ℝ → ℝ) (Z lo hi : ℝ)
    (js : List ℕ) (F : List Row → ℂ) :
    fullEval chi Z js (PerGroupIntegerHBAtlasPushforward.mediumValue lo hi F) =
      shapeSum js (fun ss => if ActualHBMediumBranchPartition.firstMedium lo hi
        (ss.flatMap Shape.blocks)=none then 0 else rectEval chi Z ss F) := by
  rw [fullEval_eq_shapeSum]
  apply shapeSum_congr
  intro ss
  exact rectEval_medium chi Z lo hi ss F

#print axioms rows_flatBlocks
#print axioms rectEval_medium
#print axioms fullEval_medium_eq_shapeSum

#print axioms fullEval_eq_shapeSum
#print axioms rectEval_cons
#print axioms shapeSum_mul
#print axioms shapeSum_sum
#print axioms rectangle_complement_partition
#print axioms rectEval_eq_complement_fibres
end
end ImbalancedChen.P5Z.F043V4AtlasSkeleton

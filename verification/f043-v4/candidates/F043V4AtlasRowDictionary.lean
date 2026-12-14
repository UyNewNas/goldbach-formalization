import ImbalancedChen.F043V4LiveMediumTensor
import ImbalancedChen.P5AllGroupOrderedRectangleReindex

/-!
F043.11.rev1. SOURCE CANDIDATE.
The actual PerGroupIntegerHBAtlasPushforward.Row list is the source.
Use the original order, not sorting or identifying equal factors.
The owner is determined by the concatenated row lengths; the same
flattening is used for factors, blocks and roles. This is a pointwise
dictionary, not yet a bank bijection or a Fourier tail estimate.
-/
namespace ImbalancedChen.P5Z.F043V4AtlasRowDictionary
noncomputable section
open Classical
open scoped BigOperators
open ImbalancedChen
open PerGroupIntegerHBAtlasPushforward
open HBRightClosedDyadicRoles (Block Owns)
open ActualRoughHeathBrownWords (Role roles roles_length)
open ActualHBPostModulusLogCutoff (completeProduct)
open ActualAllRankOccurrenceFourierBridge
open OrderedFactorTupleRectangleReindex
open P4BUpperPairOrderedRowGeometry
open AdmissibleAllRankIntegerGeometricFamily

def size : List Row → ℕ
  | [] => 0
  | r::rs => r.factors.length + size rs

def factors : (rs : List Row) → Fin (size rs) → ℕ
  | [] => Fin.elim0
  | r::rs => Fin.append (fun i : Fin r.factors.length => r.factors.get i) (factors rs)

def blocks : (rs : List Row) → Fin (size rs) → Block
  | [] => Fin.elim0
  | r::rs => Fin.append (blockVector r.factors.length r.blocks) (blocks rs)

def rowRole : (rs : List Row) → Fin (size rs) → Role
  | [] => Fin.elim0
  | r::rs => Fin.append (fun i : Fin r.factors.length => (roles r.order).getD i.val .mobius)
      (rowRole rs)

def owner : (rs : List Row) → Fin (size rs) → Fin rs.length
  | [] => Fin.elim0
  | r::rs => Fin.append (fun _ : Fin r.factors.length => 0)
      (fun i => (owner rs i).succ)

/-- Original chart indices are consumed in the same order as the rows.
No common or rounded Mobius cutoff is substituted. -/
def cutoffs : (rs : List Row) → List ℕ → Fin (size rs) → ℝ
  | [], _ => Fin.elim0
  | r::rs, js => Fin.append (fun _ : Fin r.factors.length => hbCutoff (js.getD 0 0))
      (cutoffs rs js.tail)

theorem factors_ofFn : ∀ rs : List Row, List.ofFn (factors rs) = rs.flatMap Row.factors := by
  intro rs
  induction rs with
  | nil => simp [factors,size]
  | cons r rs ih =>
    rw [factors,List.ofFn_fin_append,ih]
    simp

theorem blocks_ofFn : ∀ rs : List Row,
    (∀ r∈rs,r.blocks.length=r.factors.length) →
      List.ofFn (blocks rs) = rs.flatMap Row.blocks := by
  intro rs
  induction rs with
  | nil => intro h; simp [blocks,size]
  | cons r rs ih =>
    intro h
    rw [blocks,List.ofFn_fin_append,ofFn_blockVector (h r (by simp)),
      ih (fun q hq => h q (List.mem_cons_of_mem r hq))]
    rfl

theorem group_product_zero (r : Row) (rs : List Row) :
    integerGroupProduct (owner (r::rs)) (factors (r::rs)) 0 = r.factors.prod := by
  rw [integerGroupProduct,owner,factors,Fin.prod_univ_add]
  simp [← List.prod_ofFn]

theorem group_product_succ (r : Row) (rs : List Row) (j : Fin rs.length) :
    integerGroupProduct (owner (r::rs)) (factors (r::rs)) j.succ =
      integerGroupProduct (owner rs) (factors rs) j := by
  rw [integerGroupProduct,integerGroupProduct,owner,factors,Fin.prod_univ_add]
  simp

/-- Each original row product survives, in its exact original position. -/
theorem original_products_eq : ∀ rs : List Row,
    List.ofFn (integerGroupProduct (owner rs) (factors rs)) = originalProducts rs := by
  intro rs
  induction rs with
  | nil => simp [originalProducts]
  | cons r rs ih =>
    rw [List.ofFn_succ,group_product_zero]
    have htail : (fun j : Fin rs.length =>
        integerGroupProduct (owner (r::rs)) (factors (r::rs)) j.succ) =
        integerGroupProduct (owner rs) (factors rs) := by
      funext j
      exact group_product_succ r rs j
    rw [htail,ih]
    rfl

theorem complete_product_eq (rs : List Row) :
    completeProduct (factors rs) = (originalProducts rs).prod := by
  rw [← original_products_eq,List.prod_ofFn]
  exact (complete_product_grouped (owner rs) (factors rs)).symm

/-- The row carrier is the original full right-closed rectangle.
Unit blocks remain unit blocks; every factor has its own coordinate. -/
theorem factors_mem_rectangle : ∀ rs : List Row,
    (∀ r∈rs,r.blocks.length=r.factors.length ∧ List.Forall₂ Owns r.blocks r.factors) →
      factors rs ∈ rectangle (blocks rs) := by
  intro rs
  induction rs with
  | nil =>
    intro h
    exact (mem_rectangle _ _).mpr (fun i => Fin.elim0 i)
  | cons r rs ih =>
    intro h
    have hr := h r (by simp)
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem r hq))
    have hh := (owns_word_iff hr.1 rfl).mp hr.2
    apply (mem_rectangle _ _).mpr
    intro i
    refine Fin.addCases (m:=r.factors.length) (n:=size rs) ?_ ?_ i
    · intro j
      simpa [factors,blocks,wordVector,List.getD_eq_getElem] using hh j
    · intro j
      simpa [factors,blocks] using (mem_rectangle _ _).mp ht j

theorem size_le_six_rank : ∀ rs : List Row,
    (∀ r∈rs,r.order<3 ∧ r.factors.length=2*(r.order+1)) →
      size rs ≤ 6*rs.length := by
  intro rs
  induction rs with
  | nil => simp [size]
  | cons r rs ih =>
    intro h
    have hr := h r (by simp)
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem r hq))
    simp only [size,List.length_cons]
    omega

/-- No independent ambient support premise is needed for the live
chart: this is exactly the original Family.support field. -/
theorem live_ambient_upper {kStar t : ℕ} (F : Family kStar)
    (N : ℕ) (k : Fin (kStar+1)) (own : Fin t → Fin k.val)
    (R : Fin k.val → ℝ) (trim : ℝ) (y : Fin t → ℕ)
    (hw : integerChartWeight F N k own R trim y ≠ 0) :
    (completeProduct y:ℝ) ≤ F.upper*N := by
  have ha := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hw).1).1
  have hs := (F.support N k (fun j => (integerGroupProduct own y j:ℝ)) ha).2
  have hp : (∏ j : Fin k.val,(integerGroupProduct own y j:ℝ)) =
      (completeProduct y:ℝ) := by exact_mod_cast complete_product_grouped own y
  rwa [hp] at hs

/-- Unlike the strict-left-endpoint generic Fourier lemma, this
actual rectangle dictionary includes the unit n=U=1.  The plateau
equals one by the original rectangle_plateau theorem. -/
theorem rectangle_chart_integer {kStar t : ℕ} (F : Family kStar)
    (N : ℕ) (k : Fin (kStar+1)) (own : Fin t → Fin k.val)
    (R : Fin k.val → ℝ) (trim : ℝ) (bs : Fin t → Block)
    (y : Fin t → ℕ) (hy : y∈rectangle bs) :
    actualEuclideanChart F N k own (blockScales bs) R trim
      (WithLp.toLp 2 (logOccurrence (blockScales bs) y)) =
        (integerChartWeight F N k own R trim y:ℂ) := by
  rw [actualEuclideanChart,OccurrenceEuclideanMixedIntegral.euclideanLift_toLp]
  unfold ActualEtaPsiOccurrenceBudget.actualChart
    ActualEtaPsiOccurrenceBudget.actualEta ActualEtaPsiOccurrenceBudget.actualPsi
    integerChartWeight
  simp_rw [groupProduct_logOccurrence own (blockScales bs) y
    (blockScales_pos bs) (fun i => (rectangle_bounds bs hy i).1)]
  rw [rectangle_plateau bs hy]
  simp only [mul_one,Nat.cast_prod]

#print axioms original_products_eq
#print axioms complete_product_eq
#print axioms factors_mem_rectangle
#print axioms size_le_six_rank
#print axioms live_ambient_upper
#print axioms rectangle_chart_integer
end
end ImbalancedChen.P5Z.F043V4AtlasRowDictionary

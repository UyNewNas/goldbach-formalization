import ImbalancedChen.F043V4RectangleFourier

/-!
F043.11.rev1. SOURCE CANDIDATE.
The original fixed skeleton determines all owner/role/cutoff functions
BEFORE factor values. Bind the same original grouped log-normalized
Family to the exact weighted rectangle, with the original psi/eta.
No original source rank coverage or analytic PP bound is asserted.
-/
namespace ImbalancedChen.P5Z.F043V4SkeletonProfile
noncomputable section
open Classical
open scoped BigOperators
open ImbalancedChen
open F043V4AtlasSkeleton F043V4RectangleFourier
open ActualAllRankOccurrenceFourierBridge
open AdmissibleAllRankIntegerGeometricFamily
open ExistingIndependentFamilyLogNormalization
open LicensedOriginalIntegerProfile
open PerGroupIntegerHBAtlasPushforward (Row originalProducts hbCutoff)
open ExactOriginalSmoothDyadicPartition (R)
open ActualRoughHeathBrownWords (Role roles)
open ActualHBPostModulusLogCutoff (hbSlots completeProduct)
open P4BUpperPairOrderedRowGeometry (rowRoles ofFn_rowRoles roughTupleWeight_ofFn
  leftPart rightPart)
open ImbalancedChen.P5ActualUpperPairHBLogTransport (wordLog)

/-- The original group owner is fixed by positional lengths, not by
factor values or their products. -/
def shapeOwner : (ss : List Shape) → Fin (dim ss) → Fin ss.length
  | [] => Fin.elim0
  | s::ss => Fin.append (fun _ : Fin (2*(s.order+1)) => 0)
      (fun i => (shapeOwner ss i).succ)

def shapeRoles : (ss : List Shape) → Fin (dim ss) → Role
  | [] => Fin.elim0
  | s::ss => Fin.append (rowRoles s.order) (shapeRoles ss)

def shapeCutoffs : (ss : List Shape) → Fin (dim ss) → ℝ
  | [] => Fin.elim0
  | s::ss => Fin.append (fun _ : Fin (2*(s.order+1)) => hbCutoff s.chart)
      (shapeCutoffs ss)

def shapeScales : (ss : List Shape) → Fin ss.length → ℝ
  | [] => Fin.elim0
  | s::ss => Fin.cons (R s.chart) (shapeScales ss)

theorem shapeScales_pos (ss : List Shape) (j : Fin ss.length) :
    0<shapeScales ss j := by
  induction ss with
  | nil => exact Fin.elim0 j
  | cons s ss ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · exact ExactOriginalSmoothDyadicPartition.R_pos s.chart
    · exact ih i

theorem shape_group_zero (s : Shape) (ss : List Shape)
    (n : Fin (dim (s::ss)) → ℕ) :
    integerGroupProduct (shapeOwner (s::ss)) n 0 =
      completeProduct (leftPart (a:=2*(s.order+1)) (d:=dim ss) n) := by
  rw [integerGroupProduct,shapeOwner,Fin.prod_univ_add]
  simp [completeProduct,leftPart]

theorem shape_group_succ (s : Shape) (ss : List Shape)
    (n : Fin (dim (s::ss)) → ℕ) (j : Fin ss.length) :
    integerGroupProduct (shapeOwner (s::ss)) n j.succ =
      integerGroupProduct (shapeOwner ss)
        (rightPart (a:=2*(s.order+1)) (d:=dim ss) n) j := by
  rw [integerGroupProduct,integerGroupProduct,shapeOwner,Fin.prod_univ_add]
  simp [rightPart]

/-- Exact grouped product list of the original reconstructed rows. -/
theorem shape_originalProducts : ∀ (ss : List Shape) (n : Fin (dim ss) → ℕ),
    List.ofFn (integerGroupProduct (shapeOwner ss) n) = originalProducts (rows ss n) := by
  intro ss
  induction ss with
  | nil => intro n; simp [rows,originalProducts]
  | cons s ss ih =>
    intro n
    rw [List.ofFn_succ,shape_group_zero]
    have ht : (fun j : Fin ss.length =>
        integerGroupProduct (shapeOwner (s::ss)) n j.succ) =
        integerGroupProduct (shapeOwner ss)
          (rightPart (a:=2*(s.order+1)) (d:=dim ss) n) := by
      funext j
      exact shape_group_succ s ss n j
    rw [ht,ih]
    simp only [rows,originalProducts,List.map_cons,List.prod_ofFn,completeProduct]

theorem shape_completeProduct (ss : List Shape) (n : Fin (dim ss) → ℕ) :
    (originalProducts (rows ss n)).prod=completeProduct n := by
  rw [←shape_originalProducts,List.prod_ofFn]
  exact complete_product_grouped (shapeOwner ss) n

/-- This is the exact existing weight from rectEval, split into the
rough HB slots and original grouped smooth psi, before normalization. -/
theorem shape_weight_eq (Z : ℝ) :
    ∀ (ss : List Shape) (n : Fin (dim ss) → ℕ),
      weight ActualEtaPsiOccurrenceBudget.chi Z ss n =
        hbSlots Z (shapeCutoffs ss) (shapeRoles ss) n *
          ((∏ j : Fin ss.length, ActualEtaPsiOccurrenceBudget.psi
            ((integerGroupProduct (shapeOwner ss) n j:ℝ)/shapeScales ss j):ℝ):ℂ) := by
  intro ss
  induction ss with
  | nil => intro n; simp [weight,hbSlots,dim]
  | cons s ss ih =>
    intro n
    rw [weight,ih]
    rw [←ofFn_rowRoles s.order,roughTupleWeight_ofFn]
    rw [hbSlots,shapeCutoffs,shapeRoles,Fin.prod_univ_add,Fin.prod_univ_succ,
      shape_group_zero]
    have hp : (∏ j : Fin ss.length, ActualEtaPsiOccurrenceBudget.psi
      ((integerGroupProduct (shapeOwner (s::ss)) n j.succ:ℝ)/shapeScales (s::ss) j.succ)) =
      ∏ j : Fin ss.length, ActualEtaPsiOccurrenceBudget.psi
      ((integerGroupProduct (shapeOwner ss)
        (rightPart (a:=2*(s.order+1)) (d:=dim ss) n) j:ℝ)/shapeScales ss j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [shape_group_succ]
      rfl
    rw [hp]
    simp only [ExactOriginalSmoothDyadicPartition.psi,ExactOriginalSmoothDyadicPartition.bump,
      ActualEtaPsiOccurrenceBudget.psi,shapeScales,Fin.cons_zero,Fin.append_left,Fin.append_right,
      Complex.ofReal_mul,leftPart,rightPart,hbSlots]
    ring

/-- The exact normalized licence test on original row products becomes
the original all-rank integerChartWeight. The one supplied rank is
the literal length of the skeleton, with its fixed rank bound. -/
theorem rectEval_normalized_family {kStar : ℕ} (F : Family kStar)
    (N : ℕ) (Z trim : ℝ) (ss : List Shape) (hk : ss.length≤kStar)
    (H : List ℕ → ℂ) :
    let k : Fin (kStar+1) := ⟨ss.length,by omega⟩
    rectEval ActualEtaPsiOccurrenceBudget.chi Z ss
      (fun rows =>
        (listExtension (normalizedLicence (licence F N k)) (originalProducts rows):ℂ) *
        ((ActualEtaPsiOccurrenceBudget.eta
          (((originalProducts rows).prod:ℝ)/(N:ℝ)^(1-trim)):ℂ) *
          H (originalProducts rows))) =
      ∑ y∈OrderedFactorTupleRectangleReindex.rectangle (blockVec ss),
        hbSlots Z (shapeCutoffs ss) (shapeRoles ss) y *
          (integerChartWeight (normalizeExistingFamily F) N k
            (shapeOwner ss) (shapeScales ss) trim y:ℂ) *
          H (originalProducts (rows ss y)) := by
  dsimp only
  let k : Fin (kStar+1) := ⟨ss.length,by omega⟩
  unfold rectEval
  apply Finset.sum_congr rfl
  intro y hy
  rw [shape_weight_eq,←shape_originalProducts ss y,
    normalized_list_integer F N k (integerGroupProduct (shapeOwner ss) y)]
  unfold integerChartWeight
  rw [List.prod_ofFn]
  simp only [Complex.ofReal_mul]
  ring

#print axioms shape_originalProducts
#print axioms shape_completeProduct
#print axioms shapeScales_pos
#print axioms shape_weight_eq
#print axioms rectEval_normalized_family
end
end ImbalancedChen.P5Z.F043V4SkeletonProfile

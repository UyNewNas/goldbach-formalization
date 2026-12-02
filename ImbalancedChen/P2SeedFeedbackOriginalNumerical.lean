import ImbalancedChen.P2SeedOmegaOriginalNumerical
import ImbalancedChen.P2EnhancedSeedActualSevenLogIdentity

/-!
Directed bounds for the exact eleven affine slices of the seven feedback
integrals. The subdomain of the fifth pair is the retained region; the
sixth pair uses its full rectangle.
-/

namespace ImbalancedChen.P2SeedFeedbackOriginalNumerical

noncomputable section
open Set MeasureTheory
open scoped Interval
open P2SeedOriginalQ80Darboux
open Certificates.P2HistoricQ80DefectLookup
open Certificates.P2HistoricLogPointInterpreter (contains_iff decode)
open Certificates.P2DirectedLogRounding (Enclosure)
open P2EnhancedSeedActualFeedbackAssembly
open P2EnhancedSeedActualSevenLogIdentity

local notation "X" => Expr.var
local notation "R" => Expr.rat
local infixl:65 " +ₑ " => Expr.add
local infixl:65 " -ₑ " => Expr.sub
local infixl:70 " *ₑ " => Expr.mul
local infixl:70 " /ₑ " => Expr.div

def singleRatio : Expr := R (11/5) /ₑ ((R (227/50) *ₑ (R 1 -ₑ X)) -ₑ R 1)
def pairRatio (lo hi : Expr) : Expr :=
  (hi *ₑ ((R 1 -ₑ X) -ₑ lo)) /ₑ (lo *ₑ ((R 1 -ₑ X) -ₑ hi))
private def piece : ℕ → ℚ × ℚ × Expr
  | 0 => (67/227, 5/11, singleRatio)
  | 1 => (67/227, 10/29, singleRatio)
  | 2 => (67/227, 25/61, singleRatio)
  | 3 => (50/227, 117/454, pairRatio (R (117/227) -ₑ X) (R (10/29)))
  | 4 => (117/454, 19/58, pairRatio X (R (10/29)))
  | 5 => (19/58, 1/3, pairRatio X (R 1 -ₑ R 2 *ₑ X))
  | 6 => (50/227, 100/353, pairRatio (R (10/29)) (R (25/61)))
  | 7 => (1265/5648, 5/21, pairRatio (R 1 -ₑ R (16/5) *ₑ X) (R (100/353)))
  | 8 => (5/21, 100/353, pairRatio X (R (100/353)))
  | 9 => (50/227, 1265/5648, pairRatio (R 1 -ₑ R (16/5) *ₑ X) (R (10/29)))
  | _ => (1265/5648, 100/353, pairRatio (R (100/353)) (R (10/29)))

def left (i : Fin 11) : ℚ := (piece i.val).1
def right (i : Fin 11) : ℚ := (piece i.val).2.1
def ratio (i : Fin 11) : Expr := (piece i.val).2.2

def kernel (i : Fin 11) : Expr :=
  (R (1/50) *ₑ (ratio i).log) /ₑ (X *ₑ (R 1 -ₑ X))
def unweightedKernel (i : Fin 11) (u : ℝ) : ℝ :=
  Real.log ((ratio i).real u)/(u*(1-u))
def unweightedValue (i : Fin 11) : ℝ :=
  ∫ u in (left i:ℝ)..(right i:ℝ),unweightedKernel i u
def integralValue (i : Fin 11) : ℝ :=
  ∫ u in (left i:ℝ)..(right i:ℝ),(kernel i).real u
def curvature : Fin 11 → ℚ := ![3/2,3/5,9/10,18/5,73/10,29/10,19/10,97/5,8,37/10,17/10]
def cells : Fin 11 → ℕ := ![124,14,59,22,79,2,35,12,43,1,30]

def integralBound (i : Fin 11) : I80 :=
  midpointEnclosure (kernel i) (left i) (right i) (curvature i) (cells i)

theorem original_piece_order (i : Fin 11) : left i < right i := by
  fin_cases i <;> norm_num [left,right,piece]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem original_curvature (i : Fin 11) :
    CurvatureCheck (kernel i) (left i) (right i) 8 (curvature i) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem original_midpoints_valid (i : Fin 11) :
    MidpointsValid (kernel i) (left i) (right i) (cells i) := by
  fin_cases i <;> decide +kernel

theorem integralBound_contains (i : Fin 11) :
    (integralBound i).Contains (integralValue i) :=
  midpointEnclosure_contains _ _ _ _ _ 8 (original_piece_order i)
    (by fin_cases i <;> decide) (by decide) (by fin_cases i <;> norm_num [curvature])
    (original_curvature i) (original_midpoints_valid i)

theorem integralValue_eq_scale (i : Fin 11) :
    integralValue i = (1/50:ℝ)*unweightedValue i := by
  have he : (kernel i).real = fun u => (1/50:ℝ)*unweightedKernel i u := by
    funext u
    simp only [kernel,Expr.real,unweightedKernel,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    ring
  rw [integralValue,he,intervalIntegral.integral_const_mul]
  rfl

theorem singleton_values (j : Fin 3) :
    unweightedValue ⟨j.val,by omega⟩ = singletonCoefficient j := by
  unfold singletonCoefficient
  rw [← restrict_Ioc_eq_restrict_Icc,← intervalIntegral.integral_of_le
    (show P2EnhancedSeedSingletonPrimitive.uStar ≤ P2EnhancedSeedSingletonPrimitive.cap j by
      fin_cases j <;> norm_num [P2EnhancedSeedSingletonPrimitive.uStar,
        P2EnhancedSeedSingletonPrimitive.cap])]
  fin_cases j <;>
    norm_num [unweightedValue,unweightedKernel,ratio,piece,Fin.coe_ofNat_eq_mod,Nat.reduceMod,singleRatio,left,right,Expr.real,
      P2EnhancedSeedSingletonPrimitive.singletonLogKernel,P2EnhancedSeedSingletonPrimitive.S,
      P2EnhancedSeedSingletonPrimitive.profile,P2EnhancedSeedSingletonPrimitive.s0,
      P2EnhancedSeedSingletonPrimitive.uStar,P2EnhancedSeedSingletonPrimitive.cap]

theorem d5_values : d5Logs = unweightedValue 3+unweightedValue 4+unweightedValue 5 := by
  norm_num [d5Logs,unweightedValue,unweightedKernel,ratio,piece,Fin.coe_ofNat_eq_mod,Nat.reduceMod,pairRatio,left,right,Expr.real,
    P2EnhancedSeedD5PlusLogFubini.logSlice,P2EnhancedSeedSingletonPrimitive.a0,
    P2EnhancedSeedD5PlusGeometry.cutOne,P2EnhancedSeedD5PlusGeometry.cutTwo,
    P2EnhancedSeedD5PlusGeometry.top,P2EnhancedSeedD5PlusGeometry.supportSum,
    P2EnhancedSeedD5PlusGeometry.cap]

theorem d6_value : d6Log = unweightedValue 6 := by
  rw [d6Log,restrict_Ioo_eq_restrict_Ioc,← intervalIntegral.integral_of_le
    (show P2EnhancedSeedPairD6Primitive.uLo ≤ P2EnhancedSeedPairD6Primitive.uHi by
      norm_num [P2EnhancedSeedPairD6Primitive.uLo,P2EnhancedSeedPairD6Primitive.uHi])]
  norm_num [unweightedValue,unweightedKernel,ratio,piece,Fin.coe_ofNat_eq_mod,Nat.reduceMod,pairRatio,left,right,Expr.real,
    P2EnhancedSeedPairD6Primitive.uLo,P2EnhancedSeedPairD6Primitive.uHi,
    P2EnhancedSeedPairD6Primitive.vLo,P2EnhancedSeedPairD6Primitive.vHi,
    P2EnhancedSeedInheritedCellBounds.d6OuterSlice,
    P2EnhancedSeedInheritedCellBounds.d6LogArgument]

/-- The missing source-level D7 affine split, retaining its exact support
start and the switch at5/21. Only null integral endpoints are changed. -/
theorem d7_values : d7Log = unweightedValue 7+unweightedValue 8 := by
  let a : ℝ := P2EnhancedSeedPairD7Domain.supportStart
  let c : ℝ := P2EnhancedSeedPairD7Domain.boundaryCut
  let b : ℝ := P2EnhancedSeedPairD7Domain.uHi
  have hac : a ≤ c := by norm_num [a,c,P2EnhancedSeedPairD7Domain.supportStart,
    P2EnhancedSeedPairD7Domain.boundaryCut]
  have hcb : c ≤ b := by norm_num [c,b,P2EnhancedSeedPairD7Domain.boundaryCut,
    P2EnhancedSeedPairD7Domain.uHi]
  have hc := P2EnhancedSeedPairD7Integral.continuousOn_outerSlice
  have hiac : IntervalIntegrable P2EnhancedSeedPairD7Integral.outerSlice volume a c :=
    (hc.mono (fun u hu => ⟨hu.1,hu.2.trans hcb⟩)).intervalIntegrable_of_Icc hac
  have hicb : IntervalIntegrable P2EnhancedSeedPairD7Integral.outerSlice volume c b :=
    (hc.mono (fun u hu => ⟨hac.trans hu.1,hu.2⟩)).intervalIntegrable_of_Icc hcb
  have ha' : (left 7 : ℝ) = a := by
    norm_num [left, piece, a, P2EnhancedSeedPairD7Domain.supportStart]
  have hc' : (right 7 : ℝ) = c := by
    norm_num [right, piece, c, P2EnhancedSeedPairD7Domain.boundaryCut]
  have hc'' : (left 8 : ℝ) = c := by
    norm_num [left, piece, c, P2EnhancedSeedPairD7Domain.boundaryCut]
  have hb' : (right 8 : ℝ) = b := by
    norm_num [right, piece, b, P2EnhancedSeedPairD7Domain.uHi]
  unfold d7Log
  rw [restrict_Ioo_eq_restrict_Ioc,← intervalIntegral.integral_of_le (hac.trans hcb),
    ← intervalIntegral.integral_add_adjacent_intervals hiac hicb]
  congr 1
  · rw [unweightedValue, ha', hc']
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hac] at hu
    rw [P2EnhancedSeedPairD7Integral.outerSlice,P2EnhancedSeedPairD7Integral.logArgument,
      P2EnhancedSeedPairD7Domain.lowerEndpoint_first hu.2]
    norm_num [unweightedKernel,ratio,piece,Fin.coe_ofNat_eq_mod,Nat.reduceMod,pairRatio,Expr.real,
      P2EnhancedSeedPairD7Domain.supportLine,P2EnhancedSeedPairD7Domain.uHi]
  · rw [unweightedValue, hc'', hb']
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hcb] at hu
    rw [P2EnhancedSeedPairD7Integral.outerSlice,P2EnhancedSeedPairD7Integral.logArgument,
      P2EnhancedSeedPairD7Domain.lowerEndpoint_second hu.1]
    norm_num [unweightedKernel,ratio,piece,Fin.coe_ofNat_eq_mod,Nat.reduceMod,pairRatio,Expr.real,P2EnhancedSeedPairD7Domain.uHi]

theorem d8_values : d8Logs = unweightedValue 9+unweightedValue 10 := by
  unfold d8Logs
  rw [← intervalIntegral.integral_of_le
    (show P2EnhancedSeedPairD8Geometry.uLo ≤ P2EnhancedSeedPairD8Geometry.cut by
      norm_num [P2EnhancedSeedPairD8Geometry.uLo,P2EnhancedSeedPairD8Geometry.cut]),
    restrict_Ioo_eq_restrict_Ioc,← intervalIntegral.integral_of_le
    (show P2EnhancedSeedPairD8Geometry.cut ≤ P2EnhancedSeedPairD8Geometry.uHi by
      norm_num [P2EnhancedSeedPairD8Geometry.cut,P2EnhancedSeedPairD8Geometry.uHi])]
  norm_num [unweightedValue,unweightedKernel,ratio,piece,Fin.coe_ofNat_eq_mod,Nat.reduceMod,pairRatio,left,right,Expr.real,
    P2EnhancedSeedPairD8Integral.firstSlice,P2EnhancedSeedPairD8Integral.secondSlice,
    P2EnhancedSeedPairD8Integral.logSlice,P2EnhancedSeedPairD8Geometry.uLo,
    P2EnhancedSeedPairD8Geometry.uHi,P2EnhancedSeedPairD8Geometry.cut,
    P2EnhancedSeedPairD8Geometry.vLo,P2EnhancedSeedPairD8Geometry.vHi,
    P2EnhancedSeedPairD8Geometry.supportLine]

def sourceValue : ℝ :=
  (integralValue 0+integralValue 1+integralValue 2+
    integralValue 3+integralValue 4+integralValue 5+integralValue 6+
    integralValue 7+integralValue 8+integralValue 9+integralValue 10)/5

theorem sourceValue_eq_actual : sourceValue = actualFeedback (1/50) := by
  have h0 := singleton_values 0
  have h1 := singleton_values 1
  have h2 := singleton_values 2
  change unweightedValue 0 = singletonCoefficient 0 at h0
  change unweightedValue 1 = singletonCoefficient 1 at h1
  change unweightedValue 2 = singletonCoefficient 2 at h2
  rw [actualFeedback_eq_mul_lambda,lambda_exact_seven_logs,
    ← h0, ← h1, ← h2,
    d5_values,d6_value,d7_values,d8_values]
  simp only [sourceValue,integralValue_eq_scale]
  ring

def sourceBound : I80 :=
  let sum := ((((((((((integralBound 0).add (integralBound 1)).add (integralBound 2)).add
    (integralBound 3)).add (integralBound 4)).add (integralBound 5)).add
    (integralBound 6)).add (integralBound 7)).add (integralBound 8)).add
    (integralBound 9)).add (integralBound 10)
  sum.div (I80.point 5)

theorem sourceBound_contains : sourceBound.Contains (actualFeedback (1/50)) := by
  rw [← sourceValue_eq_actual]
  unfold sourceBound sourceValue
  have h5 : (I80.point 5).Contains (5 : ℝ) := by
    simpa only [Rat.cast_ofNat] using (I80.point_contains 5)
  apply I80.div_contains ?_ h5
    (by norm_num [I80.point,I80.ofEnclosure,Enclosure.point,Q])
  repeat' first | apply I80.add_contains | exact integralBound_contains _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem evaluatedPiece00 : integralBound 0 = ⟨3003140876500458104483, 3003379663751199259923⟩ := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem evaluatedPiece01 : integralBound 1 = ⟨289324984978815653369, 289551781573385472891⟩ := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem evaluatedPiece02 : integralBound 2 = ⟨1535998812384079502338, 1536234530282961666384⟩ := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem evaluatedPiece03 : integralBound 3 = ⟨1856257396085888281994, 1856493447171513700132⟩ := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem evaluatedPiece04 : integralBound 4 = ⟨2475588597556859296305, 2475829832527059735040⟩ := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem evaluatedPiece05 : integralBound 5 = ⟨32308128413493397879, 32391316267157371901⟩ := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem evaluatedPiece06 : integralBound 6 = ⟨2829900516217819642804, 2830135187321744691815⟩ := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem evaluatedPiece07 : integralBound 7 = ⟨247475187928663631434, 247704544602126269629⟩ := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem evaluatedPiece08 : integralBound 8 = ⟨761776831643079958918, 762018197121114319511⟩ := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem evaluatedPiece09 : integralBound 9 = ⟨153909323879904732211, 154023417486727923998⟩ := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem evaluatedPiece10 : integralBound 10 = ⟨2578372316416130967171, 2578610562859676945693⟩ := by
  decide +kernel

theorem midpoint_lower_endpoint : sourceBound.lo = 3152810594401038633781 := by
  unfold sourceBound
  dsimp only
  rw [evaluatedPiece00, evaluatedPiece01, evaluatedPiece02, evaluatedPiece03, evaluatedPiece04, evaluatedPiece05, evaluatedPiece06, evaluatedPiece07, evaluatedPiece08, evaluatedPiece09, evaluatedPiece10]
  decide +kernel

/-- The exact frozen rational in `sv:seed-feedback-certificate`. -/
theorem manuscript_seed_feedback_certificate :
    (75057365825327405 / 576460752303423488 : ℝ) ≤ lambda := by
  have h := ((contains_iff _ _).1 sourceBound_contains).1
  rw [decode, midpoint_lower_endpoint, actualFeedback_one_fiftieth] at h
  have hbound : (75057365825327405 / 576460752303423488 : ℝ) / 50 ≤
      ((3152810594401038633781 : ℤ) : ℝ) / (Q : ℝ) := by norm_num [Q]
  linarith only [hbound.trans h]

theorem actual_lambda_gt_thirteen_hundredths : (13/100:ℝ) < lambda :=
  (by norm_num : (13/100 : ℝ) < 75057365825327405 / 576460752303423488).trans_le
    manuscript_seed_feedback_certificate

theorem actualFeedback_one_fiftieth_gt : (13/5000:ℝ) < actualFeedback (1/50) := by
  rw [actualFeedback_one_fiftieth]
  linarith only [actual_lambda_gt_thirteen_hundredths]

/-- The two certified real functionals pay one scalar update of the
manuscript recurrence for each nonnegative preceding defect. -/
theorem seed_update_strict {J : ℝ} (hJ : 0 ≤ J) :
    20249/1000000 + (13/100)*J <
      P2SeedOmegaLiteralFunctional.actualJ2omega + actualFeedback J := by
  rw [actualFeedback_eq_mul_lambda, mul_comm (13/100 : ℝ)]
  exact add_lt_add_of_lt_of_le P2SeedOmegaOriginalNumerical.actualJ2omega_gt_safe_base
    (mul_le_mul_of_nonneg_left actual_lambda_gt_thirteen_hundredths.le hJ)

/-- Directed values used in the four updates of `sv:finite-seed`. -/
def manuscriptSeedRound (j : Fin 5) : ℝ :=
  ![1/50, 22849/1000000, 2321937/100000000, 232675181/10000000000,
    23273777353/1000000000000] j

theorem manuscriptSeedRound_step (j : Fin 4) :
    0 < manuscriptSeedRound j.castSucc ∧
      manuscriptSeedRound j.succ =
        20249/1000000 + (13/100) * manuscriptSeedRound j.castSucc := by
  fin_cases j <;> norm_num [manuscriptSeedRound, Matrix.cons_val_two]

theorem manuscriptSeedRound_paid (j : Fin 4) :
    manuscriptSeedRound j.succ <
      P2SeedOmegaLiteralFunctional.actualJ2omega + actualFeedback (manuscriptSeedRound j.castSucc) := by
  obtain ⟨hpos, hstep⟩ := manuscriptSeedRound_step j
  rw [hstep]
  exact seed_update_strict hpos.le

theorem manuscriptSeedRound_four_gt :
    (2327/100000 : ℝ) < manuscriptSeedRound 4 := by
  norm_num [manuscriptSeedRound, Matrix.cons_val_four]

end
end ImbalancedChen.P2SeedFeedbackOriginalNumerical

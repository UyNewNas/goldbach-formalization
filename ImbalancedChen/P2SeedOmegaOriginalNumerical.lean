import ImbalancedChen.P2SeedQ80Midpoint
import ImbalancedChen.P2SeedOmegaLiteralFunctional

/-!
Directed Q80 integral bounds for the literal second-seed functional, with
the original sign of each cost and both final unit-surface terms.
-/

namespace ImbalancedChen.P2SeedOmegaOriginalNumerical

noncomputable section
open Set MeasureTheory
open scoped Interval BigOperators
open P2SeedOriginalQ80Darboux
open Certificates.P2HistoricQ80DefectLookup
open Certificates.P2HistoricLogPointInterpreter (contains_iff decode)
open Certificates.P2DirectedLogRounding (Enclosure)
open P2SeedOmegaLiteralFibre
open P2SeedOmegaLiteralFunctional

local notation "X" => Expr.var
local notation "R" => Expr.rat
local infixl:65 " +ₑ " => Expr.add
local infixl:65 " -ₑ " => Expr.sub
local infixl:70 " *ₑ " => Expr.mul
local infixl:70 " /ₑ " => Expr.div

def power (x : Expr) : ℕ → Expr
  | 0 => R 1
  | n+1 => power x n *ₑ x

theorem power_real (x : Expr) (n : ℕ) (u : ℝ) :
    (power x n).real u = x.real u ^ n := by
  induction n with
  | zero => simp [power,Expr.real]
  | succ n ih => simp [power,Expr.real,ih,pow_succ]

def corrExpr : Expr := (X -ₑ R 1).log /ₑ X
def negativeExpr : Expr := ((R (227/50) *ₑ (R 1 -ₑ X)) -ₑ R 1).log /ₑ
  (X *ₑ (R 1 -ₑ X))
def triangleExpr (top : ℚ) : Expr :=
  ((R top *ₑ (R 1 -ₑ (R 2 *ₑ X))) /ₑ
    (X *ₑ ((R 1 -ₑ X) -ₑ R top))).log /ₑ (X *ₑ (R 1 -ₑ X))
def rectangleExpr (lo hi : ℚ) : Expr :=
  ((R hi *ₑ ((R 1 -ₑ X) -ₑ R lo)) /ₑ
    (R lo *ₑ ((R 1 -ₑ X) -ₑ R hi))).log /ₑ (X *ₑ (R 1 -ₑ X))
def badOldFirstExpr : Expr :=
  ((R (10/29) *ₑ X) /ₑ
    ((R 1 -ₑ (R 2 *ₑ X)) *ₑ ((R 1 -ₑ X) -ₑ R (10/29)))).log /ₑ
      (X *ₑ (R 1 -ₑ X))
def badMassFirstExpr : Expr :=
  (R (10/29) /ₑ (R 1 -ₑ (R 2 *ₑ X))).log /ₑ X
def badMassSecondExpr : Expr := (R (10/29) /ₑ X).log /ₑ X

private def piece : ℕ → ℚ × ℚ × Expr
  | 0 => (2, 177/50, corrExpr)
  | 1 => (2, 253/100, corrExpr)
  | 2 => (50/227, 5/11, negativeExpr)
  | 3 => (50/227, 10/29, negativeExpr)
  | 4 => (50/227, 25/61, negativeExpr)
  | 5 => (50/227, 10/29, triangleExpr (10/29))
  | 6 => (50/227, 100/353, rectangleExpr (10/29) (25/61))
  | 7 => (50/227, 100/353, triangleExpr (100/353))
  | 8 => (50/227, 100/353, rectangleExpr (100/353) (10/29))
  | 9 => (19/58, 1/3, badOldFirstExpr)
  | 10 => (1/3, 10/29, triangleExpr (10/29))
  | 11 => (19/58, 1/3, badMassFirstExpr)
  | _ => (1/3, 10/29, badMassSecondExpr)

def left (i : Fin 13) : ℚ := (piece i.val).1
def right (i : Fin 13) : ℚ := (piece i.val).2.1
def kernel (i : Fin 13) : Expr := (piece i.val).2.2
def integralValue (i : Fin 13) : ℝ :=
  ∫ u in (left i:ℝ)..(right i:ℝ),(kernel i).real u
/-- Coarse grids certify the absolute second derivative bounds. Each
integral has an independent fine grid for the midpoint approximation. -/
def curvature : Fin 13 → ℚ := ![2,2,300,300,300,750,100,550,100,75,50,15,110]
def cells : Fin 13 → ℕ := ![320,42,160,61,122,100,16,32,16,2,2,2,4]

def integralBound (i : Fin 13) : I80 :=
  midpointEnclosure (kernel i) (left i) (right i) (curvature i) (cells i)

theorem original_piece_order (i : Fin 13) : left i < right i := by
  fin_cases i <;> norm_num [left,right,piece]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem original_curvature (i : Fin 13) :
    CurvatureCheck (kernel i) (left i) (right i) 8 (curvature i) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem original_midpoints_valid (i : Fin 13) :
    MidpointsValid (kernel i) (left i) (right i) (cells i) := by
  fin_cases i <;> decide +kernel

theorem integralBound_contains (i : Fin 13) :
    (integralBound i).Contains (integralValue i) :=
  midpointEnclosure_contains _ _ _ _ _ 8 (original_piece_order i)
    (by fin_cases i <;> decide) (by decide)
    (by fin_cases i <;> norm_num [curvature]) (original_curvature i) (original_midpoints_valid i)

def e01 : Expr := (R ((227/50)/(353/100))).log
def e12 : Expr := (R ((353/100)/(29/10))).log
def e23 : Expr := (R ((29/10)/(61/25))).log
def e3b : Expr := (R ((61/25)/(11/5))).log
def e2b : Expr := (R ((29/10)/(11/5))).log
def omega : Expr := R (70893/125000)

/-- Literal source Γ9--21 mass envelopes, including both final units. -/
def massExpr : Fin 13 → Expr := ![
  omega *ₑ (R (353/100+61/25) *ₑ (R ((353/100)/(61/25))).log -ₑ
    R (2*(353/100-61/25))),
  (omega *ₑ (R (353/100) -ₑ R (29/10) *ₑ (R 1 +ₑ e12))) *ₑ e2b,
  (omega *ₑ e12) *ₑ (R (29/10) *ₑ (e23 -ₑ R 1) +ₑ R (61/25)),
  (omega *ₑ (R (227/50) -ₑ R (353/100) *ₑ (R 1 +ₑ e01))) *ₑ e3b,
  ((omega *ₑ e01) *ₑ R (353/100-29/10)) *ₑ e2b,
  (omega *ₑ e01) *ₑ (R (29/10) *ₑ (e2b -ₑ R 1) +ₑ R (11/5)),
  ((omega *ₑ e12) *ₑ R (29/10-61/25)) *ₑ e3b,
  (R (29/10) *ₑ power e23 4) /ₑ R 24,
  ((R (29/10) *ₑ power e23 3) *ₑ e3b) /ₑ R 6,
  ((R (61/25) *ₑ power e23 2) *ₑ power e3b 2) /ₑ R 4,
  ((R (61/25) *ₑ e12) *ₑ power e3b 3) /ₑ R 6,
  (((R (61/25) *ₑ e23) *ₑ power e3b 4) /ₑ R 24) +ₑ
    ((R (29/10) *ₑ power e3b 4) /ₑ R 24),
  ((R (61/25) *ₑ power e3b 6) /ₑ R 720) +ₑ
    ((R (61/25) *ₑ power e3b 5) /ₑ R 120)]

def massSum : ℕ → Expr
  | 0 => R 0
  | n+1 => massSum n +ₑ massExpr ⟨n % 13,Nat.mod_lt _ (by norm_num)⟩
def switchExpr : Expr := R ((681/100)/4) *ₑ massSum 13

theorem massExpr_real (i : Fin 13) : (massExpr i).real 0 = switchedMass i := by
  fin_cases i <;>
    norm_num [massExpr,Expr.real,power_real,switchedMass,e01,e12,e23,e3b,e2b,omega,
      l01,l12,l23,l3b,omegaCap,s0,phi1,phi2,phi3,s]

theorem switchExpr_real : switchExpr.real 0 = switchCost := by
  simp only [switchExpr,Expr.real,massSum]
  norm_num only
  rw [massExpr_real,massExpr_real,massExpr_real,massExpr_real,massExpr_real,
    massExpr_real,massExpr_real,massExpr_real,massExpr_real,massExpr_real,
    massExpr_real,massExpr_real,massExpr_real]
  norm_num [switchCost,K,Fin.sum_univ_succ,switchedMass, Matrix.cons_val,
    Fin.coe_ofNat_eq_mod, Nat.reduceMod]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem switchExpr_guards : switchExpr.Valid (I80.point 0) := by decide +kernel

def switchBound : I80 := switchExpr.eval (I80.point 0)
theorem switchBound_contains : switchBound.Contains switchCost := by
  rw [← switchExpr_real]
  have h0 : (I80.point 0).Contains (0 : ℝ) := by
    simpa only [Rat.cast_zero] using (I80.point_contains 0)
  exact switchExpr.eval_contains h0 switchExpr_guards

def sourceValue : ℝ :=
  (-(4*integralValue 0+integralValue 1)+
    (integralValue 2+integralValue 3+integralValue 4)-
    (integralValue 5+integralValue 6+integralValue 7+integralValue 8)-
    (((681/100)*(70893/125000)*(227/50)/4)*(integralValue 11+integralValue 12)-
      (integralValue 9+integralValue 10))-switchCost)/5

theorem sourceValue_eq_actual : sourceValue = actualJ2omega := by
  rw [actualJ2omega_eq_original_expression]
  norm_num [sourceValue,integralValue,kernel,left,right,piece,corrExpr,negativeExpr,
    triangleExpr,rectangleExpr,badOldFirstExpr,badMassFirstExpr,badMassSecondExpr,
    Fin.coe_ofNat_eq_mod, Nat.reduceMod,
    Expr.real,originalOneDimensionalExpression,correction,negative,
    triangleLogIntegral,rectangleLogIntegral,badMassLog,badOldLog,
    s0,phi1,phi2,phi3,a0,a1,a2,a3,b,corner,K,omegaCap]

def sourceBound : I80 :=
  let baseline := ((I80.point 4).mul (integralBound 0)).add (integralBound 1)
  let lower := ((integralBound 2).add (integralBound 3)).add (integralBound 4)
  let ordinary := (((integralBound 5).add (integralBound 6)).add (integralBound 7)).add
    (integralBound 8)
  let repair := ((I80.point ((681/100)*(70893/125000)*(227/50)/4)).mul
    ((integralBound 11).add (integralBound 12))).sub
    ((integralBound 9).add (integralBound 10))
  ((((baseline.neg.add lower).sub ordinary).sub repair).sub switchBound).div (I80.point 5)

theorem sourceBound_contains : sourceBound.Contains actualJ2omega := by
  rw [← sourceValue_eq_actual]
  have hb := I80.neg_contains (I80.add_contains
    (I80.mul_contains (I80.point_contains 4) (integralBound_contains 0))
    (integralBound_contains 1))
  have hn := I80.add_contains
    (I80.add_contains (integralBound_contains 2) (integralBound_contains 3))
    (integralBound_contains 4)
  have ho := I80.add_contains (I80.add_contains
    (I80.add_contains (integralBound_contains 5) (integralBound_contains 6))
    (integralBound_contains 7)) (integralBound_contains 8)
  have hr := I80.sub_contains (I80.mul_contains
    (I80.point_contains ((681/100)*(70893/125000)*(227/50)/4))
    (I80.add_contains (integralBound_contains 11) (integralBound_contains 12)))
    (I80.add_contains (integralBound_contains 9) (integralBound_contains 10))
  have h := I80.div_contains
    (I80.sub_contains (I80.sub_contains (I80.sub_contains
      (I80.add_contains hb hn) ho) hr) switchBound_contains)
    (I80.point_contains 5) (by norm_num [I80.point,I80.ofEnclosure,Enclosure.point,Q])
  convert h using 1 <;> norm_num [sourceBound,sourceValue]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem evaluatedPiece00 : integralBound 0 = ⟨340858650492772965152425, 340901768815523443707304⟩ := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem evaluatedPiece01 : integralBound 1 = ⟨62289929453030135181954, 62391959639677962363179⟩ := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem evaluatedPiece02 : integralBound 2 = ⟨917052747541869825223967, 917143835909244768271601⟩ := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem evaluatedPiece03 : integralBound 3 = ⟨614721446552725815423736, 614815635780012024697427⟩ := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem evaluatedPiece04 : integralBound 4 = ⟨816627376952015862042097, 816710379628630484495235⟩ := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem evaluatedPiece05 : integralBound 5 = ⟨277083647640672560952639, 277171267169355557129426⟩ := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem evaluatedPiece06 : integralBound 6 = ⟨141469509951779085654684, 141528611946497051328014⟩ := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem evaluatedPiece07 : integralBound 7 = ⟨76847641262854931476504, 76928906505592134277312⟩ := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem evaluatedPiece08 : integralBound 8 = ⟨137442995393394482770675, 137502097388112448444005⟩ := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem evaluatedPiece09 : integralBound 9 = ⟨1077583410974187232409, 1079734820982738284670⟩ := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem evaluatedPiece10 : integralBound 10 = ⟨2153067167490750228205, 2164541354203022506914⟩ := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem evaluatedPiece11 : integralBound 11 = ⟨353138100425470896842, 353568382427181107296⟩ := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem evaluatedPiece12 : integralBound 12 = ⟨691190712290862151069, 697501514982611904359⟩ := by
  decide +kernel

/-- The directed midpoint calculation gives a lower bound stronger than
the rational endpoint printed in the frozen manuscript. -/
theorem midpoint_lower_endpoint : sourceBound.lo = 24501378887088915657604 := by
  unfold sourceBound
  dsimp only
  rw [evaluatedPiece00, evaluatedPiece01, evaluatedPiece02, evaluatedPiece03, evaluatedPiece04, evaluatedPiece05, evaluatedPiece06, evaluatedPiece07, evaluatedPiece08, evaluatedPiece09, evaluatedPiece10, evaluatedPiece11, evaluatedPiece12]
  decide +kernel

/-- The exact lower endpoint printed in `sv:seed-base-certificate`. -/
theorem manuscript_seed_base_certificate :
    (11672890052052913/576460752303423488:ℝ) ≤ actualJ2omega := by
  have h := ((contains_iff _ _).1 sourceBound_contains).1
  rw [decode, midpoint_lower_endpoint] at h
  have hbound : (11672890052052913/576460752303423488 : ℝ) ≤
      ((24501378887088915657604 : ℤ) : ℝ) / (Q : ℝ) := by norm_num [Q]
  exact hbound.trans h

theorem actualJ2omega_gt_safe_base : (20249/1000000:ℝ) < actualJ2omega := by
  exact (by norm_num : (20249/1000000:ℝ) <
    11672890052052913/576460752303423488).trans_le manuscript_seed_base_certificate

theorem actualJ2omega_required_lower_bound : RequiredLowerBound :=
  actualJ2omega_gt_safe_base.le

theorem actualJ2omega_gt_one_fiftieth : (1/50:ℝ) < actualJ2omega :=
  (by norm_num : (1/50:ℝ) < 20249/1000000).trans actualJ2omega_gt_safe_base

end
end ImbalancedChen.P2SeedOmegaOriginalNumerical

import ImbalancedChen.P5OriginalAboveMuThirdLowerPhysicalCoefficient
import ImbalancedChen.P1OriginalVariableFifthContinuation
import ImbalancedChen.P2OriginalFourthCapProducerInterface

/-! Exact declaration extraction of OriginalData and its constructor through
policy5; late policy6/policy8 and unrelated estimates are not claimed. -/
namespace ImbalancedChen.P5OriginalCommonRefinedConstructor

noncomputable section
open scoped Classical BigOperators
open VariableEnvelope
open P2OriginalFourthCapProducerInterface
open P1OriginalVariableFourthContinuation
open P5OriginalAboveMuThirdLowerPhysicalCoefficient

structure OriginalData where
  e : ℚ
  chi : ℝ
  m : ℕ
  omega : ℝ
  rows4 : Finset ProducerRow
  licensed4 : ProducerRow → Prop
  J5 : Finset (P1OriginalVariableFifthContinuation.Label5 m)
  rows5 : Finset (P1OriginalVariableFifthContinuation.FifthRow m)

def old3 (d : OriginalData) (N : ℝ) : Bool → List ℕ → Bool :=
  HistoricalThirdCoarse.policy (d.e : ℝ) d.chi d.m d.omega N

def fallback23 (d : OriginalData) (N : ℝ) : Bool → List ℕ → Bool :=
  finalPolicy (d.e : ℝ) d.chi d.m d.omega N

/-- A causal union of actual prefix decisions; neither old policy is
silently replaced by the other. Both global even decisions are true. -/
def common3 (d : OriginalData) (N : ℝ) (positive : Bool) (pre : List ℕ) : Bool :=
  old3 d N positive pre || fallback23 d N positive pre

def originalSeed (d : OriginalData) (N : ℝ) (pre : List ℕ) : ℝ :=
  seedExponent (d.e : ℝ) d.chi d.m d.omega N pre

/-- Literal level used by the corrected fallback after its third node. -/
def fallbackSeed (d : OriginalData) (N : ℝ) (pre : List ℕ) : ℝ :=
  if thirdGuard N pre then
    v (primeHistoryLogCoordinates N 3 (rosserAncestor 3 pre) 1 +
      primeHistoryLogCoordinates N 3 (rosserAncestor 3 pre) 2)
  else if secondGuard N pre then
    v (primeHistoryLogCoordinates N 2 (rosserAncestor 2 pre) 1)
  else originalSeed d N pre

/-- Frozen actual common third exponent; all later seeds use this value. -/
def lambda3 (d : OriginalData) (N : ℝ) (pre : List ℕ) : ℝ :=
  max (originalSeed d N pre) (fallbackSeed d N pre)

def exponent4 (d : OriginalData) (N : ℝ) (pre : List ℕ) : ℝ :=
  if pre.length = 4 then
    finiteMax d.rows4
      (fun r => producerEligible d.licensed4 r (primeHistoryLogCoordinates N 4 pre))
      (fun r => r.bufferedCandidate (d.e : ℝ) (primeHistoryLogCoordinates N 4 pre))
      (lambda3 d N pre)
  else lambda3 d N pre

def level4 (d : OriginalData) (N : ℝ) (pre : List ℕ) : ℝ := N ^ exponent4 d N pre

def policy4 (d : OriginalData) (N : ℝ) : Bool → List ℕ → Bool :=
  firstExitDepthSplicePolicy 4 (common3 d N) (frozenParityRosserPolicy false 4 (level4 d N))

def exponent5 (d : OriginalData) (N : ℝ) (pre : List ℕ) : ℝ :=
  let inherited := exponent4 d N (rosserAncestor 4 pre)
  if pre.length = 5 then
    finiteMax d.rows5
      (fun r => P1OriginalVariableFifthContinuation.eligible d.e d.chi d.m d.omega
        d.J5 r (primeHistoryLogCoordinates N 5 pre))
      (fun r => P1OriginalVariableFifthContinuation.candidate (d.e : ℝ) r.selected
        (primeHistoryLogCoordinates N 5 pre)) inherited
  else inherited

def level5 (d : OriginalData) (N : ℝ) (pre : List ℕ) : ℝ := N ^ exponent5 d N pre

/-- Fifth admission is changed after the same retained rank-four parent. -/
def policy5 (d : OriginalData) (N : ℝ) : Bool → List ℕ → Bool :=
  firstExitDepthSplicePolicy 4 (common3 d N) (frozenParityRosserPolicy false 5 (level5 d N))


end
end ImbalancedChen.P5OriginalCommonRefinedConstructor

import ImbalancedChen.P5JointPresievedSlotAffineRealization
import ImbalancedChen.P5OriginalAllSixteenPresievedEndpointGates

/-! F086 S1: spend the original endpointTau on the actual all16 rough
slot count. The mesh is fixed before N and E. This pays only the endpoint
length cost; it does not assert that every fine box is contained in the
strict affine region or that a group assignment or tensor splitting exists. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedRankMesh
noncomputable section
open Classical
open U1011OriginalSixteenArithmeticProducts P5U1011JointOverlap
open OriginalOrdinaryCommonBetaModel OriginalOrdinaryPresievedSigma
open OriginalOrdinaryResidualArithmeticFactor OriginalCommonBetaActualParameters
open OriginalJointPresievedCompiler OriginalJointCommonBetaModel OriginalJointPresievedArithmeticSupport
open OriginalPresievedRoughRank OriginalPresievedRoughPrimeSlots OriginalPresievedRoughSlotCoefficient
open PresievedRoughSlotAffineGates JointPresievedSlotAffineRealization
open OriginalAllSixteenPresievedEndpointGates

def fixedMesh (n : ℕ) (eta : ℚ) (nu epsilon : ℝ) : ℝ :=
  endpointTau n eta / (2 * ((4 + rankBound nu epsilon : ℕ) : ℝ))

theorem fixedMesh_pos (n : ℕ) (eta : ℚ) (heta : 0 < eta) (nu epsilon : ℝ) :
    0 < fixedMesh n eta nu epsilon := by
  unfold fixedMesh endpointTau
  exact div_pos
    (div_pos (U1011OriginalFifteenMediumNumericGates.analytic_choice_bounds n eta heta).1
      (by norm_num)) (by positivity)

private theorem rank_mesh_payment (n : ℕ) (eta : ℚ) (heta : 0 < eta)
    (nu epsilon : ℝ) (hEnd : nu * epsilon < endpointTau n eta / 2)
    (r : ℕ) (hr : r ≤ rankBound nu epsilon) :
    nu * epsilon + ((4+r : ℕ) : ℝ) * fixedMesh n eta nu epsilon ≤ endpointTau n eta := by
  have hpos := fixedMesh_pos n eta heta nu epsilon
  have hcast : ((4+r : ℕ) : ℝ) ≤ ((4 + rankBound nu epsilon : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_left hr 4
  have hden : (0 : ℝ) < 2 * ((4 + rankBound nu epsilon : ℕ) : ℝ) := by positivity
  have hEq : ((4 + rankBound nu epsilon : ℕ) : ℝ) * fixedMesh n eta nu epsilon =
      endpointTau n eta / 2 := by
    unfold fixedMesh
    field_simp
  have hpay := (mul_le_mul_of_nonneg_right hcast hpos.le).trans_eq hEq
  linarith

theorem actual_jointSigma_slot_mesh_budget {n N q : ℕ} {eta : ℚ}
    (hN : 1 < N) (heta : 0 < eta) (nu0 betaEta : ℝ) (hnu : 0 < nu0) (hb : 0 < betaEta)
    (hbudget : betaEta < epsilonBudget n eta nu0)
    (hEnd : nu0 * betaEta < endpointTau n eta / 2) (E : ℕ × ℕ → Prop)
    (hq : jointPresievedSigma n N eta ((N : ℝ) ^ (nu0 * betaEta ^ 2))
      ((N : ℝ) ^ (nu0 * betaEta)) E q ≠ 0) :
    ∃ t ∈ U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N E,
      ∃ e ∈ actualSmallRosserSupport N
          (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)) ((N : ℝ) ^ (nu0 * betaEta ^ 2)),
        ∃ d ∈ fixedRoughSupport (ordinaryRetainOdd (U1011OriginalSixteenJointNearCapCompiler.D n N eta t)) N
            (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t))
            ((N : ℝ) ^ (nu0 * betaEta ^ 2)) (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t),
          q = fullPrefix t * (e * d) ∧
          d.primeFactors.card ≤ rankBound nu0 betaEta ∧
          nu0 * betaEta + ((4 + (rowSlots n N eta ((N : ℝ) ^ (nu0 * betaEta ^ 2)) t d).length : ℕ) : ℝ) *
            fixedMesh n eta nu0 betaEta ≤ endpointTau n eta ∧
          (actualPrimeTupleLog N (slotVector (rowSlots n N eta ((N : ℝ) ^ (nu0 * betaEta ^ 2)) t d)) ∈
            region (rowSlots n N eta ((N : ℝ) ^ (nu0 * betaEta ^ 2)) t d).length
              (U1011OriginalSixteenNearCapBoxProfiles.physicalResidual
                (U1011OriginalSixteenStaticNativeCompiler.selectedPolicy n N t)
                (U1011OriginalSixteenStaticNativeCompiler.ownerBox n N t) eta : ℝ)) ∧
          jointPresievedSigma n N eta ((N : ℝ) ^ (nu0 * betaEta ^ 2))
              ((N : ℝ) ^ (nu0 * betaEta)) E q =
            signedSlotCoefficient (rankBound nu0 betaEta) N
              (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t))
              ((N : ℝ) ^ (nu0 * betaEta ^ 2)) (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)
              (U1011OriginalSixteenJointNearCapCompiler.D n N eta t) d *
            commonSmallWeight N (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t))
              ((N : ℝ) ^ (nu0 * betaEta ^ 2)) (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)
              (U1011OriginalSixteenJointNearCapCompiler.D n N eta t) ((N : ℝ) ^ (nu0 * betaEta)) d e := by
  obtain ⟨t, ht, e, he, d, hd, hqed, hrank, hregion, hcoeff⟩ :=
    actual_jointSigma_slot_affine_realization hN heta nu0 betaEta hnu hb hbudget E hq
  have hlen : (rowSlots n N eta ((N : ℝ) ^ (nu0 * betaEta ^ 2)) t d).length ≤
      rankBound nu0 betaEta := by
    unfold rowSlots
    rw [canonicalSlots_length hd]
    exact hrank
  exact ⟨t, ht, e, he, d, hd, hqed, hrank,
    rank_mesh_payment n eta heta nu0 betaEta hEnd _ hlen, hregion, hcoeff⟩

end
end ImbalancedChen.P5Z.OriginalJointPresievedRankMesh

import ImbalancedChen.Part3ActualMaassPacketApplication
import ImbalancedChen.P3BM001ActualSquareE2W4B15OppositeMaassTrace
import ImbalancedChen.Part3ActualHolomorphicPacketAssembly
import Batteries.Tactic.OpenPrivate

/-! SOURCE-ONLY candidate. One actual fixed-eigenvalue oldspace block.
Baseline b27ed200a7596b066659a02d90c776f38e3c4f1a.
Not compiled; not imported by any accepted root.
The common nonzero probe remains an explicit INTERNAL proof obligation.
The classical oldspace decomposition and signed low-level ABL relation
are the original registered inputs, not new spectral assumptions.
No aggregate hABL energy is assumed.
-/

namespace ImbalancedChen.Part3.M001.F041MaassOldspaceCandidate20261210

noncomputable section
open Set MeasureTheory Finset Complex
open scoped BigOperators ComplexConjugate ENNReal
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open AllNormalizedCuspAnnihilator20261026b ActualInfinityCuspAnnihilator20261026b
open NormalizedCuspCompactFourierFubini20261026b
open ActualContinuousPoincarePairing20261110
open OriginalContinuousPoincarePackets20261110
open private maass_packet_inner maassOrderAt
  from ImbalancedChen.P3BM001ActualSquareE2W4B15OppositeMaassTrace
open private dephase
  from ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn
open private finite_cauchy_parseval_packet
  from ImbalancedChen.Part3ActualHolomorphicOldspacePacket
open private oldspace_divisor_loss
  from ImbalancedChen.Part3ActualHolomorphicPacketAssembly

/-- Literal original cusp-one packet on the SAME quotient L² oldspace.
The Poincare inner product transports the Fourier rows of the supplied
actual representatives; no pointwise L² evaluation or independent row
identification is postulated. The output is the local block inequality,
before summation with the common eigenvalue's regular/exceptional weight. -/
theorem actual_maass_oldspace_packet_le
    (z : ℕ) [NeZero z] {ι τ : Type*} [Fintype ι] [Fintype τ]
    (S : Submodule ℂ (QuotientL2 z))
    (e : OrthonormalBasis ι ℂ S) (f : τ → S)
    (hf : ∀ d, ‖f d‖ = 1)
    (ξ : ι → τ → ℂ) (hExpand : ∀ i, e i = ∑ d, ξ i d • f d)
    (Xi : ℝ) (hXi : 0 ≤ Xi)
    (hCoeff : ∀ i d, ‖ξ i d‖ ≤ Xi)
    (hCardBasis : Fintype.card ι ≤ z.divisors.card)
    (hCardDilations : Fintype.card τ ≤ z.divisors.card)
    (lambda : ℝ)
    (U : ι → Gamma0OrbitSpace z → ℂ)
    (F : τ → Gamma0OrbitSpace z → ℂ)
    (hU : ∀ i, MemLp (U i) 2 (carrierPushforward z))
    (hF : ∀ d, MemLp (F d) 2 (carrierPushforward z))
    (hE : ∀ i, (e i : QuotientL2 z) = (hU i).toLp (U i))
    (hD : ∀ d, (f d : QuotientL2 z) = (hF d).toLp (F d))
    (RE : ι → ℤ → ℂ) (RD : τ → ℤ → ℂ)
    (hRowE : ∀ i m, m ≠ 0 → ∀ y : ℝ, 0 < y →
      frameFourier z (NeZero.pos z) (originalFrame true) (U i) m y =
        orderRadial m (maassOrderAt lambda) y * RE i m)
    (hRowD : ∀ d m, m ≠ 0 → ∀ y : ℝ, 0 < y →
      frameFourier z (NeZero.pos z) (originalFrame true) (F d) m y =
        orderRadial m (maassOrderAt lambda) y * RD d m)
    (ψ : ℝ → ℂ) (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (hp : tsupport ψ ⊆ Ioi (0 : ℝ))
    (hProbe : orderProbe 1 ψ (maassOrderAt lambda) ≠ 0)
    (s : ℤ) (hs : s = 1 ∨ s = -1)
    (A : ℕ) (hA : 0 < A)
    (lam : τ → ℂ)
    (hLam : ∀ d, ‖lam d‖ ≤ (A.divisors.card : ℝ) * (A : ℝ) ^ (7/64 : ℝ))
    (hABL : ∀ d (n : ℕ), 0 < n → n.Coprime A →
      RD d (s * (A : ℤ) * (n : ℤ)) =
        lam d * P3Period64NativeReconstructionSourceOnly.e
          ((s : ℝ) * ((A : ℝ) - 1) * (n : ℝ) / z) *
          RD d (s * (n : ℤ)))
    (J : Finset ℕ) (b : ℕ → ℂ)
    (hJ : ∀ n ∈ J, 0 < n ∧ n.Coprime A) :
    (∑ i, ‖∑ n ∈ J, b n * dephase s A z n *
        RE i (s * (A : ℤ) * (n : ℤ))‖ ^ 2) ≤
      (Xi ^ 2 * (z.divisors.card : ℝ) ^ 3 * (A.divisors.card : ℝ) ^ 2 *
        (A : ℝ) ^ (7/32 : ℝ)) *
      (∑ i, ‖∑ n ∈ J, b n * dephase s 1 z n *
        RE i (s * (n : ℤ))‖ ^ 2) := by
  classical
  let c := orderProbe 1 ψ (maassOrderAt lambda)
  let w (a n : ℕ) := b n * dephase s a z n
  let ind (a n : ℕ) : ℤ := s * (a : ℤ) * (n : ℤ)
  have hInd (a : ℕ) (ha : 0 < a) (n : ℕ) (hn : n ∈ J) : ind a n ≠ 0 := by
    have hs0 : s ≠ 0 := by rcases hs with hs | hs <;> simp [hs]
    exact mul_ne_zero (mul_ne_zero hs0 (by exact_mod_cast ha.ne'))
      (by exact_mod_cast (hJ n hn).1.ne')
  let B (a : ℕ) (ha : 0 < a) : QuotientL2 z :=
    (packet_L2 z true J (w a) (ind a) (hInd a ha) ψ hψ hc hp).toLp _
  let L (a : ℕ) (ha : 0 < a) : S →ₗ[ℂ] ℂ :=
    { toFun := fun x => c⁻¹ * inner ℂ (B a ha) (x : QuotientL2 z)
      map_add' := by
        intro x y
        change c⁻¹ * inner ℂ (B a ha) ((x : QuotientL2 z) + (y : QuotientL2 z)) =
          c⁻¹ * inner ℂ (B a ha) (x : QuotientL2 z) +
          c⁻¹ * inner ℂ (B a ha) (y : QuotientL2 z)
        rw [inner_add_right, mul_add]
      map_smul' := by
        intro r x
        change c⁻¹ * inner ℂ (B a ha) (r • (x : QuotientL2 z)) =
          r * (c⁻¹ * inner ℂ (B a ha) (x : QuotientL2 z))
        rw [inner_smul_right]
        simp only [smul_eq_mul]
        ring }
  have hEvalE (a : ℕ) (ha : 0 < a) (i : ι) :
      L a ha (e i) = ∑ n ∈ J, w a n * RE i (ind a n) := by
    change c⁻¹ * inner ℂ (B a ha) (e i : QuotientL2 z) = _
    rw [hE i]
    have h := maass_packet_inner z true J (w a) (ind a) (hInd a ha)
      ψ hψ hc hp (U i) (hU i) (maassOrderAt lambda) (RE i) (hRowE i)
    change inner ℂ (B a ha) ((hU i).toLp (U i)) =
      c * markedRow J (w a) (ind a) (RE i) at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ (show c ≠ 0 from hProbe), one_mul]
    rfl
  have hEvalD (a : ℕ) (ha : 0 < a) (d : τ) :
      L a ha (f d) = ∑ n ∈ J, w a n * RD d (ind a n) := by
    change c⁻¹ * inner ℂ (B a ha) (f d : QuotientL2 z) = _
    rw [hD d]
    have h := maass_packet_inner z true J (w a) (ind a) (hInd a ha)
      ψ hψ hc hp (F d) (hF d) (maassOrderAt lambda) (RD d) (hRowD d)
    change inner ℂ (B a ha) ((hF d).toLp (F d)) =
      c * markedRow J (w a) (ind a) (RD d) at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ (show c ≠ 0 from hProbe), one_mul]
    rfl
  have hOne : 0 < (1 : ℕ) := by decide
  have hRemove (d : τ) : L A hA (f d) = lam d * L 1 hOne (f d) := by
    rw [hEvalD A hA d, hEvalD 1 hOne d, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hPhase : dephase s A z n *
        P3Period64NativeReconstructionSourceOnly.e
          ((s : ℝ) * ((A : ℝ) - 1) * (n : ℝ) / z) = dephase s 1 z n := by
      unfold dephase
      rw [← P3Period64NativeReconstructionSourceOnly.e_add]
      congr 1
      push_cast
      ring
    dsimp only [w, ind]
    rw [hABL d n (hJ n hn).1 (hJ n hn).2]
    simp only [Nat.cast_one, mul_one]
    calc
      _ = lam d * (b n * (dephase s A z n *
          P3Period64NativeReconstructionSourceOnly.e
            ((s : ℝ) * ((A : ℝ) - 1) * (n : ℝ) / z)) * RD d (s * (n : ℤ))) := by ring
      _ = _ := by rw [hPhase]
  let Λ := (A.divisors.card : ℝ) * (A : ℝ) ^ (7/64 : ℝ)
  have hBound := finite_cauchy_parseval_packet e f hf ξ hExpand
    (L A hA) (L 1 hOne) lam Λ hLam hRemove
  have hPower : Λ ^ 2 = (A.divisors.card : ℝ) ^ 2 *
      (A : ℝ) ^ (7/32 : ℝ) := by
    dsimp [Λ]
    rw [mul_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg A)]
    congr 1
    norm_num
  have hScale := oldspace_divisor_loss Xi hXi z A ξ hCoeff hCardBasis hCardDilations
  have hScale' :
      (Fintype.card τ : ℝ) * (∑ i, ∑ d, ‖ξ i d‖ ^ 2) * Λ ^ 2 ≤
        Xi ^ 2 * (z.divisors.card : ℝ) ^ 3 * (A.divisors.card : ℝ) ^ 2 *
          (A : ℝ) ^ (7/32 : ℝ) := by
    rw [hPower]
    calc
      _ = ((Fintype.card τ : ℝ) * (∑ i, ∑ d, ‖ξ i d‖ ^ 2) *
        (A.divisors.card : ℝ) ^ 2) * (A : ℝ) ^ (7/32 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hScale (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hFinal := hBound.trans (mul_le_mul_of_nonneg_right hScale'
    (Finset.sum_nonneg (fun i _ => sq_nonneg ‖L 1 hOne (e i)‖)))
  simp only [hEvalE, w, ind, Nat.cast_one, mul_one] at hFinal
  exact hFinal

#print axioms actual_maass_oldspace_packet_le

end
end ImbalancedChen.Part3.M001.F041MaassOldspaceCandidate20261210

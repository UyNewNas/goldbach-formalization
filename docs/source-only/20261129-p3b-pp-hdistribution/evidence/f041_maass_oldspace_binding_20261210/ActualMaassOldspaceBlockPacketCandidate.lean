import ImbalancedChen.P3BM001ActualSquareE2W4B15OppositeMaassTrace
import ImbalancedChen.Part3ActualHolomorphicOldspacePacket
import ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn
import Batteries.Tactic.OpenPrivate

/-! SOURCE_ONLY: one actual newform oldspace block, NOT an entire
Laplace eigenspace. Use B15's own quotient Fourier row and packet pairing,
then the existing finite packet comparison. No classical energy hypothesis.
The actual classical decomposition and dilation row relation remain inputs
to be instantiated under the original manuscript's ABL boundary. -/

namespace ImbalancedChen.Part3.M001
noncomputable section
open Set MeasureTheory Finset Complex
open scoped BigOperators ComplexConjugate ENNReal
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open AllNormalizedCuspAnnihilator20261026b ActualCuspDenominatorClasses20261110
open ActualContinuousPoincarePairing20261110
open OriginalContinuousPoincarePackets20261110 OriginalContinuousClassRemoval20261110
open NormalizedCuspCompactPoincare20261026b NormalizedCuspCompactFourierFubini20261026b
open NormalizedCuspCompactQuotientLp20261026b
open private maass_packet_inner from ImbalancedChen.P3BM001ActualSquareE2W4B15OppositeMaassTrace
open private finite_cauchy_parseval_packet from ImbalancedChen.Part3ActualHolomorphicOldspacePacket
open private dephase from ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn

set_option maxHeartbeats 800000 in
theorem actual_maass_oldspace_block_packet
    (N : ℕ) [NeZero N] {ι τ : Type*} [Fintype ι] [Fintype τ]
    (S : Submodule ℂ (QuotientL2 N))
    (e : OrthonormalBasis ι ℂ S) (f : τ → S)
    (hf : ∀ d, ‖f d‖ = 1) (ξ : ι → τ → ℂ)
    (hExpand : ∀ i, e i = ∑ d, ξ i d • f d)
    (U : ι → Gamma0OrbitSpace N → ℂ)
    (F : τ → Gamma0OrbitSpace N → ℂ)
    (hU : ∀ i, MemLp (U i) 2 (carrierPushforward N))
    (hF : ∀ d, MemLp (F d) 2 (carrierPushforward N))
    (hE : ∀ i, (e i : QuotientL2 N) = (hU i).toLp (U i))
    (hD : ∀ d, (f d : QuotientL2 N) = (hF d).toLp (F d))
    (ν : ℂ) (R : ι → ℤ → ℂ) (RD : τ → ℤ → ℂ)
    (hRU : ∀ i (m : ℤ), m ≠ 0 → ∀ y : ℝ, 0 < y →
      frameFourier N (NeZero.pos N) (originalFrame true) (U i) m y =
        orderRadial m ν y * R i m)
    (hRF : ∀ d (m : ℤ), m ≠ 0 → ∀ y : ℝ, 0 < y →
      frameFourier N (NeZero.pos N) (originalFrame true) (F d) m y =
        orderRadial m ν y * RD d m)
    (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hp : tsupport ψ ⊆ Ioi (0:ℝ)) (hProbe : orderProbe 1 ψ ν ≠ 0)
    (s : ℤ) (A : ℕ) (hs : s ≠ 0) (hA : 0 < A)
    (J : Finset ℕ) (b : ℕ → ℂ) (hJ : ∀ n ∈ J, 0 < n)
    (lam : τ → ℂ) (Λ : ℝ) (hlam : ∀ d, ‖lam d‖ ≤ Λ)
    (hDilation : ∀ d n, n ∈ J →
      dephase s A N n * RD d (s * (A : ℤ) * (n : ℤ)) =
        lam d * (dephase s 1 N n * RD d (s * (n : ℤ)))) :
    (∑ i, ‖∑ n ∈ J, b n * dephase s A N n *
          R i (s * (A : ℤ) * (n : ℤ))‖ ^ 2) ≤
      (Fintype.card τ : ℝ) * (∑ i, ∑ d, ‖ξ i d‖ ^ 2) * Λ ^ 2 *
        ∑ i, ‖∑ n ∈ J, b n * dephase s 1 N n * R i (s * (n : ℤ))‖ ^ 2 := by
  classical
  let ind (a n : ℕ) : ℤ := s * (a : ℤ) * (n : ℤ)
  let w (a n : ℕ) : ℂ := b n * dephase s a N n
  have hn (a : ℕ) (ha : 0 < a) : ∀ n ∈ J, ind a n ≠ 0 := by
    intro n h
    have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast (hJ n h).ne'
    exact mul_ne_zero (mul_ne_zero hs ha') hn'
  let B (a : ℕ) (ha : 0 < a) : QuotientL2 N :=
    (packet_L2 N true J (w a) (ind a) (hn a ha) ψ hψ hc hp).toLp _
  let L (a : ℕ) (ha : 0 < a) : S →ₗ[ℂ] ℂ :=
    ((innerSL ℂ (B a ha)).toLinearMap).comp S.subtype
  let c := orderProbe 1 ψ ν
  let P (a : ℕ) (row : ℤ → ℂ) : ℂ := ∑ n ∈ J, w a n * row (ind a n)
  have hEvalE (a : ℕ) (ha : 0 < a) (i : ι) : L a ha (e i) = c * P a (R i) := by
    change inner ℂ (B a ha) (e i : QuotientL2 N) = _
    rw [hE i]
    simpa only [B, c, P, markedRow] using
      maass_packet_inner N true J (w a) (ind a) (hn a ha) ψ hψ hc hp
        (U i) (hU i) ν (R i) (hRU i)
  have hEvalD (a : ℕ) (ha : 0 < a) (d : τ) : L a ha (f d) = c * P a (RD d) := by
    change inner ℂ (B a ha) (f d : QuotientL2 N) = _
    rw [hD d]
    simpa only [B, c, P, markedRow] using
      maass_packet_inner N true J (w a) (ind a) (hn a ha) ψ hψ hc hp
        (F d) (hF d) ν (RD d) (hRF d)
  have hRemove (d : τ) : L A hA (f d) = lam d * L 1 (by decide) (f d) := by
    rw [hEvalD A hA d, hEvalD 1 (by decide) d]
    have hP : P A (RD d) = lam d * P 1 (RD d) := by
      dsimp only [P, w, ind]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hnJ
      have hh := hDilation d n hnJ
      push_cast at hh ⊢
      simp only [mul_one] at hh ⊢
      calc
        _ = b n * (dephase s A N n * RD d (s * (A : ℤ) * (n : ℤ))) := by ring
        _ = b n * (lam d * (dephase s 1 N n * RD d (s * (n : ℤ)))) := by rw [hh]
        _ = _ := by ring
    rw [hP]
    ring
  have hBound := finite_cauchy_parseval_packet e f hf ξ hExpand
    (L A hA) (L 1 (by decide)) lam Λ hlam hRemove
  have hEnergy (a : ℕ) (ha : 0 < a) :
      (∑ i, ‖L a ha (e i)‖ ^ 2) = ‖c‖ ^ 2 * ∑ i, ‖P a (R i)‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hEvalE a ha i, norm_mul, mul_pow]
  rw [hEnergy A hA, hEnergy 1 (by decide)] at hBound
  have hcpos : 0 < ‖c‖ ^ 2 := pow_pos (norm_pos_iff.mpr hProbe) 2
  have hResult : (∑ i, ‖P A (R i)‖ ^ 2) ≤
      (Fintype.card τ : ℝ) * (∑ i, ∑ d, ‖ξ i d‖ ^ 2) * Λ ^ 2 *
        ∑ i, ‖P 1 (R i)‖ ^ 2 := by
    apply le_of_not_gt
    intro hbad
    have hbad' := mul_lt_mul_of_pos_left hbad hcpos
    exact (not_lt_of_ge (hBound.trans_eq (by ring))) hbad'
  simpa only [P, w, ind, Nat.cast_one, mul_one] using hResult

end
end ImbalancedChen.Part3.M001

#print axioms ImbalancedChen.Part3.M001.actual_maass_oldspace_block_packet

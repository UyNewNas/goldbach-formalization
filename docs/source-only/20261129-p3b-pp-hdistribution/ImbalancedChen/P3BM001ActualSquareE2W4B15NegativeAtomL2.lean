import ImbalancedChen.P3BM001ActualSquareE2W4B15NegativeMarked
import ImbalancedChen.Part3OriginalPoincarePacketL2
import Mathlib.MeasureTheory.Function.L2Space

/-! The B15 quotient pairing given by the two actual finite packets
as elements of the same quotient L² space. -/

namespace ImbalancedChen.Part3.M001

noncomputable section
open MeasureTheory CommonIntervalFourier
open Gamma0QuotientCellPushforward20261025a
open OriginalContinuousPoincarePackets20261110 (packet packet_L2)
open PrescribedLogTensorCoefficients20261112 (Modes)
open PrescribedLogTensorWindows20261112 (pattern rightPattern pattern_test right_test)
open P3NativePeriod64SamplingSourceOnly (D4)

local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

/-- The B15 common positive-frequency infinity packet on the level-z quotient. -/
def f041B15_negativeAtom_infinityVector
    (p : F041W4Block) (X : ℝ) (j : ℕ) (l : D4 → ℤ) (z : ℕ) [NeZero z]
    (ξ : Modes) : Lp ℂ 2 (carrierPushforward z) := by
  let D : ℝ := 2 ^ p.1
  let C : ℝ := 2 ^ p.2.1
  let P : ℝ := 2 ^ j
  let I := commonBlock (f041CommonPoissonCutoff D C X) j
  let w (n : ℕ) := phase ((l 1 : ℝ) / 64 * ((n : ℝ) / P))
  let ψ := pattern ξ.1.1 ξ.2.1
  have hn (n : ℕ) (h : n ∈ I) : (n : ℤ) ≠ 0 := by
    have hI : n ∈ Finset.Ico (2 ^ j)
        (min (2 ^ (j + 1)) (f041CommonPoissonCutoff D C X + 1)) := h
    have hpos := (pow_pos (by decide : 0 < (2 : ℕ)) j).trans_le (Finset.mem_Ico.mp hI).1
    exact_mod_cast hpos.ne'
  have hψ := pattern_test ξ.1.1 ξ.2.1
  exact (packet_L2 z false I (fun n => star (w n)) (fun n => (n : ℤ))
    hn ψ hψ.1 hψ.2.1 hψ.2.2).toLp _

/-- The B15 opposite-sign cusp-one packet, with the original finite keys
and the residual phase included in the coefficient before marking. -/
def f041B15_negativeAtom_cuspOneVector
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU negativeM : Bool) (l : D4 → ℤ)
    (z : ℕ) [NeZero z] (ξ : Modes) : Lp ℂ 2 (carrierPushforward z) := by
  let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU
  let β := f041ActualBeta a k S i y p₁ t₀ H p
  let h (q : F041BetaKey) := if negativeM then -(a.residue * q.1) else a.residue * q.1
  let Tz := T.filter (fun q => q.2 = z ∧ h q < 0)
  let enc : F041BetaKey ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
  let labels := Tz.map enc
  let key (r : ℕ) : F041BetaKey := (Encodable.decode r).getD (0, z)
  let b₀ (q : F041BetaKey) :=
    β q * phase ((l 2 : ℝ) / 64 * ((q.1.natAbs : ℝ) / Y) +
      (l 3 : ℝ) / 64 * ((q.2 : ℝ) / Z)) * phase (-(h q : ℝ) / (q.2 : ℝ))
  let φ := rightPattern ξ.1.2 ξ.2.2
  have hn (r : ℕ) (hr : r ∈ labels) : (h ∘ key) r ≠ 0 := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hr
    have decode : key (enc q) = q := by
      change (Encodable.decode (Encodable.encode q) : Option F041BetaKey).getD (0, z) = q
      rw [Encodable.encodek]
      rfl
    change h (key (enc q)) ≠ 0
    rw [decode]
    exact (Finset.mem_filter.mp hq).2.2.ne
  have hφ := right_test ξ.1.2 ξ.2.2
  exact (packet_L2 z true labels (b₀ ∘ key) (h ∘ key) hn φ hφ.1 hφ.2.1 hφ.2.2).toLp _

private theorem integral_eq_inner_toLp {z : ℕ} [NeZero z] (f g : Gamma0OrbitSpace z → ℂ)
    (hf : MemLp f 2 (carrierPushforward z)) (hg : MemLp g 2 (carrierPushforward z)) :
    (∫ u, star (f u) * g u ∂carrierPushforward z) = inner ℂ (hf.toLp f) (hg.toLp g) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with u hu hv
  simp only [RCLike.inner_apply', ← Complex.star_def, hu, hv]

/-- The B15 opposite-sign quotient integral is the inner product of its
own marked cusp-one and infinity vectors, in that order. -/
theorem f041B15_negativeAtom_eq_inner
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool)
    (X : ℝ) (j : ℕ) (negativeM : Bool) (l : D4 → ℤ)
    (z : ℕ) [NeZero z] (ξ : Modes) :
    f041B15_negativeAtom_integral a k S i y p₁ t₀ H p Y Z negativeU X j negativeM l z ξ =
      inner ℂ (f041B15_negativeAtom_cuspOneVector a k S i y p₁ t₀ H p Y Z negativeU negativeM l z ξ)
        (f041B15_negativeAtom_infinityVector p X j l z ξ) := by
  unfold f041B15_negativeAtom_integral f041B15_negativeAtom_cuspOneVector
    f041B15_negativeAtom_infinityVector
  exact integral_eq_inner_toLp _ _ _ _

end
end ImbalancedChen.Part3.M001

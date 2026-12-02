import ImbalancedChen.P3BM001ActualSquareE2W4PoissonFullCusp
import ImbalancedChen.Part3ActualMarkedGeometricSeries
import ImbalancedChen.Part3PrescribedTensorMarkedModulus
import Mathlib.Logic.Encodable.Basic

/-! The B15 coefficients and marks on a single actual level, paired with
one original opposite-sign compact tensor atom. -/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Finset MeasureTheory CommonIntervalFourier ActualPoissonNormalizedFSourceOnly
open Gamma0QuotientCellPushforward20261025a
open ActualMarkedGeometricSeries20261112 ActualCuspOneGeometricPairing20261112
open OriginalContinuousPoincarePackets20261110
open OriginalSignedTraceInput20261102 (traceModulus)
open OriginalNonzeroCuspOneSource20261102 (cuspOneMatrixSum)
open InfinityZeroActualFiberFourier20261026a (zeroModulus)
open OriginalOppositeMarkedKuznetsov20261112 (modulusTerm)
open PrescribedTensorOrbitExchange20261112 (orbit)
open PrescribedLogTensorCoefficients20261112 (Modes)
open PrescribedLogTensorWindows20261112 (pattern rightPattern pattern_test right_test)
open P3NativePeriod64SamplingSourceOnly (D4)
open scoped BigOperators

local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

/-- The positive-modulus series is the same B15 series with its original
natural modulus and the zero term explicitly gated out. -/
theorem f041B15_modulusTerm_tsum_eq (Φ : ℝ → ℂ) (z n : ℕ) (h : ℤ) :
    (∑' d : ℕ+, modulusTerm Φ z n h d) =
      ∑' d : ℕ, if hgate : 0 < d ∧ z.Coprime d then
        letI : NeZero d := ⟨hgate.1.ne'⟩
        ((1 / ((d : ℝ) * Real.sqrt (z : ℝ)) : ℝ) : ℂ) *
          Φ (spectralArgument 1 n h.natAbs z d) *
            cuspOneMatrixSum z d hgate.2 (n : ℤ) h
      else 0 := by
  let f (d : ℕ) : ℂ := if hgate : 0 < d ∧ z.Coprime d then
    letI : NeZero d := ⟨hgate.1.ne'⟩
    ((1 / ((d : ℝ) * Real.sqrt (z : ℝ)) : ℝ) : ℂ) *
      Φ (spectralArgument 1 n h.natAbs z d) *
        cuspOneMatrixSum z d hgate.2 (n : ℤ) h
    else 0
  change _ = ∑' d, f d
  calc
    _ = ∑' d : ℕ+, f d := by
      apply tsum_congr
      intro d
      by_cases hd : z.Coprime (d : ℕ)
      · have hgate : 0 < (d : ℕ) ∧ z.Coprime (d : ℕ) := ⟨d.property, hd⟩
        simp only [modulusTerm, dif_pos hd, f, dif_pos hgate,
          spectralArgument, one_mul, zeroModulus]
        rw [mul_comm (d : ℝ) (Real.sqrt (z : ℝ))]
        push_cast
        ring
      · simp [modulusTerm, f, hd]
    _ = _ := by
      apply tsum_subtype_eq_of_support_subset (s := {d : ℕ | 0 < d})
      intro d hd
      by_cases hpos : 0 < d
      · exact hpos
      · exact False.elim (hd (by simp [f, hpos]))

/-- The original compact packet pairing for one atom and one actual B15 level. -/
def f041B15_negativeAtom_integral
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool)
    (X : ℝ) (j : ℕ) (negativeM : Bool) (l : D4 → ℤ)
    (z : ℕ) [NeZero z] (ξ : Modes) : ℂ :=
    let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU
    let β := f041ActualBeta a k S i y p₁ t₀ H p
    let D : ℝ := 2 ^ p.1
    let C : ℝ := 2 ^ p.2.1
    let P : ℝ := 2 ^ j
    let I := commonBlock (f041CommonPoissonCutoff D C X) j
    let h (q : F041BetaKey) := if negativeM then -(a.residue * q.1) else a.residue * q.1
    let Tz := T.filter (fun q => q.2 = z ∧ h q < 0)
    let enc : F041BetaKey ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
    let labels := Tz.map enc
    let key (r : ℕ) : F041BetaKey := (Encodable.decode r).getD (0, z)
    let w (n : ℕ) := phase ((l 1 : ℝ) / 64 * ((n : ℝ) / P))
    let b₀ (q : F041BetaKey) :=
      β q * phase ((l 2 : ℝ) / 64 * ((q.1.natAbs : ℝ) / Y) +
        (l 3 : ℝ) / 64 * ((q.2 : ℝ) / Z)) * phase (-(h q : ℝ) / (q.2 : ℝ))
    let ψ := pattern ξ.1.1 ξ.2.1
    let φ := rightPattern ξ.1.2 ξ.2.2
    (∫ u, star (packet z true labels (b₀ ∘ key) (h ∘ key) φ u) *
      packet z false I (fun n => star (w n)) (fun n => (n : ℤ)) ψ u ∂carrierPushforward z)

/-- The literal B15 opposite-sign key fibre at level z, one compact atom
at a time. The key encoding is injective, even for repeated signed marks. -/
theorem f041B15_negativeAtom_marked_pair
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool)
    (X : ℝ) (j : ℕ) (negativeM : Bool) (l : D4 → ℤ)
    (z : ℕ) [NeZero z] (ξ : Modes) :
    let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU
    let β := f041ActualBeta a k S i y p₁ t₀ H p
    let D : ℝ := 2 ^ p.1
    let C : ℝ := 2 ^ p.2.1
    let P : ℝ := 2 ^ j
    let I := commonBlock (f041CommonPoissonCutoff D C X) j
    let h (q : F041BetaKey) := if negativeM then -(a.residue * q.1) else a.residue * q.1
    let Tz := T.filter (fun q => q.2 = z ∧ h q < 0)
    let w (n : ℕ) := phase ((l 1 : ℝ) / 64 * ((n : ℝ) / P))
    let b₀ (q : F041BetaKey) :=
      β q * phase ((l 2 : ℝ) / 64 * ((q.1.natAbs : ℝ) / Y) +
        (l 3 : ℝ) / 64 * ((q.2 : ℝ) / Z)) * phase (-(h q : ℝ) / (q.2 : ℝ))
    f041B15_negativeAtom_integral a k S i y p₁ t₀ H p Y Z negativeU X j negativeM l z ξ =
      ∑ q ∈ Tz, ∑ n ∈ I, w n * b₀ q *
        ∑' d : ℕ+, modulusTerm (orbit ξ) z n (h q) d := by
  classical
  intro T β D C P I h Tz w b₀
  let enc : F041BetaKey ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
  let labels := Tz.map enc
  let key (r : ℕ) : F041BetaKey := (Encodable.decode r).getD (0, z)
  let ψ := pattern ξ.1.1 ξ.2.1
  let φ := rightPattern ξ.1.2 ξ.2.2
  have hdecode (q : F041BetaKey) : key (enc q) = q := by
    change (Encodable.decode (Encodable.encode q) : Option F041BetaKey).getD (0, z) = q
    rw [Encodable.encodek]
    rfl
  have hI (n : ℕ) (hn : n ∈ I) : 0 < n := by
    have hn' : n ∈ Finset.Ico (2 ^ j)
        (min (2 ^ (j + 1)) (f041CommonPoissonCutoff D C X + 1)) := hn
    exact (pow_pos (by decide : 0 < (2 : ℕ)) j).trans_le (Finset.mem_Ico.mp hn').1
  have hLabels (r : ℕ) (hr : r ∈ labels) : (h ∘ key) r ≠ 0 := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hr
    change h (key (enc q)) ≠ 0
    rw [hdecode]
    exact (Finset.mem_filter.mp hq).2.2.ne
  obtain ⟨hψ, hcψ, hpψ⟩ := pattern_test ξ.1.1 ξ.2.1
  obtain ⟨hφ, hcφ, hpφ⟩ := right_test ξ.1.2 ξ.2.2
  unfold f041B15_negativeAtom_integral
  rw [marked_pair z I labels w (b₀ ∘ key) (h ∘ key) hI hLabels ψ φ
    hψ hcψ hpψ hφ hcφ hpφ]
  dsimp only [labels]
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro q hq
  have hh : h q < 0 := (Finset.mem_filter.mp hq).2.2
  apply Finset.sum_congr rfl
  intro n hn
  have hdiag : ¬ (z = 1 ∧ (n : ℤ) = h q) := by
    have hpos : (0 : ℤ) < n := by exact_mod_cast hI n hn
    omega
  simp only [Function.comp_apply, hdecode, pairDiagonal, sourceDiagonal,
    if_neg hdiag, star_zero, mul_zero, zero_add]
  apply congrArg (fun s : ℂ => w n * b₀ q * s)
  apply tsum_congr
  intro d
  simp only [geometricTerm, modulusTerm, traceModulus, zeroModulus,
    Int.sign_eq_neg_one_of_neg hh, orbit, ψ, φ]

end
end ImbalancedChen.Part3.M001

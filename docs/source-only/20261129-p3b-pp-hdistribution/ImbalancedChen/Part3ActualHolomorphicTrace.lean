import ImbalancedChen.Part3ActualHolomorphicPacketMeasure
import ImbalancedChen.Part3OriginalHolomorphicWeightSum

/-! The same canonical H printed rows in the original two-cusp trace.
The full-label absolute convergence is reused unchanged. The full classical
trace, Maass input and continuous integrability remain separate inputs. -/
namespace ImbalancedChen.Part3.M001.F041Drappeau20261203

noncomputable section
open Complex
open scoped BigOperators MatrixGroups ComplexConjugate
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)
open OriginalHolomorphicPeterssonSpace20261112 (formsBasis)
open scoped OriginalHolomorphicPeterssonSpace20261112
open OriginalHolomorphicCuspFrames20261110 (frameR sieveCoeff_eq_scaled_R)
open ActualContinuousPoincarePairing20261110 (originalFrame)
open ActualPositiveHolomorphicWeights20261112 (moment)
open Gamma0ActualCuspsSourceOnly (cuspOneMatrix)

private def holomorphicTraceScale (j : ℕ) : ℝ :=
  Real.sqrt (((2 * j + 1).factorial : ℝ) /
    (4 * Real.pi) ^ (2 * j + 1)) * (4 * Real.pi) ^ (j + 1)

/-- The original printed scale. This is the short scalar calculation from
the already reviewed historical `scale_sq`, without importing that module. -/
private theorem holomorphic_trace_scale_sq (j : ℕ) :
    holomorphicTraceScale j ^ 2 =
      (4 * Real.pi) * Real.Gamma (2 * (j : ℝ) + 2) := by
  let u : ℝ := 4 * Real.pi
  have hu : 0 < u := mul_pos (by norm_num) Real.pi_pos
  have hden : 0 < u ^ (2 * j + 1) := pow_pos hu _
  have hfac : 0 ≤ (((2 * j + 1).factorial : ℝ) / u ^ (2 * j + 1)) :=
    div_nonneg (Nat.cast_nonneg _) hden.le
  have hg : Real.Gamma (2 * (j : ℝ) + 2) =
      ((2 * j + 1).factorial : ℝ) := by
    rw [show 2 * (j : ℝ) + 2 = ((2 * j + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
    exact Real.Gamma_nat_eq_factorial (2 * j + 1)
  have hpow : (u ^ (j + 1)) ^ 2 = u ^ (2 * j + 1) * u := by
    calc
      (u ^ (j + 1)) ^ 2 = u ^ ((j + 1) * 2) := (pow_mul u _ _).symm
      _ = u ^ ((2 * j + 1) + 1) :=
        congrArg (fun n : ℕ => u ^ n) (by omega)
      _ = u ^ (2 * j + 1) * u := pow_succ u _
  change (Real.sqrt _ * u ^ (j + 1)) ^ 2 = u * _
  rw [mul_pow, Real.sq_sqrt hfac, hpow, hg]
  field_simp [hden.ne']

/-- Both observing rows have the same real scale and retain their original
frame. This is an identity on the actual complete Petersson basis. -/
private theorem holomorphic_trace_row_scaled
    (N : ℕ) [NeZero N] (one : Bool) (v : HolomorphicIndex N)
    (n : ℕ) (hn : 0 < n) :
    holomorphicRow N one v n =
      (holomorphicTraceScale v.1 : ℂ) *
        frameR N (NeZero.pos N) (v.1 + 1)
          (formsBasis N (v.1 + 1) v.2) (originalFrame one) n := by
  rw [holomorphicRow,
    sieveCoeff_eq_scaled_R N (NeZero.pos N) (v.1 + 1)
      (formsBasis N (v.1 + 1) v.2) (originalFrame one) hn]
  simp only [holomorphicTraceScale, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

/-- The original positive H atom, including exactly its original atomic
measure weight, is the existing `basisTerm`. The physical mark belongs to
cusp one; the natural frequency belongs to the conjugated infinity row. -/
theorem holomorphic_trace_atom_positive
    (N : ℕ) [NeZero N] {M : Type*}
    (t : M → ℝ) (RM : Bool → M → ℤ → ℂ)
    (ell : D4 → ℤ) (Y : ℝ)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (v : HolomorphicIndex N) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        regularAtom (z := ⟨N, NeZero.pos N⟩) t (holomorphicWeight N)
          RM (holomorphicRow N) false ell Y (m : ℤ) n (.inr (.inl v)) =
      OriginalHolomorphicWeightSum20261112.basisTerm N n m
        (spectralTest ell Y) v.1 v.2 := by
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hfactorR :
      (1 / (2 * Real.pi)) * 2 * holomorphicTraceScale v.1 ^ 2 =
        4 * Real.Gamma (2 * (v.1 : ℝ) + 2) := by
    rw [holomorphic_trace_scale_sq]
    field_simp [Real.pi_ne_zero]
  have hfactor :
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * 2 *
          (holomorphicTraceScale v.1 : ℂ) ^ 2 =
        4 * (Real.Gamma (2 * (v.1 : ℝ) + 2) : ℂ) := by
    exact_mod_cast hfactorR
  have hgammaArg : 2 * ((v.1 + 1 : ℕ) : ℝ) = 2 * (v.1 : ℝ) + 2 := by
    push_cast
    ring
  have hweight : 2 * (v.1 + 1) = 2 * v.1 + 2 := by omega
  have horder : (2 * v.1 + 2) - 1 = 2 * v.1 + 1 := by omega
  dsimp only [regularAtom, multiplier, PNat.val]
  simp only [row, if_pos hmZ, if_pos hnZ, Int.toNat_natCast]
  rw [holomorphic_trace_row_scaled N true v m hm,
    holomorphic_trace_row_scaled N false v n hn]
  simp only [map_mul, Complex.conj_ofReal]
  dsimp only [originalFrame]
  unfold OriginalHolomorphicWeightSum20261112.basisTerm
  rw [hgammaArg]
  simp only [ActualPositiveHolomorphicWeights20261112.holWeight,
    holomorphicWeight, hweight, horder, Bool.false_eq_true, if_false, if_true]
  calc
    _ = (((1 / (2 * Real.pi) : ℝ) : ℂ) * 2 *
          (holomorphicTraceScale v.1 : ℂ) ^ 2) *
        (I ^ (2 * v.1 + 2) * moment (2 * v.1 + 1) (spectralTest ell Y)) *
        (conj (frameR N (NeZero.pos N) (v.1 + 1)
          (formsBasis N (v.1 + 1) v.2) 1 n) *
          frameR N (NeZero.pos N) (v.1 + 1)
            (formsBasis N (v.1 + 1) v.2) cuspOneMatrix m) := by ring
    _ = _ := by rw [hfactor]; ring

/-- On the original negative-mark branch the original H multiplier is zero.
No negative-frequency holomorphic input is introduced. -/
theorem holomorphic_trace_atom_negative
    (N : ℕ) [NeZero N] {M : Type*}
    (t : M → ℝ) (RM : Bool → M → ℤ → ℂ)
    (ell : D4 → ℤ) (Y : ℝ) {m : ℤ} (hm : m < 0)
    (n : ℕ) (v : HolomorphicIndex N) :
    regularAtom (z := ⟨N, NeZero.pos N⟩) t (holomorphicWeight N)
      RM (holomorphicRow N) (decide (m < 0)) ell Y m n (.inr (.inl v)) = 0 := by
  simp [regularAtom, multiplier, hm]

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203

namespace ImbalancedChen.Part3.M001.F041Drappeau20261203

noncomputable section
open Complex
open scoped BigOperators
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)
open OriginalHolomorphicPeterssonSpace20261112 (BasisIndex)
open scoped OriginalHolomorphicPeterssonSpace20261112
open OriginalHolomorphicWeightSum20261112
  (basisTerm holSpectrum holomorphic_absolute)

/-- The two original H obligations in `sourceTrace`, on the same actual
canonical rows and full Petersson-basis labels. The positive branch reuses
the original full-label absolute convergence and its original `holSpectrum`;
the negative branch is the original zero holomorphic multiplier. -/
theorem holomorphic_trace_sum
    (N : ℕ) [NeZero N] {M : Type*}
    (t : M → ℝ) (RM : Bool → M → ℤ → ℂ)
    (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y)
    {m : ℤ} (hm : m ≠ 0) {n : ℕ} (hn : 0 < n) :
    Summable (fun v : HolomorphicIndex N =>
      (1 / (2 * Real.pi)) *
        ‖regularAtom (z := ⟨N, NeZero.pos N⟩) t (holomorphicWeight N)
          RM (holomorphicRow N) (decide (m < 0)) ell Y m n (.inr (.inl v))‖) ∧
    (∑' v : HolomorphicIndex N,
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        regularAtom (z := ⟨N, NeZero.pos N⟩) t (holomorphicWeight N)
          RM (holomorphicRow N) (decide (m < 0)) ell Y m n (.inr (.inl v))) =
      if 0 < m then holSpectrum N n m.natAbs (spectralTest ell Y) else 0 := by
  classical
  let G : Index N M (HolomorphicIndex N) → ℂ :=
    regularAtom (z := ⟨N, NeZero.pos N⟩) t (holomorphicWeight N)
      RM (holomorphicRow N) (decide (m < 0)) ell Y m n
  change Summable (fun v : HolomorphicIndex N =>
      (1 / (2 * Real.pi)) * ‖G (.inr (.inl v))‖) ∧
    (∑' v : HolomorphicIndex N,
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * G (.inr (.inl v))) =
      if 0 < m then holSpectrum N n m.natAbs (spectralTest ell Y) else 0
  have hw : 0 ≤ (1 / (2 * Real.pi) : ℝ) := by positivity
  cases m with
  | ofNat a =>
      change (a : ℤ) ≠ 0 at hm
      have ha : 0 < a := by omega
      have haZ : (0 : ℤ) < Int.ofNat a := by
        change (0 : ℤ) < (a : ℤ)
        exact_mod_cast ha
      have hneg : ¬Int.ofNat a < 0 := by
        change ¬(a : ℤ) < 0
        omega
      have hAtom (v : HolomorphicIndex N) :
          ((1 / (2 * Real.pi) : ℝ) : ℂ) * G (.inr (.inl v)) =
            basisTerm N n a (spectralTest ell Y) v.1 v.2 := by
        dsimp only [G]
        rw [show decide (Int.ofNat a < 0) = false by simp only [hneg, decide_false],
          Int.ofNat_eq_natCast]
        exact holomorphic_trace_atom_positive N t RM ell Y a n ha hn v
      have hNorm (v : HolomorphicIndex N) :
          (1 / (2 * Real.pi)) * ‖G (.inr (.inl v))‖ =
            ‖basisTerm N n a (spectralTest ell Y) v.1 v.2‖ := by
        have hv := congrArg norm (hAtom v)
        simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hw] using hv
      have hAbs : Summable (fun v : HolomorphicIndex N =>
          ‖basisTerm N n a (spectralTest ell Y) v.1 v.2‖) :=
        holomorphic_absolute N n a hn ha ell hY
      have hSum : Summable (fun v : HolomorphicIndex N =>
          basisTerm N n a (spectralTest ell Y) v.1 v.2) := hAbs.of_norm
      refine ⟨hAbs.congr (fun v => (hNorm v).symm), ?_⟩
      rw [if_pos haZ]
      change (∑' v : HolomorphicIndex N,
          ((1 / (2 * Real.pi) : ℝ) : ℂ) * G (.inr (.inl v))) =
        holSpectrum N n a (spectralTest ell Y)
      calc
        (∑' v : HolomorphicIndex N,
            ((1 / (2 * Real.pi) : ℝ) : ℂ) * G (.inr (.inl v))) =
            ∑' v : HolomorphicIndex N,
              basisTerm N n a (spectralTest ell Y) v.1 v.2 := tsum_congr hAtom
        _ = ∑' j : ℕ, ∑' i : BasisIndex N (j + 1),
              basisTerm N n a (spectralTest ell Y) j i := hSum.tsum_sigma
        _ = holSpectrum N n a (spectralTest ell Y) := by
          simp only [holSpectrum, tsum_fintype]
  | negSucc a =>
      have hneg : Int.negSucc a < 0 := by omega
      have hZero (v : HolomorphicIndex N) : G (.inr (.inl v)) = 0 :=
        holomorphic_trace_atom_negative N t RM ell Y hneg n v
      refine ⟨?_, ?_⟩
      · simpa only [hZero, norm_zero, mul_zero] using
          (summable_zero : Summable (fun _ : HolomorphicIndex N => (0 : ℝ)))
      · rw [if_neg (not_lt.mpr hneg.le)]
        simp only [hZero, mul_zero, tsum_zero]

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203

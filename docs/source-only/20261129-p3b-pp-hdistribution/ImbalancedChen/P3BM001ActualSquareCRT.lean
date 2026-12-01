import ImbalancedChen.P3BM001ActualSquare
import ImbalancedChen.Part3ComplexCRTConsumer
import ImbalancedChen.Part3E1SameCutoffProgression

/-!
# The actual clean S3' progression at its CRT modulus

The clean restored factors are combined at the physical modulus q*d*r*s.
The original smooth carrier is used for the zero frequency and the complete
signed nonzero series.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators FourierTransform SchwartzMap

/-- The clean active pair, before summing over the physical sample m. -/
def squareCRTActive (T : ℝ) (ell r s n₁ n₂ : ℕ) : Prop :=
  squareCleanMask T ell r s n₁ n₂ ∧
    n₁.Coprime (ell * r) ∧ n₂.Coprime (ell * s) ∧ Nat.ModEq ell n₁ n₂

private theorem square_primitive_pair_common_class {a : MediumAtom}
    {ell r s n₁ n₂ m : ℕ} (hres : ell.Coprime a.residue.natAbs)
    (h : squarePrimitivePair a ell r s n₁ n₂ m) :
    Nat.ModEq ell n₁ n₂ := by
  have hl : Int.ModEq (ell : ℤ) ((m : ℤ) * n₁) a.residue :=
    h.1.2.of_dvd (by exact_mod_cast dvd_mul_right ell r)
  have hr : Int.ModEq (ell : ℤ) ((m : ℤ) * n₂) a.residue :=
    h.2.2.of_dvd (by exact_mod_cast dvd_mul_right ell s)
  have ha : Int.gcd a.residue (ell : ℤ) = 1 := by
    simpa only [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm] using hres.gcd_eq_one
  have hg : Int.gcd ((m : ℤ) * n₁) (ell : ℤ) = 1 := by
    rw [← Int.gcd_emod ((m : ℤ) * n₁) ell, hl.eq, Int.gcd_emod, ha]
  have hm : m.Coprime ell :=
    (Nat.coprime_mul_iff_left.mp (by
      simpa only [Int.gcd, Int.natAbs_mul, Int.natAbs_natCast] using hg :
        (m * n₁).Coprime ell)).1
  have hprod : Nat.ModEq ell (m * n₁) (m * n₂) := by
    apply Int.natCast_modEq_iff.mp
    simpa only [Nat.cast_mul] using hl.trans hr.symm
  exact Nat.ModEq.cancel_left_of_coprime hm.symm.gcd_eq_one hprod

private theorem square_clean_crt_modulus {ell r s : ℕ} (hc : (ell * r).Coprime s) :
    (ell * r).gcd (ell * s) = ell ∧ (ell * r).lcm (ell * s) = ell * r * s := by
  have hrs : r.Coprime s := (Nat.coprime_mul_iff_left.mp hc).2
  constructor
  · rw [Nat.gcd_mul_left, hrs.gcd_eq_one, mul_one]
  · rw [Nat.lcm_mul_left, hrs.lcm_eq_mul, Nat.mul_assoc]

/-- On the clean set the two original congruences are exactly one
progression at the physical modulus. Its representative is the one
constructed by the existing CRT supplier. -/
theorem squarePrimitivePair_clean_iff_crt {a : MediumAtom} {T : ℝ}
    {ell r s n₁ n₂ m : ℕ} (hres : ell.Coprime a.residue.natAbs) :
    (squarePrimitivePair a ell r s n₁ n₂ m ∧ squareCleanMask T ell r s n₁ n₂) ↔
      (squareCRTActive T ell r s n₁ n₂ ∧
        Int.ModEq (ell * r * s : ℕ) (m : ℤ)
          (ComplexCRT.residue (ell * r) (ell * s) n₁ n₂ a.residue)) := by
  constructor
  · intro h
    have ⟨hg, hl⟩ := square_clean_crt_modulus h.2.1
    have hn : Nat.ModEq ell n₁ n₂ := square_primitive_pair_common_class hres h.1
    have hh : ComplexCRT.Compatible (ell * r) (ell * s) n₁ n₂ :=
      ⟨h.1.1.1, h.1.2.1, by simpa only [hg] using hn⟩
    refine ⟨⟨h.2, h.1.1.1, h.1.2.1, hn⟩, ?_⟩
    simpa only [hl] using ((ComplexCRT.residue_spec a.residue hh).2.2 (m : ℤ)).mp
      ⟨h.1.1.2, h.1.2.2⟩
  · intro h
    have ⟨hg, hl⟩ := square_clean_crt_modulus h.1.1.1
    have hh : ComplexCRT.Compatible (ell * r) (ell * s) n₁ n₂ :=
      ⟨h.1.2.1, h.1.2.2.1, by simpa only [hg] using h.1.2.2.2⟩
    have hcong := ((ComplexCRT.residue_spec a.residue hh).2.2 (m : ℤ)).mpr
      (by simpa only [hl] using h.2)
    exact ⟨⟨⟨h.1.2.1, hcong.1⟩, ⟨h.1.2.2.1, hcong.2⟩⟩, h.1.1⟩

/-- The clean active CRT rows on the same original q, d, r, s, n₁, n₂
carriers. The last argument is evaluated at the physical modulus and
the representative proved for that row. -/
def actualDyadicSquareCRTRows (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ)
    (T : ℝ) (f : ℕ → ℤ → ℂ) : ℂ :=
  ∑ q ∈ primitiveSmoothMajorantCarrier a, ∑ d ∈ dyadicCarrier j,
    ∑ r ∈ dyadicCarrier k, ∑ s ∈ dyadicCarrier k,
      ∑ n₁ ∈ a.alphaCarrier, ∑ n₂ ∈ a.alphaCarrier,
        if squareCRTActive T (q * d) r s n₁ n₂ then
          squareWeight a q d r s n₁ n₂ psi *
            f (q * d * r * s) (ComplexCRT.residue (q * d * r) (q * d * s) n₁ n₂ a.residue)
        else 0

/-- The actual clean restored sum is an exact sum of CRT progressions.
Nonzero original Lambda weights supply the primitive signed residue. -/
theorem actualDyadicSquareSum_clean_restored_eq_crt
    (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ) (T : ℝ)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a) :
    actualDyadicSquareSum a j k psi (fun ell r s n₁ n₂ m =>
      squarePrimitivePair a ell r s n₁ n₂ m ∧ squareCleanMask T ell r s n₁ n₂) =
      actualDyadicSquareCRTRows a j k psi T (fun L b =>
        ∑ m ∈ smoothMajorantCarrier a.V,
          if Int.ModEq (L : ℤ) (m : ℤ) b then (psi ((m : ℝ) / a.V) : ℂ) else 0) := by
  unfold actualDyadicSquareSum actualDyadicSquareCRTRows
  refine sum_congr rfl fun q hq => sum_congr rfl fun d _ =>
    sum_congr rfl fun r _ => sum_congr rfl fun s _ =>
    sum_congr rfl fun n₁ _ => sum_congr rfl fun n₂ _ => ?_
  by_cases hr : actualDispersionLambda a d r = 0
  · by_cases hcp : squareCRTActive T (q * d) r s n₁ n₂ <;>
      simp only [squareWeight, hr, hcp, if_true, if_false, mul_zero, zero_mul]
  have hqres : q.Coprime a.residue.natAbs := (mem_filter.mp hq).2
  have hdr : (d * r).Coprime a.residue.natAbs :=
    mediumAdmissible_literalLambda_coprime hAdm _ _ _ _ d r hr
  have hres : (q * d).Coprime a.residue.natAbs :=
    hqres.mul_left (hdr.of_dvd_left (dvd_mul_right d r))
  by_cases hh : squareCRTActive T (q * d) r s n₁ n₂
  · rw [if_pos hh]
    apply congrArg (squareWeight a q d r s n₁ n₂ psi * ·)
    refine sum_congr rfl fun m _ => ?_
    have he := squarePrimitivePair_clean_iff_crt
      (a := a) (T := T) (r := r) (s := s) (n₁ := n₁) (n₂ := n₂) (m := m) hres
    by_cases hm : Int.ModEq (q * d * r * s : ℕ) (m : ℤ)
        (ComplexCRT.residue (q * d * r) (q * d * s) n₁ n₂ a.residue)
    · simp only [if_pos (he.mpr ⟨hh, hm⟩), if_pos hm]
    · simp only [if_neg (fun h => hm (he.mp h).2), if_neg hm]
  · rw [if_neg hh]
    refine mul_eq_zero.mpr (Or.inr (sum_eq_zero ?_))
    intro m _
    exact if_neg (fun h => hh ((squarePrimitivePair_clean_iff_crt hres).mp h).1)

/-- One signed Fourier frequency of a CRT progression on the actual
Gevrey profile. Its physical modulus and signed residue are explicit. -/
def squareCRTMode (V : ℝ) (L : ℕ) (b h : ℤ) : ℂ :=
  if hL : 0 < L then
    letI : NeZero L := ⟨hL.ne'⟩
    ((V / (L : ℝ)) • (𝓕 GevreyCutoff.cutoffSchwartz) ((V / (L : ℝ)) * (h : ℝ))) *
      ZMod.stdAddChar ((h : ZMod L) * (b : ZMod L))
  else 0

/-- The common zero frequency at physical CRT modulus L. -/
def squareCRTZeroMode (V : ℝ) (L : ℕ) : ℂ :=
  (V / (L : ℝ)) • (𝓕 GevreyCutoff.cutoffSchwartz) 0

/-- The exact finite progression on the original smooth m carrier equals
the zero frequency plus the complete signed nonzero series. -/
theorem squareCRTProgression_eq_zero_add_nonzero {V : ℝ} (hV : 0 < V)
    {L : ℕ} (hL : 0 < L) (b : ℤ) :
    (∑ m ∈ smoothMajorantCarrier V,
        if Int.ModEq (L : ℤ) (m : ℤ) b then (GevreyCutoff.cutoff ((m : ℝ) / V) : ℂ) else 0) =
      squareCRTZeroMode V L + ∑' h : ℤ, if h = 0 then 0 else squareCRTMode V L b h := by
  let _ : NeZero L := ⟨hL.ne'⟩
  have hneg (x : ℝ) (hx : x < 0) : GevreyCutoff.cutoffSchwartz x = 0 := by
    by_contra hn
    have hf : GevreyCutoff.cutoff x ≠ 0 := by
      intro hh
      exact hn (by simp [GevreyCutoff.complexCutoff, hh])
    have hp := GevreyCutoff.cutoff_tsupport_subset (subset_tsupport _ hf)
    linarith [hp.1]
  have hcover (m : ℕ) (hm : GevreyCutoff.cutoffSchwartz ((m : ℝ) / V) ≠ 0) :
      m ∈ smoothMajorantCarrier V :=
    E1Finite.sameCutoffS2Carrier_support hV hm
  have hclass (m : ℕ) :
      (m : ZMod L) = (b : ZMod L) ↔ Int.ModEq (L : ℤ) (m : ℤ) b := by
    simpa only [Int.cast_natCast] using ZMod.intCast_eq_intCast_iff (m : ℤ) b L
  have heval (x : ℝ) : GevreyCutoff.cutoffSchwartz x = (GevreyCutoff.cutoff x : ℂ) := rfl
  have hfull :
      (∑ m ∈ smoothMajorantCarrier V,
        if Int.ModEq (L : ℤ) (m : ℤ) b then (GevreyCutoff.cutoff ((m : ℝ) / V) : ℂ) else 0) =
        ∑' h : ℤ, squareCRTMode V L b h := by
    simpa only [hclass, heval, squareCRTMode, dif_pos hL] using
      smoothProfile_progression_eq_tsum L (b : ZMod L) hV GevreyCutoff.cutoffSchwartz
        (smoothMajorantCarrier V) hneg hcover
  have hs : Summable (squareCRTMode V L b) := by
    apply Summable.of_norm
    simpa only [squareCRTMode, dif_pos hL] using
      smoothProfile_progressionFourier_norm_summable L (b : ZMod L) hV GevreyCutoff.cutoffSchwartz
  have h0 : squareCRTMode V L b 0 = squareCRTZeroMode V L := by
    simp [squareCRTMode, squareCRTZeroMode, hL]
  rw [hfull, Summable.tsum_eq_add_tsum_ite' (f := squareCRTMode V L b) 0 (hs.update 0 0), h0]

/-- The actual clean restored S3' on the common Gevrey carrier splits
into its physical zero and complete signed nonzero CRT frequencies. -/
theorem actualDyadicSquareSum_clean_restored_eq_zero_add_nonzero
    (a : MediumAtom) (j k : ℕ) (T : ℝ)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a) :
    actualDyadicSquareSum a j k GevreyCutoff.cutoff (fun ell r s n₁ n₂ m =>
      squarePrimitivePair a ell r s n₁ n₂ m ∧ squareCleanMask T ell r s n₁ n₂) =
      actualDyadicSquareCRTRows a j k GevreyCutoff.cutoff T (fun L _ => squareCRTZeroMode a.V L) +
      actualDyadicSquareCRTRows a j k GevreyCutoff.cutoff T (fun L b =>
        ∑' h : ℤ, if h = 0 then 0 else squareCRTMode a.V L b h) := by
  rw [actualDyadicSquareSum_clean_restored_eq_crt a j k GevreyCutoff.cutoff T hAdm]
  unfold actualDyadicSquareCRTRows
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun q hq => sum_congr rfl fun d hd =>
    sum_congr rfl fun r hr => sum_congr rfl fun s hs =>
    sum_congr rfl fun n₁ _ => sum_congr rfl fun n₂ _ => ?_
  by_cases hact : squareCRTActive T (q * d) r s n₁ n₂
  · simp only [if_pos hact]
    have hV : 0 < a.V := zero_lt_one.trans_le hAdm.2.1
    have hqpos := smoothMajorantCarrier_pos hAdm.2.2.1 (mem_filter.mp hq).1
    have hL := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hqpos (dyadicCarrier_pos hd))
      (dyadicCarrier_pos hr)) (dyadicCarrier_pos hs)
    rw [squareCRTProgression_eq_zero_add_nonzero hV hL, mul_add]
  · simp only [if_neg hact, add_zero]

end
end ImbalancedChen.Part3.M001

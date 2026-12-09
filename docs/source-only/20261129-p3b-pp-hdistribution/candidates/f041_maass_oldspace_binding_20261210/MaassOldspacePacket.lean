import ImbalancedChen.Part3ActualMaassPacketApplication
import ImbalancedChen.P3BM001ActualSquareE2W4B15OppositeMaassTrace
import ImbalancedChen.Part3ActualImaginaryKNonzero
import ImbalancedChen.Part3ActualGeneralKRightEndpoint
import ImbalancedChen.Part3ComplexOrderKQCalculus
import Batteries.Tactic.OpenPrivate

/-! SOURCE-ONLY candidate. One actual fixed-eigenvalue oldspace block.
Baseline b27ed200a7596b066659a02d90c776f38e3c4f1a.
Not compiled; not imported by any accepted root.
The common nonzero probe is constructed inside the candidate;
its Lean acceptance is pending.
The classical oldspace decomposition and signed low-level ABL relation
are the original registered inputs, not new spectral assumptions.
No aggregate hABL energy is assumed.
At the literal cusp 1 (s_cusp=1), ABL arXiv:2005.13915v1,
Lemma 3.1 proof, (3.5)-(3.6): d1=1,d2=d,P1=1,P2=d*ell,
so P2/d2=ell for ALL dilations of a fixed newform of level ell.
The transformed newform g depends only on that newform and ell, not d.
For gcd(A,z)=1 and gcd(A,n)=1, the local ABL factor K=1 and
lambda_g(A) is common within this single-newform block. The dilation
normalization is frequency independent and cancels in the row relation.
Do not apply this to an arbitrary entire Laplace eigenspace containing
different newforms. The actual newform block partition and low-level
Hecke relation remain registered classical input. Consequently the exact
packet identity follows by linearity alone: no norm, coefficient-size,
or divisor-count premise for dilations. Retain the original weaker
consumer loss d(z)^3 and uniform K=1, not a changed target.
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

/-- A real nonnegative tent on a sufficiently high compact interval has
strictly positive probe real part for either branch of the actual Maass
order. No independent nonvanishing or completeness input is introduced.
Source-only until the candidate is compiled. -/
private theorem exists_actual_maass_nonzero_probe (lambda : ℝ) :
    ∃ ψ : ℝ → ℂ, Continuous ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Ioi (0 : ℝ) ∧
      orderProbe 1 ψ (maassOrderAt lambda) ≠ 0 := by
  let ν := maassOrderAt lambda
  have hTail : ∃ Q : ℝ, ∀ q : ℝ, Q ≤ q →
      0 < (ComplexOrderKBridgeSourceOnly.complexOrderK ν q).re := by
    by_cases h : 1 / 4 ≤ lambda
    · have hh := ImaginaryRadialCanonicalKSelection20261026b.actual_imaginary_orderK_eventually_re_pos
        (Real.sqrt (lambda - 1 / 4))
      obtain ⟨Q, hQ⟩ := Filter.eventually_atTop.mp hh
      exact ⟨Q, fun q hq => by simpa only [ν, maassOrderAt, if_pos h] using hQ q hq⟩
    · refine ⟨1, fun q hq => ?_⟩
      have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
      have hh := ComplexOrderKBridgeSourceOnly.radialK_real_re_pos
        (Real.sqrt (1 / 4 - lambda)) (Real.log q)
      simpa only [ComplexOrderKBridgeSourceOnly.radialK, Real.exp_log hq0,
        ν, maassOrderAt, if_neg h] using hh
  obtain ⟨Q, hQ⟩ := hTail
  let a : ℝ := max 1 (Q / (2 * Real.pi)) + 1
  let c : ℝ := a + 1
  let b : ℝ := a + 2
  have ha : 0 < a := by
    dsimp [a]
    have hh : (1 : ℝ) ≤ max 1 (Q / (2 * Real.pi)) := le_max_left _ _
    linarith
  let T (y : ℝ) := max 0 (1 - |y - c|)
  let ψ (y : ℝ) : ℂ := (T y : ℂ)
  have hT : Continuous T := by dsimp [T]; fun_prop
  have hψ : Continuous ψ := Complex.continuous_ofReal.comp hT
  have hZero (y : ℝ) (hy : y ∉ Icc a b) : T y = 0 := by
    have hdist : 1 ≤ |y-c| := by
      rw [Set.mem_Icc, not_and_or] at hy
      rcases hy with h | h
      · rw [abs_of_nonpos (by dsimp [c]; linarith)]
        dsimp [c]; linarith
      · rw [abs_of_nonneg (by dsimp [b] at h; dsimp [c]; linarith)]
        dsimp [b] at h
        dsimp [c]; linarith
    exact max_eq_left (sub_nonpos.mpr hdist)
  have hSupp : Function.support ψ ⊆ Icc a b := by
    intro y hy
    by_contra hn
    exact hy (by simp [ψ, hZero y hn])
  have hTS : tsupport ψ ⊆ Icc a b :=
    closure_minimal hSupp isClosed_Icc
  have hc : HasCompactSupport ψ := isCompact_Icc.of_isClosed_subset isClosed_closure hTS
  have hp : tsupport ψ ⊆ Ioi (0 : ℝ) :=
    hTS.trans (fun y hy => ha.trans_le hy.1)
  have hRad (y : ℝ) (hy : a ≤ y) : 0 < (orderRadial 1 ν y).re := by
    have hy0 : 0 < y := ha.trans_le hy
    have hpi : 0 < 2 * Real.pi := by positivity
    have hdiv : Q / (2 * Real.pi) ≤ y := by
      have hh := le_max_right (1 : ℝ) (Q / (2 * Real.pi))
      dsimp [a] at hy
      linarith
    have harg : Q ≤ 2 * Real.pi * y := by
      simpa only [mul_comm] using (div_le_iff₀ hpi).mp hdiv
    have hpos := hQ (2 * Real.pi * y) harg
    unfold orderRadial
    simp only [Int.cast_one, abs_one, mul_one, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, mul_zero,
      sub_zero, add_zero]
    exact mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hy0)) hpos
  let F (y : ℝ) : ℂ :=
    ((y⁻¹)^2 : ℝ) • (star (ψ y) * orderRadial 1 ν y)
  have hRadCont : ContinuousOn (orderRadial 1 ν) (Ioi (0 : ℝ)) := by
    intro y hy
    have hy0 : 0 < y := hy
    have hK := (ComplexOrderKQCalculus.complexOrderK_hasDerivAt_q ν
      (show 0 < 2 * Real.pi * y by positivity)).continuousAt
    have harg : ContinuousAt (fun t : ℝ => 2 * Real.pi * t) y := by fun_prop
    have hprod := (show ContinuousAt (fun t : ℝ => 2 * (Real.sqrt t : ℂ)) y by fun_prop).mul
      (hK.comp harg)
    simpa only [orderRadial, Int.cast_one, abs_one, mul_one, Function.comp_def] using
      hprod.continuousWithinAt
  have hFCont : ContinuousOn F (Ioi (0 : ℝ)) := by
    intro y hy
    have hy0 : 0 < y := hy
    have hInv : ContinuousAt (fun t : ℝ => (t⁻¹)^2) y :=
      (continuousAt_id.inv₀ hy0.ne').pow 2
    have hStar : ContinuousAt (fun t => star (ψ t)) y :=
      continuous_star.continuousAt.comp hψ.continuousAt
    exact hInv.continuousWithinAt.smul (hStar.continuousWithinAt.mul (hRadCont y hy))
  have hIntC : IntegrableOn F (Icc a b) :=
    (hFCont.mono (fun y hy => ha.trans_le hy.1)).integrableOn_compact isCompact_Icc
  have hInd : (Icc a b).indicator F = F := by
    funext y
    by_cases hy : y ∈ Icc a b
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy]
      simp [F, ψ, hZero y hy]
  have hInt : Integrable F := by
    rw [← hInd]
    exact (integrable_indicator_iff measurableSet_Icc).mpr hIntC
  have hRe (y : ℝ) : (F y).re = (y⁻¹)^2 * T y * (orderRadial 1 ν y).re := by
    simp [F, ψ, Complex.real_smul, Complex.mul_re, mul_assoc]
  have hNonneg : ∀ y : ℝ, 0 ≤ (F y).re := by
    intro y
    rw [hRe]
    by_cases hy : y ∈ Icc a b
    · exact mul_nonneg (mul_nonneg (sq_nonneg _) (le_max_left _ _)) (hRad y hy.1).le
    · simp [hZero y hy]
  have hPositive (y : ℝ) (hy : y ∈ Ioo a b) : 0 < (F y).re := by
    rw [hRe]
    have hy0 : 0 < y := ha.trans hy.1
    have hdist : |y-c| < 1 := by
      apply abs_lt.mpr
      dsimp [c]
      have h1 := hy.1
      have h2 := hy.2
      dsimp [b] at h2
      constructor <;> linarith
    have hTpos : 0 < T y := lt_of_lt_of_le (sub_pos.mpr hdist) (le_max_right _ _)
    exact mul_pos (mul_pos (sq_pos_of_ne_zero (inv_ne_zero hy0.ne')) hTpos) (hRad y hy.1.le)
  have hSubset : Ioo a b ⊆ Function.support (fun y => (F y).re) ∩ Ioi (0 : ℝ) := by
    intro y hy
    exact ⟨(hPositive y hy).ne', ha.trans hy.1⟩
  have hab : a < b := by dsimp [b]; linarith
  have hMass : 0 < volume (Function.support (fun y => (F y).re) ∩ Ioi (0 : ℝ)) := by
    apply lt_of_lt_of_le ?_ (measure_mono hSubset)
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hIntO : IntegrableOn F (Ioi (0 : ℝ)) := hInt.integrableOn
  have hRealPos : 0 < ∫ y in Ioi (0 : ℝ), (F y).re :=
    (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall hNonneg) hIntO.re).mpr hMass
  have hP : 0 < (orderProbe 1 ψ ν).re := by
    change 0 < (∫ y in Ioi (0 : ℝ), F y).re
    rw [← integral_re hIntO]
    exact hRealPos
  refine ⟨ψ, hψ, hc, hp, ?_⟩
  intro hz
  change orderProbe 1 ψ ν = 0 at hz
  rw [hz] at hP
  simp at hP

/-- Literal original cusp-one packet on the SAME quotient L² oldspace.
The Poincare inner product transports the Fourier rows of the supplied
actual representatives; no pointwise L² evaluation or independent row
identification is postulated. The output is the local block inequality,
before summation with the common eigenvalue's regular/exceptional weight. -/
theorem actual_maass_oldspace_packet_le
    (z : ℕ) [NeZero z] {ι τ : Type*} [Fintype ι] [Fintype τ]
    (S : Submodule ℂ (QuotientL2 z))
    (e : OrthonormalBasis ι ℂ S) (f : τ → S)
    (ξ : ι → τ → ℂ) (hExpand : ∀ i, e i = ∑ d, ξ i d • f d)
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
    (s : ℤ) (hs : s = 1 ∨ s = -1)
    (A : ℕ) (hA : 0 < A)
    (lam : ℂ)
    (hLam : ‖lam‖ ≤ (A.divisors.card : ℝ) * (A : ℝ) ^ (7/64 : ℝ))
    (hABL : ∀ d (n : ℕ), 0 < n → n.Coprime A →
      RD d (s * (A : ℤ) * (n : ℤ)) =
        lam * P3Period64NativeReconstructionSourceOnly.e
          ((s : ℝ) * ((A : ℝ) - 1) * (n : ℝ) / z) *
          RD d (s * (n : ℤ)))
    (J : Finset ℕ) (b : ℕ → ℂ)
    (hJ : ∀ n ∈ J, 0 < n ∧ n.Coprime A) :
    (∑ i, ‖∑ n ∈ J, b n * dephase s A z n *
        RE i (s * (A : ℤ) * (n : ℤ))‖ ^ 2) ≤
      ((z.divisors.card : ℝ) ^ 3 * (A.divisors.card : ℝ) ^ 2 *
        (A : ℝ) ^ (7/32 : ℝ)) *
      (∑ i, ‖∑ n ∈ J, b n * dephase s 1 z n *
        RE i (s * (n : ℤ))‖ ^ 2) := by
  classical
  obtain ⟨ψ, hψ, hc, hp, hProbe⟩ := exists_actual_maass_nonzero_probe lambda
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
  have hRemove (d : τ) : L A hA (f d) = lam * L 1 hOne (f d) := by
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
      _ = lam * (b n * (dephase s A z n *
          P3Period64NativeReconstructionSourceOnly.e
            ((s : ℝ) * ((A : ℝ) - 1) * (n : ℝ) / z)) * RD d (s * (n : ℤ))) := by ring
      _ = _ := by rw [hPhase]
  have hExact (i : ι) : L A hA (e i) = lam * L 1 hOne (e i) := by
    rw [hExpand i]
    simp only [map_sum, map_smul, smul_eq_mul, hRemove]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  let Λ := (A.divisors.card : ℝ) * (A : ℝ) ^ (7/64 : ℝ)
  have hPower : Λ ^ 2 = (A.divisors.card : ℝ) ^ 2 *
      (A : ℝ) ^ (7/32 : ℝ) := by
    dsimp [Λ]
    rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg A)]
    congr 1
    norm_num
  have hDiv : 1 ≤ z.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, NeZero.ne z⟩⟩
  have hDivR : (1 : ℝ) ≤ z.divisors.card := by exact_mod_cast hDiv
  have hLoss : Λ ^ 2 ≤
      (z.divisors.card : ℝ) ^ 3 * (A.divisors.card : ℝ) ^ 2 *
        (A : ℝ) ^ (7/32 : ℝ) := by
    rw [hPower]
    have hh : (1 : ℝ) ≤ (z.divisors.card : ℝ) ^ 3 := by
      exact one_le_pow₀ hDivR
    calc
      _ = 1 * (A.divisors.card : ℝ) ^ 2 * (A : ℝ) ^ (7/32 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hScale : ‖lam‖ ^ 2 ≤
      (z.divisors.card : ℝ) ^ 3 * (A.divisors.card : ℝ) ^ 2 *
        (A : ℝ) ^ (7/32 : ℝ) :=
    (pow_le_pow_left₀ (norm_nonneg _) hLam 2).trans hLoss
  have hFinal :
      (∑ i, ‖L A hA (e i)‖ ^ 2) ≤
        ((z.divisors.card : ℝ) ^ 3 * (A.divisors.card : ℝ) ^ 2 *
          (A : ℝ) ^ (7/32 : ℝ)) * ∑ i, ‖L 1 hOne (e i)‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [hExact i, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right hScale (sq_nonneg _)
  simp only [hEvalE, w, ind, Nat.cast_one, mul_one] at hFinal
  exact hFinal

#print axioms actual_maass_oldspace_packet_le

/-- Aggregate the actual fixed-eigenvalue packet comparison over an exact
partition of the SAME selected quotient labels. The classical oldspace
decomposition supplies idx, lambda agreement, normalized dilations and
expansion. No relative-energy bound, summability, or independent row
identification is assumed. The weights may be any nonnegative function of
the common eigenvalue; both original S03 and S04 use precisely this form.

S03: I is the original regular subtype, weight l is zero outside the
height cut and otherwise ofReal (1 / cosh (pi * sqrt(l-1/4))).
S04: I is the original exceptional subtype, weight l is ofReal (W ^ tau l).
For S04 finite I, unfold tsum_fintype and ofReal_sum_of_nonneg, then use
ofReal_le_ofReal_iff with the nonnegative right side. No W>0 is required.

These are exact consumer instantiations, not a new external input.
The present declaration is SOURCE-ONLY and does not yet construct the
classical block data or the two original field values. -/
theorem actual_maass_weighted_oldspace_packet_le
    (z : ℕ) [NeZero z] {I B : Type*}
    {iota dil : B → Type*} [∀ k, Fintype (iota k)] [∀ k, Fintype (dil k)]
    (idx : (Σ k, iota k) ≃ I)
    (lambda : I → ℝ) (lambdaBlock : B → ℝ)
    (hLambda : ∀ k i, lambda (idx ⟨k,i⟩) = lambdaBlock k)
    (S : B → Submodule ℂ (QuotientL2 z))
    (e : ∀ k, OrthonormalBasis (iota k) ℂ (S k))
    (f : ∀ k, dil k → S k)
    (ξ : ∀ k, iota k → dil k → ℂ)
    (hExpand : ∀ k i, e k i = ∑ d, ξ k i d • f k d)
    (U : I → Gamma0OrbitSpace z → ℂ)
    (F : ∀ k, dil k → Gamma0OrbitSpace z → ℂ)
    (hU : ∀ i, MemLp (U i) 2 (carrierPushforward z))
    (hF : ∀ k d, MemLp (F k d) 2 (carrierPushforward z))
    (hE : ∀ k i, (e k i : QuotientL2 z) =
      (hU (idx ⟨k,i⟩)).toLp (U (idx ⟨k,i⟩)))
    (hD : ∀ k d, (f k d : QuotientL2 z) = (hF k d).toLp (F k d))
    (R : Bool → I → ℤ → ℂ) (RD : ∀ k, dil k → ℤ → ℂ)
    (hRows : ∀ i one m, m ≠ 0 → ∀ y : ℝ, 0 < y →
      frameFourier z (NeZero.pos z) (originalFrame one) (U i) m y =
        orderRadial m (maassOrderAt (lambda i)) y * R one i m)
    (hRowD : ∀ k d m, m ≠ 0 → ∀ y : ℝ, 0 < y →
      frameFourier z (NeZero.pos z) (originalFrame true) (F k d) m y =
        orderRadial m (maassOrderAt (lambdaBlock k)) y * RD k d m)
    (s : ℤ) (hs : s = 1 ∨ s = -1)
    (A : ℕ) (hA : 0 < A) (hAz : A.Coprime z)
    (lam : B → ℂ)
    (hLam : ∀ k, ‖lam k‖ ≤ (A.divisors.card : ℝ) * (A : ℝ) ^ (7/64 : ℝ))
    (hABL : A.Coprime z → ∀ k d (n : ℕ), 0 < n → n.Coprime A →
      RD k d (s * (A : ℤ) * (n : ℤ)) =
        lam k * P3Period64NativeReconstructionSourceOnly.e
          ((s : ℝ) * ((A : ℝ) - 1) * (n : ℝ) / z) *
          RD k d (s * (n : ℤ)))
    (J : Finset ℕ) (b : ℕ → ℂ)
    (hJ : ∀ n ∈ J, 0 < n ∧ n.Coprime A)
    (weight : ℝ → ℝ≥0∞) :
    (∑' i : I, weight (lambda i) * ENNReal.ofReal
      (‖∑ n ∈ J, b n * dephase s A z n *
        R true i (s * (A : ℤ) * (n : ℤ))‖ ^ 2)) ≤
      ENNReal.ofReal ((z.divisors.card : ℝ) ^ 3 *
        (A.divisors.card : ℝ) ^ 2 * (A : ℝ) ^ (7/32 : ℝ)) *
      (∑' i : I, weight (lambda i) * ENNReal.ofReal
        (‖∑ n ∈ J, b n * dephase s 1 z n *
          R true i (s * (n : ℤ))‖ ^ 2)) := by
  classical
  let C : ℝ := (z.divisors.card : ℝ) ^ 3 *
    (A.divisors.card : ℝ) ^ 2 * (A : ℝ) ^ (7/32 : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let P (a : ℕ) (i : I) : ℝ := ‖∑ n ∈ J, b n * dephase s a z n *
      R true i (s * (a : ℤ) * (n : ℤ))‖ ^ 2
  have hP (a : ℕ) (i : I) : 0 ≤ P a i := sq_nonneg _
  have hBlock (k : B) :
      (∑ i, P A (idx ⟨k,i⟩)) ≤ C * ∑ i, P 1 (idx ⟨k,i⟩) := by
    have hRowE (i : iota k) (m : ℤ) (hm : m ≠ 0) (y : ℝ) (hy : 0 < y) :
        frameFourier z (NeZero.pos z) (originalFrame true) (U (idx ⟨k,i⟩)) m y =
          orderRadial m (maassOrderAt (lambdaBlock k)) y * R true (idx ⟨k,i⟩) m := by
      rw [← hLambda k i]
      exact hRows (idx ⟨k,i⟩) true m hm y hy
    have h := actual_maass_oldspace_packet_le z (S k) (e k) (f k)
      (ξ k) (hExpand k)
      (lambdaBlock k) (fun i => U (idx ⟨k,i⟩)) (F k)
      (fun i => hU (idx ⟨k,i⟩)) (hF k) (hE k) (hD k)
      (fun i => R true (idx ⟨k,i⟩)) (RD k) hRowE (hRowD k)
      s hs A hA (lam k) (hLam k) (hABL hAz k) J b hJ
    simpa only [P, C, Nat.cast_one, mul_one] using h
  have hBlockENN (k : B) :
      (∑ i, ENNReal.ofReal (P A (idx ⟨k,i⟩))) ≤
        ENNReal.ofReal C * (∑ i, ENNReal.ofReal (P 1 (idx ⟨k,i⟩))) := by
    have h := ENNReal.ofReal_le_ofReal (hBlock k)
    rw [ENNReal.ofReal_mul hC,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hP A (idx ⟨k,i⟩)),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hP 1 (idx ⟨k,i⟩))] at h
    exact h
  let E (a : ℕ) (k : B) : ℝ≥0∞ :=
    weight (lambdaBlock k) * ∑ i, ENNReal.ofReal (P a (idx ⟨k,i⟩))
  have hSum (a : ℕ) :
      (∑' i : I, weight (lambda i) * ENNReal.ofReal (P a i)) = ∑' k : B, E a k := by
    calc
      _ = ∑' p : Σ k, iota k, weight (lambda (idx p)) *
          ENNReal.ofReal (P a (idx p)) := (idx.tsum_eq _).symm
      _ = ∑' k : B, ∑' i : iota k, weight (lambda (idx ⟨k,i⟩)) *
          ENNReal.ofReal (P a (idx ⟨k,i⟩)) := ENNReal.tsum_sigma' _
      _ = ∑' k : B, E a k := by
        apply tsum_congr
        intro k
        simp only [hLambda, ENNReal.tsum_mul_left, tsum_fintype, E]
  have hWeighted (k : B) : E A k ≤ ENNReal.ofReal C * E 1 k := by
    dsimp only [E]
    calc
      _ ≤ weight (lambdaBlock k) * (ENNReal.ofReal C *
          ∑ i, ENNReal.ofReal (P 1 (idx ⟨k,i⟩))) :=
        mul_le_mul_left' (hBlockENN k) _
      _ = _ := by ac_rfl
  have hAll : (∑' k : B, E A k) ≤ ENNReal.ofReal C * ∑' k : B, E 1 k := by
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hWeighted
  have h := hAll
  rw [← hSum A, ← hSum 1] at h
  simpa only [P, C, Nat.cast_one, mul_one] using h

#print axioms actual_maass_weighted_oldspace_packet_le


end
end ImbalancedChen.Part3.M001.F041MaassOldspaceCandidate20261210

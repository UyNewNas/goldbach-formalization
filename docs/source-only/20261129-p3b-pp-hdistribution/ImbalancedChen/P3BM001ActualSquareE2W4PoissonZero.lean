import ImbalancedChen.P3BM001ActualSquareE2W4BetaPoisson
import ImbalancedChen.P3BM001ActualSquareE2W4PacketMass
import ImbalancedChen.Part3ActualLargeGCDBetaMass
import ImbalancedChen.Part3SmoothReciprocalWeil
import ImbalancedChen.P3BM001ResidueSubpower

/-! F041, zero Poisson frequency in the actual reciprocal kernel.
The physical smoothing, signed beta and level mask are unchanged. -/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset CommonSmoothCutoff OriginalSmoothPoissonTail
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry (completeKloosterman completeKloosterman_eq)
open scoped BigOperators FourierTransform SchwartzMap

/-- The residue/level coprimality condition needed by the classical
inputs follows from the two actual rough labels, before taking norms. -/
theorem f041ActualBeta_eq_zero_of_not_level_coprime
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (q : F041BetaKey)
    (hq : ¬ a.residue.natAbs.Coprime q.2) :
    f041ActualBeta a k S i y p₁ t H p q = 0 := by
  unfold f041ActualBeta
  apply sum_eq_zero
  intro v hv
  have hkey : f041BetaKey H v = q := (mem_filter.mp hv).2
  have hlevel : v.2.1.1 * v.1.1 = q.2 := congrArg Prod.snd hkey
  by_cases hc : v.1.1.Coprime a.residue.natAbs
  · have hn : ¬ v.2.1.1.Coprime a.residue.natAbs := by
      intro hc'
      apply hq
      rw [← hlevel]
      exact Nat.coprime_mul_iff_right.mpr ⟨hc'.symm, hc.symm⟩
    simp [f041BetaWeight, f041W4LabelWeight, hn]
  · simp [f041BetaWeight, f041W4LabelWeight, hc]

/-- The zero frequency of the literal W4 Poisson kernel. -/
def f041BetaPoissonZeroKernel (a : MediumAtom) (p : F041W4Block) (q : F041BetaKey) : ℂ :=
  ∑ c ∈ smoothMajorantCarrier ((2 : ℝ)^p.2.1),
    if q.2.Coprime c then
      (scaledDyadicCutoff ((2 : ℝ)^p.2.1) c : ℂ) *
        frequency ((2 : ℝ)^p.1) c a.residue q.1 (q.2 : ℤ) 0
    else 0

theorem f041BetaKernel_eq_zero_add_nonzeroPoisson
    (a : MediumAtom) (p : F041W4Block) (q : F041BetaKey) :
    f041BetaKernel a dyadicCutoff p q = f041BetaPoissonZeroKernel a p q +
      ∑ c ∈ smoothMajorantCarrier ((2 : ℝ)^p.2.1),
        if q.2.Coprime c then
          (scaledDyadicCutoff ((2 : ℝ)^p.2.1) c : ℂ) *
            ∑' m : ℤ, if m = 0 then 0 else
              frequency ((2 : ℝ)^p.1) c a.residue q.1 (q.2 : ℤ) m
        else 0 := by
  rw [f041BetaKernel_eq_poisson, f041BetaPoissonZeroKernel, ← sum_add_distrib]
  apply sum_congr rfl
  intro c hc
  let : NeZero c := ⟨(smoothMajorantCarrier_pos (one_le_pow₀ (by norm_num)) hc).ne'⟩
  by_cases hz : q.2.Coprime c
  · have hUnit : IsUnit ((q.2 : ℤ) : ZMod c) := by
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime q.2 c).mpr hz
    have hs := (Physical.completed_summable_norm (c := c)
      (show 0 < (2 : ℝ)^p.1 by positivity) a.residue q.1 (q.2 : ℤ) hUnit).of_norm
    simp only [if_pos hz]
    rw [hs.tsum_eq_add_tsum_ite 0, mul_add]
  · simp [hz]

private theorem zero_frequency_norm_le_gcd (D : ℝ) (hD : 0 ≤ D)
    (c : ℕ) [NeZero c] (a y z : ℤ) :
    ‖frequency D c a y z 0‖ ≤
      (D / (c : ℝ)) * ‖(𝓕 dyadicCutoffSchwartz) 0‖ * (c.gcd (a * y).natAbs : ℝ) := by
  have hK : kloosterman c 0 (a * y) = completeKloosterman c 0 (a * y) := by
    rw [Physical.kloosterman_eq_zmod, completeKloosterman_eq]
    simp
  rw [frequency, zero_mul, Int.cast_zero, mul_zero, hK, norm_mul, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (div_nonneg hD (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (completeKloosterman_zero_left_norm_le_gcd c (a * y))
    (mul_nonneg (div_nonneg hD (Nat.cast_nonneg _)) (norm_nonneg _))

/-- The actual zero kernel pays the Ramanujan average on the original
dyadic modulus carrier. The divisor count uses the signed residue product. -/
theorem f041BetaPoissonZeroKernel_norm_le
    (a : MediumAtom) (p : F041W4Block) (q : F041BetaKey)
    (h : a.residue * q.1 ≠ 0) :
    ‖f041BetaPoissonZeroKernel a p q‖ ≤
      5 * (2 : ℝ)^p.1 * ‖(𝓕 dyadicCutoffSchwartz) 0‖ *
        ((a.residue * q.1).natAbs.divisors.card : ℝ) := by
  let C := (2 : ℝ)^p.2.1
  let D := (2 : ℝ)^p.1
  let M := ‖(𝓕 dyadicCutoffSchwartz) 0‖
  let A := (a.residue * q.1).natAbs
  let R := Nat.floor (5 * C / 2)
  have hA : A ≠ 0 := Int.natAbs_ne_zero.mpr h
  have hC : 0 < C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hM : 0 ≤ M := norm_nonneg _
  have hFactor : 0 ≤ 2 * D * M / C := by positivity
  have hCarrier : smoothMajorantCarrier C ⊆ Ioc 0 R := by
    intro c hc
    have hpos := smoothMajorantCarrier_pos (one_le_pow₀ (by norm_num)) hc
    exact mem_Ioc.mpr ⟨hpos, (mem_Icc.mp hc).2⟩
  have hGCD :
      (∑ c ∈ smoothMajorantCarrier C, (c.gcd A : ℝ)) ≤ (R : ℝ) * A.divisors.card := by
    calc
      _ ≤ ∑ c ∈ Ioc 0 R, (c.gcd A : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hCarrier (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ _ := by
        have hg := ActualLargeGCDBetaMass.sum_gcd_le hA R
        simp_rw [Nat.gcd_comm A] at hg
        exact_mod_cast hg
  change ‖∑ c ∈ smoothMajorantCarrier C,
    if q.2.Coprime c then (scaledDyadicCutoff C c : ℂ) *
      frequency D c a.residue q.1 (q.2 : ℤ) 0 else 0‖ ≤ 5 * D * M * A.divisors.card
  calc
    _ ≤ ∑ c ∈ smoothMajorantCarrier C,
        ‖if q.2.Coprime c then (scaledDyadicCutoff C c : ℂ) *
          frequency D c a.residue q.1 (q.2 : ℤ) 0 else 0‖ := norm_sum_le _ _
    _ ≤ ∑ c ∈ smoothMajorantCarrier C, (2 * D * M / C) * (c.gcd A : ℝ) := by
      apply sum_le_sum
      intro c hc
      have hcpos := (mem_Ioc.mp (hCarrier hc)).1
      let : NeZero c := ⟨hcpos.ne'⟩
      have hLo : C / 2 ≤ (c : ℝ) := Nat.ceil_le.mp (mem_Icc.mp hc).1
      have hRatio : D / (c : ℝ) ≤ 2 * D / C := by
        apply (div_le_div_iff₀ (by exact_mod_cast hcpos) hC).mpr
        nlinarith only [mul_nonneg hD (show 0 ≤ 2 * (c : ℝ) - C by linarith)]
      split_ifs
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (scaledDyadicCutoff_nonneg C c)]
        calc
          _ ≤ 1 * ‖frequency D c a.residue q.1 (q.2 : ℤ) 0‖ :=
            mul_le_mul_of_nonneg_right (scaledDyadicCutoff_le_one C c) (norm_nonneg _)
          _ ≤ (2 * D / C) * M * (c.gcd A : ℝ) := by
            rw [one_mul]
            exact (zero_frequency_norm_le_gcd D hD c a.residue q.1 (q.2 : ℤ)).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRatio hM) (Nat.cast_nonneg _))
          _ = _ := by ring
      · simpa only [norm_zero] using mul_nonneg hFactor (Nat.cast_nonneg (c.gcd A))
    _ = (2 * D * M / C) * ∑ c ∈ smoothMajorantCarrier C, (c.gcd A : ℝ) := (mul_sum _ _ _).symm
    _ ≤ (2 * D * M / C) * ((R : ℝ) * A.divisors.card) := mul_le_mul_of_nonneg_left hGCD hFactor
    _ ≤ (2 * D * M / C) * ((5 * C / 2) * A.divisors.card) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (Nat.cast_nonneg _)) hFactor
    _ = _ := by field_simp

private theorem signedDyadicBetaCarrier_card_le
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (H : ℝ) (p : F041W4Block) (Y Z : ℝ) (negative : Bool) (hY : 0 ≤ Y) (hZ : 1 ≤ Z) :
    ((f041SignedDyadicBetaCarrier a k S i y H p Y Z negative).card : ℝ) ≤ 4 * Y * Z := by
  let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negative
  let R := Icc 1 (Nat.floor (2 * Y)) ×ˢ Icc 1 (Nat.floor (2 * Z))
  let f : F041BetaKey → ℕ × ℕ := fun q => (q.1.natAbs, q.2)
  have hInfo (q : F041BetaKey) (hq : q ∈ T) :
      q.1 ≠ 0 ∧ (if negative then q.1 < 0 else 0 < q.1) ∧
        (q.1.natAbs : ℝ) < 2 * Y ∧ Z ≤ (q.2 : ℝ) ∧ (q.2 : ℝ) < 2 * Z :=
    let h := (mem_filter.mp hq).2
    ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  have hMap : Set.MapsTo f (↑T) (↑R) := by
    intro q hq
    obtain ⟨hn, _, hYhi, hZlo, hZhi⟩ := hInfo q hq
    exact mem_product.mpr
      ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hn), Nat.le_floor hYhi.le⟩,
        mem_Icc.mpr ⟨by exact_mod_cast hZ.trans hZlo, Nat.le_floor hZhi.le⟩⟩
  have hInj : Set.InjOn f (↑T) := by
    intro q hq r hr heq
    have hAbs : q.1.natAbs = r.1.natAbs := congrArg Prod.fst heq
    refine Prod.ext ?_ (congrArg (fun u : ℕ × ℕ => u.2) heq)
    have hqSign := (hInfo q hq).2.1
    have hrSign := (hInfo r hr).2.1
    cases negative
    · exact (Int.natAbs_inj_of_nonneg_of_nonneg hqSign.le hrSign.le).mp hAbs
    · exact (Int.natAbs_inj_of_nonpos_of_nonpos hqSign.le hrSign.le).mp hAbs
  calc
    _ ≤ (R.card : ℝ) := by exact_mod_cast card_le_card_of_injOn f hMap hInj
    _ = (Nat.floor (2 * Y) : ℝ) * (Nat.floor (2 * Z) : ℝ) := by
      simp [R, Nat.card_Icc, Nat.cast_mul]
    _ ≤ (2 * Y) * (2 * Z) :=
      mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
        (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

/-- The square of the actual zero-frequency contribution has the source
factor D²YZ times the same aggregate beta square mass. A supplied uniform
divisor factor is kept explicitly. -/
theorem f041ActualBeta_zeroPoisson_sq_le
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negative : Bool)
    (ha : a.residue ≠ 0) (hY : 0 ≤ Y) (hZ : 1 ≤ Z) (G : ℝ) (hG : 0 ≤ G)
    (hDiv : ∀ q ∈ f041SignedDyadicBetaCarrier a k S i y H p Y Z negative,
      ((a.residue * q.1).natAbs.divisors.card : ℝ) ≤ G) :
    let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negative
    let β := f041ActualBeta a k S i y p₁ t H p
    ‖∑ q ∈ T, β q * f041BetaPoissonZeroKernel a p q‖ ^ 2 ≤
      (10 * ‖(𝓕 dyadicCutoffSchwartz) 0‖ * G) ^ 2 *
        ((2 : ℝ)^p.1)^2 * Y * Z * ∑ q ∈ T, ‖β q‖^2 := by
  intro T β
  let K := 5 * (2 : ℝ)^p.1 * ‖(𝓕 dyadicCutoffSchwartz) 0‖ * G
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hP (q : F041BetaKey) (hq : q ∈ T) : ‖f041BetaPoissonZeroKernel a p q‖ ≤ K := by
    have hn := (mem_filter.mp hq).2.1
    exact (f041BetaPoissonZeroKernel_norm_le a p q (mul_ne_zero ha hn)).trans
      (mul_le_mul_of_nonneg_left (hDiv q hq) (by positivity))
  have hSum : ‖∑ q ∈ T, β q * f041BetaPoissonZeroKernel a p q‖ ≤
      K * ∑ q ∈ T, ‖β q‖ := by
    calc
      _ ≤ ∑ q ∈ T, ‖β q * f041BetaPoissonZeroKernel a p q‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ T, K * ‖β q‖ := by
        apply sum_le_sum
        intro q hq
        rw [norm_mul, mul_comm K]
        exact mul_le_mul_of_nonneg_left (hP q hq) (norm_nonneg _)
      _ = _ := (mul_sum _ _ _).symm
  let B := ∑ q ∈ T, ‖β q‖^2
  have hB : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  have hCS : (∑ q ∈ T, ‖β q‖)^2 ≤ (T.card : ℝ) * B := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt T (fun _ => (1 : ℝ)) (fun q => ‖β q‖)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
    refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) h 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hB]
  have hCard : (T.card : ℝ) ≤ 4 * Y * Z := signedDyadicBetaCarrier_card_le a k S i y H p Y Z negative hY hZ
  calc
    _ ≤ (K * ∑ q ∈ T, ‖β q‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hSum 2
    _ = K^2 * (∑ q ∈ T, ‖β q‖)^2 := mul_pow _ _ _
    _ ≤ K^2 * ((T.card : ℝ) * B) := mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
    _ ≤ K^2 * ((4 * Y * Z) * B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCard hB) (sq_nonneg _)
    _ = _ := by dsimp only [K, B]; ring

/-- Enforce the manuscript's subpower zero-mode budget on the actual shell.
The polynomial size gate is on the original residue and the original
dyadic length, with the constant chosen before all actual coefficients. -/
theorem f041ActualBeta_zeroPoisson_sq_le_subpower
    {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
        (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
        (p : F041W4Block) (Y Z : ℝ) (negative : Bool),
        a.residue ≠ 0 → 0 < a.scale → 0 ≤ Y → 1 ≤ Z →
        2 * (a.residue.natAbs : ℝ) * Y ≤ a.scale ^ κ →
        let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negative
        let β := f041ActualBeta a k S i y p₁ t H p
        ‖∑ q ∈ T, β q * f041BetaPoissonZeroKernel a p q‖ ^ 2 ≤
          C * a.scale ^ ε * ((2 : ℝ)^p.1)^2 * Y * Z * ∑ q ∈ T, ‖β q‖^2 := by
  let η := ε / κ
  have hη : 0 < η := div_pos hε hκ
  obtain ⟨Cτ, hCτ, hTau⟩ := divisor_pow_subpower 2 hη
  let M := ‖(𝓕 dyadicCutoffSchwartz) 0‖
  refine ⟨(1 + 100 * M^2) * Cτ, by positivity, ?_⟩
  intro a k S i y p₁ t H p Y Z negative ha hx hY hZ hSize T β
  let G := Real.sqrt (Cτ * a.scale ^ ε)
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hGsq : G^2 = Cτ * a.scale ^ ε := Real.sq_sqrt (by positivity)
  have hDiv (q : F041BetaKey) (hq : q ∈ T) :
      ((a.residue * q.1).natAbs.divisors.card : ℝ) ≤ G := by
    have hq' := (mem_filter.mp hq).2
    let n := (a.residue * q.1).natAbs
    have hn : 0 < n := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (mul_ne_zero ha hq'.1))
    have hBound : (n : ℝ) ≤ a.scale ^ κ := by
      calc
        _ = (a.residue.natAbs : ℝ) * (q.1.natAbs : ℝ) := by simp [n, Int.natAbs_mul]
        _ ≤ (a.residue.natAbs : ℝ) * (2 * Y) :=
          mul_le_mul_of_nonneg_left hq'.2.2.2.1.le (Nat.cast_nonneg _)
        _ = 2 * (a.residue.natAbs : ℝ) * Y := by ring
        _ ≤ _ := hSize
    apply (Real.le_sqrt (Nat.cast_nonneg _) (by positivity)).mpr
    refine (hTau n hn).trans (mul_le_mul_of_nonneg_left ?_ hCτ.le)
    calc
      _ ≤ (a.scale ^ κ) ^ η := Real.rpow_le_rpow (Nat.cast_nonneg _) hBound hη.le
      _ = a.scale ^ ε := by
        rw [← Real.rpow_mul hx.le]
        congr 1
        dsimp [η]
        field_simp
  let B := ∑ q ∈ T, ‖β q‖^2
  have hB : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  have hConst : 100 * M^2 * Cτ ≤ (1 + 100 * M^2) * Cτ :=
    mul_le_mul_of_nonneg_right (by linarith) hCτ.le
  calc
    _ ≤ (10 * M * G)^2 * ((2 : ℝ)^p.1)^2 * Y * Z * B :=
      f041ActualBeta_zeroPoisson_sq_le a k S i y p₁ t H p Y Z negative ha hY hZ G hG hDiv
    _ = (100 * M^2 * Cτ) * a.scale ^ ε * ((2 : ℝ)^p.1)^2 * Y * Z * B := by
      rw [show (10 * M * G)^2 = 100 * M^2 * G^2 by ring, hGsq]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hB
      apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hZ)
      apply mul_le_mul_of_nonneg_right _ hY
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right hConst (by positivity)

end
end ImbalancedChen.Part3.M001

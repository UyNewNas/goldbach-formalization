import ImbalancedChen.P3BM001ActualCross
import ImbalancedChen.P3BM001ActualMeanBudget
import ImbalancedChen.P3BM001ShiftedDivisorMoment
import ImbalancedChen.P3BM001FiniteZeroFrequency
import ImbalancedChen.Part3GevreyCutoff
import ImbalancedChen.RoughSquareException

/-!
The actual noncoprime rejection in the signed Gevrey cross term.
The prime witness comes from the active right rough slot. Grouping the
two physical slots by their product keeps the original signed shift off
the exact equality.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section

open Classical Finset Filter
open scoped BigOperators

private abbrev rejectedTau (n : ℕ) : ℝ := (n.divisors.card : ℝ)
local notation "τ" => rejectedTau

private abbrev rejectedShift (a : MediumAtom) (v : ℕ) : ℕ :=
  (a.residue - (v : ℤ)).natAbs

private abbrev rejectedScale (a : MediumAtom) : ℝ :=
  a.scale ^ (1 / (Real.log (Real.log a.scale)) ^ 3)

/-- The signed noncoprime summand subtracted before restoring the exact product. -/
def actualCrossRejected (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ) : ℂ :=
  actualDyadicCrossSum a j k psi (fun ell r s n m =>
    n.Coprime (ell * r) ∧ crossCongruent a ell r n m ∧
      ((n * m : ℕ) : ℤ) ≠ a.residue ∧ ¬m.Coprime s)

/-- The primes witnessed by the active original right rough coefficient. -/
def actualCrossRejectedPrimes (a : MediumAtom) (j k : ℕ) : Finset ℕ :=
  ((dyadicCarrier j ×ˢ dyadicCarrier k).filter
    (fun ds => actualDispersionLambda a ds.1 ds.2 ≠ 0)).biUnion
      (fun ds => ds.2.primeFactors)

private theorem mem_actualCrossRejectedPrimes_data {a : MediumAtom} {j k p : ℕ}
    (hp : p ∈ actualCrossRejectedPrimes a j k) :
    p.Prime ∧ ∃ d ∈ dyadicCarrier j, ∃ s ∈ dyadicCarrier k,
      actualDispersionLambda a d s ≠ 0 ∧ p ∣ s := by
  obtain ⟨⟨d,s⟩, hm, hps⟩ := mem_biUnion.mp hp
  obtain ⟨hds, ha⟩ := mem_filter.mp hm
  obtain ⟨hd, hs⟩ := mem_product.mp hds
  exact ⟨Nat.prime_of_mem_primeFactors hps, d, hd, s, hs, ha,
    Nat.dvd_of_mem_primeFactors hps⟩

private theorem activeRightPrime_gt (a : MediumAtom) (d s p : ℕ)
    (h : actualDispersionLambda a d s ≠ 0) (hp : p.Prime) (hps : p ∣ s) :
    rejectedScale a < (p : ℝ) := by
  obtain ⟨_, _, ⟨u, v⟩, huv, _, _, hu, hv, _, _⟩ :=
    literalLambda_nonzero_factors a _ _ _ _ d s h
  rw [← (Nat.mem_divisorsAntidiagonal.mp huv).1] at hps
  rcases hp.dvd_mul.mp hps with hpu | hpv
  · exact (actualRoughSupport_isRough (rejectedScale a) a.Q2 hu).2 p hp hpu
  · exact (actualRoughSupport_isRough (rejectedScale a) a.Q3 hv).2 p hp hpv

private theorem rejected_prime_witness {a : MediumAtom} {j k d s m : ℕ}
    (hd : d ∈ dyadicCarrier j) (hs : s ∈ dyadicCarrier k)
    (ha : actualDispersionLambda a d s ≠ 0) (hbad : ¬m.Coprime s) :
    ∃ p ∈ actualCrossRejectedPrimes a j k, p ∣ m ∧ p ∣ s := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show m.gcd s ≠ 1 from hbad)
  have hpm := hpd.trans (Nat.gcd_dvd_left m s)
  have hps := hpd.trans (Nat.gcd_dvd_right m s)
  exact ⟨p, mem_biUnion.mpr ⟨(d,s), mem_filter.mpr ⟨mem_product.mpr ⟨hd,hs⟩,ha⟩,
    Nat.mem_primeFactors.mpr ⟨hp,hps,(dyadicCarrier_pos hs).ne'⟩⟩, hpm, hps⟩

private theorem rejectedShift_dvd_of_congruent {a : MediumAtom} {q d r n m : ℕ}
    (h : crossCongruent a (q*d) r n m) :
    q*d*r ∣ rejectedShift a (n*m) :=
  Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp
    (show Int.ModEq ((q*d*r : ℕ) : ℤ) ((n*m : ℕ) : ℤ) a.residue from h))

private theorem rejected_modulus_weights_le (Q D R : Finset ℕ) {H : ℕ} (hH : H ≠ 0) :
    (∑ q ∈ Q, ∑ d ∈ D, ∑ r ∈ R,
      if q ∣ H ∧ d ∣ H ∧ r ∣ H then τ q * τ d ^ 3 * τ r else 0) ≤ τ H ^ 8 := by
  let T := (Q ×ˢ (D ×ˢ R)).filter (fun qdr => qdr.1 ∣ H ∧ qdr.2.1 ∣ H ∧ qdr.2.2 ∣ H)
  let S := H.divisors ×ˢ (H.divisors ×ˢ H.divisors)
  let f (qdr : ℕ × ℕ × ℕ) : ℝ := τ qdr.1 * τ qdr.2.1^3 * τ qdr.2.2
  have hsub : T ⊆ S := by
    intro t ht
    obtain ⟨_, hq, hd, hr⟩ := mem_filter.mp ht
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hq,hH⟩,
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hH⟩,Nat.mem_divisors.mpr ⟨hr,hH⟩⟩⟩
  have hTau {n : ℕ} (hn : n ∈ H.divisors) : τ n ≤ τ H := by
    exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hH (Nat.mem_divisors.mp hn).1)
  have hcard : (S.card : ℝ) = τ H * (τ H * τ H) := by
    simp only [S, card_product, Nat.cast_mul]
  calc
    _ = ∑ t ∈ T, f t := by simp only [T, f, sum_filter, sum_product]
    _ ≤ ∑ t ∈ S, f t := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [f]; positivity)
    _ ≤ ∑ _t ∈ S, τ H ^ 5 := by
      apply sum_le_sum
      intro t ht
      obtain ⟨hq,ht⟩ := mem_product.mp ht
      obtain ⟨hd,hr⟩ := mem_product.mp ht
      dsimp only [f]
      calc
        _ ≤ (τ H * τ H ^ 3) * τ H :=
          mul_le_mul (mul_le_mul (hTau hq)
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (hTau hd) 3) (by positivity) (by positivity))
              (hTau hr) (by positivity) (by positivity)
        _ = _ := by ring
    _ = _ := by rw [sum_const, nsmul_eq_mul, hcard]; ring

private theorem rejected_product_mem_window (a : MediumAtom)
    (hU : 1 ≤ a.U) (hV : 1 ≤ a.V) {n m : ℕ}
    (hn : n ∈ a.alphaCarrier) (hm : m ∈ smoothMajorantCarrier a.V) :
    n*m ∈ Ioc 0 ⌊5*a.scale⌋₊ := by
  have hn' : n ∈ factorCarrier a.U := (mem_filter.mp hn).1
  obtain ⟨hnl,hnh⟩ := mem_Icc.mp hn'
  have hn₀ : 0 < n := by
    have h : a.U ≤ (n : ℝ) := (Nat.le_ceil a.U).trans (by exact_mod_cast hnl)
    exact_mod_cast (show 0 < (n : ℝ) by linarith)
  have hnU : (n : ℝ) ≤ 2*a.U :=
    (show (n : ℝ) ≤ (⌊2*a.U⌋₊ : ℝ) by exact_mod_cast hnh).trans (Nat.floor_le (by positivity))
  have hm₀ : 0 < m := smoothMajorantCarrier_pos hV hm
  have hmV := (smoothMajorantCarrier_bounds hV hm).2
  refine mem_Ioc.mpr ⟨Nat.mul_pos hn₀ hm₀, Nat.le_floor ?_⟩
  rw [Nat.cast_mul]
  calc
    _ ≤ (2*a.U)*(5*a.V/2) := mul_le_mul hnU hmV (Nat.cast_nonneg _) (by positivity)
    _ = _ := by unfold MediumAtom.scale; ring

private theorem rejected_product_pair_sum_le (a : MediumAtom) (hU : 1 ≤ a.U)
    (hV : 1 ≤ a.V) (p : ℕ) :
    (∑ n ∈ a.alphaCarrier, ∑ m ∈ smoothMajorantCarrier a.V,
        if p ∣ n*m then τ (rejectedShift a (n*m))^8 else 0) ≤
      ∑ v ∈ (Ioc 0 ⌊5*a.scale⌋₊).filter (fun v => p ∣ v),
        τ v * τ (rejectedShift a v)^8 := by
  let T := a.alphaCarrier ×ˢ smoothMajorantCarrier a.V
  let V := Ioc 0 ⌊5*a.scale⌋₊
  let g (nm : ℕ × ℕ) := nm.1 * nm.2
  let W (v : ℕ) : ℝ := if p ∣ v then τ (rejectedShift a v)^8 else 0
  have hmap : ∀ nm ∈ T, g nm ∈ V := by
    intro nm hnm
    obtain ⟨hn,hm⟩ := mem_product.mp hnm
    exact rejected_product_mem_window a hU hV hn hm
  have hc (v : ℕ) (hv : v ∈ V) : ((T.filter (fun t => g t = v)).card : ℝ) ≤ τ v := by
    have hsub : T.filter (fun t => g t = v) ⊆ v.divisorsAntidiagonal := by
      intro nm hn
      exact Nat.mem_divisorsAntidiagonal.mpr
        ⟨(mem_filter.mp hn).2, (mem_Ioc.mp hv).1.ne'⟩
    have hcard : v.divisorsAntidiagonal.card = v.divisors.card := by
      rw [← Nat.map_div_right_divisors]
      exact card_map _
    exact_mod_cast (card_le_card hsub).trans_eq hcard
  calc
    _ = ∑ nm ∈ T, W (g nm) := by simp only [T, g, W, sum_product]
    _ = ∑ v ∈ V, ∑ nm ∈ T.filter (fun t => g t = v), W (g nm) :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ v ∈ V, τ v * W v := by
      apply sum_le_sum
      intro v hv
      have hconst : (∑ nm ∈ T.filter (fun t => g t = v), W (g nm)) =
          ((T.filter (fun t => g t = v)).card : ℝ) * W v := by
        rw [← nsmul_eq_mul, ← sum_const]
        apply sum_congr rfl
        intro nm hn
        rw [(mem_filter.mp hn).2]
      rw [hconst]
      apply mul_le_mul_of_nonneg_right (hc v hv)
      dsimp only [W]
      split_ifs <;> positivity
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro v _
      dsimp only [W]
      split_ifs <;> simp

private theorem rejected_coefficient_norm_le (a : MediumAtom) (j k q d r s n m : ℕ)
    (psi : ℝ → ℝ) (hpsi : ∀ t, |psi t| ≤ 1)
    (hU : 1 ≤ a.U) (hQ : 1 ≤ a.Q1)
    (ha : ∀ t ∈ a.alphaCarrier, ‖a.alpha t‖ ≤ 1)
    (h2 : ∀ t ∈ factorCarrier a.Q2, ‖a.gamma2 t‖ ≤ 1)
    (h3 : ∀ t ∈ factorCarrier a.Q3, ‖a.gamma3 t‖ ≤ 1)
    (hq : q ∈ primitiveSmoothMajorantCarrier a) (hd : d ∈ dyadicCarrier j)
    (hs : s ∈ dyadicCarrier k) (hn : n ∈ a.alphaCarrier) :
    ‖crossWeight a (actualDispersionLambda a) (fun q => psi ((q : ℝ) / a.Q1))
        q d r s n * (psi ((m : ℝ) / a.V) : ℂ)‖ ≤
      (4 * a.U / ((a.Q1 * (2 : ℝ)^j) * (2 : ℝ)^k)) *
        (τ q * τ d ^ 3 * τ r * τ s ^ 2) := by
  let K := 4 * a.U / ((a.Q1 * (2 : ℝ)^j) * (2 : ℝ)^k)
  let L := (actualDispersionLambda a d s * mass a.alphaCarrier a.alpha (q*d) s) /
      (Nat.totient (q*d*s) : ℂ)
  have hL : ‖L‖ ≤ K * τ q * τ d ^ 2 * τ s ^ 2 :=
    actualLambda_alphaMass_div_totient_norm_le a j k q d s hU hQ ha h2 h3 hq hd hs
  have hr : ‖actualDispersionLambda a d r‖ ≤ τ d * τ r :=
    literalLambda_norm_le a h2 h3 _ _ _ _ d r
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hqψ : |psi ((q : ℝ) / a.Q1)| ≤ 1 := hpsi _
  have hmψ : |psi ((m : ℝ) / a.V)| ≤ 1 := hpsi _
  have hnα := ha n hn
  have hleft : |psi ((q : ℝ) / a.Q1)| * ‖actualDispersionLambda a d r‖ * ‖a.alpha n‖ ≤
      τ d * τ r := by
    calc
      _ ≤ |psi ((q : ℝ) / a.Q1)| * ‖actualDispersionLambda a d r‖ :=
        mul_le_of_le_one_right (by positivity) hnα
      _ ≤ ‖actualDispersionLambda a d r‖ := mul_le_of_le_one_left (by positivity) hqψ
      _ ≤ _ := hr
  calc
    _ = (|psi ((q : ℝ) / a.Q1)| * ‖actualDispersionLambda a d r‖ * ‖a.alpha n‖ *
        ‖L‖) * |psi ((m : ℝ) / a.V)| := by
      simp only [crossWeight, L, mul_div_assoc, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |psi ((q : ℝ) / a.Q1)| * ‖actualDispersionLambda a d r‖ * ‖a.alpha n‖ *
        ‖L‖ := mul_le_of_le_one_right (by positivity) hmψ
    _ ≤ (τ d * τ r) * (K * τ q * τ d ^ 2 * τ s ^ 2) :=
      mul_le_mul hleft hL (by positivity) (by positivity)
    _ = _ := by change _ = K * _; ring

private abbrev rejectedTriple := ℕ × ℕ × ℕ

private def rejectedPrimeWeight (a : MediumAtom) (p : ℕ) (qdr snm : rejectedTriple) : ℝ :=
  let H := rejectedShift a (snm.2.1 * snm.2.2)
  if p ∣ snm.1 ∧ p ∣ snm.2.1 * snm.2.2 ∧ H ≠ 0 ∧
      qdr.1 ∣ H ∧ qdr.2.1 ∣ H ∧ qdr.2.2 ∣ H then
    τ qdr.1 * τ qdr.2.1^3 * τ qdr.2.2 * τ snm.1^2
  else 0

private theorem rejectedPrimeWeight_nonneg (a : MediumAtom) (p : ℕ) (qdr snm : rejectedTriple) :
    0 ≤ rejectedPrimeWeight a p qdr snm := by
  simp only [rejectedPrimeWeight]
  split_ifs <;> positivity

private theorem rejectedPrimeWeight_sum_le (a : MediumAtom) (j k p : ℕ)
    (hU : 1 ≤ a.U) (hV : 1 ≤ a.V) :
    (∑ t ∈ (primitiveSmoothMajorantCarrier a ×ˢ (dyadicCarrier j ×ˢ dyadicCarrier k)) ×ˢ
        (dyadicCarrier k ×ˢ (a.alphaCarrier ×ˢ smoothMajorantCarrier a.V)),
      rejectedPrimeWeight a p t.1 t.2) ≤
      (∑ s ∈ (dyadicCarrier k).filter (fun s => p ∣ s), τ s^2) *
      (∑ v ∈ (Ioc 0 ⌊5*a.scale⌋₊).filter (fun v => p ∣ v), τ v * τ (rejectedShift a v)^8) := by
  let Q := primitiveSmoothMajorantCarrier a
  let D := dyadicCarrier j
  let R := dyadicCarrier k
  let A := a.alphaCarrier
  let M := smoothMajorantCarrier a.V
  let F (q d r s n m : ℕ) := rejectedPrimeWeight a p (q,d,r) (s,n,m)
  let S (s : ℕ) : ℝ := if p ∣ s then τ s^2 else 0
  let N (n m : ℕ) : ℝ := if p ∣ n*m then τ (rejectedShift a (n*m))^8 else 0
  have hBound (s n m : ℕ) : (∑ q ∈ Q, ∑ d ∈ D, ∑ r ∈ R, F q d r s n m) ≤ S s * N n m := by
    let H := rejectedShift a (n*m)
    by_cases hps : p ∣ s
    · by_cases hpm : p ∣ n*m
      · by_cases hH : H = 0
        · have hF0 (q d r : ℕ) : F q d r s n m = 0 := by
            apply if_neg
            intro hg
            exact hg.2.2.1 hH
          simp only [hF0, sum_const_zero, S, N, if_pos hps, if_pos hpm]
          exact mul_nonneg (sq_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
        have hEq : (∑ q ∈ Q, ∑ d ∈ D, ∑ r ∈ R, F q d r s n m) =
            τ s^2 * ∑ q ∈ Q, ∑ d ∈ D, ∑ r ∈ R,
              if q ∣ H ∧ d ∣ H ∧ r ∣ H then τ q * τ d^3 * τ r else 0 := by
          simp only [mul_sum]
          apply sum_congr rfl
          intro q _
          apply sum_congr rfl
          intro d _
          apply sum_congr rfl
          intro r _
          by_cases hg : q ∣ H ∧ d ∣ H ∧ r ∣ H
          · have hpG : p ∣ s ∧ p ∣ n*m ∧ rejectedShift a (n*m) ≠ 0 ∧
                q ∣ rejectedShift a (n*m) ∧ d ∣ rejectedShift a (n*m) ∧
                  r ∣ rejectedShift a (n*m) := ⟨hps,hpm,hH,hg⟩
            simp only [F, rejectedPrimeWeight, if_pos hpG, if_pos hg]
            ring
          · have hpG : ¬(p ∣ s ∧ p ∣ n*m ∧ rejectedShift a (n*m) ≠ 0 ∧
                q ∣ rejectedShift a (n*m) ∧ d ∣ rejectedShift a (n*m) ∧
                  r ∣ rejectedShift a (n*m)) := fun h => hg h.2.2.2
            simp only [F, rejectedPrimeWeight, if_neg hpG, if_neg hg, mul_zero]
        rw [hEq]
        simp only [S, N, if_pos hps, if_pos hpm]
        exact mul_le_mul_of_nonneg_left (rejected_modulus_weights_le Q D R hH) (by positivity)
      · simp [F, rejectedPrimeWeight, S, N, if_pos hps, hpm]
    · simp [F, rejectedPrimeWeight, S, hps]
  have hSnonneg : 0 ≤ ∑ s ∈ R, S s := by
    apply sum_nonneg
    intro s _
    dsimp only [S]
    split_ifs <;> positivity
  calc
    _ = ∑ s ∈ R, ∑ n ∈ A, ∑ m ∈ M, ∑ q ∈ Q, ∑ d ∈ D, ∑ r ∈ R,
        F q d r s n m := by
      change (∑ t ∈ (Q ×ˢ (D ×ˢ R)) ×ˢ (R ×ˢ (A ×ˢ M)),
        rejectedPrimeWeight a p t.1 t.2) = _
      rw [sum_product, sum_comm]
      simp only [F, sum_product]
    _ ≤ ∑ s ∈ R, ∑ n ∈ A, ∑ m ∈ M, S s * N n m := by
      exact sum_le_sum fun s _ => sum_le_sum fun n _ => sum_le_sum fun m _ => hBound s n m
    _ = (∑ s ∈ R, S s) * (∑ n ∈ A, ∑ m ∈ M, N n m) := by
      rw [sum_mul]
      simp only [mul_sum]
    _ ≤ (∑ s ∈ R, S s) *
        (∑ v ∈ (Ioc 0 ⌊5*a.scale⌋₊).filter (fun v => p ∣ v), τ v * τ (rejectedShift a v)^8) :=
      mul_le_mul_of_nonneg_left (rejected_product_pair_sum_le a hU hV p) hSnonneg
    _ = _ := by simp only [sum_filter, S, R]

/-- Finite coefficient allocation for the rejected complex cross term.
The right slot keeps each of its active prime witnesses until the two
moments have been separated. -/
theorem actualCrossRejected_norm_le_prime_moments
    (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a)
    (hpsi : ∀ t, |psi t| ≤ 1) :
    ‖actualCrossRejected a j k psi‖ ≤ (4*a.U/((a.Q1*(2:ℝ)^j)*(2:ℝ)^k)) *
      ∑ p ∈ actualCrossRejectedPrimes a j k,
        (∑ s ∈ (dyadicCarrier k).filter (fun s => p ∣ s), τ s^2) *
        (∑ v ∈ (Ioc 0 ⌊5*a.scale⌋₊).filter (fun v => p ∣ v),
          τ v * τ (rejectedShift a v)^8) := by
  obtain ⟨hU,hV,hQ,_,_,_,_,_,_,_,_,_,ha,_,_,_,h2,h3⟩ := hAdm
  let K := 4*a.U/((a.Q1*(2:ℝ)^j)*(2:ℝ)^k)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let Q := primitiveSmoothMajorantCarrier a
  let D := dyadicCarrier j
  let R := dyadicCarrier k
  let A := a.alphaCarrier
  let M := smoothMajorantCarrier a.V
  let T := (Q ×ˢ (D ×ˢ R)) ×ˢ (R ×ˢ (A ×ˢ M))
  let Gate (qdr snm : rejectedTriple) : Prop :=
    snm.2.1.Coprime (qdr.1*qdr.2.1*qdr.2.2) ∧
    crossCongruent a (qdr.1*qdr.2.1) qdr.2.2 snm.2.1 snm.2.2 ∧
      ((snm.2.1*snm.2.2 : ℕ) : ℤ) ≠ a.residue ∧ ¬snm.2.2.Coprime snm.1
  let F (qdr snm : rejectedTriple) : ℂ :=
    if Gate qdr snm then
      crossWeight a (actualDispersionLambda a) (fun q => psi ((q : ℝ) / a.Q1))
        qdr.1 qdr.2.1 qdr.2.2 snm.1 snm.2.1 * (psi ((snm.2.2 : ℝ) / a.V) : ℂ)
    else 0
  let P := actualCrossRejectedPrimes a j k
  have hF : actualCrossRejected a j k psi = ∑ t ∈ T, F t.1 t.2 := by
    simp only [actualCrossRejected, actualDyadicCrossSum, crossSum, mul_sum,
      T, Q, D, R, A, M, sum_product, F, Gate]
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro m _
    split_ifs <;> simp
  have hpoint (t : rejectedTriple × rejectedTriple) (ht : t ∈ T) :
      ‖F t.1 t.2‖ ≤ K * ∑ p ∈ P, rejectedPrimeWeight a p t.1 t.2 := by
    obtain ⟨⟨q,d,r⟩,⟨s,n,m⟩⟩ := t
    obtain ⟨hqdr, hsnm⟩ := mem_product.mp ht
    obtain ⟨hq,hdr⟩ := mem_product.mp hqdr
    obtain ⟨hd,_⟩ := mem_product.mp hdr
    obtain ⟨hs,hnm⟩ := mem_product.mp hsnm
    obtain ⟨hn,_⟩ := mem_product.mp hnm
    have hsum : 0 ≤ ∑ p ∈ P, rejectedPrimeWeight a p (q,d,r) (s,n,m) :=
      sum_nonneg (fun p _ => rejectedPrimeWeight_nonneg a p _ _)
    have hzero : 0 ≤ K * ∑ p ∈ P, rejectedPrimeWeight a p (q,d,r) (s,n,m) :=
      mul_nonneg hK hsum
    by_cases hg : Gate (q,d,r) (s,n,m)
    · by_cases hactive : actualDispersionLambda a d s = 0
      · simpa only [F, if_pos hg, crossWeight, hactive, zero_mul, star_zero, mul_zero, norm_zero]
          using hzero
      obtain ⟨p,hp,hpm,hps⟩ :=
        rejected_prime_witness (j := j) (k := k) hd hs hactive hg.2.2.2
      let H := rejectedShift a (n*m)
      have hdiv : q*d*r ∣ H := rejectedShift_dvd_of_congruent hg.2.1
      have hqd : q*d ∣ H := (dvd_mul_right _ _).trans hdiv
      have hqH : q ∣ H := (dvd_mul_right _ _).trans hqd
      have hdH : d ∣ H := (dvd_mul_left _ _).trans hqd
      have hrH : r ∣ H := (dvd_mul_left _ _).trans hdiv
      have hH : H ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hg.2.2.1.symm)
      have hpv : p ∣ n*m := hpm.trans (dvd_mul_left _ _)
      have hpW : rejectedPrimeWeight a p (q,d,r) (s,n,m) = τ q * τ d^3 * τ r * τ s^2 := by
        have hpG : p ∣ s ∧ p ∣ n*m ∧ rejectedShift a (n*m) ≠ 0 ∧
            q ∣ rejectedShift a (n*m) ∧ d ∣ rejectedShift a (n*m) ∧
              r ∣ rejectedShift a (n*m) := ⟨hps,hpv,hH,hqH,hdH,hrH⟩
        exact if_pos hpG
      have hcoeff := rejected_coefficient_norm_le a j k q d r s n m psi hpsi hU hQ ha
        (fun i hi => (h2 i hi).1) (fun i hi => (h3 i hi).1) hq hd hs hn
      simp only [F, if_pos hg]
      refine hcoeff.trans (mul_le_mul_of_nonneg_left ?_ hK)
      rw [← hpW]
      exact single_le_sum (fun p _ => rejectedPrimeWeight_nonneg a p _ _) (show p ∈ P from hp)
    · simpa only [F, if_neg hg, norm_zero] using hzero
  rw [hF]
  calc
    _ ≤ ∑ t ∈ T, ‖F t.1 t.2‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ T, K * ∑ p ∈ P, rejectedPrimeWeight a p t.1 t.2 := sum_le_sum hpoint
    _ = K * ∑ p ∈ P, ∑ t ∈ T, rejectedPrimeWeight a p t.1 t.2 := by
      rw [← mul_sum, sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum (fun p _ => rejectedPrimeWeight_sum_le a j k p hU hV)) hK

private theorem rejectedPrime_reciprocalSquares_le
    (a : MediumAtom) (j k : ℕ) (hz : 2 ≤ ⌈rejectedScale a⌉₊) :
    (∑ p ∈ actualCrossRejectedPrimes a j k, 1 / (p : ℝ)^2) ≤
      1 / ((⌈rejectedScale a⌉₊ : ℝ) - 1) := by
  have hsub : actualCrossRejectedPrimes a j k ⊆ Icc ⌈rejectedScale a⌉₊ (2^(k+1)) := by
    intro p hp
    obtain ⟨hp',d,_,s,hs,hactive,hps⟩ := mem_actualCrossRejectedPrimes_data hp
    exact mem_Icc.mpr ⟨Nat.ceil_le.mpr (activeRightPrime_gt a d s p hactive hp' hps).le,
      (Nat.le_of_dvd (dyadicCarrier_pos hs) hps).trans (mem_Ico.mp hs).2.le⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    (ImbalancedChen.reciprocalSquare_Icc_tail_le (2^(k+1)) hz)

/-- Uniform logarithmic payment for the original rejected cross term.
Primitive and nonzero shifted-product gates are supplied by the active
right rough labels throughout. -/
theorem actualCrossRejected_norm_log_saving (sigma kappa : ℝ)
    (hsigma : 0 < sigma) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 1 < x0 ∧
      ∀ (B : ℕ) (c0 : ℝ) (a : MediumAtom),
        MediumAdmissible B sigma kappa c0 a → x0 ≤ a.scale →
        ∀ (j k : ℕ) (psi : ℝ → ℝ), (∀ t, |psi t| ≤ 1) →
          ‖actualCrossRejected a j k psi‖ ≤
            C*a.V*a.U^2/(a.Q1*(2:ℝ)^j*(Real.log a.scale)^A) := by
  obtain ⟨C0,hC0,E,x1,hx1,hMoment⟩ :=
    eventually_actual_cross_mixedShiftedDivisorMoment_le sigma kappa hsigma 8
  obtain ⟨x2,hx2⟩ := Filter.eventually_atTop.mp
    ((eventually_roughCutoff_ceil_sub_one_ge_log_pow (E+3+A)).and
      (Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ)))
  let C : ℝ := 32*C0*(2+Real.log 8)^3
  have hlog8 : 0 ≤ Real.log (8:ℝ) := Real.log_nonneg (by norm_num)
  refine ⟨C, by dsimp only [C]; positivity, max x1 x2, hx1.trans_le (le_max_left _ _), ?_⟩
  intro B c0 a hAdm hx j k psi hpsi
  let x := a.scale
  let l := Real.log x
  let T : ℝ := (2:ℝ)^k
  let Y : ℝ := a.Q1*(2:ℝ)^j
  let K : ℝ := 4*a.U/(Y*T)
  let W : ℝ := 8*T*C0*x*(2+Real.log 8)^3*l^(E+3)
  let P := actualCrossRejectedPrimes a j k
  let D : ℝ := (⌈rejectedScale a⌉₊ : ℝ) - 1
  have hx1' : x1 ≤ x := (le_max_left _ _).trans hx
  have hX : 1 ≤ x := hx1.le.trans hx1'
  have hx0 : 0 < x := zero_lt_one.trans_le hX
  have hlogs := hx2 x ((le_max_right _ _).trans hx)
  have hl1 : 1 ≤ l := hlogs.2
  have hl0 : 0 < l := zero_lt_one.trans_le hl1
  have hD : l^(E+3+A) ≤ D := hlogs.1
  have hD0 : 0 < D := (pow_pos hl0 _).trans_le hD
  have hz : 2 ≤ ⌈rejectedScale a⌉₊ := by
    exact_mod_cast (show (1 : ℝ) < (⌈rejectedScale a⌉₊ : ℝ) by dsimp only [D] at hD0; linarith)
  have hU := hAdm.1
  have hQ := hAdm.2.2.1
  have hQ2 := hAdm.2.2.2.1
  have hQ3 := hAdm.2.2.2.2.1
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hT : 0 < T := by dsimp only [T]; positivity
  have hT1 : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  let S (p : ℕ) : ℝ := ∑ s ∈ (dyadicCarrier k).filter (fun s => p ∣ s), τ s^2
  let M (p : ℕ) : ℝ := ∑ v ∈ (Ioc 0 ⌊5*x⌋₊).filter (fun v => p ∣ v),
    τ v * τ (rejectedShift a v)^8
  have hEach (p : ℕ) (hp : p ∈ P) : S p * M p ≤ W * (1 / (p : ℝ)^2) := by
    obtain ⟨hp',d,hd,s,hs,hactive,hps⟩ := mem_actualCrossRejectedPrimes_data hp
    have hm : M p ≤ C0*(x/p)*l^E := hMoment B c0 a hAdm hx1' j k d s p hd hs hactive hp' hps
    have hs0 : S p ≤ 8*T/p*(1+Real.log (2*T))^3 :=
      dyadicDivisorSquareMoment_multiples_le k p hp'
    obtain ⟨_,hTcap⟩ := actualBlock_scale_bounds a _ _ j k hQ2 hQ3 ⟨d,hd,s,hs,hactive⟩
    have hQ23x := (medium_e1_factorLengths_le_scale hsigma.le hX hAdm).2
    have hTx : 2*T ≤ 8*x := by
      have hT' : T ≤ 4*a.Q2*a.Q3 := hTcap
      have h := mul_le_mul_of_nonneg_left hQ23x (by norm_num : (0:ℝ) ≤ 4)
      linarith only [hT', h]
    have hlogT : 1+Real.log (2*T) ≤ (2+Real.log 8)*l := by
      have h := Real.log_le_log (by positivity : 0 < 2*T) hTx
      rw [Real.log_mul (by norm_num : (8:ℝ) ≠ 0) hx0.ne'] at h
      have hm := le_mul_of_one_le_right (show 0 ≤ 1+Real.log (8:ℝ) by linarith) hl1
      calc
        _ ≤ (1+Real.log 8)+l := by change Real.log (2*T) ≤ Real.log 8+l at h; linarith
        _ ≤ (1+Real.log 8)*l+l := add_le_add hm le_rfl
        _ = _ := by ring
    have hL0 : 0 ≤ 1+Real.log (2*T) := by
      linarith [Real.log_nonneg (by linarith : 1 ≤ 2*T)]
    have hsUp : S p ≤ 8*T/p*((2+Real.log 8)*l)^3 :=
      hs0.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hL0 hlogT 3) (by positivity))
    have hM0 : 0 ≤ M p := by dsimp only [M]; exact sum_nonneg (fun _ _ => by positivity)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    calc
      _ ≤ (8*T/p*((2+Real.log 8)*l)^3) * (C0*(x/p)*l^E) :=
        mul_le_mul hsUp hm hM0 (by positivity)
      _ = _ := by
        dsimp only [W]
        rw [pow_add l E 3]
        field_simp [hp0.ne']
  have htail : (∑ p ∈ P, 1 / (p : ℝ)^2) ≤ 1/D :=
    rejectedPrime_reciprocalSquares_le a j k hz
  have hcoef : 1 / D ≤ 1 / l^(E+3+A) :=
    one_div_le_one_div_of_le (pow_pos hl0 _) hD
  calc
    _ ≤ K * ∑ p ∈ P, S p * M p :=
      actualCrossRejected_norm_le_prime_moments a j k psi hAdm hpsi
    _ ≤ K * ∑ p ∈ P, W * (1/(p : ℝ)^2) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hEach) hK
    _ = (K*W) * ∑ p ∈ P, 1/(p : ℝ)^2 := by rw [← mul_sum, ← mul_assoc]
    _ ≤ (K*W)*(1/l^(E+3+A)) :=
      mul_le_mul_of_nonneg_left (htail.trans hcoef) (mul_nonneg hK hW)
    _ = _ := by
      dsimp only [K, W]
      rw [pow_add l (E+3) A]
      change (4*a.U/(Y*T)*(8*T*C0*(a.U*a.V)*(2+Real.log 8)^3*l^(E+3))) *
        (1/(l^(E+3)*l^A)) = C*a.V*a.U^2/(Y*l^A)
      dsimp only [C]
      field_simp [hY.ne', hT.ne', hl0.ne']
      ring

/-- The payment instantiated at the single Gevrey cutoff throughout the
actual dispersion proof. -/
theorem actualCrossRejected_fixedCutoff_log_saving (sigma kappa : ℝ)
    (hsigma : 0 < sigma) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 1 < x0 ∧
      ∀ (B : ℕ) (c0 : ℝ) (a : MediumAtom),
        MediumAdmissible B sigma kappa c0 a → x0 ≤ a.scale →
        ∀ j k : ℕ, ‖actualCrossRejected a j k GevreyCutoff.cutoff‖ ≤
          C*a.V*a.U^2/(a.Q1*(2:ℝ)^j*(Real.log a.scale)^A) := by
  obtain ⟨C,hC,x0,hx0,h⟩ := actualCrossRejected_norm_log_saving sigma kappa hsigma A
  refine ⟨C,hC,x0,hx0,?_⟩
  intro B c0 a hAdm hx j k
  apply h B c0 a hAdm hx j k GevreyCutoff.cutoff
  intro t
  obtain ⟨hlo,hhi⟩ := GevreyCutoff.cutoff_mem_Icc t
  rwa [abs_of_nonneg hlo]

end
end ImbalancedChen.Part3.M001

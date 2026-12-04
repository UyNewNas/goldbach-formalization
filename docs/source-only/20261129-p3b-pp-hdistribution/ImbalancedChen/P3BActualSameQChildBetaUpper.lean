import ImbalancedChen.P5OriginalOrdinaryPresievedDensityComparison
import ImbalancedChen.P5OriginalOrdinaryPresievedQuotientUpper
import ImbalancedChen.ChenQuotientSieveRemainders

/-! The native upper child with the parent's total level Q. The original
manuscript uses the common sign-sensitive beta majorant on the actual
quotient source; it does not identify this coefficient with the native
all-prime Rosser coefficient. -/
namespace ImbalancedChen.P5Z.OriginalOrdinaryPresievedDensityComparison
noncomputable section
open Classical Finset
open scoped BigOperators
open OriginalOrdinaryCommonBetaModel OriginalOrdinaryBetaRegroup
open MathlibNt.SieveTheory.BombieriVinogradov (trueLogarithmicIntegral)

/-- One common beta choice precedes all actual moving child levels.
The native density is evaluated with the original centre m*N, at the
same residual level Q/m and cutoff z. Both signed error terms use
the attached coefficient on its exact physical modulus m*d.
This is the upper direction of the frozen common-beta realization. -/
theorem exists_sameQ_child_presieved_upper
    (nu r reserve epsilonMax : ℝ) (hnu : 0 < nu) (hr : 0 < r)
    (hreserve : 0 < reserve) (hepsilonMax : 0 < epsilonMax) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1/8 ∧ epsilon < epsilonMax ∧ epsilon^2 ≤ r ∧
      ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Even N →
        0 ≤ trueLogarithmicIntegral N →
        ∀ (m cap : ℕ) (Q z : ℝ),
          0 < m → 1 < Q/(m:ℝ) →
          (∀ p : ℕ, p.Prime → p ∣ m → z ≤ (p:ℝ)) →
          (N:ℝ)^(nu*epsilon^2) ≤ z →
          z ≤ (N:ℝ)^(nu*r) → z ≤ (cap:ℝ) →
          let w := (N:ℝ)^(nu*epsilon^2)
          let B := (N:ℝ)^(nu*epsilon)
          let L := Q/(m:ℝ)
          let S := actualSmallRoughModuli (ordinaryRetainOdd L) N cap w z
          let rho := actualSmallRoughRho (ordinaryRetainOdd L) N cap w z B
          ((chenSiftedQuotientPrimeSource N m z).card:ℝ) ≤
            (trueLogarithmicIntegral N / (Nat.totient m:ℝ)) *
              actualSmallRosserPlusDensity (m*N) cap z L +
            (trueLogarithmicIntegral N / (Nat.totient m:ℝ)) *
              (reserve*singularSeries N/Real.log (N:ℝ)) +
            (∑ d∈S, rho d * chenQuotientPrimeAPError N (trueLogarithmicIntegral N) (m*d)) -
            ∑ d∈S, rho d * chenCentrePrimeAPCount N N (m*d) := by
  obtain ⟨epsilon,he,he8,heMax,her,N0,hN0,hden⟩ :=
    exists_common_beta_ordinary_density_comparison nu r reserve epsilonMax
      hnu hr hreserve hepsilonMax
  refine ⟨epsilon,he,he8,heMax,her,N0,hN0,?_⟩
  intro N hN heven hli m cap Q z hm hL hceil hwz hzmax hzcap w B L S rho
  have hN1 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hB : 1<B := Real.one_lt_rpow hN1 (mul_pos hnu he)
  have hwB : w≤B := Real.rpow_le_rpow_of_exponent_le hN1.le
    (mul_le_mul_of_nonneg_left (by nlinarith only [he,he8]) hnu.le)
  have huniv : actualSmallPrimeFinset (m*N) cap z = actualSmallPrimeFinset N cap z := by
    ext p
    simp only [mem_actualSmallPrimeFinset]
    constructor
    · rintro ⟨hc,hp,hnd,hz⟩
      exact ⟨hc,hp,fun hd=>hnd (dvd_mul_of_dvd_right hd m),hz⟩
    · rintro ⟨hc,hp,hnd,hz⟩
      refine ⟨hc,hp,?_,hz⟩
      intro hd
      rcases hp.dvd_mul.mp hd with h | h
      · exact (not_le_of_gt hz) (hceil p hp h)
      · exact hnd h
  have hprod : actualSmallPrimeProduct (m*N) cap z = actualSmallPrimeProduct N cap z := by
    simp only [actualSmallPrimeProduct,huniv]
  have hnative : actualSmallRosserPlusDensity (m*N) cap z L =
      actualSmallRosserPlusDensity N cap z L := by
    simp only [actualSmallRosserPlusDensity,actualSmallRosserSupport,actualSmallRosserPlus,hprod]
  have hsubset (d : ℕ) (hd : d∈S) : d ∈ actualSmallRosserSupport N cap z := by
    obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hd
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    rw [nativeSupport_eq_products N cap hwz]
    exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,
      fixedRoughSupport_subset_primeProduct_divisors (ordinaryRetainOdd L) N cap w z hv⟩,rfl⟩
  have hcop (d : ℕ) (hd : d∈S) : m.Coprime d := by
    have hsd := actualSmallRosserSupport_smallPrimeSupportedAt N cap z (hsubset d hd)
    by_contra hc
    obtain ⟨p,hp,hpm,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hpf := (Nat.mem_primeFactors.mpr ⟨hp,hpd,hsd.1⟩)
    exact (not_le_of_gt (hsd.2 p hpf)) (hceil p hp hpm)
  have hu := OriginalOrdinaryPresievedQuotientUpper.quotient_upper (ordinaryRetainOdd L)
    N m cap w z B hB hwB hwz hzcap
  have hden' := hden N hN heven cap (hwz.trans hzcap) z hwz hzmax L hL
  have hsum :
      (∑ d∈S, rho d*(chenPrimeAPCount N N (m*d)-chenCentrePrimeAPCount N N (m*d))) =
      (trueLogarithmicIntegral N/(Nat.totient m:ℝ))*physicalDensitySum S rho +
        (∑ d∈S, rho d*chenQuotientPrimeAPError N (trueLogarithmicIntegral N) (m*d)) -
        ∑ d∈S, rho d*chenCentrePrimeAPCount N N (m*d) := by
    unfold physicalDensitySum
    rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro d hd
    unfold chenQuotientPrimeAPError
    rw [Nat.totient_mul (hcop d hd),Nat.cast_mul]
    ring
  change _ ≤ ∑ d∈S, rho d*(chenPrimeAPCount N N (m*d)-chenCentrePrimeAPCount N N (m*d)) at hu
  rw [hsum] at hu
  rw [hnative]
  have hp := mul_le_mul_of_nonneg_left hden'
    (div_nonneg hli (Nat.cast_nonneg _ : (0:ℝ) ≤ Nat.totient m))
  change (trueLogarithmicIntegral N / (Nat.totient m:ℝ))*physicalDensitySum S rho ≤
    _ at hp
  rw [mul_add] at hp
  linarith only [hu,hp]

end
end ImbalancedChen.P5Z.OriginalOrdinaryPresievedDensityComparison

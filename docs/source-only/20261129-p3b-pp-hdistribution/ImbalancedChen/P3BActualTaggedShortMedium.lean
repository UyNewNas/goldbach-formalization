import ImbalancedChen.P3BActualCompactShortMedium
import ImbalancedChen.P4AUpperTaggedBetaAttachment

/-! Frozen `eq:current-PP`, below the one-factor threshold on the actual
upper tagged coefficient used by the original Full87 source. -/
namespace ImbalancedChen.P3BActualTaggedShortMedium

noncomputable section
open Classical Filter Finset Part3 P4B
open scoped BigOperators Topology
open P5Z.HBRightClosedDyadicRoles P5Z.ActualComputedWLocalScale
open P3BActualSmoothBlockOrders P3BActualSmoothFourierInsertion
open P3BActualSmoothCarrierWidening
open Part3.M001.F041Drappeau20261203 MeasureTheory

/-- Physical short moduli of the tagged coefficient, on its literal
carrier with no change to the rounded rough weight or small factor. -/
def shortModuli (N cap : ℕ) (w z : ℝ) : Finset ℕ :=
  (P4AUpperTaggedBetaAttachment.support N cap w z).filter
    (fun q => (q : ℝ) ≤ (N : ℝ)^(21/100 : ℝ))

/-- The signed PP estimate on the literal short part of the upper tagged
coefficient, including the actual occupied Medium rows. The coefficient
is constant across both parts of the discrepancy and uses the original
ALL/ANY and signed small-prime attachment. -/
theorem eventually_tagged_short_occupied_retained_modes
    (P K : ℕ) (hK : 2 ≤ K)
    {v b trim width kap alpha a : ℝ} (hv : 0 < v) (hvmax : v ≤ 1/1000)
    (hb : 0 < b) (hwidth : 0 < width)
    (hkap : 0 < kap) (hsmall : kap ≤ (v/2000)/200)
    (hreserve : trim + width < kap / (4 * (1 + kap)))
    (hshort : 18 * v < a) (hgapExponent : a < alpha)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b trim - alpha)
    (cap : ℕ → ℕ) (w z L : ℕ → ℝ) (tau : ℝ)
    (keep : ℕ → List ℕ → Bool) (tag : ℕ → ℕ → List Bool)
    (J₀ : ℕ) (hJ : 2 ≤ J₀)
    {Mₛ Hₛ Eₛ : ℕ+ → Type} [∀ l, Countable (Mₛ l)] [∀ l, Countable (Hₛ l)]
    [∀ l, MeasurableSpace (Mₛ l)] [∀ l, MeasurableSingletonClass (Mₛ l)]
    [∀ l, MeasurableSpace (Hₛ l)] [∀ l, MeasurableSingletonClass (Hₛ l)]
    [∀ l, Fintype (Eₛ l)]
    (t : ∀ l, Mₛ l → ℝ) (khol : ∀ l, Hₛ l → ℕ)
    (RM : ∀ l, Bool → Mₛ l → ℤ → ℂ) (RH : ∀ l, Bool → Hₛ l → ℕ → ℂ)
    (lambda : ∀ l, Eₛ l → ℝ) (RE : ∀ l, Bool → Eₛ l → ℤ → ℂ)
    (hClassical : ClassicalInputs Mₛ Hₛ Eₛ t khol RM RH lambda RE J₀
      (min (1 / 4 : ℝ) ((((v/2000) / 280) / 8) / (44 * (kap + 120))))) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      let Q := shortModuli N (cap N) (w N) (z N)
      let ρ := P4AUpperTaggedBetaAttachment.rho (keep N) (tag N)
        N (cap N) (w N) (z N) tau (L N)
      ∀ (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) (pair : List Block × List Block),
        pair ∈ blockPairBank N order →
        (∃ t : Fin 2 → Fin (N + 1), blockPairWeight K b trim width N j order pair t ≠ 0) →
        ∀ xi : EuclideanSpace ℝ (Fin 2), ‖xi‖ ≤ 1 + Real.log (N : ℝ) →
          ‖finiteProductSignedError (widenedCarrier width N) Q N (fun q => (ρ q : ℂ))
            (modeBlockMass K N j order pair xi)‖ ≤ D * N / Real.log N ^ P := by
  let Q (N : ℕ) := shortModuli N (cap N) (w N) (z N)
  let ρ (N : ℕ) := P4AUpperTaggedBetaAttachment.rho (keep N) (tag N) N (cap N) (w N) (z N) tau (L N)
  refine eventually_short_moduli_occupied_retained_modes P K hK hv hvmax hb hwidth hkap hsmall
    hreserve hshort hgapExponent hgap Q ρ ?_ J₀ hJ t khol RM RH lambda RE hClassical
  intro N _ q hq
  obtain ⟨hmod,hshort⟩ := mem_filter.mp hq
  exact ⟨Nat.pos_of_ne_zero (P4AUpperTaggedBetaAttachment.support_squarefree _ _ _ _ hmod).ne_zero,
    P4AUpperTaggedBetaAttachment.support_coprime_target _ _ _ _ hmod,
    P4AUpperTaggedBetaAttachment.rho_abs_le_one _ _ _ _ _ _ _ _ _, hshort⟩
/-- A nonzero tagged modulus above the one-factor cutoff has at least
two rough primes. The small and rough factors are the physical factors
read by the existing attached coefficient. -/
theorem nonshort_active_factors {N cap q : ℕ} (hN : 2 ≤ N)
    {w tau ell : ℝ} (hell : ell ≤ 1/1000)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool)
    (hq : q ∈ P4AUpperTaggedBetaAttachment.support N cap w ((N : ℝ)^(19/96 : ℝ)))
    (hne : P4AUpperTaggedBetaAttachment.rho keep tag N cap w
      ((N : ℝ)^(19/96 : ℝ)) tau ((N : ℝ)^ell) q ≠ 0)
    (hnot : q ∉ shortModuli N cap w ((N : ℝ)^(19/96 : ℝ))) :
    let z := (N : ℝ)^(19/96 : ℝ)
    ∃ a ∈ actualSmallRosserSupport N cap w, ∃ d ∈ P4AUpperTaggedParityCompiler.«universe» N cap w z,
      q = a*d ∧ (a : ℝ) < (N : ℝ)^ell ∧ 2 ≤ d.primeFactorsList.length := by
  intro z
  let L := (N : ℝ)^ell
  obtain ⟨⟨a,d⟩,had,rfl⟩ := mem_image.mp hq
  obtain ⟨ha,hd⟩ := mem_product.mp had
  let c := P4AUpperTaggedParityCompiler.coefficient keep tag N cap w z tau d
  have hval : c * (if 0 ≤ c then actualSmallRosserPlus N cap w L a
      else actualSmallRosserMinus N cap w L a) ≠ 0 := by
    rw [← P4AUpperTaggedBetaAttachment.rho_at_product keep tag N cap w z tau L ha hd]
    exact hne
  have haL : (a : ℝ) < L := by
    have hβ := (mul_ne_zero_iff.mp hval).2
    split_ifs at hβ
    · exact (actualSmallRosserPlus_active hβ).2.1
    · exact (actualSmallRosserMinus_active hβ).2.1
  refine ⟨a,ha,d,hd,rfl,haL,?_⟩
  by_contra hrank
  have hlen : d.primeFactorsList.length ≤ 1 := by omega
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : 0 < (N : ℝ) := zero_lt_one.trans_le hN'
  have hz : 1 ≤ z := Real.one_le_rpow hN' (by norm_num)
  have hbase : Squarefree (P2LowerFiniteCellRounding.roughProduct N cap w z) :=
    P2LowerFiniteCellRounding.roughProduct_squarefree N cap w z
  have hd0 := (P2LowerFiniteCellRounding.universe_squarefree N cap w z hd).ne_zero
  have hmem : (P2LowerFiniteCellRounding.roughProduct N cap w z).primeFactors =
      (roughPrimeUniverse N cap w z).toFinset := by
    have heq : (∏ p ∈ (roughPrimeUniverse N cap w z).toFinset, p) =
        (roughPrimeUniverse N cap w z).prod := by
      simpa using List.prod_toFinset (fun p : ℕ => p) (roughPrimeUniverse_nodup N cap w z)
    change (roughPrimeUniverse N cap w z).prod.primeFactors = _
    rw [← heq]
    exact Nat.primeFactors_prod (fun p hp => mem_roughPrimeUniverse_prime (List.mem_toFinset.mp hp))
  have hprime (p : ℕ) (hp : p ∈ d.primeFactorsList) : (p : ℝ) ≤ z := by
    have hf := Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp
    have hu : p ∈ (P2LowerFiniteCellRounding.roughProduct N cap w z).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hf,
        (Nat.dvd_of_mem_primeFactors hf).trans (Nat.mem_divisors.mp hd).1,hbase.ne_zero⟩
    rw [hmem] at hu
    exact (mem_roughPrimeUniverse_upper (List.mem_toFinset.mp hu)).le
  have hprod := List.prod_map_le_prod_map₀ (s := d.primeFactorsList)
    (fun p : ℕ => (p : ℝ)) (fun _ => z) (fun _ _ => Nat.cast_nonneg _) hprime
  have hdZ : (d : ℝ) ≤ z := by
    calc
      _ ≤ z ^ d.primeFactorsList.length := by
        simpa only [List.map_const',List.prod_replicate,actualNatList_cast_prod,
          Nat.prod_primeFactorsList hd0] using hprod
      _ ≤ z^1 := pow_le_pow_right₀ hz hlen
      _ = z := pow_one _
  apply hnot
  refine mem_filter.mpr ⟨hq,?_⟩
  calc
    ((a*d : ℕ) : ℝ) = (a : ℝ)*d := Nat.cast_mul _ _
    _ ≤ L*z := mul_le_mul haL.le hdZ (Nat.cast_nonneg _) (Real.rpow_nonneg hNpos.le _)
    _ = (N : ℝ)^(ell + (19/96 : ℝ)) := (Real.rpow_add hNpos _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN' (by linarith)


end
end ImbalancedChen.P3BActualTaggedShortMedium

import ImbalancedChen.P3BSelectedFibreSupport
import ImbalancedChen.Part3TwoLongRoughSigned
import Batteries.Tactic.OpenPrivate

/-! Exact rectangular form of the two selected occurrences of an occupied
rank-two chart. The two group caps and the complete cap are discharged
by the original owned-word geometry, rather than assumed anew.
Both the congruence and coprime mean are retained. -/

namespace ImbalancedChen.P3BActualTwoLongFibres
noncomputable section
open Classical Finset Filter Part3
open scoped BigOperators ArithmeticFunction Topology
open P3BActualHBSelectedOccurrence P3BActualModeSelectedFibres
open P3BActualSmoothFourierInsertion P3BActualSmoothBlockOrders
open P3BActualSmoothRoughCutoff P3BActualSmoothCarrierWidening
open P3BSelectedFibreSupport P3BBoundedDivisorFibres
open P5Z.ActualRoughHeathBrownWords P5Z.HBRightClosedDyadicRoles
open P5Z.ActualHBDyadicOccurrenceFamily P5Z.ActualHBDyadicProductWindow
open private twoLongDiscrepancyKernel twoLongProductError_eq_sum_kernel from ImbalancedChen.Part3TwoLongBrunComparison

def selectedCarrier : Block → Finset ℕ
  | .unit => {1}
  | .dyadic k => Ioc (2^k) (2^(k+1))

theorem mem_selectedCarrier {b : Block} {n : ℕ} :
    n ∈ selectedCarrier b ↔ Owns b n := by
  cases b <;> simp [selectedCarrier, Owns]

def selectedLongCoefficient (z y eta : ℝ) (order : Fin 3) (row : List Block)
    (hlen : row.length = 2 * (order.val + 1)) (i : Fin row.length) (n : ℕ) : ℂ :=
  blockValue z y ((roles order.val)[i.val]'(by rw [roles_length, ← hlen]; exact i.isLt))
    (row[i.val]'i.isLt) n * (n : ℂ)^(Complex.I * (eta : ℂ))

def selectedShortCoefficient (z y eta : ℝ) (order : Fin 3) (row : List Block)
    (i : Fin row.length) (n : ℕ) : ℂ :=
  orderScalar order * ((occurrenceFactors z y (roles order.val) row).eraseIdx i.val).prod n *
    (n : ℂ)^(Complex.I * (eta : ℂ))

private theorem selectedFactorization (z y : ℝ) (order : Fin 3) (row : List Block)
    (hlen : row.length = 2 * (order.val + 1)) (i : Fin row.length)
    (xi : EuclideanSpace ℝ (Fin 2)) (g : Fin 2) (d : ℕ × ℕ) :
    selectedArithmeticContribution z y order row hlen i d * factorPairMellin xi g d =
      selectedLongCoefficient z y (modeFrequency xi g) order row hlen i d.1 *
      selectedShortCoefficient z y (modeFrequency xi g) order row i d.2 := by
  unfold selectedArithmeticContribution factorPairMellin selectedLongCoefficient selectedShortCoefficient
  ring

private theorem selectedLong_nonzero_mem (z y eta : ℝ) (order : Fin 3) (row : List Block)
    (hlen : row.length = 2 * (order.val + 1)) (i : Fin row.length) (n : ℕ)
    (hn : selectedLongCoefficient z y eta order row hlen i n ≠ 0) :
    n ∈ selectedCarrier (row[i.val]'i.isLt) := by
  apply mem_selectedCarrier.mpr
  by_contra h
  apply hn
  simp [selectedLongCoefficient, blockValue, h]

private theorem sum_eq_of_mutual_support {ι : Type*} [DecidableEq ι]
    (S T : Finset ι) (w : ι → ℂ)
    (hST : ∀ i ∈ S, w i ≠ 0 → i ∈ T)
    (hTS : ∀ i ∈ T, w i ≠ 0 → i ∈ S) :
    (∑ i ∈ S, w i) = ∑ i ∈ T, w i := by
  have hS : (∑ i ∈ S ∩ T, w i) = ∑ i ∈ S, w i := by
    apply sum_subset inter_subset_left
    intro i hi hn
    by_contra hne
    exact hn (mem_inter.mpr ⟨hi, hST i hi hne⟩)
  have hT : (∑ i ∈ S ∩ T, w i) = ∑ i ∈ T, w i := by
    apply sum_subset inter_subset_right
    intro i hi hn
    by_contra hne
    exact hn (mem_inter.mpr ⟨hTS i hi hne, hi⟩)
  exact hS.symm.trans hT

private theorem swap_four_sums (S T C : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ n ∈ S, ∑ c ∈ C, ∑ v ∈ T, ∑ d ∈ C, F n c v d) =
    ∑ c ∈ C, ∑ d ∈ C, ∑ n ∈ S, ∑ v ∈ T, F n c v d := by
  rw [sum_comm (s := S) (t := C)]
  apply sum_congr rfl
  intro c _
  calc
    _ = ∑ n ∈ S, ∑ d ∈ C, ∑ v ∈ T, F n c v d := by
      apply sum_congr rfl
      intro n _
      exact sum_comm
    _ = _ := sum_comm

/-- Same Q and rho, literal selected long carriers, and the original
two complementary coefficients. The widened complete product cap
and the two individual original group caps are already proved. -/
theorem eventually_modeBlockError_eq_selected_twoLong
    (K : ℕ) {b kappa width a : ℝ} (hb : 0 < b) (hwidth : 0 < width)
    (ha : 0 < a) (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b kappa - a) :
    ∀ᶠ N : ℕ in atTop, ∀ (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
      (pair : List Block × List Block) (t : Fin 2 → Fin (N+1)),
      blockPairWeight K b kappa width N j order pair t ≠ 0 →
      ∀ (h₀ : pair.1.length = 2 * ((order 0).val + 1))
        (h₁ : pair.2.length = 2 * ((order 1).val + 1))
        (i₀ : Fin pair.1.length) (i₁ : Fin pair.2.length)
        (xi : EuclideanSpace ℝ (Fin 2)) (Q : Finset ℕ) (rho : ℕ → ℂ),
        let z := chartRoughness K j
        let y (i : Fin 2) := (2 * (2 : ℝ)^j i)^(1/3 : ℝ)
        let f := selectedLongCoefficient z (y 0) (modeFrequency xi 0) (order 0) pair.1 h₀ i₀
        let g := selectedLongCoefficient z (y 1) (modeFrequency xi 1) (order 1) pair.2 h₁ i₁
        let c := selectedShortCoefficient z (y 0) (modeFrequency xi 0) (order 0) pair.1 i₀
        let d := selectedShortCoefficient z (y 1) (modeFrequency xi 1) (order 1) pair.2 i₁
        finiteProductSignedError (widenedCarrier width N) Q N rho
          (modeBlockMass K N j order pair xi) =
        centerPhase j xi * ∑ q ∈ Q, rho q *
          ∑ u ∈ Icc 1 N, ∑ v ∈ Icc 1 N, c u * d v *
            twoLongProductError q N (u*v)
              (selectedCarrier (pair.1[i₀.val]'i₀.isLt))
              (selectedCarrier (pair.2[i₁.val]'i₁.isLt))
              (fun n k => f n * g k) := by
  filter_upwards [eventually_selected_pair_products_le_target K hb hwidth ha hgap,
    eventually_ge_atTop (2 : ℕ)] with N hCaps hN
  intro j order pair t hOcc h₀ h₁ i₀ i₁ xi Q rho z y f g c d
  let F := factorPairBank N
  let C := Icc 1 N
  let S := selectedCarrier (pair.1[i₀.val]'i₀.isLt)
  let T := selectedCarrier (pair.2[i₁.val]'i₁.isLt)
  let weight (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℂ :=
    centerPhase j xi * ((f p.1.1 * c p.1.2) * (g p.2.1 * d p.2.2))
  let product (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
    p.1.1 * p.1.2 * (p.2.1 * p.2.2)
  have hFactor₀ (p : ℕ × ℕ) :
      selectedArithmeticContribution z (y 0) (order 0) pair.1 h₀ i₀ p * factorPairMellin xi 0 p =
        f p.1 * c p.2 := selectedFactorization _ _ _ _ _ _ _ _ _
  have hFactor₁ (p : ℕ × ℕ) :
      selectedArithmeticContribution z (y 1) (order 1) pair.2 h₁ i₁ p * factorPairMellin xi 1 p =
        g p.1 * d p.2 := selectedFactorization _ _ _ _ _ _ _ _ _
  have hNonzero (p : (ℕ × ℕ) × (ℕ × ℕ)) (hp : weight p ≠ 0) :
      selectedArithmeticContribution z (y 0) (order 0) pair.1 h₀ i₀ p.1 ≠ 0 ∧
      selectedArithmeticContribution z (y 1) (order 1) pair.2 h₁ i₁ p.2 ≠ 0 := by
    have h := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hp).2)
    rw [← hFactor₀, ← hFactor₁] at h
    exact ⟨(mul_ne_zero_iff.mp h.1).1, (mul_ne_zero_iff.mp h.2).1⟩
  have hMass : modeBlockMass K N j order pair xi = finiteProductMass (F ×ˢ F) product weight := by
    funext m
    rw [modeBlockMass_eq_selected_fibres K N m j order pair h₀ h₁ i₀ i₁ xi]
    simp only [finiteProductMass, sum_product, F, product, weight, ← hFactor₀, ← hFactor₁]
    rfl
  rw [hMass, finiteProductSignedError_fibres _ _ _ _ _ _ _ (fun p _ hp => ?_)]
  · have hST (p : (ℕ × ℕ) × (ℕ × ℕ)) (hp : p ∈ F ×ˢ F) (hw : weight p ≠ 0) :
        p ∈ (S ×ˢ C) ×ˢ (T ×ˢ C) := by
      have h₀p := (mem_product.mp hp).1
      have h₁p := (mem_product.mp hp).2
      have hc₀ := (mem_product.mp (mem_filter.mp h₀p).1).2
      have hc₁ := (mem_product.mp (mem_filter.mp h₁p).1).2
      have hn := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hw).2
      exact mem_product.mpr ⟨mem_product.mpr ⟨selectedLong_nonzero_mem _ _ _ _ _ _ _ _ (mul_ne_zero_iff.mp hn.1).1, hc₀⟩,
        mem_product.mpr ⟨selectedLong_nonzero_mem _ _ _ _ _ _ _ _ (mul_ne_zero_iff.mp hn.2).1, hc₁⟩⟩
    have hTS (p : (ℕ × ℕ) × (ℕ × ℕ)) (hp : p ∈ (S ×ˢ C) ×ˢ (T ×ˢ C)) (hw : weight p ≠ 0) :
        p ∈ F ×ˢ F := by
      obtain ⟨ha₀, ha₁⟩ := hNonzero p hw
      obtain ⟨hCap₀, hCap₁⟩ := hCaps j order pair t hOcc h₀ h₁ i₀ i₁ p.1 p.2 ha₀ ha₁
      obtain ⟨hp₀, hp₁⟩ := mem_product.mp hp
      obtain ⟨hn₀, hc₀⟩ := mem_product.mp hp₀
      obtain ⟨hn₁, hc₁⟩ := mem_product.mp hp₁
      have hPos₀ : 0 < p.1.1 := (lower_pos _).trans_le (owns_bounds (mem_selectedCarrier.mp hn₀)).1
      have hPos₁ : 0 < p.2.1 := (lower_pos _).trans_le (owns_bounds (mem_selectedCarrier.mp hn₁)).1
      have hnCap₀ : p.1.1 ≤ N :=
        (Nat.le_mul_of_pos_right _ (mem_Icc.mp hc₀).1).trans hCap₀
      have hnCap₁ : p.2.1 ≤ N :=
        (Nat.le_mul_of_pos_right _ (mem_Icc.mp hc₁).1).trans hCap₁
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hPos₀, hnCap₀⟩, hc₀⟩, hCap₀⟩,
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hPos₁, hnCap₁⟩, hc₁⟩, hCap₁⟩⟩
    have hRect (q : ℕ) :
        (∑ p ∈ F ×ˢ F, weight p * finiteProductKernel q N (product p)) =
        ∑ p ∈ (S ×ˢ C) ×ˢ (T ×ˢ C), weight p * finiteProductKernel q N (product p) :=
      sum_eq_of_mutual_support _ _ _ (fun p hp h => hST p hp (mul_ne_zero_iff.mp h).1)
        (fun p hp h => hTS p hp (mul_ne_zero_iff.mp h).1)
    simp_rw [hRect]
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    rw [mul_left_comm (centerPhase j xi)]
    congr 1
    simp only [sum_product]
    rw [swap_four_sums S T C]
    simp only [twoLongProductError_eq_sum_kernel, mul_sum]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro k _
    dsimp only [weight, product]
    have hk : finiteProductKernel q N (n * u * (k * v)) =
        twoLongDiscrepancyKernel q N (u * v * n * k) := by
      rw [show n * u * (k * v) = u * v * n * k by ac_rfl]
      rfl
    rw [hk]
    ring
  · obtain ⟨h₀p, h₁p⟩ := hNonzero p hp
    exact selected_pair_product_mem_widenedCarrier hN hwidth hOcc h₀ h₁ i₀ i₁ p.1 p.2 h₀p h₁p


/-- Compress the two actual complementary products. This is a finite
coefficient, not an independent replacement of either group frequency. -/
def shortPairCoefficient (N : ℕ) (c d : ℕ → ℂ) : ℕ → ℂ :=
  finiteProductMass (Icc 1 N ×ˢ Icc 1 N) (fun p : ℕ × ℕ => p.1*p.2)
    (fun p => c p.1 * d p.2)

theorem sum_shortPairCoefficient_mul (N : ℕ) (c d F : ℕ → ℂ) :
    (∑ m ∈ Icc 1 (N*N), shortPairCoefficient N c d m * F m) =
      ∑ u ∈ Icc 1 N, ∑ v ∈ Icc 1 N, c u * d v * F (u*v) := by
  unfold shortPairCoefficient finiteProductMass
  simp only [sum_mul]
  rw [sum_comm]
  have hR : (∑ p ∈ Icc 1 N ×ˢ Icc 1 N, c p.1 * d p.2 * F (p.1*p.2)) =
      ∑ u ∈ Icc 1 N, ∑ v ∈ Icc 1 N, c u * d v * F (u*v) := by rw [sum_product]
  rw [← hR]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hu, hv⟩ := mem_product.mp hp
  obtain ⟨hu₁, hu₂⟩ := mem_Icc.mp hu
  obtain ⟨hv₁, hv₂⟩ := mem_Icc.mp hv
  have hprod : p.1*p.2 ∈ Icc 1 (N*N) :=
    mem_Icc.mpr ⟨Nat.mul_pos hu₁ hv₁, Nat.mul_le_mul hu₂ hv₂⟩
  rw [sum_eq_single (p.1*p.2)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · exact fun h => (h hprod).elim

/-- The actual short coefficient vanishes above any proved bound on
its nonzero contributing products. -/
theorem shortPairCoefficient_eq_zero_of_bound
    (N : ℕ) (c d : ℕ → ℂ) {B : ℝ} {m : ℕ}
    (hBound : ∀ u ∈ Icc 1 N, ∀ v ∈ Icc 1 N,
      c u ≠ 0 → d v ≠ 0 → ((u*v : ℕ) : ℝ) ≤ B)
    (hm : B < (m : ℝ)) : shortPairCoefficient N c d m = 0 := by
  unfold shortPairCoefficient finiteProductMass
  apply sum_eq_zero
  intro p hp
  split_ifs with he
  · by_contra hn
    obtain ⟨hc, hd⟩ := mul_ne_zero_iff.mp hn
    have h := hBound p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2 hc hd
    change p.1*p.2 = m at he
    rw [he] at h
    exact (not_le_of_gt hm) h
  · rfl

set_option maxHeartbeats 800000 in
/-- Compress the actual two complementary products to the exact joint
signed error on a short-product carrier, with the original centre
phase outside. Both frequencies and the complete coprime mean survive. -/
theorem eventually_modeBlockError_eq_twoLongJointSignedError
    (K : ℕ) {b kappa width a : ℝ} (hb : 0 < b) (hwidth : 0 < width)
    (ha : 0 < a) (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b kappa - a) :
    ∀ᶠ N : ℕ in atTop, ∀ (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
      (pair : List Block × List Block) (t : Fin 2 → Fin (N+1)),
      blockPairWeight K b kappa width N j order pair t ≠ 0 →
      ∀ (h₀ : pair.1.length = 2 * ((order 0).val + 1))
        (h₁ : pair.2.length = 2 * ((order 1).val + 1))
        (i₀ : Fin pair.1.length) (i₁ : Fin pair.2.length)
        (xi : EuclideanSpace ℝ (Fin 2)) (Q : Finset ℕ) (rho : ℕ → ℂ),
        let z := chartRoughness K j
        let y (i : Fin 2) := (2 * (2 : ℝ)^j i)^(1/3 : ℝ)
        let f := selectedLongCoefficient z (y 0) (modeFrequency xi 0) (order 0) pair.1 h₀ i₀
        let g := selectedLongCoefficient z (y 1) (modeFrequency xi 1) (order 1) pair.2 h₁ i₁
        let c := selectedShortCoefficient z (y 0) (modeFrequency xi 0) (order 0) pair.1 i₀
        let d := selectedShortCoefficient z (y 1) (modeFrequency xi 1) (order 1) pair.2 i₁
        finiteProductSignedError (widenedCarrier width N) Q N rho
          (modeBlockMass K N j order pair xi) =
        centerPhase j xi * twoLongJointSignedError Q (Icc 1 (N*N))
          (selectedCarrier (pair.1[i₀.val]'i₀.isLt))
          (selectedCarrier (pair.2[i₁.val]'i₁.isLt)) N rho
          (fun m n k => shortPairCoefficient N c d m * (f n * g k)) := by
  filter_upwards [eventually_modeBlockError_eq_selected_twoLong K hb hwidth ha hgap] with N hN
  intro j order pair t hOcc h₀ h₁ i₀ i₁ xi Q rho z y f g c d
  rw [hN j order pair t hOcc h₀ h₁ i₀ i₁ xi Q rho]
  congr 1
  unfold twoLongJointSignedError
  apply sum_congr rfl
  intro q _
  congr 1
  rw [twoLongJointError_factor_short]
  exact (sum_shortPairCoefficient_mul N c d (fun m => twoLongProductError q N m
    (selectedCarrier (pair.1[i₀.val]'i₀.isLt))
    (selectedCarrier (pair.2[i₁.val]'i₁.isLt)) (fun n k => f n * g k))).symm

end
end ImbalancedChen.P3BActualTwoLongFibres

#print axioms ImbalancedChen.P3BActualTwoLongFibres.eventually_modeBlockError_eq_selected_twoLong


#print axioms ImbalancedChen.P3BActualTwoLongFibres.sum_shortPairCoefficient_mul
#print axioms ImbalancedChen.P3BActualTwoLongFibres.shortPairCoefficient_eq_zero_of_bound
#print axioms ImbalancedChen.P3BActualTwoLongFibres.eventually_modeBlockError_eq_twoLongJointSignedError

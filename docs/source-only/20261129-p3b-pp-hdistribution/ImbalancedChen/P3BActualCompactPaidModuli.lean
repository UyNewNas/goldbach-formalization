import ImbalancedChen.P3BActualCompactRankTwoMedium

/-! The disjoint low-modulus and rough-rank-two contributions to the original
compact retained modes. The remaining support is at rough rank at least three. -/

namespace ImbalancedChen.P5Z.ActualCompactRankTwo

noncomputable section
open Classical Filter Finset
open scoped BigOperators Topology
open Part3 P4B P3BActualAttachedCoarseCap
open P3BActualSmoothBlockOrders P3BActualSmoothFourierInsertion P3BActualSmoothCarrierWidening
open ActualComputedWLocalScale
open Part3.M001.F041Drappeau20261203 MeasureTheory
open private roughSupportTwo from ImbalancedChen.P3BActualCompactRankTwo
open private signedError_filter_active from ImbalancedChen.P3BAll16ComputedWFourier

/-- The active physical moduli paid by either the low-modulus estimate or
the rough-rank-two estimate. -/
def shortOrRankTwoModuli (e h epsilon : ℝ) (m N : ℕ) (cap : ℕ → ℕ) : Finset ℕ :=
  compactShortModuli e h epsilon m N cap ∪
    (rankTwoModuli e h epsilon m N cap ∩ activeModuli e h epsilon m N cap)

/-- The uncovered active moduli exceed the low cutoff and their literal
rough factor contains at least three primes. The small factor retains the
original strict level. -/
theorem compact_unpaid_modulus_factors
    {e h epsilon : ℝ} {m N : ℕ} (cap : ℕ → ℕ) (hN : 2 ≤ N)
    (he : e ≤ 1 / 384) (hepsilon : epsilon ≤ e)
    {q : ℕ} (hq : q ∈ activeModuli e h epsilon m N cap \
      shortOrRankTwoModuli e h epsilon m N cap) :
    let w := (N : ℝ) ^ (epsilon ^ 2)
    let z := (N : ℝ) ^ thirdPrefixRho
    let retain := actualExtendedThirdCompactUpperPolicy e h m N false
    (N : ℝ) ^ (21 / 100 : ℝ) < (q : ℝ) ∧
      ∃ s ∈ actualSmallRosserSupport N (cap N) w,
        ∃ d ∈ fixedRoughSupport retain N (cap N) w z,
          q = s * d ∧ (s : ℝ) < (N : ℝ) ^ epsilon ∧
            fixedRoughCoefficient retain N (cap N) w z d ≠ 0 ∧
            3 ≤ d.primeFactorsList.length := by
  intro w z retain
  obtain ⟨hactive, hunpaid⟩ := Finset.mem_sdiff.mp hq
  have hlarge : (N : ℝ) ^ (21 / 100 : ℝ) < q := by
    apply lt_of_not_ge
    intro hle
    exact hunpaid (mem_union_left _ (mem_filter.mpr ⟨hactive, hle⟩))
  obtain ⟨s, hs, d, hd, hprod, hsLevel, hdne⟩ :=
    actualSmallRoughRho_ne_zero_factors retain N (cap N) w z ((N : ℝ) ^ epsilon)
      (by simpa only [attachedUpperCoefficient, one_mul, retain, w, z] using
        (mem_filter.mp hactive).2)
  refine ⟨hlarge, s, hs, d, hd, hprod, hsLevel, hdne, ?_⟩
  by_contra hrank
  by_cases htwo : d.primeFactorsList.length = 2
  · have hTwo : q ∈ rankTwoModuli e h epsilon m N cap := by
      apply mem_image.mpr
      exact ⟨(s, d), mem_product.mpr ⟨hs, mem_filter.mpr ⟨hd, htwo⟩⟩, hprod.symm⟩
    exact hunpaid (mem_union_right _ (mem_inter.mpr ⟨hTwo, hactive⟩))
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans_le hNreal
  have hz : 1 ≤ z := Real.one_le_rpow hNreal (by norm_num [thirdPrefixRho])
  have hdpos := (fixedRoughSupport_squarefree retain N (cap N) w z hd).ne_zero
  have hBound := List.prod_map_le_prod_map₀ (s := d.primeFactorsList)
    (fun p : ℕ => (p : ℝ)) (fun _ : ℕ => z) (fun p _ => Nat.cast_nonneg p)
    (fun p hp => (mem_roughPrimeUniverse_upper
      (fixedRoughSupport_primeFactors_mem retain N (cap N) w z hd
        (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp))).le)
  have hdLevel : (d : ℝ) ≤ z := calc
    (d : ℝ) ≤ z ^ d.primeFactorsList.length := by
      simpa only [List.map_const', List.prod_replicate, actualNatList_cast_prod,
        Nat.prod_primeFactorsList hdpos] using hBound
    _ ≤ z ^ (1 : ℕ) := pow_le_pow_right₀ hz (by omega)
    _ = z := pow_one _
  exact hlarge.not_ge (calc
    (q : ℝ) = (s : ℝ) * (d : ℝ) := by rw [hprod, Nat.cast_mul]
    _ ≤ (N : ℝ) ^ epsilon * z :=
      mul_le_mul hsLevel.le hdLevel (Nat.cast_nonneg _) (Real.rpow_nonneg hNpos.le _)
    _ = (N : ℝ) ^ (epsilon + thirdPrefixRho) := (Real.rpow_add hNpos _ _).symm
    _ ≤ (N : ℝ) ^ (21 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hNreal (by
        norm_num [thirdPrefixRho]
        linarith only [he, hepsilon]))

/-- The low and rank-two parts jointly pay the retained modes once per
active modulus, with the original signed coefficient and coprime mean. -/
theorem eventually_compact_short_or_rankTwo_occupied_retained_modes
    (P K : ℕ) (hK : 2 ≤ K)
    {v b trim width kap alpha a : ℝ} (hv : 0 < v) (hvmax : v ≤ 1/1000)
    (hb : 0 < b) (hwidth : 0 < width)
    (hkap : 0 < kap) (hsmall : kap ≤ (v/2000)/200)
    (hreserve : trim + width < kap / (4 * (1 + kap)))
    (hshort : 18 * v < a) (hgapExponent : a < alpha)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b trim - alpha)
    {e h epsilon : ℝ} (he₀ : 0 ≤ e) (he : e ≤ 1/384) (hε : 0 < epsilon) (hepsilon : epsilon ≤ e)
    (mesh : ℕ) (cap : ℕ → ℕ) (J₀ : ℕ) (hJ : 2 ≤ J₀)
    {Mₛ Hₛ Eₛ : ℕ+ → Type} [∀ z, Countable (Mₛ z)] [∀ z, Countable (Hₛ z)]
    [∀ z, MeasurableSpace (Mₛ z)] [∀ z, MeasurableSingletonClass (Mₛ z)]
    [∀ z, MeasurableSpace (Hₛ z)] [∀ z, MeasurableSingletonClass (Hₛ z)]
    [∀ z, Fintype (Eₛ z)]
    (t : ∀ z, Mₛ z → ℝ) (khol : ∀ z, Hₛ z → ℕ)
    (RM : ∀ z, Bool → Mₛ z → ℤ → ℂ) (RH : ∀ z, Bool → Hₛ z → ℕ → ℂ)
    (lambda : ∀ z, Eₛ z → ℝ) (RE : ∀ z, Bool → Eₛ z → ℤ → ℂ)
    (hClassical : ClassicalInputs Mₛ Hₛ Eₛ t khol RM RH lambda RE J₀
      (min (1 / 4 : ℝ) ((((v/2000) / 280) / 8) / (44 * (kap + 120))))) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      let Q := shortOrRankTwoModuli e h epsilon mesh N cap
      let ρ := attachedUpperCoefficient 1 thirdPrefixRho epsilon
        (fun M => actualExtendedThirdCompactUpperPolicy e h mesh M false) cap N
      ∀ (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) (pair : List HBRightClosedDyadicRoles.Block × List HBRightClosedDyadicRoles.Block),
        pair ∈ blockPairBank N order →
        (∃ t : Fin 2 → Fin (N + 1), blockPairWeight K b trim width N j order pair t ≠ 0) →
        ∀ xi : EuclideanSpace ℝ (Fin 2), ‖xi‖ ≤ 1 + Real.log (N : ℝ) →
          ‖finiteProductSignedError (widenedCarrier width N) Q N (fun q => (ρ q : ℂ))
            (modeBlockMass K N j order pair xi)‖ ≤ D * N / Real.log N ^ P := by
  obtain ⟨D₁, hD₁, hLow⟩ := eventually_compact_short_subset_occupied_retained_modes P K hK
    hv hvmax hb hwidth hkap hsmall hreserve hshort hgapExponent hgap he₀ he hepsilon mesh cap
    (fun N => compactShortModuli e h epsilon mesh N cap \ rankTwoModuli e h epsilon mesh N cap)
    (fun _ => sdiff_subset) J₀ hJ t khol RM RH lambda RE hClassical
  obtain ⟨D₂, hD₂, hTwo⟩ := eventually_compact_rankTwo_occupied_retained_modes P K hK
    hv hvmax hb hwidth hkap hsmall hreserve hshort hgapExponent hgap he₀ he hε hepsilon
    mesh cap J₀ hJ t khol RM RH lambda RE hClassical
  refine ⟨D₁ + D₂, by positivity, ?_⟩
  filter_upwards [hLow, hTwo] with N hLowN hTwoN
  intro Q ρ j order pair hbank hocc xi hxi
  let L := compactShortModuli e h epsilon mesh N cap
  let R := rankTwoModuli e h epsilon mesh N cap
  let S := activeModuli e h epsilon mesh N cap
  have hL : L ⊆ S := filter_subset _ _
  have hR : R ∩ S = R.filter (fun q => ρ q ≠ 0) := by
    ext q
    simp only [R, S, activeModuli, mem_inter, mem_filter]
    exact ⟨fun hq => ⟨hq.1, hq.2.2⟩, fun hq => ⟨hq.1,
      rankTwoModuli_subset e h epsilon mesh N cap hq.1, hq.2⟩⟩
  have hUnion : (L \ R) ∪ (R ∩ S) = Q := by
    ext q
    simp only [Q, shortOrRankTwoModuli, mem_union, Finset.mem_sdiff, mem_inter]
    constructor
    · rintro (hq | hq)
      · exact Or.inl hq.1
      · exact Or.inr hq
    · rintro (hq | hq)
      · by_cases hr : q ∈ R
        · exact Or.inr ⟨hr, hL hq⟩
        · exact Or.inl ⟨hq, hr⟩
      · exact Or.inr hq
  have hDisjoint : Disjoint (L \ R) (R ∩ S) :=
    Finset.disjoint_left.mpr fun _ hl hr => (Finset.mem_sdiff.mp hl).2 (mem_inter.mp hr).1
  let E (T : Finset ℕ) : ℂ :=
    finiteProductSignedError (widenedCarrier width N) T N (fun q => (ρ q : ℂ))
      (modeBlockMass K N j order pair xi)
  change ‖E Q‖ ≤ _
  have hSplit : E Q = E (L \ R) + E (R ∩ S) := by
    rw [← hUnion]
    unfold E finiteProductSignedError
    rw [sum_union hDisjoint]
  have hZero : E (R ∩ S) = E R := by
    rw [hR]
    exact signedError_filter_active _ _ _ _ _
  rw [hSplit, hZero]
  calc
    _ ≤ ‖E (L \ R)‖ + ‖E R‖ := norm_add_le _ _
    _ ≤ D₁ * N / Real.log N ^ P + D₂ * N / Real.log N ^ P :=
      add_le_add (hLowN j order pair hbank hocc xi hxi) (hTwoN j order pair hbank hocc xi hxi)
    _ = _ := by rw [add_mul, add_div]

end

end ImbalancedChen.P5Z.ActualCompactRankTwo

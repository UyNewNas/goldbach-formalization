import ImbalancedChen.P3BM001SmoothRoughSplit
import ImbalancedChen.P3BM001LambdaReindex

/-!
# The actual physical moduli behind a fixed Lambda block

The source of every term is the original pair `(q2,q3)` in the physical
factor carriers. Its four factors are constructed from its prime powers;
no split witness or support-equivalence hypothesis is supplied by a caller.
The finite image identity and its injectivity preserve each signed term
exactly once before applying the already proved Lambda reindexing.
-/

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators

def canonicalFactors (z : ℝ) (q : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((smoothPart z q.1, smoothPart z q.2), (roughPart z q.1, roughPart z q.2))

def physicalFactors (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  (p.2.1 * p.1.1, p.2.2 * p.1.2)

def lambdaFactorTuples (a : MediumAtom) (D R Is It Iu Iv : Finset ℕ) :
    Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((Is ×ˢ It) ×ˢ (Iu ×ˢ Iv)).filter fun p =>
    p.1.1 * p.1.2 ∈ D ∧ p.2.1 * p.2.2 ∈ R ∧
      p.2.1 * p.1.1 ∈ factorCarrier a.Q2 ∧
      p.2.2 * p.1.2 ∈ factorCarrier a.Q3

/-- A block of actual physical moduli, selected by their unique prime-power
split. Every condition is a predicate on the original q2,q3 pair. -/
def selectedModuli (a : MediumAtom) (z : ℝ)
    (D R Is It Iu Iv : Finset ℕ) : Finset (ℕ × ℕ) :=
  (factorCarrier a.Q2 ×ˢ factorCarrier a.Q3).filter fun q =>
    smoothPart z q.1 ∈ Is ∧ smoothPart z q.2 ∈ It ∧
    roughPart z q.1 ∈ Iu ∧ roughPart z q.2 ∈ Iv ∧
    smoothPart z q.1 * smoothPart z q.2 ∈ D ∧
    roughPart z q.1 * roughPart z q.2 ∈ R

private theorem actualLambda_factorCarrier_pos {X : ℝ} (hX : 1 ≤ X)
    {n : ℕ} (hn : n ∈ factorCarrier X) : 0 < n := by
  have hx : X ≤ (n : ℝ) := (Nat.le_ceil X).trans
    (by exact_mod_cast (mem_Icc.mp hn).1)
  exact_mod_cast (zero_lt_one.trans_le (hX.trans hx))

private theorem physicalFactors_canonicalFactors (z : ℝ) (q : ℕ × ℕ)
    (h2 : 0 < q.1) (h3 : 0 < q.2) :
    physicalFactors (canonicalFactors z q) = q := by
  apply Prod.ext
  · exact (Nat.mul_comm _ _).trans (smoothPart_mul_roughPart z h2)
  · exact (Nat.mul_comm _ _).trans (smoothPart_mul_roughPart z h3)

private theorem canonicalFactors_physicalFactors
    (a : MediumAtom) (z : ℝ) (D R Is It Iu Iv : Finset ℕ)
    (hIs : ∀ s ∈ Is, IsSmooth z s) (hIt : ∀ t ∈ It, IsSmooth z t)
    (hIu : ∀ u ∈ Iu, IsRough z u) (hIv : ∀ v ∈ Iv, IsRough z v)
    {p : (ℕ × ℕ) × (ℕ × ℕ)} (hp : p ∈ lambdaFactorTuples a D R Is It Iu Iv) :
    canonicalFactors z (physicalFactors p) = p := by
  obtain ⟨hp, _⟩ := mem_filter.mp hp
  obtain ⟨hst, huv⟩ := mem_product.mp hp
  obtain ⟨hs, ht⟩ := mem_product.mp hst
  obtain ⟨hu, hv⟩ := mem_product.mp huv
  have h2 := canonical_split_eq (hIs _ hs) (hIu _ hu) (Nat.mul_comm p.1.1 p.2.1)
  have h3 := canonical_split_eq (hIt _ ht) (hIv _ hv) (Nat.mul_comm p.1.2 p.2.2)
  have hs' : smoothPart z (p.2.1 * p.1.1) = p.1.1 :=
    congrArg (fun v : ℕ × ℕ => v.1) h2
  have ht' : smoothPart z (p.2.2 * p.1.2) = p.1.2 :=
    congrArg (fun v : ℕ × ℕ => v.1) h3
  have hu' : roughPart z (p.2.1 * p.1.1) = p.2.1 :=
    congrArg (fun v : ℕ × ℕ => v.2) h2
  have hv' : roughPart z (p.2.2 * p.1.2) = p.2.2 :=
    congrArg (fun v : ℕ × ℕ => v.2) h3
  exact Prod.ext (Prod.ext hs' ht') (Prod.ext hu' hv')

private theorem canonicalFactors_mem_lambdaFactorTuples
    (a : MediumAtom) (z : ℝ) (D R Is It Iu Iv : Finset ℕ)
    (hQ2 : 1 ≤ a.Q2) (hQ3 : 1 ≤ a.Q3)
    {q : ℕ × ℕ} (hq : q ∈ selectedModuli a z D R Is It Iu Iv) :
    canonicalFactors z q ∈ lambdaFactorTuples a D R Is It Iu Iv := by
  obtain ⟨hq, hs, ht, hu, hv, hd, hr⟩ := mem_filter.mp hq
  obtain ⟨hq2, hq3⟩ := mem_product.mp hq
  have hphys := physicalFactors_canonicalFactors z q
    (actualLambda_factorCarrier_pos hQ2 hq2) (actualLambda_factorCarrier_pos hQ3 hq3)
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨mem_product.mpr ⟨hs, ht⟩,
    mem_product.mpr ⟨hu, hv⟩⟩, hd, hr, ?_, ?_⟩
  · change (physicalFactors (canonicalFactors z q)).1 ∈ factorCarrier a.Q2
    simpa only [hphys] using hq2
  · change (physicalFactors (canonicalFactors z q)).2 ∈ factorCarrier a.Q3
    simpa only [hphys] using hq3

private theorem physicalFactors_mem_selectedModuli
    (a : MediumAtom) (z : ℝ) (D R Is It Iu Iv : Finset ℕ)
    (hIs : ∀ s ∈ Is, IsSmooth z s) (hIt : ∀ t ∈ It, IsSmooth z t)
    (hIu : ∀ u ∈ Iu, IsRough z u) (hIv : ∀ v ∈ Iv, IsRough z v)
    {p : (ℕ × ℕ) × (ℕ × ℕ)} (hp : p ∈ lambdaFactorTuples a D R Is It Iu Iv) :
    physicalFactors p ∈ selectedModuli a z D R Is It Iu Iv := by
  have hcan := canonicalFactors_physicalFactors a z D R Is It Iu Iv hIs hIt hIu hIv hp
  obtain ⟨hp, hd, hr, hq2, hq3⟩ := mem_filter.mp hp
  obtain ⟨hst, huv⟩ := mem_product.mp hp
  obtain ⟨hs, ht⟩ := mem_product.mp hst
  obtain ⟨hu, hv⟩ := mem_product.mp huv
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨hq2, hq3⟩, ?_⟩
  change (canonicalFactors z (physicalFactors p)).1.1 ∈ Is ∧
    (canonicalFactors z (physicalFactors p)).1.2 ∈ It ∧
    (canonicalFactors z (physicalFactors p)).2.1 ∈ Iu ∧
    (canonicalFactors z (physicalFactors p)).2.2 ∈ Iv ∧
    (canonicalFactors z (physicalFactors p)).1.1 *
      (canonicalFactors z (physicalFactors p)).1.2 ∈ D ∧
    (canonicalFactors z (physicalFactors p)).2.1 *
      (canonicalFactors z (physicalFactors p)).2.2 ∈ R
  rw [hcan]
  exact ⟨hs, ht, hu, hv, hd, hr⟩

/-- Both directions of the support identity are constructed from the
actual canonical split, with no externally supplied decomposition witness. -/
theorem selectedModuli_eq_image_lambdaFactorTuples
    (a : MediumAtom) (z : ℝ) (D R Is It Iu Iv : Finset ℕ)
    (hQ2 : 1 ≤ a.Q2) (hQ3 : 1 ≤ a.Q3)
    (hIs : ∀ s ∈ Is, IsSmooth z s) (hIt : ∀ t ∈ It, IsSmooth z t)
    (hIu : ∀ u ∈ Iu, IsRough z u) (hIv : ∀ v ∈ Iv, IsRough z v) :
    selectedModuli a z D R Is It Iu Iv =
      (lambdaFactorTuples a D R Is It Iu Iv).image physicalFactors := by
  ext q
  constructor
  · intro hq
    obtain ⟨hpair, _⟩ := mem_filter.mp hq
    obtain ⟨h2, h3⟩ := mem_product.mp hpair
    exact mem_image.mpr ⟨canonicalFactors z q,
      canonicalFactors_mem_lambdaFactorTuples a z D R Is It Iu Iv hQ2 hQ3 hq,
      physicalFactors_canonicalFactors z q (actualLambda_factorCarrier_pos hQ2 h2)
        (actualLambda_factorCarrier_pos hQ3 h3)⟩
  · intro hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact physicalFactors_mem_selectedModuli a z D R Is It Iu Iv hIs hIt hIu hIv hp

/-- Exact reindexing for arbitrary signed complex weights on the original
physical q2,q3 pairs; prime-power uniqueness supplies injectivity. -/
theorem sum_selectedModuli_eq_lambdaFactorTuples
    (a : MediumAtom) (z : ℝ) (D R Is It Iu Iv : Finset ℕ)
    (hQ2 : 1 ≤ a.Q2) (hQ3 : 1 ≤ a.Q3)
    (hIs : ∀ s ∈ Is, IsSmooth z s) (hIt : ∀ t ∈ It, IsSmooth z t)
    (hIu : ∀ u ∈ Iu, IsRough z u) (hIv : ∀ v ∈ Iv, IsRough z v)
    (f : (ℕ × ℕ) → ℂ) :
    (∑ q ∈ selectedModuli a z D R Is It Iu Iv, f q) =
      ∑ p ∈ lambdaFactorTuples a D R Is It Iu Iv, f (physicalFactors p) := by
  rw [selectedModuli_eq_image_lambdaFactorTuples a z D R Is It Iu Iv hQ2 hQ3
    hIs hIt hIu hIv]
  apply sum_image
  intro p hp p' hp' heq
  calc
    p = canonicalFactors z (physicalFactors p) :=
      (canonicalFactors_physicalFactors a z D R Is It Iu Iv hIs hIt hIu hIv hp).symm
    _ = canonicalFactors z (physicalFactors p') := congrArg (canonicalFactors z) heq
    _ = p' := canonicalFactors_physicalFactors a z D R Is It Iu Iv hIs hIt hIu hIv hp'

/-- The original signed factorized discrepancy restricted to one actual
block. All d values in the block remain inside this single sum. -/
def actualLambdaBlockSignedError (a : MediumAtom) (z : ℝ)
    (D R Is It Iu Iv : Finset ℕ) : ℂ :=
  ∑ q ∈ factorCarrier a.Q1, a.gamma1 q *
    ∑ p ∈ selectedModuli a z D R Is It Iu Iv,
      a.gamma2 p.1 * a.gamma3 p.2 * a.discrepancy (q * p.1 * p.2)

/-- Literal ana:Lambda now reindexes the original physical moduli on the
block, retaining the same gamma1, gamma2, gamma3 and discrepancy. -/
theorem actualLambdaBlockSignedError_eq_literalLambda
    (a : MediumAtom) (z : ℝ) (D R Is It Iu Iv : Finset ℕ)
    (hQ2 : 1 ≤ a.Q2) (hQ3 : 1 ≤ a.Q3)
    (hIs : ∀ s ∈ Is, IsSmooth z s) (hIt : ∀ t ∈ It, IsSmooth z t)
    (hIu : ∀ u ∈ Iu, IsRough z u) (hIv : ∀ v ∈ Iv, IsRough z v) :
    actualLambdaBlockSignedError a z D R Is It Iu Iv =
      ∑ q ∈ factorCarrier a.Q1, a.gamma1 q *
        ∑ d ∈ D, ∑ r ∈ R,
          literalLambda a Is It Iu Iv d r * a.discrepancy (q * d * r) := by
  rw [literalLambda_signedBlock_reindex a (factorCarrier a.Q1) D R Is It Iu Iv
    (fun s hs => (hIs s hs).1) (fun t ht => (hIt t ht).1)
    (fun u hu => (hIu u hu).1) (fun v hv => (hIv v hv).1)]
  unfold actualLambdaBlockSignedError
  apply sum_congr rfl
  intro q _
  congr 1
  rw [sum_selectedModuli_eq_lambdaFactorTuples a z D R Is It Iu Iv hQ2 hQ3
    hIs hIt hIu hIv]
  simp only [lambdaFactorTuples, sum_filter, sum_product, physicalFactors]

end
end ImbalancedChen.Part3.M001

import ImbalancedChen.P3BM001ActualLambda

/-!
# Exact-product deletion before the literal Lambda Cauchy step

The signed residue, original alpha interval, original complex coefficients
and primitive-coprime mean are retained.  The exact equality `n*m = a`
is removed before squaring.  The elementary coprimality argument uses
only the original active-gamma gates from `MediumAdmissible`.

No distribution estimate or bound for the deleted first moment is assumed
or asserted here.  All d values in one block remain in the common sum.
-/

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators

/-- Literal manuscript C_r(m), on the unchanged alpha interval. -/
def dispersionC (a : MediumAtom) (ell r m : ℕ) : ℂ :=
  (if Nat.Coprime m (ell * r) then (1 : ℂ) else 0) *
    (∑ n ∈ a.alphaCarrier,
      if Nat.Coprime n (ell * r) then a.alpha n else 0) /
    (Nat.totient (ell * r) : ℂ)

/-- Literal manuscript X'_r(m): the exact product is deleted inside the
original coprime alpha sum, before Cauchy or any norm is taken. -/
def deletedX (a : MediumAtom) (ell r m : ℕ) : ℂ :=
  ∑ n ∈ a.alphaCarrier,
    if Nat.Coprime n (ell * r) then
      a.alpha n *
        ((if (((n * m : ℕ) : ℤ) % ((ell * r : ℕ) : ℤ) =
            a.residue % ((ell * r : ℕ) : ℤ)) then (1 : ℂ) else 0) -
          (if ((n * m : ℕ) : ℤ) = a.residue then (1 : ℂ) else 0))
    else 0

/-- The original signed first moment on the exact product.  This term
has no modulus argument and uses the integer residue without natAbs. -/
def exactProductMass (a : MediumAtom) : ℂ :=
  ∑ n ∈ a.alphaCarrier, ∑ m ∈ a.betaCarrier,
    a.alpha n * a.beta m *
      (if ((n * m : ℕ) : ℤ) = a.residue then (1 : ℂ) else 0)

/-- The complete signed (q,d,m) sum to which one Cauchy inequality is
applied.  Lambda and all its complex signs remain inside the r sum. -/
def deletedSignedBlock (a : MediumAtom) (D R Is It Iu Iv : Finset ℕ) : ℂ :=
  ∑ q ∈ factorCarrier a.Q1, ∑ d ∈ D, ∑ m ∈ a.betaCarrier,
    (a.gamma1 q * a.beta m) *
      (∑ r ∈ R, literalLambda a Is It Iu Iv d r *
        (deletedX a (q * d) r m - dispersionC a (q * d) r m))

/-- The deleted exact product remains a linear correction with the
same original signed coefficient in every supported q,d,r term. -/
def exactProductSignedBlock (a : MediumAtom) (D R Is It Iu Iv : Finset ℕ) : ℂ :=
  ∑ q ∈ factorCarrier a.Q1, ∑ d ∈ D, ∑ r ∈ R,
    a.gamma1 q * literalLambda a Is It Iu Iv d r * exactProductMass a

private theorem product_coprime_of_reduced_congruence
    {residue : ℤ} {q n m : ℕ}
    (ha : Nat.Coprime q residue.natAbs)
    (h : ((n * m : ℕ) : ℤ) % (q : ℤ) = residue % (q : ℤ)) :
    Nat.Coprime n q ∧ Nat.Coprime m q := by
  have ha' : Int.gcd residue (q : ℤ) = 1 := by
    simpa only [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm] using ha.gcd_eq_one
  have hg : Int.gcd ((n * m : ℕ) : ℤ) (q : ℤ) = 1 := by
    rw [← Int.gcd_emod ((n * m : ℕ) : ℤ) (q : ℤ), h, Int.gcd_emod, ha']
  have hnm : Nat.Coprime (n * m) q := by
    simpa [Int.gcd, Int.natAbs_mul] using hg
  exact Nat.coprime_mul_iff_left.mp hnm

private theorem primitiveKernel_eq_deleted (a : MediumAtom) (q n m : ℕ)
    (ha : Nat.Coprime q a.residue.natAbs) :
    a.alpha n *
        ((if (((n * m : ℕ) : ℤ) % (q : ℤ) = a.residue % (q : ℤ))
            then (1 : ℂ) else 0) -
          (if Nat.Coprime (n * m) q then (1 : ℂ) else 0) /
            (Nat.totient q : ℂ)) =
      (if Nat.Coprime n q then
        a.alpha n *
          ((if (((n * m : ℕ) : ℤ) % (q : ℤ) = a.residue % (q : ℤ))
              then (1 : ℂ) else 0) -
            (if ((n * m : ℕ) : ℤ) = a.residue then (1 : ℂ) else 0))
       else 0) -
        (if Nat.Coprime m q then (1 : ℂ) else 0) *
          (if Nat.Coprime n q then a.alpha n else 0) /
            (Nat.totient q : ℂ) +
        a.alpha n *
          (if ((n * m : ℕ) : ℤ) = a.residue then (1 : ℂ) else 0) := by
  by_cases hn : Nat.Coprime n q
  · by_cases hm : Nat.Coprime m q
    · have hnm : Nat.Coprime (n * m) q :=
        Nat.coprime_mul_iff_left.mpr ⟨hn, hm⟩
      simp only [if_pos hn, if_pos hm, if_pos hnm]
      ring
    · have hnm : ¬Nat.Coprime (n * m) q := by
        intro h
        exact hm (Nat.coprime_mul_iff_left.mp h).2
      simp only [if_pos hn, if_neg hm, if_neg hnm]
      ring
  · have hcong : ¬(((n * m : ℕ) : ℤ) % (q : ℤ) = a.residue % (q : ℤ)) := by
      intro h
      exact hn (product_coprime_of_reduced_congruence ha h).1
    have heq : ¬((n * m : ℕ) : ℤ) = a.residue := by
      intro h
      exact hcong (congrArg (fun z : ℤ => z % (q : ℤ)) h)
    simp only [Nat.coprime_mul_iff_left, hn, false_and, if_false,
      if_neg hcong, if_neg heq, zero_div, sub_zero, mul_zero, zero_mul,
      zero_add]

/-- The original atom discrepancy is exactly its deleted Cauchy entrance
plus the original exact-product first moment.  The sole arithmetic premise
is the original reduced-residue condition for this physical modulus. -/
theorem discrepancy_eq_deletedX_sub_dispersionC_add_exactProductMass
    (a : MediumAtom) (ell r : ℕ)
    (ha : Nat.Coprime (ell * r) a.residue.natAbs) :
    a.discrepancy (ell * r) =
      (∑ m ∈ a.betaCarrier, a.beta m *
        (deletedX a ell r m - dispersionC a ell r m)) + exactProductMass a := by
  have hrow (m : ℕ) :
      (∑ n ∈ a.alphaCarrier, a.alpha n *
        ((if (((n * m : ℕ) : ℤ) % ((ell * r : ℕ) : ℤ) =
            a.residue % ((ell * r : ℕ) : ℤ)) then (1 : ℂ) else 0) -
          (if Nat.Coprime (n * m) (ell * r) then (1 : ℂ) else 0) /
            (Nat.totient (ell * r) : ℂ))) =
        deletedX a ell r m - dispersionC a ell r m +
          ∑ n ∈ a.alphaCarrier, a.alpha n *
            (if ((n * m : ℕ) : ℤ) = a.residue then (1 : ℂ) else 0) := by
    simp_rw [primitiveKernel_eq_deleted a (ell * r) _ m ha]
    simp only [sum_add_distrib, sum_sub_distrib, deletedX, dispersionC,
      mul_sum, sum_div]
  have hdis : a.discrepancy (ell * r) =
      ∑ m ∈ a.betaCarrier, a.beta m *
        (∑ n ∈ a.alphaCarrier, a.alpha n *
          ((if (((n * m : ℕ) : ℤ) % ((ell * r : ℕ) : ℤ) =
              a.residue % ((ell * r : ℕ) : ℤ)) then (1 : ℂ) else 0) -
            (if Nat.Coprime (n * m) (ell * r) then (1 : ℂ) else 0) /
              (Nat.totient (ell * r) : ℂ))) := by
    unfold MediumAtom.discrepancy
    rw [sum_comm]
    apply sum_congr rfl
    intro m _
    rw [mul_sum]
    apply sum_congr rfl
    intro n _
    ring
  rw [hdis]
  simp_rw [hrow, mul_add]
  rw [sum_add_distrib]
  congr 1
  unfold exactProductMass
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  ring

/-- A nonzero literal Lambda term forces its actual product d*r to be
coprime to the residue, using the two original physical gamma gates. -/
theorem mediumAdmissible_literalLambda_coprime
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (hAdm : MediumAdmissible B sigma kappa c0 a)
    (Is It Iu Iv : Finset ℕ) (d r : ℕ)
    (hLambda : literalLambda a Is It Iu Iv d r ≠ 0) :
    Nat.Coprime (d * r) a.residue.natAbs := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h2, h3⟩ := hAdm
  by_contra hbad
  apply hLambda
  unfold literalLambda
  apply sum_eq_zero
  intro p hp
  apply sum_eq_zero
  intro z hz
  split_ifs with h
  · by_cases hg2 : a.gamma2 (z.1 * p.1) = 0
    · simp only [hg2, zero_mul]
    · by_cases hg3 : a.gamma3 (z.2 * p.2) = 0
      · simp only [hg3, mul_zero]
      · have hc := ((h2 _ h.2.2.2.2.1).2 hg2).mul_left
          ((h3 _ h.2.2.2.2.2).2 hg3)
        have hprod : (z.1 * p.1) * (z.2 * p.2) = d * r := by
          rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1,
            ← (Nat.mem_divisorsAntidiagonal.mp hz).1]
          ac_rfl
        exact (hbad (hprod ▸ hc)).elim
  · rfl

/-- The first original gamma gate and the proved literal Lambda gate
give the actual reduced physical modulus required by deletion. -/
theorem mediumAdmissible_gamma1_literalLambda_coprime
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (hAdm : MediumAdmissible B sigma kappa c0 a)
    (Is It Iu Iv : Finset ℕ) (q d r : ℕ)
    (hq : q ∈ factorCarrier a.Q1)
    (hactive : a.gamma1 q * literalLambda a Is It Iu Iv d r ≠ 0) :
    Nat.Coprime (q * d * r) a.residue.natAbs := by
  have hLambda := mediumAdmissible_literalLambda_coprime hAdm Is It Iu Iv d r
    (mul_ne_zero_iff.mp hactive).2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _⟩ := hAdm
  simpa only [Nat.mul_assoc] using
    ((h1 q hq).2 (mul_ne_zero_iff.mp hactive).1).mul_left hLambda

/-- The complete literal Lambda signed block splits into its genuine
deleted (q,d,m) Cauchy entrance and its signed exact-product correction.
All reduced-residue premises are proved from MediumAdmissible. -/
theorem literalLambda_signedBlock_eq_deletedSignedBlock_add_exactProductSignedBlock
    {B : ℕ} {sigma kappa c0 : ℝ} (a : MediumAtom)
    (hAdm : MediumAdmissible B sigma kappa c0 a)
    (D R Is It Iu Iv : Finset ℕ) :
    (∑ q ∈ factorCarrier a.Q1, a.gamma1 q *
      ∑ d ∈ D, ∑ r ∈ R,
        literalLambda a Is It Iu Iv d r * a.discrepancy (q * d * r)) =
      deletedSignedBlock a D R Is It Iu Iv +
        exactProductSignedBlock a D R Is It Iu Iv := by
  have hsum :
      (∑ q ∈ factorCarrier a.Q1, a.gamma1 q *
        ∑ d ∈ D, ∑ r ∈ R,
          literalLambda a Is It Iu Iv d r * a.discrepancy (q * d * r)) =
      ∑ q ∈ factorCarrier a.Q1, ∑ d ∈ D, ∑ r ∈ R,
        (a.gamma1 q * literalLambda a Is It Iu Iv d r) *
          ((∑ m ∈ a.betaCarrier, a.beta m *
            (deletedX a (q * d) r m - dispersionC a (q * d) r m)) +
              exactProductMass a) := by
    simp only [mul_sum]
    apply sum_congr rfl
    intro q hq
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro r _
    rw [← mul_assoc]
    by_cases hactive : a.gamma1 q * literalLambda a Is It Iu Iv d r = 0
    · simp only [hactive, zero_mul, sum_const_zero]
    · rw [discrepancy_eq_deletedX_sub_dispersionC_add_exactProductMass a
        (q * d) r
        (mediumAdmissible_gamma1_literalLambda_coprime hAdm Is It Iu Iv q d r
          hq hactive)]
  rw [hsum]
  simp only [mul_add, mul_sum, sum_add_distrib]
  unfold deletedSignedBlock exactProductSignedBlock
  congr 1
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  ring

/-- The same deletion identity at the original physical-modulus block.
The accepted prime-power ownership identity supplies the literal Lambda,
and the original admissibility supplies every coefficient coprimality. -/
theorem actualLambdaBlockSignedError_eq_deletedSignedBlock_add_exactProductSignedBlock
    {B : ℕ} {sigma kappa c0 : ℝ} (a : MediumAtom) (z : ℝ)
    (hAdm : MediumAdmissible B sigma kappa c0 a)
    (D R Is It Iu Iv : Finset ℕ)
    (hIs : ∀ s ∈ Is, IsSmooth z s) (hIt : ∀ t ∈ It, IsSmooth z t)
    (hIu : ∀ u ∈ Iu, IsRough z u) (hIv : ∀ v ∈ Iv, IsRough z v) :
    actualLambdaBlockSignedError a z D R Is It Iu Iv =
      deletedSignedBlock a D R Is It Iu Iv +
        exactProductSignedBlock a D R Is It Iu Iv := by
  rw [actualLambdaBlockSignedError_eq_literalLambda a z D R Is It Iu Iv
    hAdm.2.2.2.1 hAdm.2.2.2.2.1 hIs hIt hIu hIv]
  exact literalLambda_signedBlock_eq_deletedSignedBlock_add_exactProductSignedBlock
    a hAdm D R Is It Iu Iv

end
end ImbalancedChen.Part3.M001

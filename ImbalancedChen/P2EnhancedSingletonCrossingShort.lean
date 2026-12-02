import ImbalancedChen.P2EnhancedSingletonSignedShort
import ImbalancedChen.P2EnhancedSingletonSignedFactor
import ImbalancedChen.P2EnhancedSingletonGateCentre

/-!
Restriction of the classical short-modulus estimate to the actual rough
rows of a native singleton. In particular it applies to the crossing
rows in the affine mesh split, with all three window labels retained.
-/

namespace ImbalancedChen.P2EnhancedSingletonSignedAP

noncomputable section

open Finset Filter Wu2008DoubleSieve P2EnhancedTwentyOneSameQWeighted
open P5Z.OriginalOrdinaryBetaRegroup P2EnhancedNativeLowerResidualFactor
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)
open scoped Classical

/-- The exact small test with the classical cutoff removed. -/
def singletonCellUncutTest (N cap rank : ℕ) (Q w : ℝ) (m : ℕ) : ℝ :=
  ∑ e ∈ actualSmallRosserSupport N cap w,
    (if Even rank then actualSmallRosserMinus N cap w (Q / (m : ℝ)) e
      else actualSmallRosserPlus N cap w (Q / (m : ℝ)) e) * primeAPError N (m * e) N

/-- The actual progression count tested against the inherited small sign. -/
def singletonCellSignedCount (N cap rank : ℕ) (Q w : ℝ) (m : ℕ) : ℝ :=
  ∑ e ∈ actualSmallRosserSupport N cap w,
    (if Even rank then actualSmallRosserMinus N cap w (Q / (m : ℝ)) e
      else actualSmallRosserPlus N cap w (Q / (m : ℝ)) e) *
        (MathlibNt.SieveTheory.BombieriVinogradov.primesInAP N (m * e) N : ℝ)

/-- The full signed count uses the same coefficients as the native
small-modulus test, together with the full centre already estimated on
crossing rows. -/
theorem singletonCellUncutTest_eq_count_sub_centre
    (N cap rank : ℕ) (Q w : ℝ) (m : ℕ) (hm : RoughPrimeSupportedAt w m) :
    singletonCellUncutTest N cap rank Q w m =
      singletonCellSignedCount N cap rank Q w m -
      logarithmicIntegral N / Nat.totient m * singletonCellSmallDensity N cap rank w (Q / (m : ℝ)) := by
  let beta := if Even rank then actualSmallRosserMinus N cap w (Q / (m : ℝ))
    else actualSmallRosserPlus N cap w (Q / (m : ℝ))
  have hD : singletonCellSmallDensity N cap rank w (Q / (m : ℝ)) =
      ∑ e ∈ actualSmallRosserSupport N cap w, beta e / (Nat.totient e : ℝ) := by
    by_cases hr : Even rank
    · simp only [singletonCellSmallDensity, hr, if_true, actualSmallRosserMinusDensity,
        reciprocalTotientDensity, beta]
    · simp only [singletonCellSmallDensity, hr, if_false, actualSmallRosserPlusDensity,
        reciprocalTotientDensity, beta]
  unfold singletonCellUncutTest singletonCellSignedCount
  rw [hD, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e he
  have hcop := (smallPrimeSupportedAt_coprime_roughPrimeSupportedAt
    (actualSmallRosserSupport_smallPrimeSupportedAt N cap w he) hm).symm
  unfold primeAPError
  rw [Nat.totient_mul hcop, Nat.cast_mul]
  by_cases hr : Even rank <;>
    simp only [beta, hr, if_true, if_false, div_eq_mul_inv, mul_inv_rev] <;> ring

/-- The complete grouped classical error and the masked error on the
selected rough rows are bounded at the same Pan cutoff. Both are
charged to the same absolute sum of original marked atoms. -/
theorem short_native_rough_rows_log_saving_with_grouped {ι : Type*} {rank : ℕ} {rho W U : ℝ}
    (hrho : 0 < rho) (hW : 0 ≤ W) (hU : 0 < U) :
    ∃ D : ℝ, 0 < D ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in atTop, ∀ (cap : ℕ) (Q s0 : ℝ) (t : Fin 3 → ℝ)
        (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ) (slot : ι → Fin rank → ℕ)
        (R : Finset (SingletonAtom ι)),
        let w := (N : ℝ) ^ rho
        let X := panModulusCutoff N D
        Q ≤ (N : ℝ) → Set.InjOn slot (E : Set ι) →
        (∀ j ∈ E, (∏ i, slot j i) = B j) →
        (∀ j ∈ E, ∀ i, (slot j i).Prime) →
        (∀ j ∈ E, (B j).Coprime N) →
        (∀ j ∈ E, ∀ i, w ≤ slot j i) →
        (∀ j ∈ E, RoughPrimeSupportedAt w (B j)) →
        (∀ j ∈ E, w ≤ cutoff Q (B j) s0) →
        (∀ j ∈ E, |weight j| ≤ W) →
        (∀ a ∈ R, a ∈ singletonAtoms N cap Q s0 t E B ∧
          a.2.2.2 ∈ roughSupport ((B a.1 * a.2.2.1) * N) cap w (cutoff Q (B a.1) s0)) →
        (|∑ a ∈ R,
          let m := fullModulus B a
          let z := cutoff Q (B a.1) s0
          let m₀ := (B a.1 * a.2.2.1)
          let d := a.2.2.2
          weight a.1 * lowerRoughWeight (m₀ * N) cap w z (Q / (m₀ : ℝ)) d *
            (singletonCellSignedCount N cap d.primeFactors.card Q w m -
              logarithmicIntegral N / Nat.totient m *
                singletonCellSmallDensity N cap d.primeFactors.card w (Q / (m : ℝ)) -
              singletonCellSmallTest N cap X d.primeFactors.card Q w m)| ≤
          C * (N : ℝ) / Real.log (N : ℝ) ^ U) ∧
        (|∑ m ∈ ((singletonAtoms N cap Q s0 t E B).image (fullModulus B)).filter (fun m => m ≤ X),
          groupedCoeff N cap Q s0 t E B weight m * primeAPError N m N| ≤
          C * (N : ℝ) / Real.log (N : ℝ) ^ U) := by
  obtain ⟨D, hD, C, hC, hBV⟩ :=
    short_marked_singleton_atom_abs_sum_log_saving (ι := ι) (rank := rank) hrho hW hU
  refine ⟨D, hD, C, hC, ?_⟩
  filter_upwards [hBV] with N hN
  intro cap Q s0 t E B weight slot R
  dsimp only
  intro hQN hslot hprod hp hcop hsize hB hz hw hR
  let w := (N : ℝ) ^ rho
  let X := panModulusCutoff N D
  have hAtomBudget := hN cap Q s0 t E B weight slot hQN hslot hprod hp hcop hsize hz hw
  refine ⟨?_, (grouped_short_abs_le_atom_abs_sum N cap X Q s0 t E B weight).trans hAtomBudget⟩
  let S := actualSmallRosserSupport N cap w
  let merge := fun (x : SingletonAtom ι × ℕ) =>
    (⟨x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2 * x.2⟩ : SingletonAtom ι)
  let A := (R ×ˢ S).filter fun x =>
    atomRosser N (B x.1.1) cap x.1.2.2.1 Q (cutoff Q (B x.1.1) s0) (x.1.2.2.2 * x.2) ≠ 0 ∧
      fullModulus B (merge x) ≤ X
  have hslotmem (a : SingletonAtom ι) (ha : a ∈ R) : a.1 ∈ E :=
    (mem_sigma.mp (hR a ha).1).1
  have hwin (a : SingletonAtom ι) (ha : a ∈ R) :
      a.2.2.1 ∈ primeWindow (B a.1 * N) (cutoff Q (B a.1) s0) (cutoff Q (B a.1) (t a.2.1)) := by
    have h := (mem_sigma.mp (hR a ha).1).2
    exact (mem_sigma.mp (mem_sigma.mp h).2).1
  have hBp (a : SingletonAtom ι) (ha : a ∈ R) :
      RoughPrimeSupportedAt w (B a.1 * a.2.2.1) := by
    obtain ⟨hprime, _, hlo, _⟩ := mem_primeWindow.mp (hwin a ha)
    refine ⟨mul_ne_zero (hB a.1 (hslotmem a ha)).1 hprime.ne_zero, ?_⟩
    intro q hq
    rw [Nat.primeFactors_mul (hB a.1 (hslotmem a ha)).1 hprime.ne_zero,
      hprime.primeFactors, mem_union, mem_singleton] at hq
    rcases hq with hq | rfl
    · exact (hB a.1 (hslotmem a ha)).2 q hq
    · exact (hz a.1 (hslotmem a ha)).trans hlo
  have hmod (a : SingletonAtom ι) (ha : a ∈ R) : RoughPrimeSupportedAt w (fullModulus B a) := by
    have hhead := hBp a ha
    have htail := roughSupport_rough (hR a ha).2
    refine ⟨mul_ne_zero hhead.1 htail.1, ?_⟩
    intro q hq
    change q ∈ (B a.1 * a.2.2.1 * a.2.2.2).primeFactors at hq
    rw [Nat.primeFactors_mul hhead.1 htail.1, mem_union] at hq
    exact hq.elim (hhead.2 q) (htail.2 q)
  have hAtom (x : SingletonAtom ι × ℕ) (hx : x ∈ A) :
      merge x ∈ (singletonAtoms N cap Q s0 t E B).filter (fun a => fullModulus B a ≤ X) := by
    obtain ⟨hxprod, hne, hcut⟩ := mem_filter.mp hx
    have hr := (mem_product.mp hxprod).1
    have hsupport := (actualSmallRosserMinus_active hne).1
    exact mem_filter.mpr ⟨mem_sigma.mpr ⟨hslotmem x.1 hr, mem_sigma.mpr ⟨mem_univ _,
      mem_sigma.mpr ⟨hwin x.1 hr, mem_filter.mpr ⟨hsupport, hne⟩⟩⟩⟩, hcut⟩
  have hinj : Set.InjOn merge A := by
    rintro ⟨a, e⟩ hx ⟨b, f⟩ hy h
    have hx' := mem_product.mp (mem_filter.mp hx).1
    have hy' := mem_product.mp (mem_filter.mp hy).1
    have hmul : a.2.2.2 * e = b.2.2.2 * f := congrArg (fun x : SingletonAtom ι => x.2.2.2) h
    have hpair : (e, a.2.2.2) = (f, b.2.2.2) :=
      smallRough_factorization_unique
        (actualSmallRosserSupport_smallPrimeSupportedAt N cap w hx'.2)
        (roughSupport_rough (hR _ hx'.1).2)
        (actualSmallRosserSupport_smallPrimeSupportedAt N cap w hy'.2)
        (roughSupport_rough (hR _ hy'.1).2) (by simpa only [Nat.mul_comm] using hmul)
    have h1 := congrArg (fun x : SingletonAtom ι => x.1) h
    change a.1 = b.1 at h1
    have h2 := congrArg (fun x : SingletonAtom ι => x.2.1) h
    change a.2.1 = b.2.1 at h2
    have h3 := congrArg (fun x : SingletonAtom ι => x.2.2.1) h
    change a.2.2.1 = b.2.2.1 at h3
    apply Prod.ext
    · exact Sigma.ext h1 (heq_of_eq (Sigma.ext h2
        (heq_of_eq (Sigma.ext h3 (heq_of_eq (congrArg Prod.snd hpair))))))
    · exact congrArg Prod.fst hpair
  let f := fun (a : SingletonAtom ι) =>
    signedWeight N cap Q s0 B weight a * primeAPError N (fullModulus B a) N
  have hs (a : SingletonAtom ι) (ha : a ∈ R) :
      (let m := fullModulus B a
       let z := cutoff Q (B a.1) s0
       let m₀ := B a.1 * a.2.2.1
       let d := a.2.2.2
       weight a.1 * lowerRoughWeight (m₀ * N) cap w z (Q / (m₀ : ℝ)) d *
        (singletonCellSignedCount N cap d.primeFactors.card Q w m -
          logarithmicIntegral N / Nat.totient m *
            singletonCellSmallDensity N cap d.primeFactors.card w (Q / (m : ℝ)) -
          singletonCellSmallTest N cap X d.primeFactors.card Q w m)) =
      ∑ e ∈ S, if (a, e) ∈ A then f (merge (a, e)) else 0 := by
    dsimp only
    rw [← singletonCellUncutTest_eq_count_sub_centre _ _ _ _ _ _ (hmod a ha)]
    simp only [singletonCellUncutTest, singletonCellSmallTest, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro e he
    have hc := atomRosser_eq_rough_mul_small (Q := Q) (hBp a ha) (hz _ (hslotmem a ha))
      (hR a ha).2 he
    have hfull : fullModulus B (merge (a, e)) = fullModulus B a * e := by
      simp only [fullModulus, merge, Nat.mul_assoc]
    have hmem : (a, e) ∈ A ↔
        atomRosser N (B a.1) cap a.2.2.1 Q (cutoff Q (B a.1) s0) (a.2.2.2 * e) ≠ 0 ∧
          fullModulus B a * e ≤ X := by
      have he' : e ∈ S := he
      simp only [A, mem_filter, mem_product, ha, he', and_self, true_and, hfull]
    have hsmall :
        lowerResidualSmallWeight N cap w (Q / ((B a.1 * a.2.2.1 : ℕ) : ℝ)) a.2.2.2 e =
        if Even a.2.2.2.primeFactors.card then
          actualSmallRosserMinus N cap w (Q / (fullModulus B a : ℝ)) e
        else actualSmallRosserPlus N cap w (Q / (fullModulus B a : ℝ)) e := by
      simp only [lowerResidualSmallWeight, fullModulus, Nat.cast_mul, div_div, mul_assoc]
    rw [← hsmall]
    simp only [hmem]
    by_cases hcut : X < fullModulus B a * e
    · simp only [if_pos hcut, sub_self, mul_zero, not_le_of_gt hcut, and_false, if_false]
    · rw [if_neg hcut, mul_zero, sub_zero]
      have hle := Nat.le_of_not_gt hcut
      by_cases hne : atomRosser N (B a.1) cap a.2.2.1 Q (cutoff Q (B a.1) s0)
          (a.2.2.2 * e) ≠ 0
      · rw [if_pos ⟨hne, hle⟩]
        unfold f
        rw [hfull]
        simp only [signedWeight, merge, hc]
        ring
      · have hz' := hc.symm.trans (not_ne_iff.mp hne)
        rw [if_neg (fun h => hne h.1), ← mul_assoc _ _ (primeAPError N (fullModulus B a * e) N),
          mul_assoc (weight a.1), hz', mul_zero, zero_mul]
  calc
    _ = |∑ x ∈ A, f (merge x)| := by
      rw [sum_congr rfl hs]
      apply congrArg abs
      rw [← sum_product R S (fun x => if x ∈ A then f (merge x) else 0)]
      rw [← sum_filter]
      congr 1
      ext x
      exact ⟨fun hx => (mem_filter.mp hx).2, fun hx => mem_filter.mpr ⟨filter_subset _ _ hx, hx⟩⟩
    _ ≤ ∑ x ∈ A, |f (merge x)| := abs_sum_le_sum_abs _ _
    _ = ∑ a ∈ A.image merge, |f a| := (sum_image (f := fun a => |f a|) hinj).symm
    _ ≤ ∑ a ∈ (singletonAtoms N cap Q s0 t E B).filter (fun a => fullModulus B a ≤ X), |f a| :=
      sum_le_sum_of_subset_of_nonneg (fun a ha => by
        obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
        exact hAtom x hx) (fun a _ _ => abs_nonneg _)
    _ ≤ _ := hAtomBudget

/-- On any subset of literal native rough rows, deleting the complete
short moduli changes the signed AP error by a classical logarithmic
saving. The choice of cutoff and threshold precedes the rough subset,
so the subset may consist of the actual mesh crossing rows. -/
theorem short_native_rough_rows_log_saving {ι : Type*} {rank : ℕ} {rho W U : ℝ}
    (hrho : 0 < rho) (hW : 0 ≤ W) (hU : 0 < U) :
    ∃ D : ℝ, 0 < D ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in atTop, ∀ (cap : ℕ) (Q s0 : ℝ) (t : Fin 3 → ℝ)
        (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ) (slot : ι → Fin rank → ℕ)
        (R : Finset (SingletonAtom ι)),
        let w := (N : ℝ) ^ rho
        let X := panModulusCutoff N D
        Q ≤ (N : ℝ) → Set.InjOn slot (E : Set ι) →
        (∀ j ∈ E, (∏ i, slot j i) = B j) →
        (∀ j ∈ E, ∀ i, (slot j i).Prime) →
        (∀ j ∈ E, (B j).Coprime N) →
        (∀ j ∈ E, ∀ i, w ≤ slot j i) →
        (∀ j ∈ E, RoughPrimeSupportedAt w (B j)) →
        (∀ j ∈ E, w ≤ cutoff Q (B j) s0) →
        (∀ j ∈ E, |weight j| ≤ W) →
        (∀ a ∈ R, a ∈ singletonAtoms N cap Q s0 t E B ∧
          a.2.2.2 ∈ roughSupport ((B a.1 * a.2.2.1) * N) cap w (cutoff Q (B a.1) s0)) →
        |∑ a ∈ R,
          let m := fullModulus B a
          let z := cutoff Q (B a.1) s0
          let m₀ := (B a.1 * a.2.2.1)
          let d := a.2.2.2
          weight a.1 * lowerRoughWeight (m₀ * N) cap w z (Q / (m₀ : ℝ)) d *
            (singletonCellSignedCount N cap d.primeFactors.card Q w m -
              logarithmicIntegral N / Nat.totient m *
                singletonCellSmallDensity N cap d.primeFactors.card w (Q / (m : ℝ)) -
              singletonCellSmallTest N cap X d.primeFactors.card Q w m)| ≤
          C * (N : ℝ) / Real.log (N : ℝ) ^ U := by
  obtain ⟨D, hD, C, hC, hshort⟩ :=
    short_native_rough_rows_log_saving_with_grouped (ι := ι) (rank := rank) hrho hW hU
  refine ⟨D, hD, C, hC, ?_⟩
  filter_upwards [hshort] with N hN
  intro cap Q s0 t E B weight slot R
  dsimp only
  intro hQN hslot hprod hp hcop hsize hB hz hw hR
  exact (hN cap Q s0 t E B weight slot R hQN hslot hprod hp hcop hsize hB hz hw hR).1

end
end ImbalancedChen.P2EnhancedSingletonSignedAP

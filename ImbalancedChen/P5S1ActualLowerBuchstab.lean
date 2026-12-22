import ImbalancedChen.P5S1ActualMarkedCutoff
import ImbalancedChen.SingularSeries
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Actual lower Buchstab edge at one fixed total Q (F079/F082).
The original cell-owner choice is supplied before evaluating any count.
No table entry, limiting integral, or full lower bound is assumed. -/

namespace ImbalancedChen.P5S1ActualLowerBuchstab

noncomputable section
open scoped BigOperators Classical
open P5S1ActualMarkedCutoff

variable {ι : Type*}

/-- Physical cutoff at the SAME total level on each label. -/
def cutoff (Q : ℝ) (b : ℕ) (s : ℝ) : ℝ := (Q / (b : ℝ)) ^ (1 / s)

/-- Keep the original marked occurrence, including its inherited mask,
and append each true least-prime branch exactly once. -/
def children (N : ℕ) (Q : ℝ) (T : Finset ι) (B : ι → ℕ) (s : ι → ℝ) :
    Finset (Sigma fun _ : ι => ℕ) :=
  T.sigma (fun t => primeBand N (cutoff Q (B t) 6) (cutoff Q (B t) (s t)))

/-- After appending r the exact second argument is log(Q/(Br))/log r. -/
def childArgument (Q : ℝ) (B : ι → ℕ) (x : Sigma fun _ : ι => ℕ) : ℝ :=
  Real.log (Q / ((B x.1 * x.2 : ℕ) : ℝ)) / Real.log (x.2 : ℝ)

/-- One exact finite Theta_Q summand; liN is the original li(N) scalar.
No continuous child mass replaces this finite measure. -/
def thetaAtom (N : ℕ) (Q liN : ℝ) (b : ℕ) (sigma : ℝ) : ℝ :=
  4 * liN * sigma * singularSeries (b * N) /
    ((Nat.totient b : ℝ) * Real.log (Q / (b : ℝ)))

def closedCell (i : Fin 200) : Set ℝ :=
  Set.Icc (1 + (i.val : ℝ) / 50) (1 + ((i.val : ℝ) + 1) / 50)

def childCount (N : ℕ) (B : ι → ℕ) (sigma : ι → ℝ)
    (x : Sigma fun _ : ι => ℕ) : ℝ :=
  sigma x.1 * (chenSiftedQuotientPrimeSource N (B x.1 * x.2) (x.2 : ℝ)).card

/-- The ordinary lower anchor at 6 pays the whole true child sum.
A previous-generation upper bound is used for each nonnegative marked
cell family, never for each individual modulus. The closed-cell witness
only licenses the unique prechosen owner; an overlapping knot is not counted
again. No statement on the sought parent lower defect is a premise. -/
theorem previous_upper_buchstab_lower
    (N : ℕ) (Q liN : ℝ) (T : Finset ι) (B : ι → ℕ) (sigma s : ι → ℝ)
    (Aminus Aplus : ℝ → ℝ) (H : ℕ → Fin 200 → ℝ) (m : ℕ)
    (owner : (Sigma fun _ : ι => ℕ) → Fin 200) (eAnchor : ℝ) (eOld : Fin 200 → ℝ)
    (hB : ∀ t ∈ T, 0 < B t)
    (hR : ∀ t ∈ T, 1 ≤ Q / (B t : ℝ))
    (hs : ∀ t ∈ T, 0 < s t ∧ s t ≤ 6)
    (hCells : ∀ x ∈ children N Q T B s, childArgument Q B x ∈ closedCell (owner x))
    (hAnchor : Aminus 6 * (∑ t ∈ T, thetaAtom N Q liN (B t) (sigma t)) - eAnchor ≤
      markedCount N T B sigma (fun t => cutoff Q (B t) 6))
    (hPrev : ∀ j : Fin 200,
      (∀ x ∈ (children N Q T B s).filter (fun x => owner x = j),
        childArgument Q B x ∈ closedCell j) →
      (∑ x ∈ (children N Q T B s).filter (fun x => owner x = j), childCount N B sigma x) ≤
        (∑ x ∈ (children N Q T B s).filter (fun x => owner x = j),
          (Aplus (childArgument Q B x) - H m (owner x)) *
            thetaAtom N Q liN (B x.1 * x.2) (sigma x.1)) + eOld j) :
    Aminus 6 * (∑ t ∈ T, thetaAtom N Q liN (B t) (sigma t)) -
      (∑ x ∈ children N Q T B s, Aplus (childArgument Q B x) *
        thetaAtom N Q liN (B x.1 * x.2) (sigma x.1)) +
      (∑ x ∈ children N Q T B s, H m (owner x) *
        thetaAtom N Q liN (B x.1 * x.2) (sigma x.1)) -
      (eAnchor + ∑ j, eOld j) ≤
        markedCount N T B sigma (fun t => cutoff Q (B t) (s t)) := by
  let S := children N Q T B s
  let C := childCount N B sigma
  let base : (Sigma fun _ : ι => ℕ) → ℝ := fun x =>
    Aplus (childArgument Q B x) * thetaAtom N Q liN (B x.1 * x.2) (sigma x.1)
  let gain : (Sigma fun _ : ι => ℕ) → ℝ := fun x =>
    H m (owner x) * thetaAtom N Q liN (B x.1 * x.2) (sigma x.1)
  let F : (Sigma fun _ : ι => ℕ) → ℝ := fun x =>
    (Aplus (childArgument Q B x) - H m (owner x)) *
      thetaAtom N Q liN (B x.1 * x.2) (sigma x.1)
  have hcut (t : ι) (ht : t ∈ T) : cutoff Q (B t) 6 ≤ cutoff Q (B t) (s t) :=
    Real.rpow_le_rpow_of_exponent_le (hR t ht)
      (one_div_le_one_div_of_le (hs t ht).1 (hs t ht).2)
  have hsplit :
      markedCount N T B sigma (fun t => cutoff Q (B t) 6) =
        markedCount N T B sigma (fun t => cutoff Q (B t) (s t)) + ∑ x ∈ S, C x := by
    dsimp only [S, children]
    rw [Finset.sum_sigma]
    simpa only [C, childCount, Finset.mul_sum] using
      (marked_exact_buchstab_split N T B sigma
        (fun t => cutoff Q (B t) 6) (fun t => cutoff Q (B t) (s t)) hB hcut)
  have hsum :
      (∑ j : Fin 200, ∑ x ∈ S with owner x = j, C x) ≤
        ∑ j : Fin 200, ((∑ x ∈ S with owner x = j, F x) + eOld j) := by
    apply Finset.sum_le_sum
    intro j _
    apply hPrev j
    intro x hx
    obtain ⟨hxS, howner⟩ := Finset.mem_filter.mp hx
    simpa only [howner] using hCells x hxS
  rw [Finset.sum_add_distrib, Finset.sum_fiberwise S owner C,
    Finset.sum_fiberwise S owner F] at hsum
  have hprice : (∑ x ∈ S, F x) = (∑ x ∈ S, base x) - ∑ x ∈ S, gain x := by
    simp only [F, sub_mul, Finset.sum_sub_distrib, base, gain]
  rw [hprice] at hsum
  change Aminus 6 * (∑ t ∈ T, thetaAtom N Q liN (B t) (sigma t)) -
    (∑ x ∈ S, base x) + (∑ x ∈ S, gain x) -
    (eAnchor + ∑ j, eOld j) ≤ markedCount N T B sigma (fun t => cutoff Q (B t) (s t))
  linarith only [hAnchor, hsplit, hsum]

end
end ImbalancedChen.P5S1ActualLowerBuchstab

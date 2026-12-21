import ImbalancedChen.P5S1ActualLowerBuchstab

/-!
The complementary original upper Buchstab edge H_new from h_old.
All true children remain in the splitter. Only the own lower bound at
argument < 2 is replaced by zero, using the actual child's nonnegativity.
-/

namespace ImbalancedChen.P5S1ActualUpperBuchstab

noncomputable section
open scoped BigOperators Classical
open P5S1ActualMarkedCutoff P5S1ActualLowerBuchstab

variable {ι : Type*}

/-- Original lower-child support w ≥ 2, not a replacement of w by max(2,w).
The upper endpoint 5 is licensed by the real closed-cell condition. -/
def activeChildren (N : ℕ) (Q : ℝ) (T : Finset ι) (B : ι → ℕ) (s : ι → ℝ) :
    Finset (Sigma fun _ : ι => ℕ) :=
  (children N Q T B s).filter (fun x => 2 ≤ childArgument Q B x)

/-- The ordinary upper anchor at 6, minus qualified whole-cell lower
bounds at the preceding generation, gives the genuine next upper
candidate. Below 2 one retains only the independently true zero bound. -/
theorem previous_lower_buchstab_upper
    (N : ℕ) (Q liN : ℝ) (T : Finset ι) (B : ι → ℕ) (sigma s : ι → ℝ)
    (Aminus Aplus : ℝ → ℝ) (h : ℕ → Fin 200 → ℝ) (m : ℕ)
    (owner : (Sigma fun _ : ι => ℕ) → Fin 200) (eAnchor : ℝ) (eOld : Fin 200 → ℝ)
    (hB : ∀ t ∈ T, 0 < B t)
    (hSigma : ∀ t ∈ T, 0 ≤ sigma t)
    (hR : ∀ t ∈ T, 1 ≤ Q / (B t : ℝ))
    (hs : ∀ t ∈ T, 0 < s t ∧ s t ≤ 6)
    (hCells : ∀ x ∈ activeChildren N Q T B s,
      childArgument Q B x ∈ closedCell (owner x))
    (hAnchor : markedCount N T B sigma (fun t => cutoff Q (B t) 6) ≤
      Aplus 6 * (∑ t ∈ T, thetaAtom N Q liN (B t) (sigma t)) + eAnchor)
    (hPrev : ∀ j : Fin 200,
      (∀ x ∈ (activeChildren N Q T B s).filter (fun x => owner x = j),
        childArgument Q B x ∈ closedCell j) →
      (∑ x ∈ (activeChildren N Q T B s).filter (fun x => owner x = j),
        (Aminus (childArgument Q B x) + h m (owner x)) *
          thetaAtom N Q liN (B x.1 * x.2) (sigma x.1)) - eOld j ≤
        ∑ x ∈ (activeChildren N Q T B s).filter (fun x => owner x = j),
          childCount N B sigma x) :
    markedCount N T B sigma (fun t => cutoff Q (B t) (s t)) ≤
      Aplus 6 * (∑ t ∈ T, thetaAtom N Q liN (B t) (sigma t)) -
        (∑ x ∈ activeChildren N Q T B s, Aminus (childArgument Q B x) *
          thetaAtom N Q liN (B x.1 * x.2) (sigma x.1)) -
        (∑ x ∈ activeChildren N Q T B s, h m (owner x) *
          thetaAtom N Q liN (B x.1 * x.2) (sigma x.1)) +
        (eAnchor + ∑ j, eOld j) := by
  let S := children N Q T B s
  let P := activeChildren N Q T B s
  let C := childCount N B sigma
  let base : (Sigma fun _ : ι => ℕ) → ℝ := fun x =>
    Aminus (childArgument Q B x) * thetaAtom N Q liN (B x.1 * x.2) (sigma x.1)
  let gain : (Sigma fun _ : ι => ℕ) → ℝ := fun x =>
    h m (owner x) * thetaAtom N Q liN (B x.1 * x.2) (sigma x.1)
  let F : (Sigma fun _ : ι => ℕ) → ℝ := fun x =>
    (Aminus (childArgument Q B x) + h m (owner x)) *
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
  have hsub : P ⊆ S := Finset.filter_subset _ _
  have hnon (x : Sigma fun _ : ι => ℕ) (hx : x ∈ S) : 0 ≤ C x := by
    change x ∈ T.sigma (fun t => primeBand N (cutoff Q (B t) 6)
      (cutoff Q (B t) (s t))) at hx
    exact mul_nonneg (hSigma x.1 (Finset.mem_sigma.mp hx).1) (Nat.cast_nonneg _)
  have hdrop : (∑ x ∈ P, C x) ≤ ∑ x ∈ S, C x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hnon x hx)
  have hsum :
      (∑ j : Fin 200, ((∑ x ∈ P with owner x = j, F x) - eOld j)) ≤
        ∑ j : Fin 200, ∑ x ∈ P with owner x = j, C x := by
    apply Finset.sum_le_sum
    intro j _
    apply hPrev j
    intro x hx
    obtain ⟨hxP, howner⟩ := Finset.mem_filter.mp hx
    simpa only [howner] using hCells x hxP
  rw [Finset.sum_sub_distrib, Finset.sum_fiberwise P owner F,
    Finset.sum_fiberwise P owner C] at hsum
  have hprice : (∑ x ∈ P, F x) = (∑ x ∈ P, base x) + ∑ x ∈ P, gain x := by
    simp only [F, add_mul, Finset.sum_add_distrib, base, gain]
  rw [hprice] at hsum
  change markedCount N T B sigma (fun t => cutoff Q (B t) (s t)) ≤
    Aplus 6 * (∑ t ∈ T, thetaAtom N Q liN (B t) (sigma t)) -
    (∑ x ∈ P, base x) - (∑ x ∈ P, gain x) + (eAnchor + ∑ j, eOld j)
  linarith only [hAnchor, hsplit, hsum, hdrop]

end
end ImbalancedChen.P5S1ActualUpperBuchstab

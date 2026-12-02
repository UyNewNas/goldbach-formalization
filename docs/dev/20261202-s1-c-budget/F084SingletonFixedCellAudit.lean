import ImbalancedChen.P2EnhancedSingletonCellTensor

open Finset ImbalancedChen
open ImbalancedChen.P2EnhancedSingletonSignedAP
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418 (primeAPError)
open scoped Classical

example {ι : Type*} (D A : ℝ) (upper : ι → ℕ)
    (word selected rest : List ι) (hpartition : (selected ++ rest).Perm word) :
    let g := singletonCellGroups D A upper word selected rest
    (g.1 ++ g.2.1 ++ g.2.2).Perm word := by
  exact singletonCellGroups_perm D A upper word selected rest hpartition

example {ι : Type*} {N x δ θ α A : ℝ}
    (hx : 1 < x) (hN : 0 ≤ N) (hNscale : N ≤ x ^ α)
    (hδ0 : 0 < δ) (hδ : δ < 1 / 100000) (hθlo : 1 / 2 ≤ θ) (hθhi : θ ≤ 5 / 8)
    (hAlower : x ^ δ ≤ A) (hAupper : A ≤ x ^ (1 / 3 - δ / 2))
    (upper : ι → ℕ) (word selected rest : List ι) (hpartition : (selected ++ rest).Perm word)
    (hpositive : ∀ i ∈ word, 0 < upper i)
    (hfull : actualDwellSupport (x ^ (θ - 2 * δ)) (word.map upper))
    (hrest : actualDwellSupport (x ^ (θ - 2 * δ) / ((selected.map upper).prod : ℝ)) (rest.map upper))
    (hblower : x ^ (2 * θ - 1) ≤ ((selected.map upper).prod : ℝ))
    (hbupper : ((selected.map upper).prod : ℝ) ≤ x ^ actualSelectedSubproductUpper α θ) :
    let g := singletonCellGroups (x ^ (θ - 2 * δ)) A upper word selected rest
    let a : ℝ := (g.1.map upper).prod
    let b : ℝ := (g.2.1.map upper).prod
    let c : ℝ := (g.2.2.map upper).prod
    a ≤ A ∧ A ^ 2 * b * c ^ 2 ≤ x ^ (1 - 4 * δ) ∧
      N ^ (7 / 32 : ℝ) * A * a * b ^ 5 * c ^ 2 ≤ x ^ (2 - 4 * δ) ∧
      (A * c / b) ^ (7 / 16 : ℝ) * A * a * b ^ 5 * c ^ 2 ≤ x ^ (2 - 39 * δ / 8) := by
  exact singletonCellGroups_monomials hx hN hNscale hδ0 hδ hθlo hθhi hAlower hAupper upper word selected rest
    hpartition hpositive hfull hrest hblower hbupper

example {N : ℕ} (hN : 1 ≤ N)
    {τ : ℝ} (hτ : 0 ≤ τ) (word : List ℕ) (n : ℕ) :
    |singletonGroupGamma N τ word n| ≤ 1 := by
  exact singletonGroupGamma_abs_le_one hN hτ word n

example {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    (marks residual : List ℕ) (horder : residual.Pairwise (· ≥ ·)) (c : ℝ) (H : ℕ → ℝ) :
    let B := actualPrimeFineLabelFinset N τ
    let F := fun n => if Squarefree n then H n else 0
    (∑ ps ∈ actualPrimeSlotBox B marks,
      ∑ r ∈ ((actualPrimeSlotBox B residual).filter List.SortedGT).image List.prod, c * F (ps.prod * r)) =
      ∑ qs ∈ actualPrimeSlotBox B (marks ++ residual),
        (c / (actualPrimeFineWordMultiplicity residual : ℝ)) * F qs.prod := by
  exact marked_residual_word_expansion hN hτ marks residual horder c H

example {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    (D A : ℝ) (upper : ℕ → ℕ) (marks residual selected rest : List ℕ)
    (horder : residual.Pairwise (· ≥ ·)) (hpartition : (selected ++ rest).Perm (marks ++ residual))
    (c : ℝ) (H : ℕ → ℝ) :
    let B := actualPrimeFineLabelFinset N τ
    let F := fun n => if Squarefree n then H n else 0
    let g := singletonCellGroups D A upper (marks ++ residual) selected rest
    let T₁ := actualPrimeSlotBox B g.1
    let T₂ := actualPrimeSlotBox B g.2.1
    let T₃ := actualPrimeSlotBox B g.2.2
    let scalar := c / (actualPrimeFineWordMultiplicity residual : ℝ) *
      (actualPrimeFineWordMultiplicity g.1 : ℝ) * (actualPrimeFineWordMultiplicity g.2.1 : ℝ) *
      (actualPrimeFineWordMultiplicity g.2.2 : ℝ)
    (∑ ps ∈ actualPrimeSlotBox B marks,
      ∑ r ∈ ((actualPrimeSlotBox B residual).filter List.SortedGT).image List.prod, c * F (ps.prod * r)) =
      ∑ a ∈ T₁.image List.prod, ∑ b ∈ T₂.image List.prod, ∑ d ∈ T₃.image List.prod,
        scalar * singletonGroupGamma N τ g.1 a * singletonGroupGamma N τ g.2.1 b *
          singletonGroupGamma N τ g.2.2 d * F (a * b * d) := by
  exact marked_singleton_cell_tensor hN hτ D A upper marks residual selected rest horder hpartition c H

example {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    (cap X : ℕ) (Q w D A : ℝ) (upper : ℕ → ℕ)
    (marks residual selected rest : List ℕ) (horder : residual.Pairwise (· ≥ ·))
    (hpartition : (selected ++ rest).Perm (marks ++ residual)) (c : ℝ) :
    let B := actualPrimeFineLabelFinset N τ
    let g := singletonCellGroups D A upper (marks ++ residual) selected rest
    let scalar := c / (actualPrimeFineWordMultiplicity residual : ℝ) *
      (actualPrimeFineWordMultiplicity g.1 : ℝ) * (actualPrimeFineWordMultiplicity g.2.1 : ℝ) *
      (actualPrimeFineWordMultiplicity g.2.2 : ℝ)
    (∑ ps ∈ actualPrimeSlotBox B marks,
      ∑ r ∈ ((actualPrimeSlotBox B residual).filter List.SortedGT).image List.prod,
        c * (if Squarefree (ps.prod * r) then
          singletonCellSmallTest N cap X r.primeFactors.card Q w (ps.prod * r) else 0)) =
      ∑ a ∈ (actualPrimeSlotBox B g.1).image List.prod,
        ∑ b ∈ (actualPrimeSlotBox B g.2.1).image List.prod,
          ∑ d ∈ (actualPrimeSlotBox B g.2.2).image List.prod,
            scalar * singletonGroupGamma N τ g.1 a * singletonGroupGamma N τ g.2.1 b *
              singletonGroupGamma N τ g.2.2 d *
              (if Squarefree (a * b * d) then
                singletonCellSmallTest N cap X residual.length Q w (a * b * d) else 0) := by
  exact marked_singleton_cell_native_tensor hN hτ cap X Q w D A upper marks residual selected rest
    horder hpartition c

/-- The kernel has the original strict long cutoff at the complete modulus. -/
example (N cap X rank m : ℕ) (Q w : ℝ) :
    singletonCellSmallTest N cap X rank Q w m =
      ∑ e ∈ actualSmallRosserSupport N cap w,
        (if Even rank then actualSmallRosserMinus N cap w (Q / (m : ℝ)) e
          else actualSmallRosserPlus N cap w (Q / (m : ℝ)) e) *
          (if X < m * e then primeAPError N (m * e) N else 0) :=
  rfl

/-- Each group convolution is supported below its own computed endpoint. -/
example (N : ℕ) (τ D A : ℝ) (marks residual selected rest : List ℕ) :
    let upper := actualPrimeFineLabelIntegerUpper N τ
    let g := singletonCellGroups D A upper (marks ++ residual) selected rest
    ∀ l ∈ [g.1, g.2.1, g.2.2],
      ∀ n ∈ (actualPrimeSlotBox (actualPrimeFineLabelFinset N τ) l).image List.prod,
        n ≤ (l.map upper).prod := by
  dsimp only
  intro l _ n hn
  obtain ⟨ps, hps, rfl⟩ := mem_image.mp hn
  exact actualPrimeSlotBox_prod_le_upper _ _ l
    (fun _ _ _ hp => actualPrimeFineLabelFinset_le_integerUpper hp) ps hps

#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.singletonCellGroups_perm
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.singletonCellGroups_monomials
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.singletonGroupGamma_abs_le_one
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.marked_residual_word_expansion
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.marked_singleton_cell_tensor
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.marked_singleton_cell_native_tensor
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.active_rough_endpoint_support
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.long_remainder_eq_rough_small
#print axioms ImbalancedChen.P5Z.ActualNormalizedPrimeLabelCoefficient.gamma_abs_le_one

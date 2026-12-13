import ImbalancedChen.ActualPrimeFineWordMultiplicity

/-! F043.6: exact three-group coefficient tensor for the physical fine
label boxes. Each group uses its own repeated-label factorial product,
not the factorial of the total group length. The whole-word order-specific
weight must be transported as a function of the complete product.
This is not a licence to discard role-dependent weights. -/
namespace ImbalancedChen.F043V4
noncomputable section
open scoped Classical BigOperators

def groupCarrier (N : ℕ) (τ : ℝ) (J : List ℕ) : Finset ℕ :=
  (actualPrimeSlotBox (actualPrimeFineLabelFinset N τ) J).image List.prod

def groupGamma (N : ℕ) (τ : ℝ) (J : List ℕ) (q : ℕ) : ℝ :=
  (actualPrimeTupleCoefficient (actualPrimeSlotBox (actualPrimeFineLabelFinset N τ) J) q : ℝ) /
    (actualPrimeFineWordMultiplicity J : ℝ)

theorem wordMultiplicity_pos (J : List ℕ) : 0 < actualPrimeFineWordMultiplicity J := by
  unfold actualPrimeFineWordMultiplicity
  exact Finset.prod_pos fun i _ => Nat.factorial_pos _

theorem groupGamma_restore (N : ℕ) (τ : ℝ) (J : List ℕ) (q : ℕ) :
    (actualPrimeFineWordMultiplicity J : ℝ) * groupGamma N τ J q =
    (actualPrimeTupleCoefficient (actualPrimeSlotBox (actualPrimeFineLabelFinset N τ) J) q : ℝ) := by
  have h : (actualPrimeFineWordMultiplicity J : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (wordMultiplicity_pos J)
  unfold groupGamma
  field_simp

theorem groupGamma_squarefree {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    (J : List ℕ) (hJ : J.Pairwise (· ≥ ·)) (q : ℕ) (hq : Squarefree q) :
    groupGamma N τ J q =
      if q ∈ ((actualPrimeSlotBox (actualPrimeFineLabelFinset N τ) J).filter
        List.SortedGT).image List.prod then 1 else 0 := by
  have h : (actualPrimeFineWordMultiplicity J : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (wordMultiplicity_pos J)
  have hf := actualPrimeFineWord_literal_multiplicity hN hτ J hJ q
  rw [if_pos hq] at hf
  unfold groupGamma
  rw [hf]
  field_simp

/-- Exact complete-product pushforward for one fixed whole-box partition.
The scalar is the product of the three label factorials divided by the
full label factorial, even for an empty group. No residual factorial
replacement is used. H can include the signed weight of a single allowed
order after binding it to the actual sorted full product. -/
theorem actualThreeGroup_normalized (N : ℕ) (τ : ℝ)
    (J J₁ J₂ J₃ : List ℕ) (hp : J.Perm (J₁ ++ J₂ ++ J₃))
    (c : ℝ) (H : ℕ → ℝ) :
    (∑ ps ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N τ) J,
      (c / (actualPrimeFineWordMultiplicity J : ℝ)) * H ps.prod) =
      ∑ a ∈ groupCarrier N τ J₁, ∑ b ∈ groupCarrier N τ J₂,
        ∑ d ∈ groupCarrier N τ J₃,
          (c * ((actualPrimeFineWordMultiplicity J₁ : ℝ) *
            (actualPrimeFineWordMultiplicity J₂ : ℝ) *
            (actualPrimeFineWordMultiplicity J₃ : ℝ)) /
            (actualPrimeFineWordMultiplicity J : ℝ)) *
          groupGamma N τ J₁ a * groupGamma N τ J₂ b *
          groupGamma N τ J₃ d * H (a * b * d) := by
  let B := actualPrimeFineLabelFinset N τ
  let s := c / (actualPrimeFineWordMultiplicity J : ℝ)
  change (∑ ps ∈ actualPrimeSlotBox B J, s * H ps.prod) = _
  rw [actualPrimeSlotBox_product_sum_perm B hp (fun n => s * H n), List.append_assoc,
    actualPrimeSlotBox_product_sum_append B J₁ (J₂ ++ J₃) (fun n => s * H n)]
  have hr (a : ℕ) := actualPrimeSlotBox_product_sum_append B J₂ J₃
    (fun n => s * H (a * n))
  simp_rw [hr, ← mul_assoc]
  rw [actualPrimeTuple_sum_by_product (actualPrimeSlotBox B J₁)
    (fun a => ∑ qs ∈ actualPrimeSlotBox B J₂, ∑ rs ∈ actualPrimeSlotBox B J₃,
      s * H (a * qs.prod * rs.prod))]
  unfold groupCarrier
  apply Finset.sum_congr rfl
  intro a _
  rw [actualPrimeTuple_sum_by_product (actualPrimeSlotBox B J₂)
    (fun b => ∑ rs ∈ actualPrimeSlotBox B J₃, s * H (a * b * rs.prod))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [actualPrimeTuple_sum_by_product (actualPrimeSlotBox B J₃)
    (fun d => s * H (a * b * d))]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  change (actualPrimeTupleCoefficient (actualPrimeSlotBox B J₁) a : ℝ) *
    ((actualPrimeTupleCoefficient (actualPrimeSlotBox B J₂) b : ℝ) *
      ((actualPrimeTupleCoefficient (actualPrimeSlotBox B J₃) d : ℝ) *
        (s * H (a * b * d)))) = _
  rw [← groupGamma_restore N τ J₁ a, ← groupGamma_restore N τ J₂ b,
    ← groupGamma_restore N τ J₃ d]
  dsimp [s]
  ring

end

/-- V4 Analysis section 3: the same-cell marked slot and residual slot
have two unrestricted assignments at product 35, but only one with
marked > residual. This is a finite counterexample to the free-marked
factorial shortcut, not to all actual manuscript instances. -/
def q35Unrestricted : Finset (ℕ × ℕ) :=
  (({5,7} : Finset ℕ).product ({5,7} : Finset ℕ)).filter
    (fun a => a.1 * a.2 = 35)

def q35Allowed : Finset (ℕ × ℕ) :=
  q35Unrestricted.filter (fun a => a.2 < a.1)

theorem q35_unrestricted_card : q35Unrestricted.card = 2 := by decide
theorem q35_allowed_card : q35Allowed.card = 1 := by decide
theorem q35_residual_shortcut_false :
    q35Allowed.card ≠ q35Unrestricted.card / Nat.factorial 1 := by decide

#print axioms wordMultiplicity_pos
#print axioms groupGamma_restore
#print axioms groupGamma_squarefree
#print axioms actualThreeGroup_normalized
#print axioms q35_unrestricted_card
#print axioms q35_allowed_card
#print axioms q35_residual_shortcut_false
end ImbalancedChen.F043V4

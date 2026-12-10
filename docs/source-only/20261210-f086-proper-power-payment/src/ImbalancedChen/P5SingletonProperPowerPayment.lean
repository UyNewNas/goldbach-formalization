import ImbalancedChen.P5SingletonProperPowerOffcentre
import ImbalancedChen.P5SingletonProperPowerMean
import ImbalancedChen.P5SingletonProperPowerCentre

namespace ImbalancedChen.P5Z.SingletonProperPowerPayment
noncomputable section
open Classical Filter
open scoped BigOperators Topology
open Part3 U1011SingletonPrimeTrimCharts
open SingletonProperPowerOffcentre SingletonProperPowerMean SingletonProperPowerCentre

/-- Pay the full proper-power discrepancy on the original inclusive cap.
The mean is paid once over all proper powers, whereas only the AP term
is split at the exact centre. All three previous suppliers use the
same trim and literal original normalized Mangoldt weight.
The native support profile remains an explicit supplier obligation. -/
theorem eventually_proper_power_paid (κ δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ (Q : Finset ℕ) (rho : ℕ → ℝ),
      (∀ q ∈ Q, 0 < q ∧ (q : ℝ) < (N : ℝ) ^ (153/256 : ℝ)) →
      (∀ q ∈ Q, |rho q| ≤ 1) →
      |∑ q ∈ Q, rho q * ∑ b ∈ (Finset.range (N+1)).filter
        (fun b => IsPrimePow b ∧ ¬b.Prime),
        ((if Nat.ModEq q b N then
          primeTrim N κ (b : ℝ) * (ArithmeticFunction.vonMangoldt b / Real.log (b : ℝ))
          else 0) -
          (primeTrim N κ (b : ℝ) * (ArithmeticFunction.vonMangoldt b / Real.log (b : ℝ))) *
            ((if Nat.Coprime b q then (1 : ℝ) else 0) / (q.totient : ℝ)))| ≤
        δ * singularNormalization N := by
  filter_upwards [eventually_offcentre_AP_paid κ (δ/3) (by positivity),
    eventually_proper_power_mean_paid κ (δ/3) (by positivity),
    eventually_proper_power_centre_paid κ (δ/3) (by positivity),
    eventually_ge_atTop (2 : ℕ)] with N hoff hmean hcentre hN
  intro Q rho hcap hrho
  have hQ : Q ⊆ Finset.Icc 1 N := by
    intro q hq
    have h := hcap q hq
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hpow : (N : ℝ) ^ (153/256 : ℝ) ≤ N := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hN1 (show (153/256 : ℝ) ≤ 1 by norm_num)
    exact Finset.mem_Icc.mpr ⟨h.1, by exact_mod_cast h.2.le.trans hpow⟩
  let S := (Finset.range (N+1)).filter (fun b => IsPrimePow b ∧ ¬b.Prime)
  let w := fun b : ℕ => primeTrim N κ (b : ℝ) *
    (ArithmeticFunction.vonMangoldt b / Real.log (b : ℝ))
  let f := fun (q b : ℕ) => if Nat.ModEq q b N then w b else 0
  let g := fun (q b : ℕ) => w b *
    ((if Nat.Coprime b q then (1 : ℝ) else 0) / (q.totient : ℝ))
  let c := if IsPrimePow N ∧ ¬N.Prime then w N else 0
  have hErase : S.erase N = offcentrePowers N := by
    ext b
    simp [S, offcentrePowers, and_assoc, and_left_comm, and_comm]
  have hsplit (q : ℕ) :
      (∑ b ∈ S, f q b) = (∑ b ∈ offcentrePowers N, f q b) + c := by
    by_cases hp : IsPrimePow N ∧ ¬N.Prime
    · have hn : N ∈ S := by simp [S, hp]
      calc
        _ = (∑ b ∈ S.erase N, f q b) + f q N :=
          (Finset.sum_erase_add _ _ hn).symm
        _ = _ := by
          rw [hErase]
          simp [f, c, hp, show Nat.ModEq q N N from Nat.ModEq.refl N]
    · have hn : N ∉ S := by simp [S, hp]
      have he : S.erase N = S := by
        ext b
        simp only [Finset.mem_erase]
        exact ⟨And.right, fun hb => ⟨fun h => hn (h ▸ hb), hb⟩⟩
      rw [← hErase, he]
      simp [c, hp]
  let A := ∑ q ∈ Q, rho q * ∑ b ∈ offcentrePowers N, f q b
  let B := ∑ q ∈ Q, rho q * c
  let M := ∑ q ∈ Q, rho q * ∑ b ∈ S, g q b
  have hdecomp : (∑ q ∈ Q, rho q * ∑ b ∈ S, (f q b - g q b)) =
      A + B - M := by
    simp only [Finset.sum_sub_distrib, hsplit, mul_sub, mul_add,
      Finset.sum_add_distrib, A, B, M]
  have ha : |A| ≤ (δ/3) * singularNormalization N := hoff Q rho hrho
  have hb : |B| ≤ (δ/3) * singularNormalization N := hcentre Q rho hcap hrho
  have hm : |M| ≤ (δ/3) * singularNormalization N := hmean Q rho hQ hrho
  change |∑ q ∈ Q, rho q * ∑ b ∈ S, (f q b - g q b)| ≤ _
  rw [hdecomp]
  calc
    _ ≤ |A+B| + |M| := abs_sub _ _
    _ ≤ |A| + |B| + |M| := add_le_add_right (abs_add _ _) _
    _ ≤ (δ/3) * singularNormalization N + (δ/3) * singularNormalization N +
        (δ/3) * singularNormalization N := add_le_add (add_le_add ha hb) hm
    _ = _ := by ring

end
end ImbalancedChen.P5Z.SingletonProperPowerPayment

import ImbalancedChen.P3BActualTaggedConductorSplit
import ImbalancedChen.P3BM001BDHActualHigh
import ImbalancedChen.P3BSubhalfHighGlobal

/-! Finite high-conductor control for the literal tagged Medium discrepancy.
Both coefficient energies are retained. The existing conductor rearrangement
keeps the extra cofactor mask in both rows; the existing primitive large sieve
and dyadic conductor cover are reused without changing their statements. -/
namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3 Part3.M001 AnalyticNumberTheory.LargeSieve
open P3BRowPrefixPrimitiveLS P3BSubhalfHighGlobal
open scoped BigOperators
open private primitiveLane lane_nonneg levelShellMean_eq invTotient_mul_le mask_norm_le
  from ImbalancedChen.P3BRowIntervalConductorPayment
open private bdhAlphaStar bdhAmplitude_star_prefix from ImbalancedChen.P3BM001BDHActualHigh

private theorem masked_energy_le (r : ℕ) (a : ℤ → ℂ) (M : ℤ) (L : ℕ) :
    energy (coprimeMask r a) M L ≤ energy a M L := by
  apply sum_le_sum
  intro n hn
  exact pow_le_pow_left₀ (norm_nonneg _) (mask_norm_le r a n) 2

private theorem interval_shell_energy (a b : ℤ → ℂ) (Ma Mb : ℤ)
    (Na Nb D : ℕ) (hD : 0 < D) (Y Z : ℤ → ℕ)
    (hYZ : ∀ m ∈ Icc (Ma+1) (Ma+Na), Y m ≤ Z m)
    (hZ : ∀ m ∈ Icc (Ma+1) (Ma+Na), Z m ≤ Nb) :
    (∑ d ∈ Icc D (2*D), (d.totient:ℝ)⁻¹ *
      ∑ χ : PrimitiveCharacter d, ‖intervalRow a b Ma Mb Na Y Z χ‖) ≤
      (2*((Nat.log2 Nb+1:ℕ):ℝ)/(D:ℝ)) *
        (Real.sqrt (largeSieveBound Na (1/((2*D:ℕ):ℝ)^2)*energy a Ma Na) *
         Real.sqrt (largeSieveBound Nb (1/((2*D:ℕ):ℝ)^2)*energy b Mb Nb)) := by
  have hDr : (0:ℝ) < D := by exact_mod_cast hD
  calc
    _ ≤ (D:ℝ)⁻¹ * intervalMean a b Ma Mb Na Y Z (Icc D (2*D)) := by
      unfold intervalMean
      rw [mul_sum]
      apply sum_le_sum
      intro d hd
      have hDd : (D:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
      rw [←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => norm_nonneg _)
      have hi := (one_le_div hDr).mpr hDd
      calc
        _ = 1*(d.totient:ℝ)⁻¹ := by ring
        _ ≤ ((d:ℝ)/(D:ℝ))*(d.totient:ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hi (by positivity)
        _ = _ := by ring
    _ ≤ (D:ℝ)⁻¹ * (2*((Nat.log2 Nb+1:ℕ):ℝ) *
        (Real.sqrt (largeSieveBound Na (1/((2*D:ℕ):ℝ)^2)*energy a Ma Na) *
         Real.sqrt (largeSieveBound Nb (1/((2*D:ℕ):ℝ)^2)*energy b Mb Nb))) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hDr.le)
      exact intervalMean_le a b Ma Mb Na Nb (2*D) Y Z hYZ hZ (by omega) _
        (fun d hd => mem_Icc.mpr ⟨hD.trans_le (mem_Icc.mp hd).1,(mem_Icc.mp hd).2⟩)
    _ = _ := by ring

private theorem level_shell_energy (a b : ℤ → ℂ) (Ma Mb : ℤ)
    (Na Nb Q D : ℕ) (hD : 2 ≤ D) (Y Z : ℤ → ℕ)
    (hYZ : ∀ m ∈ Icc (Ma+1) (Ma+Na), Y m ≤ Z m)
    (hZ : ∀ m ∈ Icc (Ma+1) (Ma+Na), Z m ≤ Nb) :
    levelShellMean a b Ma Mb Na Y Z Q D ≤ conductorHarmonicFactor Q^2 *
      ((2*((Nat.log2 Nb+1:ℕ):ℝ)/(D:ℝ)) *
        (Real.sqrt (largeSieveBound Na (1/((2*D:ℕ):ℝ)^2)*energy a Ma Na) *
         Real.sqrt (largeSieveBound Nb (1/((2*D:ℕ):ℝ)^2)*energy b Mb Nb))) := by
  let F := primitiveLane a b Ma Mb Na Y Z
  let E := (2*((Nat.log2 Nb+1:ℕ):ℝ)/(D:ℝ)) *
    (Real.sqrt (largeSieveBound Na (1/((2*D:ℕ):ℝ)^2)*energy a Ma Na) *
     Real.sqrt (largeSieveBound Nb (1/((2*D:ℕ):ℝ)^2)*energy b Mb Nb))
  have hD0 : 0 < D := by omega
  have hE : 0 ≤ E := by dsimp [E]; positivity
  rw [levelShellMean_eq a b Ma Mb Na Y Z Q D hD]
  change (∑ d ∈ Icc D (2*D), ∑ r ∈ Icc 1 (Q/d), ((d*r).totient:ℝ)⁻¹*F r d) ≤ _
  calc
    _ ≤ ∑ d ∈ Icc D (2*D), ∑ r ∈ Icc 1 (Q/d),
        (r.totient:ℝ)⁻¹*((d.totient:ℝ)⁻¹*F r d) := by
      apply sum_le_sum
      intro d hd
      apply sum_le_sum
      intro r hr
      have h := invTotient_mul_le (hD0.trans_le (mem_Icc.mp hd).1) (mem_Icc.mp hr).1
      calc
        _ ≤ ((d.totient:ℝ)⁻¹*(r.totient:ℝ)⁻¹)*F r d :=
          mul_le_mul_of_nonneg_right h (lane_nonneg _ _ _ _ _ _ _ _ _)
        _ = _ := by ring
    _ ≤ ∑ d ∈ Icc D (2*D), ∑ r ∈ Icc 1 Q,
        (r.totient:ℝ)⁻¹*((d.totient:ℝ)⁻¹*F r d) := by
      apply sum_le_sum
      intro d hd
      apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self Q d))
      intro r hr hnot
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (lane_nonneg _ _ _ _ _ _ _ _ _))
    _ = ∑ r ∈ Icc 1 Q, (r.totient:ℝ)⁻¹ *
        ∑ d ∈ Icc D (2*D), (d.totient:ℝ)⁻¹*F r d := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ r ∈ Icc 1 Q, (r.totient:ℝ)⁻¹*E := by
      apply sum_le_sum
      intro r hr
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (interval_shell_energy (coprimeMask r a) (coprimeMask r b)
        Ma Mb Na Nb D hD0 Y Z hYZ hZ).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      · apply Real.sqrt_le_sqrt
        exact mul_le_mul_of_nonneg_left (masked_energy_le r a Ma Na)
          (by unfold largeSieveBound; positivity)
      · apply Real.sqrt_le_sqrt
        exact mul_le_mul_of_nonneg_left (masked_energy_le r b Mb Nb)
          (by unfold largeSieveBound; positivity)
    _ = (∑ r ∈ Icc 1 Q, (r.totient:ℝ)⁻¹)*E := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_inv_totient_le_harmonic_sq Q) hE

private def intStar (S : Finset ℕ) (a : ℕ → ℂ) (m : ℤ) : ℂ :=
  bdhAlphaStar S a m.toNat

private theorem intStar_energy (S : Finset ℕ) (a : ℕ → ℂ) (U : ℕ)
    (hS : S ⊆ Icc 1 U) :
    energy (intStar S a) 0 U = ∑ n ∈ S, ‖a n‖^2 := by
  have he : (∑ n ∈ Icc 1 U, ‖bdhAlphaStar S a n‖^2) =
      energy (intStar S a) 0 U := by
    unfold energy intStar
    refine sum_bij (fun n _ => (n:ℤ)) ?_ ?_ ?_ ?_
    · intro n hn
      have h := mem_Icc.mp hn
      simp only [zero_add]
      exact mem_Icc.mpr ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
    · intro x hx y hy h
      exact_mod_cast h
    · intro n hn
      have h := mem_Icc.mp hn
      refine ⟨n.toNat,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro n hn
      simp only [Int.toNat_natCast]
  rw [←he]
  calc
    _ = ∑ n ∈ S, ‖bdhAlphaStar S a n‖^2 := by
      symm
      apply sum_subset hS
      intro n hn hnot
      simp [bdhAlphaStar,hnot]
    _ = _ := by
      apply sum_congr rfl
      intro n hn
      simp only [bdhAlphaStar,if_pos hn,norm_star]

private theorem Ioc_zero_eq (U : ℕ) : (Ioc 0 U : Finset ℕ) = Icc 1 U := by
  ext n
  simp only [mem_Ioc,mem_Icc]
  omega

private theorem bdh_product_norm_eq_row (d : MediumAtom) (U V q : ℕ)
    (ha : d.alphaCarrier ⊆ Icc 1 U) (hb : d.betaCarrier ⊆ Icc 1 V)
    (χ : DirichletCharacter ℂ q) :
    ‖bdhAmplitude d.alphaCarrier d.alpha 1 q χ *
      bdhAmplitude d.betaCarrier d.beta 1 q χ‖ =
    ‖levelIntervalRow (intStar d.alphaCarrier d.alpha) (intStar d.betaCarrier d.beta)
      0 0 U (fun _ => 0) (fun _ => V) χ‖ := by
  have he := sum_Ioc_nat_eq_sum_Icc_int (0:ℤ) 0 U
    (fun n => intStar d.alphaCarrier d.alpha n * χ (n:ZMod q))
  simp only [Nat.cast_zero,zero_add,intStar,Int.toNat_natCast,Int.cast_natCast,Ioc_zero_eq] at he
  rw [bdhAmplitude_star_prefix _ _ U 1 q ha,
    bdhAmplitude_star_prefix _ _ V 1 q hb]
  simp only [norm_mul,norm_star]
  rw [←norm_mul]
  congr 1
  unfold levelIntervalRow
  simp only [zero_add,intStar,Int.toNat_natCast,Int.cast_natCast,Ioc_zero_eq]
  rw [←sum_mul,←he]
  simp only [Nat.coprime_one_right_iff,if_true]

/-- The actual two coefficient amplitudes, on a full physical modulus pool,
with the original alpha and beta second moments left visible. -/
theorem actual_high_shell_le_energy (d : MediumAtom) (Q D U V : ℕ)
    (hD : 2 ≤ D) (ha : d.alphaCarrier ⊆ Icc 1 U) (hb : d.betaCarrier ⊆ Icc 1 V) :
    (∑ q ∈ Icc 1 Q, (q.totient:ℝ)⁻¹ *
      ∑ χ ∈ (nonprincipalCharacters q).filter (fun χ => D ≤ χ.conductor ∧ χ.conductor ≤ 2*D),
        ‖bdhAmplitude d.alphaCarrier d.alpha 1 q χ *
          bdhAmplitude d.betaCarrier d.beta 1 q χ‖) ≤
    conductorHarmonicFactor Q^2 * ((2*((Nat.log2 V+1:ℕ):ℝ)/(D:ℝ)) *
      (Real.sqrt (largeSieveBound U (1/((2*D:ℕ):ℝ)^2) *
        (∑ n ∈ d.alphaCarrier, ‖d.alpha n‖^2)) *
       Real.sqrt (largeSieveBound V (1/((2*D:ℕ):ℝ)^2) *
        (∑ n ∈ d.betaCarrier, ‖d.beta n‖^2)))) := by
  simp_rw [bdh_product_norm_eq_row d U V _ ha hb]
  have h := level_shell_energy (intStar d.alphaCarrier d.alpha)
    (intStar d.betaCarrier d.beta) 0 0 U V Q D hD (fun _ => 0) (fun _ => V)
    (fun _ _ => Nat.zero_le V) (fun _ _ => le_rfl)
  rw [intStar_energy _ _ U ha,intStar_energy _ _ V hb] at h
  exact h

/-- Every high conductor of the existing discrepancy is paid by its assigned
dyadic shell. This bound is uniform in the residue N and needs no pointwise
one-bounded substitute for beta. -/
theorem highDiscrepancy_norm_sum_le_shell_energy (N Q R U V : ℕ) (d : MediumAtom)
    (hR : 2 ≤ R) (ha : d.alphaCarrier ⊆ Icc 1 U) (hb : d.betaCarrier ⊆ Icc 1 V) :
    (∑ q ∈ Icc 1 Q, ‖highDiscrepancy R N d q‖) ≤
    ∑ j ∈ shellBank Q R, conductorHarmonicFactor Q^2 *
      ((2*((Nat.log2 V+1:ℕ):ℝ)/(dyadic j:ℝ)) *
        (Real.sqrt (largeSieveBound U (1/((2*dyadic j:ℕ):ℝ)^2) *
          (∑ n ∈ d.alphaCarrier, ‖d.alpha n‖^2)) *
         Real.sqrt (largeSieveBound V (1/((2*dyadic j:ℕ):ℝ)^2) *
          (∑ n ∈ d.betaCarrier, ‖d.beta n‖^2)))) := by
  let F (q : ℕ) (χ : DirichletCharacter ℂ q) :=
    ‖bdhAmplitude d.alphaCarrier d.alpha 1 q χ *
      bdhAmplitude d.betaCarrier d.beta 1 q χ‖
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (q.totient:ℝ)⁻¹ * ∑ χ ∈ highChars q R, F q χ := by
      apply sum_le_sum
      intro q hq
      unfold highDiscrepancy
      rw [norm_div,Complex.norm_natCast,div_eq_mul_inv,mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro χ hχ
      dsimp only [F]
      rw [mul_assoc,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
    _ ≤ ∑ q ∈ Icc 1 Q, (q.totient:ℝ)⁻¹ *
        ∑ j ∈ shellBank Q R, ∑ χ ∈ shellChars q j, F q χ := by
      apply sum_le_sum
      intro q hq
      exact mul_le_mul_of_nonneg_left
        (high_chars_le_shells q Q R hq hR (F q) (fun _ => norm_nonneg _)) (by positivity)
    _ = ∑ j ∈ shellBank Q R, ∑ q ∈ Icc 1 Q,
        (q.totient:ℝ)⁻¹ * ∑ χ ∈ shellChars q j, F q χ := by
      simp only [mul_sum]
      exact sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      exact actual_high_shell_le_energy d Q (dyadic j) U V
        (mem_filter.mp hj).2.1 ha hb

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder

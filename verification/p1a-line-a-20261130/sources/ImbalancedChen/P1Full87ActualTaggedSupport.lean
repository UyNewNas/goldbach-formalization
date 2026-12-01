import ImbalancedChen.P1Full87ActualPhysicalSupport
import ImbalancedChen.P4AHeldTaggedCompilerSupport

/-!
Support of the tagged parity compiler on the current actual Full87
policy, with its original saved-sixth chronology and finite eighth read.
The only coarse support supplier is the already proved ceiling for that
same policy. An active rounded cell supplies a real retained witness,
preserves its rough rank, and enlarges its product by at most N^(tau*rank).
The small beta factor belongs to this same signed physical coefficient.

The fine width is chosen before N. It spends the explicit remainder
after the small-prime exponent in the 1/1000 support reserve. This result
pays support only; it does not assert that the fine density error has
been paid or that the tagged atoms have the required signed PP form.
-/
namespace ImbalancedChen.P1Full87ActualTaggedSupport
noncomputable section
open scoped Classical BigOperators
open P5OriginalCommonRefinedConstructor (OriginalData)
open P4AUpperTaggedParityCompiler P4AHeldTaggedCompilerSupport

abbrev keep (delta : ℝ) (n : ℕ) (d : OriginalData) (m N : ℕ) :=
  P1Full87ActualFiniteEighth.policy delta n d m N true false

/-- Both the rank and the coarse exponent come from the actual retained
support, including short words and inherited branches. -/
theorem raw_range (delta : ℝ) (n : ℕ) (d : OriginalData) (he : 0 ≤ d.e)
    (m N cap : ℕ) (hN : 2 ≤ N) (omega z : ℝ) (hw : 0 < omega) {x : ℕ}
    (hx : x ∈ rawSupport (keep delta n d m N) N cap ((N:ℝ)^omega) z) :
    x.primeFactorsList.length < J0 omega ∧ (x:ℝ) < (N:ℝ)^(299/500:ℝ) := by
  have hn : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hn0 := zero_lt_one.trans hn
  have hlo := P4ASpliceDifferenceLowerModulus.retained_pow_primeFactors_card_le
    (keep delta n d m N) N cap (Real.rpow_nonneg hn0.le omega) z hx
  have hhi := P1Full87ActualPhysicalSupport.actualRoughSupport_lt_theta
    delta n d he m N cap true ((N:ℝ)^omega) z hN hx
  have hp : (N:ℝ)^(omega*(x.primeFactors.card:ℝ)) ≤ (N:ℝ)^(299/500:ℝ) := by
    rw [Real.rpow_mul hn0.le,Real.rpow_natCast]
    exact hlo.trans hhi.le
  have hc := (Real.rpow_le_rpow_left_iff hn).mp hp
  have hsf := fixedRoughSupport_squarefree (keep delta n d m N)
    N cap ((N:ℝ)^omega) z hx
  have hl : x.primeFactorsList.length = x.primeFactors.card := by
    change x.primeFactorsList.length = x.primeFactorsList.toFinset.card
    exact (List.toFinset_card_of_nodup hsf.nodup_primeFactorsList).symm
  have hdiv : (x.primeFactors.card:ℝ) ≤ (599/1000:ℝ)/omega := by
    apply (le_div_iff₀ hw).mpr
    nlinarith
  have hlt : (x.primeFactors.card:ℝ) < (J0 omega:ℝ) := by
    linarith [J0_spec omega]
  refine ⟨?_,hhi⟩
  rw [hl]
  exact_mod_cast hlt

/-- Every nonzero rounded rough coefficient has an actual retained
witness in its own cell. Both signs therefore preserve the rank bound. -/
theorem rough_range (delta : ℝ) (n : ℕ) (d : OriginalData) (he : 0 ≤ d.e)
    (m : ℕ) (tags : ℕ → List Bool) (N cap : ℕ) (hN : 2 ≤ N)
    (omega z tau : ℝ) (hw : 0 < omega) (ht : 0 < tau) {x : ℕ}
    (hc : coefficient (keep delta n d m N) tags
      N cap ((N:ℝ)^omega) z tau x ≠ 0) :
    x.primeFactorsList.length < J0 omega ∧
      (x:ℝ) < (N:ℝ)^((299/500:ℝ)+tau*(J0 omega:ℝ)) := by
  obtain ⟨f,hraw,hcell,_,_⟩ := active_has_raw_witness _ _ _ _ _ _ _ hc
  obtain ⟨hr,hf⟩ := raw_range delta n d he m N cap hN omega z hw hraw
  have hrank : x.primeFactorsList.length < J0 omega := by
    rw [← cell_rank_preserved _ _ _ _ _ _ hcell]
    exact hr
  have hr' : (x.primeFactorsList.length:ℝ) ≤ (J0 omega:ℝ) := by
    exact_mod_cast hrank.le
  have hm : x ∈ «universe» N cap ((N:ℝ)^omega) z := by
    by_contra h
    exact hc (by simp only [coefficient,if_neg h])
  have hn : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hn0 := zero_lt_one.trans hn
  refine ⟨hrank,?_⟩
  calc
    _ ≤ _ := same_cell_product_le _ N cap hN _ z tau ht hm hcell
    _ < (N:ℝ)^(tau*(x.primeFactorsList.length:ℝ)) * (N:ℝ)^(299/500:ℝ) :=
      mul_lt_mul_of_pos_left hf (Real.rpow_pos_of_pos hn0 _)
    _ = (N:ℝ)^((299/500:ℝ)+tau*(x.primeFactorsList.length:ℝ)) := by
      rw [Real.rpow_add hn0]
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn.le
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr' ht.le))

/-- The literal tagged physical rho spends its own small-factor and
fine-cell inflation. The same rho is used on both sides of the support
claim; no support of the raw coefficient is substituted for it. -/
theorem rho_support (delta : ℝ) (n : ℕ) (d : OriginalData) (he : 0 ≤ d.e)
    (m : ℕ) (omega ell tau : ℝ) (hw : 0 < omega) (ht : 0 < tau)
    (hbudget : ell+tau*(J0 omega:ℝ) < 1/1000)
    (N cap : ℕ) (hN : 2 ≤ N) (z : ℝ) (tags : ℕ → List Bool) {q : ℕ}
    (hq : P4AUpperTaggedBetaAttachment.rho (keep delta n d m N) tags
      N cap ((N:ℝ)^omega) z tau ((N:ℝ)^ell) q ≠ 0) :
    (q:ℝ) < (N:ℝ)^(599/1000:ℝ) := by
  let w := (N:ℝ)^omega
  let L := (N:ℝ)^ell
  have hm : q ∈ P4AUpperTaggedBetaAttachment.support N cap w z := by
    by_contra hx
    exact hq (smallRoughRho_eq_zero_of_not_mem _ _ _ _ _ hx)
  obtain ⟨⟨a,b⟩,had,hprod⟩ := Finset.mem_image.mp hm
  obtain ⟨ha,hh⟩ := Finset.mem_product.mp had
  have hv := P4AUpperTaggedBetaAttachment.rho_at_product
    (keep delta n d m N) tags N cap w z tau L ha hh
  have hpair : coefficient (keep delta n d m N) tags N cap w z tau b *
      (if 0 ≤ coefficient (keep delta n d m N) tags N cap w z tau b
       then actualSmallRosserPlus N cap w L a else actualSmallRosserMinus N cap w L a) ≠ 0 := by
    rw [← hv,hprod]
    exact hq
  obtain ⟨hc,hb⟩ := mul_ne_zero_iff.mp hpair
  have haL : (a:ℝ) < L := by
    split_ifs at hb
    · exact (actualSmallRosserPlus_active hb).2.1
    · exact (actualSmallRosserMinus_active hb).2.1
  have hrough := (rough_range delta n d he m tags N cap hN omega z tau hw ht hc).2
  have hn : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hn0 := zero_lt_one.trans hn
  calc
    (q:ℝ) = (a:ℝ)*(b:ℝ) := by rw [← hprod,Nat.cast_mul]
    _ ≤ L*(b:ℝ) := mul_le_mul_of_nonneg_right haL.le (Nat.cast_nonneg b)
    _ < L*(N:ℝ)^((299/500:ℝ)+tau*(J0 omega:ℝ)) :=
      mul_lt_mul_of_pos_left hrough (Real.rpow_pos_of_pos hn0 ell)
    _ = (N:ℝ)^(ell+((299/500:ℝ)+tau*(J0 omega:ℝ))) :=
      (Real.rpow_add hn0 _ _).symm
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hn.le
      linarith only [hbudget]

/-- A pre-N support schedule for every finer width. The tag is arbitrary
only in this geometric helper; its actual source realization is fixed by
the compiler-read module at the final coefficient's use site. -/
theorem data_physical_range (delta : ℝ) (n : ℕ) (d : OriginalData) (he : 0 ≤ d.e)
    (m : ℕ) (omega ell : ℝ) (hw : 0 < omega) (hl : ell < 1/1000) :
    ∃ tau0 : ℝ, 0 < tau0 ∧ ∀ tau : ℝ, 0 < tau → tau ≤ tau0 →
      ell+tau*(J0 omega:ℝ) < 1/1000 ∧
      ∀ (N cap : ℕ), 2 ≤ N → ∀ (z : ℝ) (tags : ℕ → List Bool) (q : ℕ),
        P4AUpperTaggedBetaAttachment.rho (keep delta n d m N) tags
          N cap ((N:ℝ)^omega) z tau ((N:ℝ)^ell) q ≠ 0 →
            (q:ℝ) < (N:ℝ)^(599/1000:ℝ) := by
  let J := (J0 omega:ℝ)
  let tau0 := (1/1000-ell)/(2*(J+1))
  have hJ : 0 ≤ J := Nat.cast_nonneg _
  have hden : 0 < 2*(J+1) := by positivity
  have hbudget := div_mul_cancel₀ (1/1000-ell) hden.ne'
  refine ⟨tau0,div_pos (sub_pos.mpr hl) hden,?_⟩
  intro tau ht hsmall
  have htime : ell+tau*J < 1/1000 := by
    have hh := mul_le_mul_of_nonneg_right hsmall hJ
    have heq : tau0*(2*(J+1)) = 1/1000-ell := hbudget
    nlinarith [show 0 < tau0 from ht.trans_le hsmall,
      mul_nonneg (ht.trans_le hsmall).le hJ]
  refine ⟨htime,?_⟩
  intro N cap hN z tags q hq
  exact rho_support delta n d he m omega ell tau hw ht htime N cap hN z tags hq

end
end ImbalancedChen.P1Full87ActualTaggedSupport

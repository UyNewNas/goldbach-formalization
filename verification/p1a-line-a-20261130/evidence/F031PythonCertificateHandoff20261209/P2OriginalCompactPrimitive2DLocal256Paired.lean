import Batteries.Tactic.OpenPrivate
import ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Affine
import ImbalancedChen.P2OriginalCompactPrimitive2DPaired

/-!
SOURCE ONLY / UNCOMPILED. Fixed Local256 paired charge for original F031.

The original midpoint choice, shifted-gap bound, root-side lemmas and
continuity-to-integrability bridge remain the accepted Paired suppliers.
Only the directed affine query and its dependent integer charges are new.
The exact original threshold split and both paired pieces are retained.
-/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Paired

noncomputable section
open Set MeasureTheory
open P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactPrimitive2DLocal256Affine (integral integral_sound)
open P2OriginalCompactPrimitive2DPaired (chosen)

open private shifted_gap chosen_sound continuousOn_to_intervalIntegrable
  root_eq side_of_root_left side_of_root_right from
  ImbalancedChen.P2OriginalCompactPrimitive2DPaired

/-- The exact integer charge of one unsplit rpieces interval. -/
def piece (l h A C B D : ℚ) : ℤ :=
  let ac := chosen A C l h
  max 0 ((integral (ac.1+B) (ac.2+D) l h).2 - (integral ac.1 ac.2 l h).1)

/-- One exact producer piece, using the actual fbar and the prior inner-query
certificate. The local argument premises are precisely the producer's cap
minorant and increment upper inequalities. -/
theorem piece_sound (l h A C B D : ℚ) (hlh : l ≤ h)
    (hside : (2 ≤ A*l+C ∧ 2 ≤ A*h+C) ∨ (A*l+C ≤ 2 ∧ A*h+C ≤ 2))
    (old new : ℝ → ℝ)
    (hc : ContinuousOn (fun r => fbar (new r)-fbar (old r)) (Icc (l:ℝ) (h:ℝ)))
    (hargs : ∀ r ∈ Icc (l:ℝ) (h:ℝ),
      (A:ℝ)*r+(C:ℝ) ≤ old r ∧
        0 ≤ (B:ℝ)*r+(D:ℝ) ∧ new r ≤ old r+((B:ℝ)*r+(D:ℝ))) :
    (∫ r in (l:ℝ)..(h:ℝ), fbar (new r)-fbar (old r)) ≤ q80 (piece l h A C B D) := by
  let a := (chosen A C l h).1
  let c := (chosen A C l h).2
  let g : ℝ → ℝ := fun r => fbar (((a+B:ℚ):ℝ)*r+((c+D:ℚ):ℝ))
  let f : ℝ → ℝ := fun r => fbar ((a:ℝ)*r+(c:ℝ))
  have hlhR : (l:ℝ) ≤ (h:ℝ) := by exact_mod_cast hlh
  have hg : Continuous g := continuous_actualExtendedThirdLowerFactor.comp
    ((continuous_const.mul continuous_id).add continuous_const)
  have hf : Continuous f := continuous_actualExtendedThirdLowerFactor.comp
    ((continuous_const.mul continuous_id).add continuous_const)
  have hi := intervalIntegral.integral_mono_on hlhR
    (continuousOn_to_intervalIntegrable hlhR hc)
    ((hg.sub hf).intervalIntegrable (l:ℝ) (h:ℝ)) (fun r hr => by
      have ha := hargs r hr
      have hs := shifted_gap ha.1 ha.2.1 ha.2.2
      have he := chosen_sound A C l h hside hr
      change max 2 ((A:ℝ)*r+(C:ℝ)) = (a:ℝ)*r+(c:ℝ) at he
      rw [he] at hs
      change fbar (new r)-fbar (old r) ≤ g r-f r
      dsimp [g,f]
      push_cast
      rw [show ((a:ℝ)+(B:ℝ))*r+((c:ℝ)+(D:ℝ)) =
        (a:ℝ)*r+(c:ℝ)+((B:ℝ)*r+(D:ℝ)) by ring]
      exact hs)
  change (∫ r in (l:ℝ)..(h:ℝ), fbar (new r)-fbar (old r)) ≤ (∫ r in (l:ℝ)..(h:ℝ), g r - f r) at hi
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hf.intervalIntegrable _ _)] at hi
  have hu := (integral_sound (a+B) (c+D) l h hlh).2
  have hlo := (integral_sound a c l h hlh).1
  change (∫ r in (l:ℝ)..(h:ℝ), g r) ≤ q80 (integral (a+B) (c+D) l h).2 at hu
  change q80 (integral a c l h).1 ≤ (∫ r in (l:ℝ)..(h:ℝ), f r) at hlo
  have hdiff : q80 ((integral (a+B) (c+D) l h).2 - (integral a c l h).1) =
      q80 (integral (a+B) (c+D) l h).2 - q80 (integral a c l h).1 := by
    unfold q80
    push_cast
    ring
  calc
    _ ≤ (∫ r in (l:ℝ)..(h:ℝ), g r) - (∫ r in (l:ℝ)..(h:ℝ), f r) := hi
    _ ≤ q80 (integral (a+B) (c+D) l h).2 - q80 (integral a c l h).1 := sub_le_sub hu hlo
    _ = q80 ((integral (a+B) (c+D) l h).2 - (integral a c l h).1) := hdiff.symm
    _ ≤ q80 (piece l h A C B D) := by
      unfold q80 piece
      dsimp only
      have hm := le_max_right (0:ℤ) ((integral (a+B) (c+D) l h).2 - (integral a c l h).1)
      exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)

/-- Original rpieces and paired_upper together: no sampled crossing. -/
def pairedUpper (l h A C B D : ℚ) : ℤ :=
  if A = 0 then piece l h A C B D
  else
    let k := (2-C)/A
    if l < k ∧ k < h then
      piece l k A C B D + piece k h A C B D
    else piece l h A C B D

/-- The original nonnegative charge construction is unchanged. -/
theorem pairedUpper_nonneg (l h A C B D : ℚ) :
    0 ≤ pairedUpper l h A C B D := by
  unfold pairedUpper
  split
  · exact le_max_left _ _
  · dsimp only
    split
    · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
    · exact le_max_left _ _

theorem pairedUpper_sound (l h A C B D : ℚ) (hlh : l ≤ h)
    (old new : ℝ → ℝ)
    (hc : ContinuousOn (fun r => fbar (new r)-fbar (old r)) (Icc (l:ℝ) (h:ℝ)))
    (hargs : ∀ r ∈ Icc (l:ℝ) (h:ℝ),
      (A:ℝ)*r+(C:ℝ) ≤ old r ∧
        0 ≤ (B:ℝ)*r+(D:ℝ) ∧ new r ≤ old r+((B:ℝ)*r+(D:ℝ))) :
    (∫ r in (l:ℝ)..(h:ℝ), fbar (new r)-fbar (old r)) ≤ q80 (pairedUpper l h A C B D) := by
  by_cases hA : A=0
  · have hs : (2 ≤ A*l+C ∧ 2 ≤ A*h+C) ∨ (A*l+C ≤ 2 ∧ A*h+C ≤ 2) := by
      subst A
      simp only [zero_mul,zero_add]
      rcases le_total 2 C with h | h
      · exact Or.inl ⟨h,h⟩
      · exact Or.inr ⟨h,h⟩
    simpa only [pairedUpper,if_pos hA] using piece_sound l h A C B D hlh hs old new hc hargs
  · let k := (2-C)/A
    have hk : A*k+C=2 := root_eq hA
    by_cases hs : l < k ∧ k < h
    · have h₁ : (l:ℝ) ≤ (k:ℝ) := by exact_mod_cast hs.1.le
      have h₂ : (k:ℝ) ≤ (h:ℝ) := by exact_mod_cast hs.2.le
      have hsub₁ : Icc (l:ℝ) (k:ℝ) ⊆ Icc (l:ℝ) (h:ℝ) := Icc_subset_Icc le_rfl h₂
      have hsub₂ : Icc (k:ℝ) (h:ℝ) ⊆ Icc (l:ℝ) (h:ℝ) := Icc_subset_Icc h₁ le_rfl
      have hc₁ := hc.mono hsub₁
      have hc₂ := hc.mono hsub₂
      have hp₁ := piece_sound l k A C B D hs.1.le
        (side_of_root_right hk le_rfl hs.1.le) old new hc₁ (fun r hr => hargs r (hsub₁ hr))
      have hp₂ := piece_sound k h A C B D hs.2.le
        (side_of_root_left hk le_rfl hs.2.le) old new hc₂ (fun r hr => hargs r (hsub₂ hr))
      have hi := intervalIntegral.integral_add_adjacent_intervals
        (continuousOn_to_intervalIntegrable h₁ hc₁) (continuousOn_to_intervalIntegrable h₂ hc₂)
      rw [← hi]
      simp only [pairedUpper,if_neg hA]
      change _ ≤ q80 (if l < k ∧ k < h then _ else _)
      rw [if_pos hs]
      have he : q80 (piece l k A C B D+piece k h A C B D) =
          q80 (piece l k A C B D)+q80 (piece k h A C B D) := by
        unfold q80
        push_cast
        ring
      rw [he]
      exact add_le_add hp₁ hp₂
    · have hh : k ≤ l ∨ h ≤ k := by
        by_cases ht : l < k
        · right
          exact le_of_not_gt (fun h' => hs ⟨ht,h'⟩)
        · exact Or.inl (le_of_not_gt ht)
      have hside := hh.elim (fun hkl => side_of_root_left hk hkl hlh)
        (fun hhk => side_of_root_right hk hhk hlh)
      simpa only [pairedUpper,if_neg hA,show ¬(l < (2-C)/A ∧ (2-C)/A < h) from hs,
        if_false] using piece_sound l h A C B D hlh hside old new hc hargs

end
end ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Paired

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Paired.pairedUpper_nonneg
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Paired.piece_sound
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Paired.pairedUpper_sound

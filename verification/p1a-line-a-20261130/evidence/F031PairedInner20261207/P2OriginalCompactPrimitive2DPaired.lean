import ImbalancedChen.P2OriginalCompactPrimitive2DAffineCandidate

/-! Original paired_upper, with the existing shifted_gap proof migrated
from ActualThirdOriginalP4AOriginalClippedGapLeaf. The old module object is
not in the accepted compact cache; no new mathematical assumption. -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DPaired
noncomputable section
open Set MeasureTheory
open P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactPrimitive2DAffineCandidate
open OriginalU2CoupledRecurrenceSourceOnly

/-- The pure concavity argument is the genuine actual-factor proof already
written in the frozen shifted-increment draft, isolated from its old cap
data ancestry. It uses concavity only on [2,infinity), including endpoint2. -/
private theorem fixed_increment_antitone {a b d : ℝ}
    (ha : 2≤a) (hab : a≤b) (hd : 0≤d) :
    actualExtendedThirdLowerFactor (b+d)-actualExtendedThirdLowerFactor b≤
      actualExtendedThirdLowerFactor (a+d)-actualExtendedThirdLowerFactor a := by
  by_cases he : a=b
  · subst b
    exact le_rfl
  have hablt : a<b := lt_of_le_of_ne hab he
  have hden : 0<b+d-a := by linarith only [hablt,hd]
  let u : ℝ := (b-a)/(b+d-a)
  let v : ℝ := d/(b+d-a)
  have hu : 0≤u := div_nonneg (sub_nonneg.mpr hab) hden.le
  have hv : 0≤v := div_nonneg hd hden.le
  have huv : u+v=1 := by
    dsimp [u,v]
    field_simp [hden.ne']
    ring
  have hvu : v+u=1 := by linarith only [huv]
  have harg1 : u*a+v*(b+d)=a+d := by
    dsimp [u,v]
    field_simp [hden.ne']
    ring
  have harg2 : v*a+u*(b+d)=b := by
    dsimp [u,v]
    field_simp [hden.ne']
    ring
  have hbd : 2≤b+d := by linarith only [ha,hab,hd]
  have hleft := actual_lower_concaveOn_Ici_two.2 ha hbd hu hv huv
  have hright := actual_lower_concaveOn_Ici_two.2 ha hbd hv hu hvu
  simp only [smul_eq_mul] at hleft hright
  rw [harg1] at hleft
  rw [harg2] at hright
  have hsum :
      (u*actualExtendedThirdLowerFactor a+v*actualExtendedThirdLowerFactor (b+d))+
        (v*actualExtendedThirdLowerFactor a+u*actualExtendedThirdLowerFactor (b+d))=
      actualExtendedThirdLowerFactor a+actualExtendedThirdLowerFactor (b+d) := by
    calc
      _=(u+v)*actualExtendedThirdLowerFactor a+
        (u+v)*actualExtendedThirdLowerFactor (b+d) := by ring
      _=_ := by rw [huv]; ring
  linarith only [hleft,hright,hsum]

/-- The old<=2 branch is handled by the actual zero clamp, not by global
concavity of the extension across2. -/
private theorem shifted_gap_of_old_le_two {q s t d : ℝ}
    (hqs : q≤s) (hs : s≤2) (_hd : 0≤d) (ht : t≤s+d) :
    actualExtendedThirdLowerFactor t-actualExtendedThirdLowerFactor s≤
      actualExtendedThirdLowerFactor (max 2 q+d)-
        actualExtendedThirdLowerFactor (max 2 q) := by
  have hq : q≤2 := hqs.trans hs
  rw [max_eq_left hq,actualExtendedThirdLowerFactor_of_le_two hs,
    actualExtendedThirdLowerFactor_of_le_two le_rfl,sub_zero,sub_zero]
  exact monotone_actualExtendedThirdLowerFactor (ht.trans (by linarith only [hs]))

private theorem shifted_gap_of_two_le_old {q s t d : ℝ}
    (hqs : q≤s) (hs : 2≤s) (hd : 0≤d) (ht : t≤s+d) :
    actualExtendedThirdLowerFactor t-actualExtendedThirdLowerFactor s≤
      actualExtendedThirdLowerFactor (max 2 q+d)-
        actualExtendedThirdLowerFactor (max 2 q) := by
  have hbase : max 2 q≤s := max_le hs hqs
  have hanti := fixed_increment_antitone (le_max_left 2 q) hbase hd
  exact (sub_le_sub_right (monotone_actualExtendedThirdLowerFactor ht)
    (actualExtendedThirdLowerFactor s)).trans hanti

private theorem shifted_gap {q s t d : ℝ}
    (hqs : q≤s) (hd : 0≤d) (ht : t≤s+d) :
    actualExtendedThirdLowerFactor t-actualExtendedThirdLowerFactor s≤
      actualExtendedThirdLowerFactor (max 2 q+d)-
        actualExtendedThirdLowerFactor (max 2 q) := by
  by_cases hs : s≤2
  · exact shifted_gap_of_old_le_two hqs hs hd ht
  · exact shifted_gap_of_two_le_old hqs (le_of_not_ge hs) hd ht

private theorem affine_between {A C l h r : ℝ} (hr : r ∈ Icc l h) :
    min (A*l+C) (A*h+C) ≤ A*r+C ∧ A*r+C ≤ max (A*l+C) (A*h+C) := by
  by_cases ha : 0 ≤ A
  · have hl := mul_le_mul_of_nonneg_left hr.1 ha
    have hh := mul_le_mul_of_nonneg_left hr.2 ha
    exact ⟨(min_le_left _ _).trans (by linarith), (show A*r+C ≤ A*h+C by linarith).trans (le_max_right _ _)⟩
  · have hl := mul_le_mul_of_nonpos_left hr.1 (le_of_not_ge ha)
    have hh := mul_le_mul_of_nonpos_left hr.2 (le_of_not_ge ha)
    exact ⟨(min_le_right _ _).trans (by linarith), (show A*r+C ≤ A*l+C by linarith).trans (le_max_left _ _)⟩

/-- Exact midpoint branch of the producer. -/
def chosen (A C l h : ℚ) : ℚ × ℚ :=
  if 2 ≤ A*((l+h)/2)+C then (A,C) else (0,2)

private theorem chosen_sound (A C l h : ℚ)
    (hside : (2 ≤ A*l+C ∧ 2 ≤ A*h+C) ∨ (A*l+C ≤ 2 ∧ A*h+C ≤ 2))
    {r : ℝ} (hr : r ∈ Icc (l:ℝ) (h:ℝ)) :
    max 2 ((A:ℝ)*r+(C:ℝ)) =
      ((chosen A C l h).1:ℝ)*r+((chosen A C l h).2:ℝ) := by
  have hb := affine_between (A := (A:ℝ)) (C := (C:ℝ)) hr
  have hm : A*((l+h)/2)+C = ((A*l+C)+(A*h+C))/2 := by ring
  by_cases hmid : 2 ≤ A*((l+h)/2)+C
  · have hends : 2 ≤ A*l+C ∧ 2 ≤ A*h+C := by
      rcases hside with hs | hs
      · exact hs
      · rw [hm] at hmid
        constructor <;> linarith [hs.1,hs.2]
    have h1 : (2:ℝ) ≤ (A:ℝ)*(l:ℝ)+(C:ℝ) := by exact_mod_cast hends.1
    have h2 : (2:ℝ) ≤ (A:ℝ)*(h:ℝ)+(C:ℝ) := by exact_mod_cast hends.2
    rw [max_eq_right ((le_min h1 h2).trans hb.1)]
    simp [chosen,hmid]
  · have hends : A*l+C ≤ 2 ∧ A*h+C ≤ 2 := by
      rcases hside with hs | hs
      · rw [hm] at hmid
        exfalso
        exact hmid (by linarith [hs.1,hs.2])
      · exact hs
    have h1 : (A:ℝ)*(l:ℝ)+(C:ℝ) ≤ 2 := by exact_mod_cast hends.1
    have h2 : (A:ℝ)*(h:ℝ)+(C:ℝ) ≤ 2 := by exact_mod_cast hends.2
    rw [max_eq_left (hb.2.trans (max_le h1 h2))]
    simp [chosen,hmid]

/-- The exact integer charge of one unsplit rpieces interval. -/
def piece (l h A C B D : ℚ) : ℤ :=
  let ac := chosen A C l h
  max 0 ((integral (ac.1+B) (ac.2+D) l h).2 - (integral ac.1 ac.2 l h).1)

private theorem continuousOn_to_intervalIntegrable {g : ℝ → ℝ} {l h : ℝ}
    (hlh : l ≤ h) (hc : ContinuousOn g (Icc l h)) :
    IntervalIntegrable g volume l h :=
  (show ContinuousOn g (uIcc l h) by rwa [uIcc_of_le hlh]).intervalIntegrable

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

private theorem root_eq {A C : ℚ} (hA : A ≠ 0) : A*((2-C)/A)+C = 2 := by
  field_simp [hA]
  ring

private theorem side_of_root_left {A C l h k : ℚ} (hk : A*k+C=2)
    (hkl : k ≤ l) (hlh : l ≤ h) :
    (2 ≤ A*l+C ∧ 2 ≤ A*h+C) ∨ (A*l+C ≤ 2 ∧ A*h+C ≤ 2) := by
  by_cases ha : 0 ≤ A
  · left
    constructor
    · linarith [mul_le_mul_of_nonneg_left hkl ha]
    · linarith [mul_le_mul_of_nonneg_left (hkl.trans hlh) ha]
  · right
    constructor
    · linarith [mul_le_mul_of_nonpos_left hkl (le_of_not_ge ha)]
    · linarith [mul_le_mul_of_nonpos_left (hkl.trans hlh) (le_of_not_ge ha)]

private theorem side_of_root_right {A C l h k : ℚ} (hk : A*k+C=2)
    (hhk : h ≤ k) (hlh : l ≤ h) :
    (2 ≤ A*l+C ∧ 2 ≤ A*h+C) ∨ (A*l+C ≤ 2 ∧ A*h+C ≤ 2) := by
  by_cases ha : 0 ≤ A
  · right
    constructor
    · linarith [mul_le_mul_of_nonneg_left (hlh.trans hhk) ha]
    · linarith [mul_le_mul_of_nonneg_left hhk ha]
  · left
    constructor
    · linarith [mul_le_mul_of_nonpos_left (hlh.trans hhk) (le_of_not_ge ha)]
    · linarith [mul_le_mul_of_nonpos_left hhk (le_of_not_ge ha)]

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
end ImbalancedChen.P2OriginalCompactPrimitive2DPaired

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DPaired.piece_sound
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DPaired.pairedUpper_sound

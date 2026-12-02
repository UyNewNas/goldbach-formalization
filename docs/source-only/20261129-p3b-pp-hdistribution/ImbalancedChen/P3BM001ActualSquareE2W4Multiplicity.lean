
import ImbalancedChen.P3BM001ActualSquareE2W4Beta
import ImbalancedChen.Part3LichtmanSignedDifferenceMultiplicity

/-! F041, ana:multiplicity-bound: restrict the literal W4 coefficients
to the original nonzero frequency gates and transport both signs of f
to the existing positive-f signed-difference collision theorem. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators
open ImbalancedChen.Part3.LichtmanSignedDifferenceMultiplicity
  (sourceCarrier output multiplicity multiplicityL2 difference divisorMaximum
   signedDifference_multiplicityL2_bound frequencyCarrier)
open private mem_dyadicCarrier_iff mem_frequencyCarrier_iff source_output_bounds from
  ImbalancedChen.Part3LichtmanSignedDifferenceMultiplicity
open private f041W4LabelWeight_norm_le from ImbalancedChen.P3BM001ActualSquareE2W4Beta
open private f041W4SignedBlock from ImbalancedChen.P3BM001ActualSquareE2W4Smooth

def f041W4ActiveGate (a : MediumAtom) (H : ℝ) (l : ℕ × ℕ) : Prop :=
  l.1.Coprime a.residue.natAbs ∧ f041W4H H l ≠ 0 ∧ |(f041W4H H l:ℝ)| ≤ H

def f041BetaActiveLabels (a : MediumAtom) (k S : ℕ) (i : Fin 3)
    (y : E2GridIndex → ℕ) (H : ℝ) (p : F041W4Block) : Finset F041BetaLabel :=
  (f041BetaLabels a k S i y p).filter
    (fun v => f041W4ActiveGate a H v.1 ∧ f041W4ActiveGate a H v.2.1)

private def f041BetaActiveFibre (a : MediumAtom) (k S : ℕ) (i : Fin 3)
    (y : E2GridIndex → ℕ) (H : ℝ) (p : F041W4Block) (z : F041BetaKey) :
    Finset F041BetaLabel :=
  (f041BetaActiveLabels a k S i y H p).filter (fun v => f041BetaKey H v = z)

/-- Removing zero masked frequencies does not change the actual beta. -/
theorem f041ActualBeta_eq_active
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (z : F041BetaKey) :
    f041ActualBeta a k S i y p₁ t H p z =
      ∑ v ∈ f041BetaActiveFibre a k S i y H p z, f041BetaWeight a S p₁ t H v := by
  unfold f041ActualBeta
  symm
  apply sum_subset
  · intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hv).1).1,(mem_filter.mp hv).2⟩
  · intro v hv hn
    have hgate : ¬ (f041W4ActiveGate a H v.1 ∧ f041W4ActiveGate a H v.2.1) :=
      fun h => hn (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hv).1,h⟩,(mem_filter.mp hv).2⟩)
    unfold f041BetaWeight f041W4LabelWeight
    by_cases h₁ : f041W4ActiveGate a H v.1
    · have h₂ : ¬ f041W4ActiveGate a H v.2.1 := fun hh => hgate ⟨h₁,hh⟩
      rw [if_neg (show ¬ (v.2.1.1.Coprime a.residue.natAbs ∧
        f041W4H H v.2.1 ≠ 0 ∧ |(f041W4H H v.2.1:ℝ)| ≤ H) from h₂),star_zero,mul_zero]
    · rw [if_neg (show ¬ (v.1.1.Coprime a.residue.natAbs ∧
        f041W4H H v.1 ≠ 0 ∧ |(f041W4H H v.1:ℝ)| ≤ H) from h₁),zero_mul]

abbrev F041PositiveTuple := (ℕ × ℕ × ℕ) × (ℤ × ℤ)

/-- For negative f negate both h labels, not y. Retain the sign as a
separate label to account for the two possible preimages. -/
def f041BetaPositiveTuple (H : ℝ) (v : F041BetaLabel) : F041PositiveTuple :=
  ((v.2.1.1,v.1.1,v.2.2.natAbs),
    (if v.2.2 < 0 then -f041W4H H v.1 else f041W4H H v.1,
     if v.2.2 < 0 then -f041W4H H v.2.1 else f041W4H H v.2.1))

private def f041BetaLift (H : ℝ) (v : F041BetaLabel) : F041PositiveTuple × Bool :=
  (f041BetaPositiveTuple H v, decide (v.2.2 < 0))

theorem f041BetaPositiveTuple_output (H : ℝ) (v : F041BetaLabel) :
    output (f041BetaPositiveTuple H v) = ((f041BetaKey H v).2,(f041BetaKey H v).1) := by
  apply Prod.ext
  · rfl
  · change (v.2.2.natAbs:ℤ) * difference (f041BetaPositiveTuple H v) =
      v.2.2*(f041W4H H v.1*v.2.1.1-f041W4H H v.2.1*v.1.1)
    by_cases hf : v.2.2 < 0
    · have hf' : (v.2.2.natAbs:ℤ) = -v.2.2 := by omega
      simp only [difference,f041BetaPositiveTuple,if_pos hf,hf']
      ring
    · have hf' : (v.2.2.natAbs:ℤ) = v.2.2 := by omega
      simp only [difference,f041BetaPositiveTuple,if_neg hf,hf']

private theorem f041BetaLift_injective (H : ℝ) : Function.Injective (f041BetaLift H) := by
  intro v w he
  have hs₁ : v.2.1.1 = w.2.1.1 := congrArg (fun t => t.1.1.1) he
  have hs₂ : v.1.1 = w.1.1 := congrArg (fun t => t.1.1.2.1) he
  have habs : v.2.2.natAbs = w.2.2.natAbs := congrArg (fun t => t.1.1.2.2) he
  have hsign : decide (v.2.2 < 0) = decide (w.2.2 < 0) := congrArg Prod.snd he
  have hf : v.2.2 = w.2.2 := by
    by_cases hv : v.2.2 < 0 <;> by_cases hw : w.2.2 < 0 <;>
      simp [hv,hw] at hsign <;> omega
  have hh₁ := congrArg (fun t => t.1.2.1) he
  have hh₂ := congrArg (fun t => t.1.2.2) he
  change (if v.2.2 < 0 then -f041W4H H v.1 else f041W4H H v.1) =
    (if w.2.2 < 0 then -f041W4H H w.1 else f041W4H H w.1) at hh₁
  change (if v.2.2 < 0 then -f041W4H H v.2.1 else f041W4H H v.2.1) =
    (if w.2.2 < 0 then -f041W4H H w.2.1 else f041W4H H w.2.1) at hh₂
  rw [hf] at hh₁ hh₂
  have hj₁ : v.1.2 = w.1.2 := by
    by_cases hw : w.2.2 < 0 <;> simp only [hw,if_true,if_false,f041W4H] at hh₁ <;> omega
  have hj₂ : v.2.1.2 = w.2.1.2 := by
    by_cases hw : w.2.2 < 0 <;> simp only [hw,if_true,if_false,f041W4H] at hh₂ <;> omega
  exact Prod.ext (Prod.ext hs₂ hj₁) (Prod.ext (Prod.ext hs₁ hj₂) hf)

/-- The actual active tuple has the exact source carrier of the frozen
multiplicity lemma, after the signed-f transport. -/
theorem f041BetaPositiveTuple_mem
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (H : ℝ) (p : F041W4Block) (v : F041BetaLabel)
    (hv : v ∈ f041BetaActiveLabels a k S i y H p)
    (hn : (f041BetaKey H v).1 ≠ 0) :
    f041BetaPositiveTuple H v ∈ sourceCarrier S H ((2:ℝ)^p.2.2) := by
  obtain ⟨hv,hgate⟩ := mem_filter.mp hv
  have hl := mem_product.mp hv
  have hr := mem_product.mp hl.2
  have hs₂ := (mem_Ico.mp (mem_inter.mp (mem_product.mp hl.1).1).2)
  have hs₁ := (mem_Ico.mp (mem_inter.mp (mem_product.mp hr.1).1).2)
  have hf := (mem_Ico.mp (mem_filter.mp hr.2).2)
  have hspos₁ : 0 < v.2.1.1 := by omega
  have hspos₂ : 0 < v.1.1 := by omega
  have hfp : 0 < v.2.2.natAbs := dyadicCarrier_pos (mem_filter.mp hr.2).2
  have hH : 0 ≤ H := (abs_nonneg _).trans hgate.1.2.2
  have hfreq (l : ℕ × ℕ) (hg : f041W4ActiveGate a H l) :
      (if v.2.2 < 0 then -f041W4H H l else f041W4H H l) ∈ frequencyCarrier H := by
    have ha : ((f041W4H H l).natAbs:ℝ) = |(f041W4H H l:ℝ)| := by
      simpa only [Int.cast_natCast, Int.cast_abs] using
        congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs (f041W4H H l))
    apply (mem_frequencyCarrier_iff hH).2
    by_cases hf : v.2.2 < 0
    · simp only [if_pos hf,neg_ne_zero,Int.natAbs_neg]
      exact ⟨hg.2.1,ha.trans_le hg.2.2⟩
    · simp only [if_neg hf]
      exact ⟨hg.2.1,ha.trans_le hg.2.2⟩
  apply mem_filter.mpr
  constructor
  · apply mem_product.mpr
    constructor
    · apply mem_product.mpr
      refine ⟨(mem_dyadicCarrier_iff).2 ⟨hspos₁,by exact_mod_cast hs₁.1,by exact_mod_cast hs₁.2⟩,
        mem_product.mpr ⟨(mem_dyadicCarrier_iff).2 ⟨hspos₂,by exact_mod_cast hs₂.1,by exact_mod_cast hs₂.2⟩,?_⟩⟩
      apply (mem_dyadicCarrier_iff).2
      refine ⟨hfp,by exact_mod_cast hf.1,?_⟩
      have h := (show (v.2.2.natAbs:ℝ) < (2:ℝ)^(p.2.2+1) by exact_mod_cast hf.2)
      rwa [pow_succ, mul_comm] at h
    · exact mem_product.mpr ⟨hfreq v.1 hgate.1,hfreq v.2.1 hgate.2⟩
  · intro hz
    have he := congrArg Prod.snd (f041BetaPositiveTuple_output H v)
    change ((v.2.2.natAbs:ℤ)*difference (f041BetaPositiveTuple H v)) = (f041BetaKey H v).1 at he
    rw [hz,mul_zero] at he
    exact hn he.symm

/-- Domination by the literal positive-f manuscript tuple count, with
the factor two paying the retained two signed f labels. -/
theorem f041ActualBeta_norm_le_twice_multiplicity
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ) (p₁ : ℕ × ℕ)
    (t : ZMod (f041FourierPeriod a)) (H : ℝ) (p : F041W4Block)
    (z : F041BetaKey) (hS : 0 < S) (hz : z.1 ≠ 0) :
    ‖f041ActualBeta a k S i y p₁ t H p z‖ ≤
      2*(multiplicity S H ((2:ℝ)^p.2.2) z.2 z.1:ℝ) := by
  let A := f041BetaActiveFibre a k S i y H p z
  let D := (sourceCarrier S H ((2:ℝ)^p.2.2)).filter (fun v => output v = (z.2,z.1))
  have hcard : A.card ≤ (D ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn (f041BetaLift H)
    · intro v hv
      have hkey := (mem_filter.mp hv).2
      apply mem_product.mpr
      refine ⟨mem_filter.mpr ⟨f041BetaPositiveTuple_mem a k S i y H p v
        (mem_filter.mp hv).1 (by rw [hkey]; exact hz),?_⟩,mem_univ _⟩
      change output (f041BetaPositiveTuple H v) = (z.2,z.1)
      rw [f041BetaPositiveTuple_output,hkey]
    · exact (f041BetaLift_injective H).injOn
  rw [f041ActualBeta_eq_active]
  calc
    _ ≤ ∑ v ∈ A, ‖f041BetaWeight a S p₁ t H v‖ := norm_sum_le _ _
    _ ≤ ∑ _v ∈ A, (1:ℝ) := by
      apply sum_le_sum
      intro v hv
      have hh := mem_product.mp (mem_filter.mp (mem_filter.mp hv).1).1
      unfold f041BetaWeight
      rw [norm_mul,norm_star]
      simpa only [one_mul] using mul_le_mul
        (f041W4LabelWeight_norm_le ha k S i y p₁ t H _ hh.1 hS)
        (f041W4LabelWeight_norm_le ha k S i y p₁ t H _ (mem_product.mp hh.2).1 hS)
        (norm_nonneg _) zero_le_one
    _ = (A.card:ℝ) := by simp
    _ ≤ ((D ×ˢ (univ:Finset Bool)).card:ℝ) := by exact_mod_cast hcard
    _ = _ := by
      change ((D ×ˢ (univ:Finset Bool)).card:ℝ) = 2*(D.card:ℝ)
      simp [card_product,mul_comm]

/-- The literal beta mass at nonzero multiples of nu. All original
image keys remain in the sum, even if their coefficient vanishes. -/
def f041ActualBetaL2 (a : MediumAtom) (k S : ℕ) (i : Fin 3)
    (y : E2GridIndex → ℕ) (p₁ : ℕ × ℕ)
    (t : ZMod (f041FourierPeriod a)) (H : ℝ) (p : F041W4Block) (nu : ℕ) : ℝ :=
  ∑ z ∈ (f041BetaImage a k S i y H p).filter
      (fun z => z.1 ≠ 0 ∧ (nu:ℤ) ∣ z.1),
    ‖f041ActualBeta a k S i y p₁ t H p z‖^2

theorem f041ActualBetaL2_le_four_source
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ) (p₁ : ℕ × ℕ)
    (t : ZMod (f041FourierPeriod a)) (H : ℝ) (p : F041W4Block)
    (nu : ℕ) (hS : 0 < S) :
    f041ActualBetaL2 a k S i y p₁ t H p nu ≤
      4*multiplicityL2 S H ((2:ℝ)^p.2.2) nu := by
  let A := f041BetaActiveLabels a k S i y H p
  let E := (f041BetaImage a k S i y H p).filter
    (fun z => z.1 ≠ 0 ∧ (nu:ℤ) ∣ z.1)
  let E' := (A.image (f041BetaKey H)).filter (fun z => z.1 ≠ 0 ∧ (nu:ℤ) ∣ z.1)
  let J (z : F041BetaKey) : ℝ := ‖f041ActualBeta a k S i y p₁ t H p z‖^2
  have hsub : E' ⊆ E := by
    intro z hz
    obtain ⟨hz,hg⟩ := mem_filter.mp hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hv).1,hg⟩
  have hsum : (∑ z ∈ E', J z) = ∑ z ∈ E,J z := by
    apply sum_subset hsub
    intro z hz hn
    have hb : f041ActualBeta a k S i y p₁ t H p z = 0 := by
      rw [f041ActualBeta_eq_active]
      apply sum_eq_zero
      intro v hv
      exact False.elim (hn (mem_filter.mpr
        ⟨mem_image.mpr ⟨v,(mem_filter.mp hv).1,(mem_filter.mp hv).2⟩,(mem_filter.mp hz).2⟩))
    simp [J,hb]
  let G := (sourceCarrier S H ((2:ℝ)^p.2.2)).image output
  let L (q : ℕ × ℤ) : ℝ :=
    if (nu:ℤ) ∣ q.2 then (multiplicity S H ((2:ℝ)^p.2.2) q.1 q.2:ℝ)^2 else 0
  have hm : E'.image Prod.swap ⊆ G := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hq
    obtain ⟨v,hv,hkey⟩ := mem_image.mp (mem_filter.mp hz).1
    have hmem := f041BetaPositiveTuple_mem a k S i y H p v hv
      (by rw [hkey]; exact (mem_filter.mp hz).2.1)
    refine mem_image.mpr ⟨f041BetaPositiveTuple H v,hmem,?_⟩
    rw [f041BetaPositiveTuple_output,hkey]
    rfl
  change (∑ z ∈ E,J z) ≤ _
  rw [← hsum]
  calc
    _ ≤ ∑ z ∈ E',4*L z.swap := by
      apply sum_le_sum
      intro z hz
      have h := f041ActualBeta_norm_le_twice_multiplicity ha k S i y p₁ t H p z hS
        (mem_filter.mp hz).2.1
      have hh := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 h
      simp only [L,Prod.swap,if_pos (mem_filter.mp hz).2.2]
      dsimp only [J]
      calc
        _ ≤ (2*(multiplicity S H ((2:ℝ)^p.2.2) z.2 z.1:ℝ))^2 := hh
        _ = _ := by ring
    _ = 4*∑ q ∈ E'.image Prod.swap,L q := by
      rw [mul_sum, sum_image]
      · exact (fun _ _ _ _ he => Prod.swap_injective he)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum_of_subset_of_nonneg hm
      intro q _ _
      unfold L
      split_ifs <;> positivity

/-- The exact finite divisor/harmonic payment, with both signed f
branches counted. This is the actual beta, not a free coefficient. -/
theorem f041ActualBetaL2_bound
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ) (p₁ : ℕ × ℕ)
    (t : ZMod (f041FourierPeriod a)) (H : ℝ) (p : F041W4Block)
    (nu : ℕ) (hS : 0 < S) (hH : 1 ≤ H) (hnu : 0 < nu) :
    f041ActualBetaL2 a k S i y p₁ t H p nu ≤
      2304 * (divisorMaximum S H ((2:ℝ)^p.2.2):ℝ)^5 *
        (harmonic (Nat.floor (2*(S:ℝ))):ℝ) * (1+H/S) *
        (H*S)^2 * ((2:ℝ)^p.2.2) / (nu:ℝ) ∧
    (8*((2:ℝ)^p.2.2)*H*S ≤ (nu:ℝ) →
      f041ActualBetaL2 a k S i y p₁ t H p nu = 0) := by
  have hS' : (1:ℝ) ≤ S := by exact_mod_cast hS
  have hF : (1:ℝ) ≤ (2:ℝ)^p.2.2 := one_le_pow₀ (by norm_num)
  obtain ⟨hb,hzero⟩ := signedDifference_multiplicityL2_bound S H ((2:ℝ)^p.2.2) hS' hH hF nu hnu
  have hactual := f041ActualBetaL2_le_four_source ha k S i y p₁ t H p nu hS
  constructor
  · exact hactual.trans ((mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))
  · intro hlarge
    rw [hzero hlarge, mul_zero] at hactual
    exact le_antisymm hactual (sum_nonneg (fun _ _ => sq_nonneg _))

end
end ImbalancedChen.Part3.M001


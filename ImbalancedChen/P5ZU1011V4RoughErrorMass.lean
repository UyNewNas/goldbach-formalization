import ImbalancedChen.P5ZU1011V4RoughUpper
import ImbalancedChen.ActualPrimeBoxMass

/-! F086 V4: a single reciprocal mass controls both pinned Buchstab
error terms. SOURCE_ONLY until compiled. No distribution input added. -/
namespace ImbalancedChen.P5U1011JointOverlap
open Classical Filter Topology LiLiuPrereqBuchstab
open scoped BigOperators
open ImbalancedChen.P5U10OriginalMean
noncomputable section

def jointBoxSlots (t : Label) : Fin 4 → ℕ :=
  ![t.2.2,t.2.1,t.1.2,t.1.1]

theorem jointBoxSlots_injective : Function.Injective jointBoxSlots := by
  intro t u h
  have h0 := congrFun h (0 : Fin 4)
  have h1 := congrFun h (1 : Fin 4)
  have h2 := congrFun h (2 : Fin 4)
  have h3 := congrFun h (3 : Fin 4)
  exact Prod.ext (Prod.ext (by simpa [jointBoxSlots] using h3)
    (by simpa [jointBoxSlots] using h2))
    (Prod.ext (by simpa [jointBoxSlots] using h1)
    (by simpa [jointBoxSlots] using h0))

theorem jointBoxSlots_mem {N : ℕ} {E : ℕ × ℕ → Prop} {t : Label}
    (ht : t ∈ jointSelector N E) :
    jointBoxSlots t ∈ actualPrimeBoxTuples N
      (fun _ : Fin 4 => (417 / 5000 : ℝ))
      (fun _ : Fin 4 => (59 / 250 : ℝ)) := by
  obtain ⟨h1,h2,h3,h4,h12,h23,h34⟩ := joint_carrier_order ht
  obtain ⟨ha,_,hd,_⟩ := joint_band_and_mask ht
  have h12R : (t.1.1 : ℝ) ≤ t.1.2 := by exact_mod_cast h12.le
  have h23R : (t.1.2 : ℝ) ≤ t.2.1 := by exact_mod_cast h23.le
  have h34R : (t.2.1 : ℝ) ≤ t.2.2 := by exact_mod_cast h34.le
  have slot_mem (i : Fin 4) : jointBoxSlots t i ∈ chenAdditivePrimeCarrier N := by
    fin_cases i
    · simpa [jointBoxSlots] using h4
    · simpa [jointBoxSlots] using h3
    · simpa [jointBoxSlots] using h2
    · simpa [jointBoxSlots] using h1
  apply mem_actualPrimeBoxTuples_iff.mpr
  intro i
  have hh := mem_chenAdditivePrimeCarrier.mp (slot_mem i)
  refine ⟨hh.2.1,hh.2.1.coprime_iff_not_dvd.mp hh.2.2,?_,?_⟩
  · fin_cases i
    · simpa [jointBoxSlots] using ha.trans (h12R.trans (h23R.trans h34R))
    · simpa [jointBoxSlots] using ha.trans (h12R.trans h23R)
    · simpa [jointBoxSlots] using ha.trans h12R
    · simpa [jointBoxSlots] using ha
  · fin_cases i
    · simpa [jointBoxSlots] using hd
    · simpa [jointBoxSlots] using h34R.trans_lt hd
    · simpa [jointBoxSlots] using (h23R.trans h34R).trans_lt hd
    · simpa [jointBoxSlots] using (h12R.trans (h23R.trans h34R)).trans_lt hd

def jointReciprocalMass (_N : ℕ) (S : Finset Label) : ℝ :=
  ∑ t ∈ S, 1 / (multiplier t : ℝ)

theorem jointReciprocalMass_le_box {N : ℕ} {E : ℕ × ℕ → Prop} {S : Finset Label}
    (hS : S ⊆ jointSelector N E) :
    jointReciprocalMass N S ≤ actualPrimeBoxMass N
      (fun _ : Fin 4 => (417 / 5000 : ℝ))
      (fun _ : Fin 4 => (59 / 250 : ℝ)) := by
  classical
  let T := S.image jointBoxSlots
  let w : (Fin 4 → ℕ) → ℝ := fun p => ∏ i, 1 / ((p i : ℝ)-1)
  have hT : T ⊆ actualPrimeBoxTuples N
      (fun _ : Fin 4 => (417 / 5000 : ℝ))
      (fun _ : Fin 4 => (59 / 250 : ℝ)) := by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
    exact jointBoxSlots_mem (hS ht)
  calc
    _ ≤ ∑ t ∈ S, w (jointBoxSlots t) := by
      apply Finset.sum_le_sum
      intro t ht
      have hmem := mem_actualPrimeBoxTuples_iff.mp (jointBoxSlots_mem (hS ht))
      have he : 1 / (multiplier t : ℝ) =
          ∏ i : Fin 4, 1 / (jointBoxSlots t i : ℝ) := by
        simp [multiplier,jointBoxSlots,Fin.prod_univ_succ,Nat.cast_mul,div_eq_mul_inv]
        ring
      rw [he]
      apply Finset.prod_le_prod
      · intro i _
        positivity
      · intro i _
        have hp : (1 : ℝ) < jointBoxSlots t i := by
          exact_mod_cast (hmem i).1.one_lt
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
    _ = ∑ p ∈ T, w p := by
      symm
      exact Finset.sum_image (fun a _ b _ hab => jointBoxSlots_injective hab)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hT
      (fun p hp _ => actualPrimeBoxWeight_nonneg hp)

theorem eventually_jointReciprocalMass_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop,
      ∀ S : Finset Label, S ⊆ jointSelector N E → jointReciprocalMass N S ≤ C := by
  let a : Fin 4 → ℝ := fun _ => 417 / 5000
  let b : Fin 4 → ℝ := fun _ => 59 / 250
  let L : ℝ := ∏ i, Real.log (b i / a i)
  have hlim : Tendsto (fun N : ℕ => actualPrimeBoxMass N a b) atTop (𝓝 L) :=
    tendsto_actualPrimeBoxMass a b (by intro i; norm_num [a])
      (by intro i; norm_num [a,b])
  refine ⟨|L|+1,by positivity,?_⟩
  have hlt : L < |L|+1 := by linarith [le_abs_self L]
  filter_upwards [hlim.eventually (gt_mem_nhds hlt)] with N hN E S hS
  exact (jointReciprocalMass_le_box hS).trans (le_of_lt hN)

end
end ImbalancedChen.P5U1011JointOverlap

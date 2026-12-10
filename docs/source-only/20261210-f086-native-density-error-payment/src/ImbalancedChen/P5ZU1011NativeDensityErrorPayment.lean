import ImbalancedChen.P5ZU1011NativeFixedCellDensityLimit
import ImbalancedChen.ActualPrimeBoxMass

/-! F086 S1: exact historical uniform native density error payment,
using the already compiled physical slot/totient proof body rather than
the missing reserve wrappers. This is an error limit, not an integral
limit for a moving mask. Original DensityErrorZero is left untouched;
do not coimport duplicate providers before canonical migration. -/
namespace ImbalancedChen.P5Z.U1011SameRhoDensityErrorZero
noncomputable section
open Set Classical Filter Topology
open scoped BigOperators
open U11Integral U1011OriginalSixteenArithmeticProducts
open U1011OriginalSixteenJointNearCapCompiler
open U1011OriginalFifteenJointNativeRows P5U1011JointOverlap
open U1011SameRhoNativePrimeBoxDensity

theorem ordinaryTuples_totient_mass_le_box {n N : ℕ} (h1 : 1 < N)
    (E : ℕ × ℕ → Prop) :
    (∑ t ∈ ordinaryTuples n N E, 1 / (Nat.totient (fullPrefix t) : ℝ)) ≤
      actualPrimeBoxMass N (fun _ : Fin 4 => (417 / 5000 : ℝ))
        (fun _ => (59 / 250 : ℝ)) := by
  have hslots (t : Four) (ht : t ∈ ordinaryTuples n N E) :
      slots t ∈ actualPrimeBoxTuples N (fun _ : Fin 4 => (417 / 5000 : ℝ))
        (fun _ => (59 / 250 : ℝ)) := by
    have hs := (Finset.mem_filter.mp ht).1
    apply (mem_actualPrimeBoxTuples_log_iff h1 _ _ (slots t)).mpr
    refine ⟨?_, ?_⟩
    · intro i
      have hc := (mem_chenAdditivePrimeCarrier.mp (slots_carrier hs i)).2
      exact ⟨hc.1, hc.1.coprime_iff_not_dvd.mp hc.2⟩
    · simpa only [coordinates, U1011OriginalFifteenNativeGridCells.cube,
        U1011OriginalFifteenNativeGridCells.lower,
        U1011OriginalFifteenNativeGridCells.upper, Rat.cast_div, Rat.cast_ofNat] using
        joint_coordinates_cube h1 hs
  have hharm : (∑ t ∈ ordinaryTuples n N E, 1 / (Nat.totient (fullPrefix t) : ℝ)) ≤
      actualPrimeBoxMass N (fun _ : Fin 4 => (417 / 5000 : ℝ))
        (fun _ => (59 / 250 : ℝ)) := by
    let T := ordinaryTuples n N E
    let wt : (Fin 4 → ℕ) → ℝ := fun p => ∏ i, 1 / ((p i : ℝ) - 1)
    have hsub : T.image slots ⊆ actualPrimeBoxTuples N
        (fun _ : Fin 4 => (417 / 5000 : ℝ)) (fun _ => (59 / 250 : ℝ)) := by
      intro p hp
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
      exact hslots t ht
    have hinj : Function.Injective slots := by
      intro t u hu
      rcases t with ⟨⟨a,b⟩,⟨c,d⟩⟩
      rcases u with ⟨⟨a',b'⟩,⟨c',d'⟩⟩
      have h0 := congrFun hu (0 : Fin 4)
      have h1' := congrFun hu (1 : Fin 4)
      have h2 := congrFun hu (2 : Fin 4)
      have h3 := congrFun hu (3 : Fin 4)
      simp [slots] at h0 h1' h2 h3
      simp [h0,h1',h2,h3]
    calc
      _ = ∑ t ∈ T, wt (slots t) := by
        apply Finset.sum_congr rfl
        intro t ht
        exact actualPrimeBoxTuple_reciprocalTotient (hslots t ht)
          (slots_strictAnti (Finset.mem_filter.mp ht).1).injective
      _ = ∑ p ∈ T.image slots, wt p := by
        rw [Finset.sum_image (fun x hx y hy h => hinj h)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun p hp _ => actualPrimeBoxWeight_nonneg hp)
  exact hharm

def densityError (n N : ℕ) (eta : ℚ) (E : ℕ × ℕ → Prop) : ℝ :=
  ∑ t ∈ ordinaryTuples n N E,
    |ownerDensity n N eta (coordinates N t) * Real.log (N : ℝ) / singularSeries N -
      ownerLimit n eta (coordinates N t)| / (Nat.totient (fullPrefix t) : ℝ)

theorem densityError_nonneg (n N : ℕ) (eta : ℚ) (E : ℕ × ℕ → Prop) :
    0 ≤ densityError n N eta E :=
  Finset.sum_nonneg (fun _ _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))

theorem eventually_all_outer_masks_densityError_lt (n : ℕ) (eta : ℚ) (heta : 0 < eta)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
      ∀ E : ℕ × ℕ → Prop, densityError n N eta E < epsilon := by
  let L : ℝ := ∏ i : Fin 4, Real.log ((59 / 250 : ℝ) / (417 / 5000 : ℝ))
  let M : ℝ := |L| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hLM : L < M := by dsimp [M]; linarith only [le_abs_self L]
  have hmass : ∀ᶠ N : ℕ in atTop,
      actualPrimeBoxMass N (fun _ : Fin 4 => (417 / 5000 : ℝ))
        (fun _ => (59 / 250 : ℝ)) < M :=
    (tendsto_actualPrimeBoxMass (fun _ : Fin 4 => (417 / 5000 : ℝ))
      (fun _ => (59 / 250 : ℝ)) (fun _ => by norm_num) (fun _ => by norm_num)).eventually
        (gt_mem_nhds hLM)
  have htol : 0 < epsilon / (2 * M) := div_pos hepsilon (mul_pos (by norm_num) hM)
  filter_upwards [eventually_uniform_native_owner_density n eta heta (epsilon / (2 * M)) htol,
    hmass.filter_mono inf_le_left,
    (eventually_gt_atTop (1 : ℕ)).filter_mono inf_le_left] with N hclose hmassN hN
  intro E
  have hh := ordinaryTuples_totient_mass_le_box (n := n) hN E
  have hpay : densityError n N eta E ≤ epsilon / (2 * M) *
      (∑ t ∈ ordinaryTuples n N E, 1 / (Nat.totient (fullPrefix t) : ℝ)) := by
    unfold densityError
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (hclose E t ht).le (Nat.cast_nonneg _)
  have hbound := hpay.trans (mul_le_mul_of_nonneg_left (hh.trans hmassN.le) htol.le)
  have hcancel : epsilon / (2 * M) * M = epsilon / 2 := by field_simp [hM.ne']
  rw [hcancel] at hbound
  exact hbound.trans_lt (by linarith only [hepsilon])

/-- Arbitrary moving E has only an ERROR limit here; no integral limit
for its actual retained mass is inferred. -/
theorem tendsto_densityError_moving_mask (n : ℕ) (eta : ℚ) (heta : 0 < eta)
    (E : ℕ → ℕ × ℕ → Prop) :
    Tendsto (fun N : ℕ => densityError n N eta (E N))
      (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N}) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  filter_upwards [eventually_all_outer_masks_densityError_lt n eta heta epsilon hepsilon] with N hN
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (densityError_nonneg n N eta (E N))] using hN (E N)

end
end ImbalancedChen.P5Z.U1011SameRhoDensityErrorZero

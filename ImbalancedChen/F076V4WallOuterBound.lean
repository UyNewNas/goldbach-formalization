import ImbalancedChen.F076V4WallFibre

/-! F076.mass.domain: outer fibre mass bound from the fixed positive
compact exponent box. The omitted slot contributes the unit weight
only in the outer carrier, never in the original prime tuple. -/
namespace ImbalancedChen.F076V4WallOuterBound
open Filter Topology
open F076V4WallFibre F076V4RectangleMass F076V4UniformMesh F076V4MeshSigns
open MathlibNt.SieveTheory.MertensTheorem
open scoped BigOperators
noncomputable section

theorem coordinate_power (N p : ℕ) (hN : 1<N) (hp : Nat.Prime p) :
    (p:ℝ)=(N:ℝ)^(Real.log (p:ℝ)/Real.log (N:ℝ)) := by
  have hNr : (1:ℝ)<(N:ℝ) := by exact_mod_cast hN
  have hNp : 0<(N:ℝ) := by linarith
  have hpR : 0<(p:ℝ) := by exact_mod_cast hp.pos
  rw [Real.rpow_def_of_pos hNp]
  have he : Real.log (N:ℝ)*(Real.log (p:ℝ)/Real.log (N:ℝ)) =
      Real.log (p:ℝ) := by
    field_simp [(Real.log_pos hNr).ne']
  rw [he,Real.exp_log hpR]

def outerBox {I : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (j : I) (a A : ℝ) : Finset (I → ℕ) :=
  Fintype.piFinset (fun i => if i=j then {1} else primeInterval N (a/2) A)

def outerCap (a A : ℝ) (k : ℕ) : ℝ :=
  (max 1 (Real.log (A/(a/2))+1))^k

theorem outer_subset {I : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (P : Finset (I → ℕ)) (j : I) (a A : ℝ)
    (hN : 1<N) (ha : 0<a)
    (hp : ∀ p ∈ P,∀ i,(p i).Prime ∧ a≤coord N p i ∧ coord N p i≤A) :
    outerTuples P j ⊆ outerBox N j a A := by
  intro q hq
  obtain ⟨p,hpP,rfl⟩ := Finset.mem_image.mp hq
  apply Fintype.mem_piFinset.mpr
  intro i
  by_cases hi : i=j
  · simp [hi,eraseSlot]
  · simp only [hi,if_false,eraseSlot]
    have hNr : (1:ℝ)<(N:ℝ) := by exact_mod_cast hN
    obtain ⟨hprime,hl,hu⟩ := hp p hpP i
    have he : (p i:ℝ)=(N:ℝ)^(coord N p i) :=
      coordinate_power N (p i) hN hprime
    apply Finset.mem_filter.mpr
    refine ⟨mem_Ioc_rpowFloor_iff.mpr ⟨?_,?_⟩,hprime⟩
    · rw [he]
      exact Real.rpow_lt_rpow_of_exponent_lt hNr (by linarith)
    · rw [he]
      exact Real.rpow_le_rpow_of_exponent_le hNr.le hu

theorem outer_box_mass_bound {I : Type*} [Fintype I] [DecidableEq I]
    (a A : ℝ) (ha : 0<a) (hA : a<A) :
    ∀ᶠ N : ℕ in atTop, ∀ j : I,
      (∑ q ∈ outerBox N j a A,tupleWeight q)≤outerCap a A (Fintype.card I) := by
  have hl : 0<a/2 := by linarith
  have hr : a/2<A := by linarith
  have ht := Metric.tendsto_nhds.1 (mass_limit hl hr) 1 (by norm_num)
  filter_upwards [ht] with N hN
  rw [Real.dist_eq,abs_lt] at hN
  intro j
  unfold outerBox tupleWeight outerCap
  rw [← Finset.prod_univ_sum
    (fun i : I => if i=j then {1} else primeInterval N (a/2) A)
    (fun (_ : I) (p : ℕ) => 1/(p:ℝ))]
  calc
    _ ≤ ∏ _i : I,max 1 (Real.log (A/(a/2))+1) := by
      apply Finset.prod_le_prod
      · intro i _
        exact Finset.sum_nonneg fun _ _ => by positivity
      · intro i _
        by_cases hi : i=j
        · simp [hi]
        · simp only [hi,if_false]
          change mass N (a/2) A ≤ _
          exact (le_of_lt (by linarith : mass N (a/2) A < Real.log (A/(a/2))+1)).trans
            (le_max_right _ _)
    _ = _ := by simp

/-- Uniform over all actual finite subsets and all selected coordinates,
after one threshold depending only on the fixed compact ambient box. -/
theorem outer_mass_bound {I : Type*} [Fintype I] [DecidableEq I]
    (a A : ℝ) (ha : 0<a) (hA : a<A) :
    ∀ᶠ N : ℕ in atTop, ∀ (P : Finset (I → ℕ)) (j : I),
      (∀ p ∈ P,∀ i,(p i).Prime ∧ a≤coord N p i ∧ coord N p i≤A) →
      (∑ q ∈ outerTuples P j,tupleWeight q)≤outerCap a A (Fintype.card I) := by
  filter_upwards [outer_box_mass_bound (I:=I) a A ha hA,
    eventually_gt_atTop (1:ℕ)] with N hmass hN
  intro P j hp
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (outer_subset N P j a A hN ha hp)
    (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)).trans (hmass j)

theorem compact_strip_absolute {I : Type*} [Fintype I] [DecidableEq I]
    (j : I) (c : I → ℝ) (b a A reserve : ℝ)
    (ha : 0<a) (hA : a<A) (hc : c j≠0) (hr : 0<reserve) :
    ∃ eta : ℝ,0<eta ∧ ∀ᶠ N : ℕ in atTop,
      ∀ P : Finset (I → ℕ),
        (∀ p ∈ P,∀ i,(p i).Prime ∧ a≤coord N p i ∧ coord N p i≤A) →
        (∀ p ∈ P,|affineValue c b (coord N p)|≤eta) →
        (∑ p ∈ P,tupleWeight p)≤reserve := by
  have hC : 0≤outerCap a A (Fintype.card I) := by
    unfold outerCap
    exact pow_nonneg ((zero_le_one : (0:ℝ)≤1).trans (le_max_left _ _)) _
  obtain ⟨eta,heta,ht⟩ := strip_absolute j c b a A
    (outerCap a A (Fintype.card I)) reserve ha hc hC hr
  refine ⟨eta,heta,?_⟩
  filter_upwards [ht,outer_mass_bound (I:=I) a A ha hA,
    eventually_gt_atTop (1:ℕ)] with N hstrip hmass hN
  intro P hp hw
  apply hstrip P _ hw (hmass P j hp)
  intro p hP i
  obtain ⟨hprime,hl,hu⟩ := hp p hP i
  exact ⟨hprime,hl,hu,coordinate_power N (p i) hN hprime⟩

#print axioms coordinate_power
#print axioms outer_mass_bound
#print axioms compact_strip_absolute
end
end ImbalancedChen.F076V4WallOuterBound

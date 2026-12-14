import ImbalancedChen.P5OriginalJointPresievedMovingStrip
import ImbalancedChen.PowerErrorBudget

/-! Quantitative arithmetic strips at widths O(log(N)^(-4)).
This uses the integer-completion estimate and the fixed positive prime
box. No uniform PNT on shrinking boxes is invoked. SOURCE ONLY. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedMovingStrip
noncomputable section
open scoped Classical BigOperators Topology
open Filter Set P1ActualMovingAffineWallMass

theorem affineStripMass_le_sum_movingStripMass {d r N : ℕ}
    (a b : Fin d → ℝ) (L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ)
    (c : Fin r → ℝ) (delta : ℝ) :
    actualPrimeAffineWallStripMass N a b L c delta ≤
      ∑ j : Fin r, movingStripMass N a b (linearCoefficients (L j)) (c j) delta := by
  classical
  unfold actualPrimeAffineWallStripMass movingStripMass movingStripTuples
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm (s := Finset.univ) (t := actualPrimeBoxTuples N a b)]
  apply Finset.sum_le_sum
  intro p hp
  have hw : 0 ≤ tupleWeight p := actualPrimeBoxWeight_nonneg hp
  by_cases h : actualPrimeTupleLog N p ∈ primeAffineWallStrip L c delta
  · obtain ⟨j,hj⟩ := h
    have hj' : |affineValue (linearCoefficients (L j)) (actualPrimeTupleLog N p)-c j|
        ≤ delta := by
      rw [← linear_apply_eq_affineValue]
      exact hj
    rw [if_pos (show actualPrimeTupleLog N p ∈ primeAffineWallStrip L c delta from ⟨j,hj⟩)]
    change tupleWeight p ≤ _
    calc
      _ = (if |affineValue (linearCoefficients (L j)) (actualPrimeTupleLog N p)-c j| ≤ delta
        then tupleWeight p else 0) := by rw [if_pos hj']
      _ ≤ _ := Finset.single_le_sum
        (fun i _ => by split_ifs <;> linarith) (Finset.mem_univ j)
  · rw [if_neg h]
    exact Finset.sum_nonneg (fun i _ => by split_ifs <;> linarith)

/-- Retain the exact wall atoms and make their reciprocal-power cost
smaller than log^-3 on the fixed positive prime floor. -/
theorem eventually_wall_floor_le_log_three (a : ℝ) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, 1 < (N:ℝ)^a ∧
      1/((N:ℝ)^a-1) ≤ 1/(Real.log (N:ℝ))^3 := by
  have hratio := (tendsto_nat_log_pow_div_rpow 3 ha).eventually
    (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1:ℝ))
  filter_upwards [hratio,hlog,eventually_gt_atTop (1:ℕ)] with N hrat hL hN
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hp : 0<(N:ℝ)^a := Real.rpow_pos_of_pos hN0 _
  have hL3 : 1≤(Real.log (N:ℝ))^3 := one_le_pow₀ hL
  have hrat' := (div_lt_iff₀ hp).mp hrat
  have hden : (Real.log (N:ℝ))^3 ≤ (N:ℝ)^a-1 := by linarith
  have hp1 : 1<(N:ℝ)^a := by linarith
  exact ⟨hp1,div_le_div_of_nonneg_left zero_le_one (by linarith) hden⟩

private theorem exp_sub_one_le_linear {x : ℝ} (hx : 0≤x) (hx1 : x≤1) :
    Real.exp x-1 ≤ Real.exp 1*x := by
  have hn := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at hn
  have hh := mul_le_mul_of_nonneg_right hn (Real.exp_pos x).le
  rw [inv_mul_cancel₀ (Real.exp_ne_zero x)] at hh
  have hmul := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx1) hx
  nlinarith only [hh,hmul]

/-- A single real affine row is paid uniformly in the moving height and
in every nonnegative width bounded by C/log^4. -/
theorem exists_movingStrip_log_three {k : ℕ} (a b C : ℝ)
    (ha : 0<a) (hab : a<b) (hC : 0≤C)
    (v : Fin (k+1) → ℝ) (j : Fin (k+1)) (hv : v j ≠ 0) :
    ∃ K : ℝ, 0<K ∧ ∃ N0 : ℕ, 2≤N0 ∧ ∀ N : ℕ, N0≤N →
      ∀ c delta : ℝ, 0≤delta → delta≤ C/(Real.log (N:ℝ))^4 →
        movingStripMass N (fun _ => a) (fun _ => b) v c delta ≤
          K/(Real.log (N:ℝ))^3 := by
  let D := 2*C/|v j|
  let M := |∏ i : Fin k, Real.log (b/a)|+1
  have hD : 0≤D := by positivity
  have hM : 0<M := by positivity
  have hvpos : 0<|v j| := abs_pos.mpr hv
  have hbox := tendsto_actualPrimeBoxMass
    (fun _ : Fin k => a) (fun _ => b) (fun _ => ha) (fun _ => hab)
  have hbound := hbox.eventually
    (gt_mem_nhds (show (∏ i : Fin k, Real.log (b/a))<M from
      lt_of_le_of_lt (le_abs_self _) (by dsimp [M]; linarith)))
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (max 1 D))
  obtain ⟨N0,hN0⟩ := eventually_atTop.mp
    (hlog.and ((eventually_wall_floor_le_log_three a ha).and hbound))
  refine ⟨(2*Real.exp 1*D+1)*M,by positivity,max 2 N0,le_max_left _ _,?_⟩
  intro N hN c delta hdelta hwidth
  have hN2 : 2≤N := (le_max_left _ _).trans hN
  obtain ⟨hL,hfloor,hMbound⟩ := hN0 N ((le_max_right _ _).trans hN)
  let L := Real.log (N:ℝ)
  have hL1 : 1≤L := (le_max_left _ _).trans hL
  have hLD : D≤L := (le_max_right _ _).trans hL
  have hL0 : 0<L := by linarith
  have hL3 : L≤L^3 := by
    calc
      L = L^1 := by simp
      _ ≤ L^3 := pow_le_pow_right₀ hL1 (by decide)
  let x := 2*delta*L/|v j|
  have hx : 0≤x := by positivity
  have hxbound : x≤ D/L^3 := by
    calc
      x ≤ 2*(C/L^4)*L/|v j| :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwidth (by norm_num)) hL0.le)
          hvpos.le
      _ = D/L^3 := by dsimp [D]; field_simp [hL0.ne',hvpos.ne'] <;> ring
  have hx1 : x≤1 := hxbound.trans ((div_le_iff₀ (pow_pos hL0 3)).mpr
    (by simpa using hLD.trans hL3))
  have hbase := movingStripMass_le (a := fun _ => a) (b := fun _ => b)
    (v := v) (by omega : 1<N) j hv hfloor.1 c delta hdelta
  have hrest : actualPrimeBoxMass N (j.removeNth (fun _ => a))
      (j.removeNth (fun _ => b)) ≤ M := by
    simpa [Fin.removeNth] using hMbound.le
  have hscalar : 2*(Real.exp x-1)+1/((N:ℝ)^a-1) ≤
      (2*Real.exp 1*D+1)/L^3 := by
    have he := (exp_sub_one_le_linear hx hx1).trans
      (mul_le_mul_of_nonneg_left hxbound (Real.exp_pos 1).le)
    calc
      _ ≤ 2*(Real.exp 1*(D/L^3))+1/L^3 := by
        linarith [hfloor.2]
      _ = _ := by ring
  have hnonneg : 0≤2*(Real.exp x-1)+1/((N:ℝ)^a-1) :=
    add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.one_le_exp hx)))
      (one_div_nonneg.mpr (sub_nonneg.mpr hfloor.1.le))
  calc
    _ ≤ (2*(Real.exp x-1)+1/((N:ℝ)^a-1)) *
        actualPrimeBoxMass N (j.removeNth (fun _ => a)) (j.removeNth (fun _ => b)) := hbase
    _ ≤ (2*(Real.exp x-1)+1/((N:ℝ)^a-1))*M :=
      mul_le_mul_of_nonneg_left hrest hnonneg
    _ ≤ ((2*Real.exp 1*D+1)/L^3)*M :=
      mul_le_mul_of_nonneg_right hscalar hM.le
    _ = _ := by ring

/-- One threshold and a sum of fixed constants pay every proper row of
the actual finite affine family. Width can vary with N. -/
theorem exists_affineStripMass_log_three {d r : ℕ} (a b C : ℝ)
    (ha : 0<a) (hab : a<b) (hC : 0≤C)
    (L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (c : Fin r → ℝ)
    (hL : ∀ i, L i ≠ 0) :
    ∃ K : ℝ, 0<K ∧ ∃ N0 : ℕ, 2≤N0 ∧ ∀ N : ℕ, N0≤N →
      ∀ delta : ℝ, 0≤delta → delta≤C/(Real.log (N:ℝ))^4 →
        actualPrimeAffineWallStripMass N (fun _ => a) (fun _ => b) L c delta ≤
          K/(Real.log (N:ℝ))^3 := by
  cases d with
  | zero =>
    have hr : ∀ i : Fin r, False := by
      intro i
      apply hL i
      ext x
      have hx : x=0 := Subsingleton.elim _ _
      simp [hx]
    refine ⟨1,by norm_num,2,le_rfl,?_⟩
    intro N hN delta hdelta hwidth
    unfold actualPrimeAffineWallStripMass
    have hempty : (actualPrimeBoxTuples N (fun _ : Fin 0 => a) (fun _ => b)).filter
        (fun p => actualPrimeTupleLog N p ∈ primeAffineWallStrip L c delta) = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro p hp
      obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hp).2
      exact hr i
    rw [hempty,Finset.sum_empty]
    positivity
  | succ k =>
    have hj (i : Fin r) : ∃ j, linearCoefficients (L i) j ≠ 0 :=
      exists_nonzero_coordinate (linearCoefficients_ne_zero (hL i))
    choose j hj using hj
    choose K hK T hT hbound using fun i : Fin r =>
      exists_movingStrip_log_three a b C ha hab hC (linearCoefficients (L i)) (j i) (hj i)
    refine ⟨1+∑ i, K i,by positivity,max 2 (Finset.univ.sup T),le_max_left _ _,?_⟩
    intro N hN delta hdelta hwidth
    have hN2 : 2≤N := (le_max_left _ _).trans hN
    have hrow (i : Fin r) := hbound i N
      ((Finset.le_sup (f := T) (Finset.mem_univ i)).trans ((le_max_right _ _).trans hN))
      (c i) delta hdelta hwidth
    calc
      _ ≤ ∑ i : Fin r, movingStripMass N (fun _ => a) (fun _ => b)
          (linearCoefficients (L i)) (c i) delta := affineStripMass_le_sum_movingStripMass _ _ _ _ _
      _ ≤ ∑ i : Fin r, K i/(Real.log (N:ℝ))^3 :=
        Finset.sum_le_sum (fun i _ => hrow i)
      _ = (∑ i : Fin r, K i)/(Real.log (N:ℝ))^3 := by rw [Finset.sum_div]
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

#print axioms affineStripMass_le_sum_movingStripMass
#print axioms eventually_wall_floor_le_log_three
#print axioms exists_movingStrip_log_three
#print axioms exists_affineStripMass_log_three
end
end ImbalancedChen.P5Z.OriginalJointPresievedMovingStrip

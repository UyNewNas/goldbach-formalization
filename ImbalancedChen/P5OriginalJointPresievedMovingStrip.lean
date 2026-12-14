import ImbalancedChen.P1ActualMovingAffineWallMass
import ImbalancedChen.AffinePrimeWallReserve

/-! F086: quantitative moving strip bound, not a fixed-width PNT limit.
For one nonzero affine coordinate, the possible prime completions lie
in a short multiplicative interval. Counting ALL integers there gives
a uniform bound including arithmetic atoms on the exact wall.
SOURCE ONLY / UNCOMPILED. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedMovingStrip

noncomputable section
open Classical Filter
open scoped BigOperators
open P1ActualMovingAffineWallMass

/-- Elementary harmonic estimate on any finite integer set whose
largest/smallest ratio is at most K. This includes empty sets. -/
theorem reciprocal_sub_one_sum_le_ratio (S : Finset ℕ) (A K : ℝ)
    (hA : 1 < A) (hK : 1 ≤ K)
    (hp : ∀ p ∈ S, 2 ≤ p ∧ A ≤ (p : ℝ))
    (hratio : ∀ p ∈ S, ∀ q ∈ S, (q : ℝ) ≤ K * (p : ℝ)) :
    (∑ p ∈ S, 1 / ((p : ℝ)-1)) ≤ 2*(K-1)+1/(A-1) := by
  by_cases hS : S.Nonempty
  · let p := S.min' hS
    let q := S.max' hS
    have hpm : p ∈ S := Finset.min'_mem S hS
    have hqm : q ∈ S := Finset.max'_mem S hS
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp p hpm).1
    have hpA := (hp p hpm).2
    have hp0 : 0 < (p : ℝ)-1 := by linarith
    have hpq : p ≤ q := Finset.min'_le S q hqm
    have hsub : S ⊆ Finset.Icc p q := fun x hx =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S x hx,Finset.le_max' S x hx⟩
    have hcard : (S.card : ℝ) ≤ (q : ℝ)-(p : ℝ)+1 := by
      have h := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h
      have hh : (S.card : ℝ) ≤ ((q+1-p : ℕ) : ℝ) := by exact_mod_cast h
      rw [Nat.cast_sub (by omega : p ≤ q+1),Nat.cast_add,Nat.cast_one] at hh
      linarith
    have hcard' : (S.card : ℝ) ≤ (K-1)*(p : ℝ)+1 := by
      linarith [hratio p hpm q hqm]
    calc
      _ ≤ ∑ _x ∈ S, 1/((p : ℝ)-1) := by
        apply Finset.sum_le_sum
        intro x hx
        have hpx : (p : ℝ) ≤ x := by exact_mod_cast Finset.min'_le S x hx
        exact div_le_div_of_nonneg_left zero_le_one hp0 (by linarith)
      _ = (S.card : ℝ)/((p : ℝ)-1) := by simp [div_eq_mul_inv]
      _ ≤ ((K-1)*(p : ℝ)+1)/((p : ℝ)-1) :=
        div_le_div_of_nonneg_right hcard' hp0.le
      _ = (K-1)*((p : ℝ)/((p : ℝ)-1))+1/((p : ℝ)-1) := by ring
      _ ≤ 2*(K-1)+1/(A-1) := by
        have hratio2 : (p : ℝ)/((p : ℝ)-1) ≤ 2 := by
          apply (div_le_iff₀ hp0).mpr
          linarith
        have hsingle : 1/((p : ℝ)-1) ≤ 1/(A-1) :=
          div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr hA) (by linarith)
        have h := mul_le_mul_of_nonneg_left hratio2 (sub_nonneg.mpr hK)
        linarith
  · have h : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [h,Finset.sum_empty]
    exact add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hK))
      (one_div_nonneg.mpr (sub_nonneg.mpr hA.le))

/-- Actual prime box filtered by a moving affine strip. Heights and
widths are arbitrary, no fixed-width limit is taken. -/
def movingStripTuples {d : ℕ} (N : ℕ) (a b v : Fin d → ℝ)
    (c delta : ℝ) : Finset (Fin d → ℕ) :=
  (actualPrimeBoxTuples N a b).filter
    (fun p => |affineValue v (actualPrimeTupleLog N p)-c| ≤ delta)

def movingStripMass {d : ℕ} (N : ℕ) (a b v : Fin d → ℝ)
    (c delta : ℝ) : ℝ :=
  ∑ p ∈ movingStripTuples N a b v c delta, tupleWeight p

/-- Over a fixed remaining tuple, the moving strip restricts the log
coordinate to length 2*delta/|v_j|. Its reciprocal-prime mass is bounded
by all integer completions, uniformly in the moving affine height. -/
theorem movingStripMass_le {k N : ℕ} {a b v : Fin (k+1) → ℝ}
    (hN : 1 < N) (j : Fin (k+1)) (hv : v j ≠ 0)
    (hA : 1 < (N : ℝ)^(a j)) (c delta : ℝ) (hdelta : 0 ≤ delta) :
    movingStripMass N a b v c delta ≤
      (2*(Real.exp (2*delta*Real.log (N : ℝ)/|v j|)-1)+
        1/((N : ℝ)^(a j)-1)) *
      actualPrimeBoxMass N (j.removeNth a) (j.removeNth b) := by
  let S := movingStripTuples N a b v c delta
  let T := actualPrimeBoxTuples N (j.removeNth a) (j.removeNth b)
  let K := Real.exp (2*delta*Real.log (N : ℝ)/|v j|)
  let D := 2*(K-1)+1/((N : ℝ)^(a j)-1)
  have hn : (1:ℝ)<N := by exact_mod_cast hN
  have hlog := Real.log_pos hn
  have hvpos := abs_pos.mpr hv
  have hK : 1 ≤ K := Real.one_le_exp (by positivity)
  have hD : 0 ≤ D := add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hK))
    (one_div_nonneg.mpr (sub_nonneg.mpr hA.le))
  have hmaps : ∀ p ∈ S, j.removeNth p ∈ T := fun p hp =>
    removeNth_mem_box j (Finset.mem_filter.mp hp).1
  have hfibre (y : Fin k → ℕ) (hy : y ∈ T) :
      (∑ p ∈ S.filter (fun p => j.removeNth p = y), tupleWeight p) ≤
        D * tupleWeight y := by
    let U := S.filter (fun p => j.removeNth p = y)
    let P := U.image (fun p => p j)
    have hinj : Set.InjOn (fun p : Fin (k+1) → ℕ => p j) (U : Set (Fin (k+1) → ℕ)) := by
      intro p hp q hq heq
      have hd := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
      calc
        p = j.insertNth (p j) (j.removeNth p) := (Fin.insertNth_self_removeNth j p).symm
        _ = j.insertNth (q j) (j.removeNth q) := by rw [heq,hd]
        _ = q := Fin.insertNth_self_removeNth j q
    have hP (p : ℕ) (hp : p ∈ P) : 2 ≤ p ∧ (N : ℝ)^(a j) ≤ p := by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
      have hd := mem_actualPrimeBoxTuples_iff.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1 j
      exact ⟨hd.1.two_le,hd.2.2.1⟩
    have hratio : ∀ p ∈ P, ∀ q ∈ P, (q : ℝ) ≤ K*(p : ℝ) := by
      intro p hp q hq
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hq
      have hxS := (Finset.mem_filter.mp hx).1
      have hzS := (Finset.mem_filter.mp hz).1
      have hdx := (Finset.mem_filter.mp hx).2
      have hdz := (Finset.mem_filter.mp hz).2
      have hxw := (Finset.mem_filter.mp hxS).2
      have hzw := (Finset.mem_filter.mp hzS).2
      have hrest : (∑ i : Fin k, v (j.succAbove i)*actualPrimeTupleLog N x (j.succAbove i)) =
          ∑ i : Fin k, v (j.succAbove i)*actualPrimeTupleLog N z (j.succAbove i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := congrFun (hdx.trans hdz.symm) i
        change x (j.succAbove i) = z (j.succAbove i) at hi'
        simp only [actualPrimeTupleLog,hi']
      have hxs := Fin.add_sum_removeNth j (fun i => v i*actualPrimeTupleLog N x i)
      have hzs := Fin.add_sum_removeNth j (fun i => v i*actualPrimeTupleLog N z i)
      change _ = affineValue v (actualPrimeTupleLog N x) at hxs
      change _ = affineValue v (actualPrimeTupleLog N z) at hzs
      have hmul : |v j*(actualPrimeTupleLog N z j-actualPrimeTupleLog N x j)| ≤ 2*delta := by
        apply abs_le.mpr
        obtain ⟨hxl,hxu⟩ := abs_le.mp hxw
        obtain ⟨hzl,hzu⟩ := abs_le.mp hzw
        constructor <;> nlinarith only [hxs,hzs,hrest,hxl,hxu,hzl,hzu]
      rw [abs_mul] at hmul
      have hdiff : actualPrimeTupleLog N z j-actualPrimeTupleLog N x j ≤ 2*delta/|v j| := by
        apply (le_div_iff₀ hvpos).mpr
        calc
          _ ≤ |v j| * |actualPrimeTupleLog N z j-actualPrimeTupleLog N x j| := by
            rw [mul_comm (actualPrimeTupleLog N z j-actualPrimeTupleLog N x j)]
            exact mul_le_mul_of_nonneg_left (le_abs_self _) hvpos.le
          _ ≤ _ := hmul
      have hlogdiff : Real.log (z j : ℝ)-Real.log (x j : ℝ) ≤
          2*delta*Real.log (N : ℝ)/|v j| := by
        unfold actualPrimeTupleLog at hdiff
        have hm := mul_le_mul_of_nonneg_right hdiff hlog.le
        have heq : (Real.log (z j : ℝ)/Real.log (N : ℝ) -
            Real.log (x j : ℝ)/Real.log (N : ℝ))*Real.log (N : ℝ) =
              Real.log (z j : ℝ)-Real.log (x j : ℝ) := by
          field_simp [hlog.ne'] <;> ring
        rw [heq] at hm
        convert hm using 1 <;> ring
      have hxpos : (0:ℝ)<x j := by
        exact_mod_cast (mem_actualPrimeBoxTuples_iff.mp (Finset.mem_filter.mp hxS).1 j).1.pos
      have hzpos : (0:ℝ)<z j := by
        exact_mod_cast (mem_actualPrimeBoxTuples_iff.mp (Finset.mem_filter.mp hzS).1 j).1.pos
      have hh := Real.exp_le_exp.mpr hlogdiff
      rw [Real.exp_sub,Real.exp_log hzpos,Real.exp_log hxpos] at hh
      exact (div_le_iff₀ hxpos).mp hh
    have hbound := reciprocal_sub_one_sum_le_ratio P ((N : ℝ)^(a j)) K hA hK hP hratio
    have hweight : (∑ p ∈ U, tupleWeight p) =
        (∑ x ∈ P, 1/((x : ℝ)-1))*tupleWeight y := by
      rw [Finset.sum_mul,Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro p hp
      rw [tupleWeight_removeNth j p,(Finset.mem_filter.mp hp).2]
    rw [show S.filter (fun p => j.removeNth p = y) = U from rfl,hweight]
    exact mul_le_mul_of_nonneg_right hbound (actualPrimeBoxWeight_nonneg hy)
  unfold movingStripMass
  change (∑ p ∈ S, tupleWeight p) ≤ D*actualPrimeBoxMass N (j.removeNth a) (j.removeNth b)
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := T)
    (g := j.removeNth) hmaps tupleWeight]
  unfold actualPrimeBoxMass
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hfibre

#print axioms reciprocal_sub_one_sum_le_ratio
#print axioms movingStripMass_le
end
end ImbalancedChen.P5Z.OriginalJointPresievedMovingStrip

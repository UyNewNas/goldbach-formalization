import ImbalancedChen.F076V4RectangleMass
import ImbalancedChen.F076V4WallOuterBound

/-! F076.mass.domain: an exact clipped half-open mesh for the compact
exponent interval (a,A]. Unlike the padded mesh, this carrier has no
lower or upper overshoot. The omitted face x_i=a is a separate boundary
obligation and is not silently included in the integral. -/
namespace ImbalancedChen.F076V4ClippedGrid

open Filter Topology
open F076V4RectangleMass F076V4ProductMesh F076V4UniformMesh F076V4WallOuterBound
open MathlibNt.SieveTheory.MertensTheorem
open scoped BigOperators
noncomputable section

def count (a A h : ℝ) : ℕ := Nat.ceil ((A-a)/h)

def left (a h : ℝ) (j : ℕ) : ℝ := a+h*(j:ℝ)

def right (a A h : ℝ) (j : ℕ) : ℝ :=
  min A (a+h*((j:ℝ)+1))

def inCell (a A h : ℝ) (j : ℕ) (x : ℝ) : Prop :=
  left a h j < x ∧ x ≤ right a A h j

def coord (N p : ℕ) : ℝ :=
  Real.log (p:ℝ)/Real.log (N:ℝ)

/-- Half-open clipped cells are pairwise disjoint. -/
theorem cell_unique {a A h x : ℝ} (hh : 0<h) {i j : ℕ}
    (hi : inCell a A h i x) (hj : inCell a A h j x) : i=j := by
  rcases lt_trichotomy i j with hij | he | hji
  · have hstep : i+1≤j := by omega
    have hstepR : (i:ℝ)+1≤(j:ℝ) := by exact_mod_cast hstep
    have hmul := mul_le_mul_of_nonneg_left hstepR hh.le
    have hbound : right a A h i≤left a h j := by
      unfold right left
      exact (min_le_right _ _).trans (by nlinarith)
    exact False.elim (lt_irrefl _ (hj.1.trans_le (hi.2.trans hbound)))
  · exact he
  · have hstepR : (j:ℝ)+1≤(i:ℝ) := by
      exact_mod_cast (Nat.succ_le_iff.mpr hji)
    have hmul := mul_le_mul_of_nonneg_left hstepR hh.le
    have hbound : right a A h j≤left a h i := by
      unfold right left
      exact (min_le_right _ _).trans (by nlinarith)
    exact False.elim (lt_irrefl _ (hi.1.trans_le (hj.2.trans hbound)))

/-- Every x in (a,A] belongs to exactly one clipped cell. -/
theorem clipped_cover {a A h x : ℝ} (ha : a<A) (hh : 0<h)
    (hax : a<x) (hxA : x≤A) :
    ∃! j : Fin (count a A h), inCell a A h j.val x := by
  let q : ℝ := (x-a)/h
  let Q : ℝ := (A-a)/h
  have hQ : 0<Q := div_pos (by linarith [ha]) hh
  have hq : 0<q := div_pos (by linarith) hh
  have hqQ : q≤Q :=
    div_le_div_of_nonneg_right (sub_le_sub_right hxA a) hh.le
  let k := Nat.ceil q
  have hkpos : 0<k := Nat.ceil_pos.mpr hq
  have hkQ : k≤Nat.ceil Q := Nat.ceil_le_ceil hqQ
  let j := k-1
  have hj : j<count a A h := by
    change k-1 < Nat.ceil Q
    omega
  have hqle : q≤(k:ℝ) := Nat.le_ceil q
  have hklt : (k:ℝ)<q+1 := Nat.ceil_lt_add_one hq.le
  have hjcast : (j:ℝ)=(k:ℝ)-1 := by
    dsimp [j]
    rw [Nat.cast_sub (by omega : 1≤k)]
    simp
  have hqh : q*h=x-a := by
    dsimp [q]
    field_simp [hh.ne']
  have hleft : left a h j<x := by
    unfold left
    rw [hjcast]
    have hmul := mul_lt_mul_of_pos_right
      (show (k:ℝ)-1<q by linarith) hh
    nlinarith
  have hright0 : x≤a+h*(k:ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hqle hh.le
    nlinarith
  have hright : x≤right a A h j := by
    unfold right
    rw [hjcast]
    have he : (k:ℝ)-1+1=(k:ℝ) := by ring
    rw [he]
    exact le_min hxA hright0
  let J : Fin (count a A h) := ⟨j,hj⟩
  refine ⟨J,⟨hleft,hright⟩,?_⟩
  intro K hK
  exact Fin.ext (cell_unique hh hK ⟨hleft,hright⟩)

/-- Prime membership in a clipped cell is exactly exponent-coordinate
membership in that same half-open interval. -/
theorem prime_cell_iff (N : ℕ) (a A h : ℝ) (j p : ℕ)
    (hN : 1<N) (hp : Nat.Prime p) :
    p∈primeInterval N (left a h j) (right a A h j) ↔
      Nat.Prime p ∧ inCell a A h j (coord N p) := by
  have hNr : (1:ℝ)<(N:ℝ) := by exact_mod_cast hN
  have hNpos : 0<(N:ℝ) := by linarith
  have hlog : 0<Real.log (N:ℝ) := Real.log_pos hNr
  have hcoord := coordinate_power N p hN hp
  constructor
  · intro h
    have hf := Finset.mem_filter.mp h
    obtain ⟨hl,hr⟩ := mem_Ioc_rpowFloor_iff.mp hf.1
    have hp0 : 0<(p:ℝ) := by exact_mod_cast hp.pos
    have h1 := (Real.log_lt_log_iff (Real.rpow_pos_of_pos hNpos _) hp0).mpr hl
    have h2 := (Real.log_le_log_iff hp0 (Real.rpow_pos_of_pos hNpos _)).mpr hr
    rw [Real.log_rpow hNpos] at h1 h2
    refine ⟨hf.2,?_,?_⟩
    · exact (lt_div_iff₀ hlog).mpr (by simpa [mul_comm] using h1)
    · exact (div_le_iff₀ hlog).mpr (by simpa [mul_comm] using h2)
  · rintro ⟨hp',⟨hl,hr⟩⟩
    have hpowlo : (N:ℝ)^(left a h j)<(p:ℝ) := by
      rw [hcoord]
      exact Real.rpow_lt_rpow_of_exponent_lt hNr hl
    have hpowhi : (p:ℝ)≤(N:ℝ)^(right a A h j) := by
      rw [hcoord]
      exact Real.rpow_le_rpow_of_exponent_le hNr.le hr
    exact Finset.mem_filter.mpr
      ⟨mem_Ioc_rpowFloor_iff.mpr ⟨hpowlo,hpowhi⟩,hp'⟩

/-- Prime membership in the exact compact interval (a,A]. -/
theorem compact_prime_iff (N : ℕ) (a A : ℝ) (p : ℕ)
    (hN : 1<N) (hp : Nat.Prime p) :
    p∈primeInterval N a A ↔ Nat.Prime p ∧ a<coord N p ∧ coord N p≤A := by
  have hNr : (1:ℝ)<(N:ℝ) := by exact_mod_cast hN
  have hNpos : 0<(N:ℝ) := by linarith
  have hlog : 0<Real.log (N:ℝ) := Real.log_pos hNr
  have hcoord := coordinate_power N p hN hp
  constructor
  · intro h
    have hf := Finset.mem_filter.mp h
    obtain ⟨hl,hr⟩ := mem_Ioc_rpowFloor_iff.mp hf.1
    have hp0 : 0<(p:ℝ) := by exact_mod_cast hp.pos
    have h1 := (Real.log_lt_log_iff (Real.rpow_pos_of_pos hNpos _) hp0).mpr hl
    have h2 := (Real.log_le_log_iff hp0 (Real.rpow_pos_of_pos hNpos _)).mpr hr
    rw [Real.log_rpow hNpos] at h1 h2
    refine ⟨hf.2,?_,?_⟩
    · exact (lt_div_iff₀ hlog).mpr (by simpa [mul_comm] using h1)
    · exact (div_le_iff₀ hlog).mpr (by simpa [mul_comm] using h2)
  · rintro ⟨hp',hl,hr⟩
    have hpowlo : (N:ℝ)^a<(p:ℝ) := by
      rw [hcoord]
      exact Real.rpow_lt_rpow_of_exponent_lt hNr hl
    have hpowhi : (p:ℝ)≤(N:ℝ)^A := by
      rw [hcoord]
      exact Real.rpow_le_rpow_of_exponent_le hNr.le hr
    exact Finset.mem_filter.mpr
      ⟨mem_Ioc_rpowFloor_iff.mpr ⟨hpowlo,hpowhi⟩,hp'⟩


/-- Every indexed clipped cell has positive width and stays inside
the exact compact interval [a,A]. The final indexed cell is nonempty. -/
theorem cell_edges {a A h : ℝ} (ha : 0<a) (hA : a<A) (hh : 0<h)
    (j : Fin (count a A h)) :
    0<left a h j.val ∧
    left a h j.val<right a A h j.val ∧
    right a A h j.val≤A := by
  let Q : ℝ := (A-a)/h
  have hQ : 0<Q := div_pos (by linarith) hh
  have hceil : (Nat.ceil Q:ℝ)<Q+1 := Nat.ceil_lt_add_one hQ.le
  have hstep : (j.val:ℝ)+1≤(Nat.ceil Q:ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr j.isLt)
  have hjQ : (j.val:ℝ)<Q := by linarith
  have hQh : h*Q=A-a := by
    dsimp [Q]
    field_simp [hh.ne']
  have hmul : h*(j.val:ℝ)<A-a := by
    calc
      h*(j.val:ℝ)<h*Q := mul_lt_mul_of_pos_left hjQ hh
      _ = A-a := hQh
  have hnext : left a h j.val<a+h*((j.val:ℝ)+1) := by
    unfold left
    nlinarith
  have hleftA : left a h j.val<A := by
    unfold left
    nlinarith [hmul]
  have hleftpos : 0<left a h j.val := by
    unfold left
    nlinarith [mul_nonneg hh.le (Nat.cast_nonneg j.val)]
  have hmin : left a h j.val<min A (a+h*((j.val:ℝ)+1)) :=
    lt_min hleftA hnext
  exact ⟨hleftpos,hmin,min_le_left _ _⟩

def boxPrimes {I : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (a A h : ℝ) (j : I → Fin (count a A h)) : Finset (I → ℕ) :=
  Fintype.piFinset fun i => primeInterval N (left a h (j i).val)
    (right a A h (j i).val)

def gridPrimes {I : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (a A h : ℝ) (cells : Finset (I → Fin (count a A h))) :
    Finset (I → ℕ) :=
  cells.biUnion (boxPrimes N a A h)

def compactPrimes {I : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (a A : ℝ) : Finset (I → ℕ) :=
  Fintype.piFinset fun _ => primeInterval N a A

theorem boxes_disjoint {I : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (a A h : ℝ) (hN : 1<N) (hh : 0<h)
    {j k : I → Fin (count a A h)} (hne : j≠k) :
    Disjoint (boxPrimes N a A h j) (boxPrimes N a A h k) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p hp hpk
  have hcoords : ∀ i,
      inCell a A h (j i).val (coord N (p i)) ∧
      inCell a A h (k i).val (coord N (p i)) := by
    intro i
    have h1 := Fintype.mem_piFinset.mp hp i
    have h2 := Fintype.mem_piFinset.mp hpk i
    have hp1 := (Finset.mem_filter.mp h1).2
    have hp2 := (Finset.mem_filter.mp h2).2
    have hc1 := (prime_cell_iff N a A h (j i).val (p i) hN hp1).mp h1
    have hc2 := (prime_cell_iff N a A h (k i).val (p i) hN hp2).mp h2
    exact ⟨hc1.2,hc2.2⟩
  apply hne
  funext i
  exact Fin.ext (cell_unique hh (hcoords i).1 (hcoords i).2)

theorem gridPrimes_eq_compactPrimes {I : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (a A h : ℝ) (hN : 1<N) (ha : a<A) (hh : 0<h) :
    gridPrimes N a A h (Finset.univ : Finset (I → Fin (count a A h))) =
      compactPrimes N a A := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨j,hj,hpbox⟩ := Finset.mem_biUnion.mp hp
    apply Fintype.mem_piFinset.mpr
    intro i
    have hpi := Fintype.mem_piFinset.mp hpbox i
    have hpprime := (Finset.mem_filter.mp hpi).2
    have hc := (prime_cell_iff N a A h (j i).val (p i) hN hpprime).mp hpi
    have hleft : a≤left a h (j i).val := by
      unfold left
      exact le_add_of_nonneg_right (mul_nonneg hh.le (Nat.cast_nonneg _))
    have hright : right a A h (j i).val≤A := min_le_left _ _
    exact (compact_prime_iff N a A (p i) hN hpprime).mpr
      ⟨hpprime,(hleft.trans_lt hc.2.1),hc.2.2.trans hright⟩
  · intro hp
    have hcoord : ∀ i, Nat.Prime (p i) ∧ a<coord N (p i) ∧ coord N (p i)≤A := by
      intro i
      exact (compact_prime_iff N a A (p i) hN
        ((Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp i)).2)).mp
          (Fintype.mem_piFinset.mp hp i)
    let J : I → Fin (count a A h) := fun i =>
      Classical.choose (clipped_cover ha hh (hcoord i).2.1 (hcoord i).2.2)
    have hJ : ∀ i,inCell a A h (J i).val (coord N (p i)) := by
      intro i
      exact (Classical.choose_spec
        (clipped_cover ha hh (hcoord i).2.1 (hcoord i).2.2)).1
    apply Finset.mem_biUnion.mpr
    refine ⟨J,Finset.mem_univ J,?_⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    exact (prime_cell_iff N a A h (J i).val (p i) hN (hcoord i).1).mpr
      ⟨(hcoord i).1,hJ i⟩

/-- The clipped cells partition the entire ordered tuple carrier in
(a,A]^I, with no padded tuples from outside the original compact box. -/
theorem grid_sum_eq_compact {I : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (a A h : ℝ) (f : (I → ℕ) → ℝ)
    (hN : 1<N) (ha : a<A) (hh : 0<h) :
    (∑ j ∈ (Finset.univ : Finset (I → Fin (count a A h))),
      ∑ p ∈ boxPrimes N a A h j,f p) =
      ∑ p ∈ compactPrimes N a A,f p := by
  classical
  rw [← gridPrimes_eq_compactPrimes N a A h hN ha hh]
  unfold gridPrimes
  symm
  apply Finset.sum_biUnion
  intro j _ k _ hne
  exact boxes_disjoint N a A h hN hh hne

#print axioms cell_unique
#print axioms clipped_cover
#print axioms prime_cell_iff
#print axioms compact_prime_iff
#print axioms boxes_disjoint
#print axioms gridPrimes_eq_compactPrimes
#print axioms grid_sum_eq_compact
end
end ImbalancedChen.F076V4ClippedGrid

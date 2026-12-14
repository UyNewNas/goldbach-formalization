import ImbalancedChen.F076V4RectangleMass
import ImbalancedChen.F076V4WallOuterBound

/-! F076.mass.domain: a clipped, disjoint half-open mesh for the exact
compact exponent interval (a,A]. Unlike the earlier padded mesh, this
carrier has no lower or upper overshoot. The omitted face x_i=a is
isolated as a separate boundary obligation. -/
namespace ImbalancedChen.F076V4ClippedGrid

open Filter Topology
open F076V4RectangleMass F076V4ProductMesh F076V4WallOuterBound
open MathlibNt.SieveTheory.MertensTheorem
open scoped BigOperators
noncomputable section

def count (a A h : ℝ) : ℕ := Nat.ceil ((A-a)/h)+1

def left (a h : ℝ) (j : ℕ) : ℝ := a+h*(j:ℝ)

def right (a A h : ℝ) (j : ℕ) : ℝ :=
  min A (a+h*((j:ℝ)+1))

def inCell (a A h : ℝ) (j : ℕ) (x : ℝ) : Prop :=
  left a h j < x ∧ x ≤ right a A h j

theorem count_pos {a A h : ℝ} (ha : a<A) (hh : 0<h) :
    0<count a A h := by
  unfold count
  omega

/-- Every point strictly above the lower face belongs to exactly one
clipped cell. The final cell is cut at A, so no upper overshoot occurs. -/
theorem clipped_cover {a A h x : ℝ} (ha : a<A) (hh : 0<h)
    (hax : a<x) (hxA : x≤A) :
    ∃! j : Fin (count a A h), inCell a A h j.val x := by
  let q := (x-a)/h
  let Q := (A-a)/h
  have hq : 0<q := div_pos (by linarith) hh
  have hqQ : q≤Q :=
    div_le_div_of_nonneg_right (sub_le_sub_right hxA a) hh.le
  let k := Nat.ceil q
  have hkpos : 0<k := Nat.ceil_pos.mpr hq
  have hkQ : k≤Nat.ceil Q := Nat.ceil_le_ceil hqQ
  let j := k-1
  have hj : j<count a A h := by
    dsimp [j,count]
    omega
  have hqle : q≤(k:ℝ) := Nat.le_ceil q
  have hqgt : (k:ℝ)<q+1 := Nat.ceil_lt_add_one hq
  have hjcast : (j:ℝ)=(k:ℝ)-1 := by
    dsimp [j]
    rw [Nat.cast_sub (by omega : 1≤k)]
    simp
  have hleft : left a h j < x := by
    unfold left
    dsimp [q] at hqgt
    rw [hjcast]
    have hm := mul_lt_mul_of_pos_right (show (k:ℝ)-1<q by linarith) hh
    dsimp [q] at hm
    nlinarith
  have hright0 : x≤a+h*(k:ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hqle hh.le
    dsimp [q] at hm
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
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : (J.val:ℝ)+1≤(K.val:ℝ) := by
      exact_mod_cast (show J.val+1≤K.val by omega)
    have hmul := mul_le_mul_of_nonneg_left hstep hh.le
    have hbound : right a A h J.val≤left a h K.val := by
      unfold right left
      exact (min_le_right _ _).trans (by nlinarith)
    exact (not_lt_of_ge hbound) (lt_of_lt_of_le hK.1 hK.1)
  · have hstep : (K.val:ℝ)+1≤(J.val:ℝ) := by
      exact_mod_cast (show K.val+1≤J.val by omega)
    have hmul := mul_le_mul_of_nonneg_left hstep hh.le
    have hbound : right a A h K.val≤left a h J.val := by
      unfold right left
      exact (min_le_right _ _).trans (by nlinarith)
    exact (not_lt_of_ge hbound) (lt_of_lt_of_le hK.2 (by
      have := hK.2
      exact this))

def cellPrimes (N : ℕ) (a A h : ℝ) (j : ℕ) : Finset ℕ :=
  primeInterval N (left a h j) (right a A h j)

def boxPrimes {I : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (a A h : ℝ) (j : I → Fin (count a A h)) : Finset (I → ℕ) :=
  Fintype.piFinset fun i => cellPrimes N a A h (j i).val

def gridPrimes {I : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (a A h : ℝ) (cells : Finset (I → Fin (count a A h))) :
    Finset (I → ℕ) :=
  cells.biUnion (boxPrimes N a A h)

def compactPrimes {I : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (a A : ℝ) : Finset (I → ℕ) :=
  Fintype.piFinset fun _ => primeInterval N a A

theorem prime_cell_iff (N : ℕ) (a A h : ℝ) (j : ℕ) (p : ℕ)
    (hN : 1<N) (hp : Nat.Prime p)
    (hlo : 0<left a h j) (hhi : left a h j<right a A h j) :
    p∈cellPrimes N a A h j ↔
      Nat.Prime p ∧ inCell a A h j
        (Real.log (p:ℝ)/Real.log (N:ℝ)) := by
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
    refine ⟨hp,?_,?_⟩
    · exact (lt_div_iff₀ hlog).mpr (by simpa [mul_comm] using h1)
    · have hupper : (Real.log (p:ℝ)/Real.log (N:ℝ))≤right a A h j := by
        exact (div_le_iff₀ hlog).mpr (by simpa [mul_comm] using h2)
      exact hupper
  · rintro ⟨_,⟨hl,hr⟩⟩
    have hpowlo : (N:ℝ)^(left a h j)<(p:ℝ) := by
      rw [← hcoord]
      exact Real.rpow_lt_rpow_of_exponent_lt hNr hl
    have hpowhi : (p:ℝ)≤(N:ℝ)^(right a A h j) := by
      rw [← hcoord]
      exact Real.rpow_le_rpow_of_exponent_le hNr.le hr
    exact Finset.mem_filter.mpr
      ⟨mem_Ioc_rpowFloor_iff.mpr ⟨hpowlo,hpowhi⟩,hp⟩

theorem boxes_disjoint {I : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (a A h : ℝ) (hN : 1<N) (hh : 0<h) (ha : 0<a)
    {j k : I → Fin (count a A h)} (hne : j≠k) :
    Disjoint (boxPrimes N a A h j) (boxPrimes N a A h k) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p hp hpk
  have hj := F076V4RectangleMass.prime_coordinates_in_box
    N (0:ℝ) 1 (fun _ => (⟨0,by omega⟩ : Fin 1)) p hN
      (by
        have : p∈boxPrimes N a A h j := hp
        exact this)
  have hcoords : ∀ i,
      inCell a A h (j i).val (Real.log (p i:ℝ)/Real.log (N:ℝ)) ∧
      inCell a A h (k i).val (Real.log (p i:ℝ)/Real.log (N:ℝ)) := by
    intro i
    have h1 := Fintype.mem_piFinset.mp hp i
    have h2 := Fintype.mem_piFinset.mp hpk i
    have hp1 := Finset.mem_filter.mp h1
    have hp2 := Finset.mem_filter.mp h2
    have hcoord := coordinate_power N (p i) hN hp1.2
    have hNr : (1:ℝ)<(N:ℝ) := by exact_mod_cast hN
    have hNpos : 0<(N:ℝ) := by linarith
    have hlog : 0<Real.log (N:ℝ) := Real.log_pos hNr
    have h1lo := (mem_Ioc_rpowFloor_iff.mp hp1.1).1
    have h1hi := (mem_Ioc_rpowFloor_iff.mp hp1.1).2
    have h2lo := (mem_Ioc_rpowFloor_iff.mp hp2.1).1
    have h2hi := (mem_Ioc_rpowFloor_iff.mp hp2.1).2
    have hp0 : 0<(p i:ℝ) := by exact_mod_cast hp1.2.pos
    have hL1 := (Real.log_lt_log_iff (Real.rpow_pos_of_pos hNpos _) hp0).mpr h1lo
    have hU1 := (Real.log_le_log_iff hp0 (Real.rpow_pos_of_pos hNpos _)).mpr h1hi
    have hL2 := (Real.log_lt_log_iff (Real.rpow_pos_of_pos hNpos _) hp0).mpr h2lo
    have hU2 := (Real.log_le_log_iff hp0 (Real.rpow_pos_of_pos hNpos _)).mpr h2hi
    rw [Real.log_rpow hNpos] at hL1 hU1 hL2 hU2
    constructor
    · exact ⟨(lt_div_iff₀ hlog).mpr (by simpa [mul_comm] using hL1),
        (div_le_iff₀ hlog).mpr (by simpa [mul_comm] using hU1)⟩
    · exact ⟨(lt_div_iff₀ hlog).mpr (by simpa [mul_comm] using hL2),
        (div_le_iff₀ hlog).mpr (by simpa [mul_comm] using hU2)⟩
  apply hne
  funext i
  exact Fin.ext (by
    by_contra hij
    exact (not_lt_of_ge (by
      by_cases hlt : (j i).val < (k i).val
      · have hstep : (j i).val+1≤(k i).val := by omega
        have hm := mul_le_mul_of_nonneg_left (show ((j i).val:ℝ)+1≤(k i).val by exact_mod_cast hstep) hh.le
        have hbound : right a A h (j i).val≤left a h (k i).val := by
          unfold right left
          exact (min_le_right _ _).trans (by nlinarith)
        exact hbound
      · have hstep : (k i).val+1≤(j i).val := by omega
        have hm := mul_le_mul_of_nonneg_left (show ((k i).val:ℝ)+1≤(j i).val by exact_mod_cast hstep) hh.le
        have hbound : right a A h (k i).val≤left a h (j i).val := by
          unfold right left
          exact (min_le_right _ _).trans (by nlinarith)
        exact hbound)
      (by
        by_cases hlt : (j i).val < (k i).val
        · exact lt_of_lt_of_le (hcoords i).1.2 (hcoords i).2.1
        · exact lt_of_lt_of_le (hcoords i).2.2 (hcoords i).1.1)))

end
end ImbalancedChen.F076V4ClippedGrid

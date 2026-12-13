import Mathlib.Tactic
import Mathlib.Algebra.Order.Floor.Ring

/-! F082.1: directed integer division and fixed finite positive partition.
This is a local proof candidate. Geometric weight enclosures and admission
of the actual split marked families remain separate obligations. -/
namespace ImbalancedChen.F082V4DirectedRound
open scoped BigOperators

/-- This adapter uses the same integer division as the frozen recurrence,
including the case of signed integer operands. -/
theorem ediv_cast_floor (q : ℕ) (n : ℤ) :
    ((n / (q:ℤ) : ℤ) : ℝ) = (⌊(n:ℝ)/(q:ℝ)⌋ : ℝ) := by
  rw [Int.floor_div_natCast, Int.floor_intCast]

theorem ediv_cast_le (q : ℕ) (n : ℤ) :
    ((n / (q:ℤ) : ℤ) : ℝ) ≤ (n:ℝ)/(q:ℝ) := by
  rw [ediv_cast_floor]
  exact Int.floor_le _

theorem product_directed (q : ℕ) (hq : 0<q) (w x : ℤ)
    (hw : 0≤w) (hx : 0≤x) (W X : ℝ)
    (hW : (w:ℝ)/(q:ℝ)≤W) (hX : (x:ℝ)/(q:ℝ)≤X) :
    ((w*x/(q:ℤ):ℤ):ℝ)/(q:ℝ)≤W*X := by
  have hqr : 0<(q:ℝ) := by exact_mod_cast hq
  have hw' : 0≤(w:ℝ)/(q:ℝ) := div_nonneg (by exact_mod_cast hw) hqr.le
  have hx' : 0≤(x:ℝ)/(q:ℝ) := div_nonneg (by exact_mod_cast hx) hqr.le
  calc
    _ ≤ ((w*x:ℤ):ℝ)/(q:ℝ)/(q:ℝ) :=
      div_le_div_of_nonneg_right (ediv_cast_le q (w*x)) hqr.le
    _ = ((w:ℝ)/(q:ℝ))*((x:ℝ)/(q:ℝ)) := by push_cast; ring
    _ ≤ W*X := mul_le_mul hW hX hx' (hw'.trans hW)

theorem outer_directed (q d : ℕ) (hq : 0<q) (hd : 0<d)
    (b n : ℤ) (B S : ℝ) (hb : (b:ℝ)/(q:ℝ)≤B)
    (hn : (n:ℝ)/(q:ℝ)≤S) :
    ((b+n/(d:ℤ):ℤ):ℝ)/(q:ℝ)≤ B+S/(d:ℝ) := by
  have hqr : 0<(q:ℝ) := by exact_mod_cast hq
  have hdr : 0<(d:ℝ) := by exact_mod_cast hd
  push_cast
  rw [add_div]
  apply add_le_add hb
  calc
    _ ≤ (n:ℝ)/(d:ℝ)/(q:ℝ) :=
      div_le_div_of_nonneg_right (ediv_cast_le d n) hqr.le
    _ = (n:ℝ)/(q:ℝ)/(d:ℝ) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hn hdr.le

/-- Each integer contribution is checked before the outer divisor.
This retains duplicate list entries as separate contributions. -/
theorem sum_directed {I : Type*} (q : ℕ) (_hq : 0<q)
    (xs : List I) (f : I → ℤ) (g : I → ℝ)
    (h : ∀ x ∈ xs, (f x:ℝ)/(q:ℝ)≤g x) :
    (((xs.map f).sum:ℤ):ℝ)/(q:ℝ)≤(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a tail ih =>
    have ha := h a (by simp)
    have ht := ih (by
      intro x hx
      exact h x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons,Int.cast_add,add_div]
    exact add_le_add ha ht

/-- Literal signed base plus one outer floor. The signed base is
not clamped, and the proof does not assume that it is nonnegative. -/
theorem action_directed {I : Type*} (q d : ℕ) (hq : 0<q) (hd : 0<d)
    (b : ℤ) (B : ℝ) (xs : List I) (f : I → ℤ) (g : I → ℝ)
    (hb : (b:ℝ)/(q:ℝ)≤B)
    (h : ∀ x ∈ xs, (f x:ℝ)/(q:ℝ)≤g x) :
    ((b+(xs.map f).sum/(d:ℤ):ℤ):ℝ)/(q:ℝ)≤
      B+(xs.map g).sum/(d:ℝ) :=
  outer_directed q d hq hd b (xs.map f).sum B (xs.map g).sum hb
    (sum_directed q hq xs f g h)

/-- Choose one fixed owner per label, including at closed-cell seams.
Exact finite sum identity: neither labels nor weights are duplicated. -/
theorem partition_sum {I J : Type*} [DecidableEq J] [Fintype J]
    (labels : Finset I) (owner : I → J) (f : I → ℝ) :
    (∑ j : J, ∑ i ∈ labels.filter (fun i => owner i=j), f i) =
      ∑ i ∈ labels,f i := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp

/-- All piecewise estimates use a common absolute error scale, not
their potentially vanishing individual normalization masses.
The finite family and piece index are fixed before epsilon and N. -/
theorem finite_upper {J : Type*} [Fintype J]
    (count main : J → ℕ → ℝ) (scale : ℕ → ℝ)
    (hscale : ∀ N,0≤scale N)
    (h : ∀ j e, 0<e → ∃ T : ℕ, ∀ N : ℕ, T≤N → Even N →
      count j N≤main j N+e*scale N) :
    ∀ eps : ℝ, 0<eps → ∃ T : ℕ, ∀ N : ℕ, T≤N → Even N →
      (∑ j,count j N)≤(∑ j,main j N)+eps*scale N := by
  classical
  intro eps he
  let k : ℝ := Fintype.card J
  let delta := eps/(k+1)
  have hk : 0≤k := by unfold k; positivity
  have hp : 0<k+1 := by linarith
  have hdelta : 0<delta := div_pos he hp
  choose t ht using fun j => h j delta hdelta
  refine ⟨Finset.univ.sup t,?_⟩
  intro N hN hev
  have hm : ∀ j : J, t j≤N := fun j =>
    (Finset.le_sup (f:=t) (Finset.mem_univ j)).trans hN
  have hs : (∑ j,count j N)≤∑ j,(main j N+delta*scale N) :=
    Finset.sum_le_sum fun j _ => ht j N (hm j) hev
  have hbudget : k*delta≤eps := by
    have heq : delta*(k+1)=eps := by
      dsimp [delta]
      field_simp [hp.ne']
    nlinarith only [heq,hdelta]
  calc
    _ ≤ ∑ j,(main j N+delta*scale N) := hs
    _ = (∑ j,main j N)+(k*delta)*scale N := by
      rw [Finset.sum_add_distrib]
      simp [k,nsmul_eq_mul,mul_assoc]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hbudget (hscale N)) _

theorem finite_lower {J : Type*} [Fintype J]
    (count main : J → ℕ → ℝ) (scale : ℕ → ℝ)
    (hscale : ∀ N,0≤scale N)
    (h : ∀ j e, 0<e → ∃ T : ℕ, ∀ N : ℕ, T≤N → Even N →
      main j N-e*scale N≤count j N) :
    ∀ eps : ℝ, 0<eps → ∃ T : ℕ, ∀ N : ℕ, T≤N → Even N →
      (∑ j,main j N)-eps*scale N≤∑ j,count j N := by
  have hu : ∀ j e, 0<e → ∃ T : ℕ, ∀ N : ℕ, T≤N → Even N →
      -count j N≤ -main j N+e*scale N := by
    intro j e he
    obtain ⟨T,hT⟩ := h j e he
    exact ⟨T,fun N hN hev => by linarith only [hT N hN hev]⟩
  intro eps he
  obtain ⟨T,hT⟩ := finite_upper (fun j N => -count j N)
    (fun j N => -main j N) scale hscale hu eps he
  refine ⟨T,?_⟩
  intro N hN hev
  have hh := hT N hN hev
  simp only [Finset.sum_neg_distrib] at hh
  linarith

#print axioms ediv_cast_floor
#print axioms product_directed
#print axioms action_directed
#print axioms partition_sum
#print axioms finite_upper
#print axioms finite_lower
end ImbalancedChen.F082V4DirectedRound

import Mathlib.Tactic
import ImbalancedChen.F082V4Transition
import ImbalancedChen.F082V4DirectedRound

/-! F082.1: direct binding of the strict-checked directed floors to the
literal frozen recurrence. Integral lower enclosures and the actual
marked arithmetic action licenses remain separate. -/
namespace ImbalancedChen.F082V4CandidateBinding
open F082V4 F082V4DirectedRound

def q80 : ℕ := 2^80

theorem q80_pos : 0 < q80 := by norm_num [q80]
theorem Q_eq : Q = (q80 : ℤ) := by norm_num [Q,q80]

noncomputable def decode (x : ℤ) : ℝ := (x:ℝ)/(q80:ℝ)

theorem decode_nonneg {x : ℤ} (h : 0≤x) : 0≤decode x := by
  unfold decode
  exact div_nonneg (by exact_mod_cast h) (by positivity)

theorem decode_add (x y : ℤ) : decode (x+y)=decode x+decode y := by
  simp only [decode,Int.cast_add,add_div]

theorem point_directed (old : Table) (p : Fin 200 × ℕ) :
    decode ((p.2:ℤ)*old true p.1) = (p.2:ℝ)*decode (old true p.1) := by
  unfold decode
  push_cast
  ring

theorem weight_directed (old : Table) (b : Bool) (p : Fin 200 × ℕ)
    (hx : 0≤old b p.1) (W X : ℝ)
    (hW : decode (p.2:ℤ)≤W) (hX : decode (old b p.1)≤X) :
    decode ((p.2:ℤ)*old b p.1/Q)≤W*X := by
  rw [Q_eq]
  exact product_directed q80 q80_pos _ _ (by positivity) hx W X hW hX

/-- The actual candidate, including both individually rounded weight lists
and the signed base, is bounded by the given real action terms.
No analytic premise about W1/W2 is discharged by this arithmetic lemma. -/
theorem candidate_directed (old : Table) (a : Action) (d : ℕ)
    (hd : 0<d) (hdiv : a.divisor=(d:ℤ))
    (B : ℝ) (P L U : (Fin 200 × ℕ) → ℝ)
    (hb : decode a.base≤B)
    (hp : ∀ p ∈ a.points, (p.2:ℝ)*decode (old true p.1)≤P p)
    (hl : ∀ p ∈ a.lowerWeights,
      0≤old false p.1 ∧ decode (p.2:ℤ)≤L p)
    (hu : ∀ p ∈ a.upperWeights,
      0≤old true p.1 ∧ decode (p.2:ℤ)≤U p) :
    decode (candidate old a) ≤
      B+((a.points.map P).sum+
        (a.lowerWeights.map fun p => L p * decode (old false p.1)).sum+
        (a.upperWeights.map fun p => U p * decode (old true p.1)).sum)/(d:ℝ) := by
  have hP : decode ((a.points.map fun p => (p.2:ℤ)*old true p.1).sum)≤
      (a.points.map P).sum := by
    apply sum_directed q80 q80_pos
    intro p hm
    change decode ((p.2:ℤ)*old true p.1)≤P p
    rw [point_directed]
    exact hp p hm
  have hL : decode ((a.lowerWeights.map fun p => (p.2:ℤ)*old false p.1/Q).sum)≤
      (a.lowerWeights.map fun p => L p*decode (old false p.1)).sum := by
    apply sum_directed q80 q80_pos
    intro p hm
    exact weight_directed old false p (hl p hm).1 _ _ (hl p hm).2 le_rfl
  have hU : decode ((a.upperWeights.map fun p => (p.2:ℤ)*old true p.1/Q).sum)≤
      (a.upperWeights.map fun p => U p*decode (old true p.1)).sum := by
    apply sum_directed q80 q80_pos
    intro p hm
    exact weight_directed old true p (hu p hm).1 _ _ (hu p hm).2 le_rfl
  unfold candidate
  rw [hdiv]
  apply outer_directed q80 d q80_pos hd _ _ _ _ hb
  change decode (_+_+_)≤_
  rw [decode_add,decode_add]
  exact add_le_add (add_le_add hP hL) hU

/-- The actual suffix list, not a replacement formula, is directed
whenever its log coefficients have real lower enclosures. -/
theorem suffix_directed (logs : Fin 200 → ℕ) (old : Table) (b : Bool)
    (k : ℕ) (W : Fin 200 → ℝ)
    (hx : ∀ j,0≤old b j)
    (hw : ∀ j,decode (logs j:ℤ)≤W j) :
    decode (suffix logs old b k)≤
      (((List.finRange 200).filter fun j => k≤j.val).map
        fun j => W j*decode (old b j)).sum := by
  unfold suffix
  apply sum_directed q80 q80_pos
  intro j _
  change decode (old b j*(logs j:ℤ)/Q)≤_
  rw [mul_comm (old b j)]
  exact weight_directed old b (j,logs j) (hx j) _ _ (hw j) le_rfl

/-- Nonnegative initial cells and retention make the directed-product
sign hypotheses available at every generation, even for negative bases. -/
theorem seed_nonneg (b : Bool) (i : Fin 200) : 0≤seed b i := by
  unfold seed
  split <;> norm_num [Q]

theorem iterate_nonneg (logs : Fin 200 → ℕ) (bank : List Action) (n : ℕ) :
    ∀ b i, 0 ≤ iterate logs bank n b i := by
  induction n with
  | zero => exact seed_nonneg
  | succ n ih =>
    intro b i
    exact (ih b i).trans (step_retains logs bank (iterate logs bank n) b i)

#print axioms candidate_directed
#print axioms suffix_directed
#print axioms iterate_nonneg
end ImbalancedChen.F082V4CandidateBinding

import Mathlib.Tactic
import ImbalancedChen.F082V4Transition

/-! F082.2.rev2: independent closed-cell propositions, designated
fixed-point reads, archive weakening, and old-only finite max induction.
The admitted-query predicate and the actual seed/ordinary/W1/W2
arithmetic licenses are explicit inputs. No such license is installed. -/
namespace ImbalancedChen.F082V4ClosedCell
open F082V4
open scoped BigOperators
noncomputable section

def grid (i : ℕ) : ℝ := 1 + (i : ℝ)/50
def InGrid (i : Fin 200) (s : ℝ) : Prop :=
  grid i.val ≤ s ∧ s ≤ grid (i.val+1)

theorem target_le {i : Fin 200} {s a : ℝ}
    (hs : InGrid i s) (ha : grid (i.val+1) ≤ a) : s ≤ a :=
  hs.2.trans ha

theorem suffix_start (i : ℕ) (hi : 50 ≤ i) :
    grid (i-49) = grid (i+1)-1 := by
  unfold grid
  rw [Nat.cast_sub (by omega : 49 ≤ i),Nat.cast_add]
  push_cast
  ring

theorem grid_mono : Monotone grid := by
  intro i j hij
  unfold grid
  have h : (i:ℝ)≤j := by exact_mod_cast hij
  linarith

theorem upper_suffix_start (i : ℕ) (hi : 50 ≤ i) :
    grid (max 50 (i-49)) = max 2 (grid (i+1)-1) := by
  have h50 : grid 50 = 2 := by norm_num [grid]
  rcases le_total 50 (i-49) with h | h
  · rw [max_eq_right h,suffix_start i hi]
    have hh := grid_mono h
    rw [h50,suffix_start i hi] at hh
    exact (max_eq_right hh).symm
  · rw [max_eq_left h,h50]
    have hh := grid_mono h
    rw [h50,suffix_start i hi] at hh
    exact (max_eq_left hh).symm

/-- A preselected family. The admitted predicate must bind these fields
to the actual marked arithmetic queries and common physical Q.
No estimate is a field of this structure. -/
structure Query (ι : Type) where
  labels : ℕ → Finset ι
  mass : ℕ → ι → ℝ
  arg : ℕ → ι → ℝ
  count : ℕ → ℝ
  scale : ℕ → ℝ
  mass_nonneg : ∀ N i, i ∈ labels N → 0 ≤ mass N i

def OnCell {ι : Type} (F : Query ι) (j : Fin 200) : Prop :=
  ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Even N →
    ∀ i ∈ F.labels N, InGrid j (F.arg N i)

def AtAnchor {ι : Type} (F : Query ι) (x : ℝ) : Prop :=
  ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Even N →
    ∀ i ∈ F.labels N, F.arg N i = x

theorem anchor_in_cell {ι : Type} {F : Query ι} {x : ℝ}
    {j : Fin 200} (hx : InGrid j x) (ha : AtAnchor F x) : OnCell F j := by
  obtain ⟨N0,hN0⟩ := ha
  refine ⟨N0,?_⟩
  intro N hN he i hi
  rw [hN0 N hN he i hi]
  exact hx

def upperExpr {ι : Type} (F : Query ι) (A : ℝ → ℝ) (d : ℤ) (N : ℕ) : ℝ :=
  ∑ i ∈ F.labels N, F.mass N i * (A (F.arg N i) - (d:ℝ)/(2:ℝ)^80)

def lowerExpr {ι : Type} (F : Query ι) (A : ℝ → ℝ) (d : ℤ) (N : ℕ) : ℝ :=
  ∑ i ∈ F.labels N, F.mass N i * (A (F.arg N i) + (d:ℝ)/(2:ℝ)^80)

def UpperBound {ι : Type} (F : Query ι) (A : ℝ → ℝ) (d : ℤ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Even N →
    F.count N ≤ upperExpr F A d N + e*F.scale N

def LowerBound {ι : Type} (F : Query ι) (A : ℝ → ℝ) (d : ℤ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Even N →
    lowerExpr F A d N - e*F.scale N ≤ F.count N

theorem upper_weaken {ι : Type} {F : Query ι} {A : ℝ → ℝ} {d e : ℤ}
    (hde : d ≤ e) (h : UpperBound F A e) : UpperBound F A d := by
  intro eps heps
  obtain ⟨N0,hN0⟩ := h eps heps
  refine ⟨N0,?_⟩
  intro N hN hev
  apply (hN0 N hN hev).trans
  apply add_le_add_left
  unfold upperExpr
  apply Finset.sum_le_sum
  intro i hi
  have hd : (d:ℝ)≤(e:ℝ) := by exact_mod_cast hde
  have hdiv := div_le_div_of_nonneg_right hd (by positivity : 0≤(2:ℝ)^80)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hdiv _) (F.mass_nonneg N i hi)

theorem lower_weaken {ι : Type} {F : Query ι} {A : ℝ → ℝ} {d e : ℤ}
    (hde : d ≤ e) (h : LowerBound F A e) : LowerBound F A d := by
  intro eps heps
  obtain ⟨N0,hN0⟩ := h eps heps
  refine ⟨N0,?_⟩
  intro N hN hev
  apply le_trans _ (hN0 N hN hev)
  apply sub_le_sub_right
  unfold lowerExpr
  apply Finset.sum_le_sum
  intro i hi
  have hd : (d:ℝ)≤(e:ℝ) := by exact_mod_cast hde
  have hdiv := div_le_div_of_nonneg_right hd (by positivity : 0≤(2:ℝ)^80)
  exact mul_le_mul_of_nonneg_left (add_le_add_right hdiv _) (F.mass_nonneg N i hi)

/-- Two independent propositions per closed cell, not one common
step-function value at a seam. -/
def UpperCell {ι : Type} (admitted : Query ι → Prop) (A : ℝ → ℝ)
    (j : Fin 200) (d : ℤ) : Prop :=
  ∀ F, admitted F → OnCell F j → UpperBound F A d

def LowerCell {ι : Type} (admitted : Query ι → Prop) (A : ℝ → ℝ)
    (j : Fin 200) (d : ℤ) : Prop :=
  ∀ F, admitted F → OnCell F j → LowerBound F A d

theorem designated_upper {ι : Type} {admitted : Query ι → Prop}
    {A : ℝ → ℝ} {F : Query ι} {j : Fin 200} {x : ℝ} {d : ℤ}
    (h : UpperCell admitted A j d) (hf : admitted F)
    (hx : InGrid j x) (ha : AtAnchor F x) : UpperBound F A d :=
  h F hf (anchor_in_cell hx ha)

theorem designated_lower {ι : Type} {admitted : Query ι → Prop}
    {A : ℝ → ℝ} {F : Query ι} {j : Fin 200} {x : ℝ} {d : ℤ}
    (h : LowerCell admitted A j d) (hf : admitted F)
    (hx : InGrid j x) (ha : AtAnchor F x) : LowerBound F A d :=
  h F hf (anchor_in_cell hx ha)

/-- If a query has been restricted to either of the two independently
proved cells, the common knot minimum is safe in the respective side. -/
theorem shared_upper_min {ι : Type} {F : Query ι} {A : ℝ → ℝ} {d e : ℤ}
    (h : UpperBound F A d ∨ UpperBound F A e) : UpperBound F A (min d e) := by
  rcases h with h | h
  · exact upper_weaken (min_le_left _ _) h
  · exact upper_weaken (min_le_right _ _) h

theorem shared_lower_min {ι : Type} {F : Query ι} {A : ℝ → ℝ} {d e : ℤ}
    (h : LowerBound F A d ∨ LowerBound F A e) : LowerBound F A (min d e) := by
  rcases h with h | h
  · exact lower_weaken (min_le_left _ _) h
  · exact lower_weaken (min_le_right _ _) h

/-- Same query, two separately established oriented estimates.
The two thresholds can be made simultaneous without dividing by mass. -/
theorem common_threshold {ι : Type} {F : Query ι} {Ap Am : ℝ → ℝ}
    {H h : ℤ} (hu : UpperBound F Ap H) (hl : LowerBound F Am h)
    (eps : ℝ) (he : 0<eps) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0≤N → Even N →
      lowerExpr F Am h N-eps*F.scale N≤F.count N ∧
      F.count N≤upperExpr F Ap H N+eps*F.scale N := by
  obtain ⟨nu,hnu⟩ := hu eps he
  obtain ⟨nl,hnl⟩ := hl eps he
  exact ⟨max nu nl,fun N hN hev =>
    ⟨hnl N ((le_max_right nu nl).trans hN) hev,
     hnu N ((le_max_left nu nl).trans hN) hev⟩⟩

/-- On the ordinary A+ constant segment, monotonicity of the actual
count transfers the fixed action upper estimate to the entire target.
The base equality must be proved for the SAME labels and weights. -/
theorem plateau_transfer {ι : Type} {F G : Query ι} {A : ℝ → ℝ} {d : ℤ}
    (hc : ∀ N, F.count N≤G.count N)
    (hb : ∀ N, upperExpr G A d N=upperExpr F A d N)
    (hs : ∀ N, G.scale N=F.scale N)
    (h : UpperBound G A d) : UpperBound F A d := by
  intro eps he
  obtain ⟨N0,hN0⟩ := h eps he
  refine ⟨N0,?_⟩
  intro N hN hev
  calc
    F.count N≤G.count N := hc N
    _≤upperExpr G A d N+eps*G.scale N := hN0 N hN hev
    _=upperExpr F A d N+eps*F.scale N := by rw [hb N,hs N]

def Licensed {ι : Type} (admitted : Query ι → Prop) (Ap Am : ℝ → ℝ)
    (b : Bool) (i : Fin 200) (d : ℤ) : Prop :=
  if b then UpperCell admitted Ap i d else LowerCell admitted Am i d

theorem licensed_weaken {ι : Type} {admitted : Query ι → Prop}
    {Ap Am : ℝ → ℝ} {b : Bool} {i : Fin 200} {d e : ℤ}
    (hde : d≤e) (h : Licensed admitted Ap Am b i e) :
    Licensed admitted Ap Am b i d := by
  cases b with
  | false =>
    change LowerCell admitted Am i e at h
    change LowerCell admitted Am i d
    intro F hf hi
    exact lower_weaken hde (h F hf hi)
  | true =>
    change UpperCell admitted Ap i e at h
    change UpperCell admitted Ap i d
    intro F hf hi
    exact upper_weaken hde (h F hf hi)

/-- Maximum of two valid candidates for exactly the same cell and side. -/
theorem licensed_max {ι : Type} {admitted : Query ι → Prop}
    {Ap Am : ℝ → ℝ} {b : Bool} {i : Fin 200} {d e : ℤ}
    (hd : Licensed admitted Ap Am b i d) (he : Licensed admitted Ap Am b i e) :
    Licensed admitted Ap Am b i (max d e) := by
  rcases le_total d e with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

def TableSound {ι : Type} (admitted : Query ι → Prop) (Ap Am : ℝ → ℝ)
    (X : Table) : Prop :=
  ∀ b i, Licensed admitted Ap Am b i (X b i)

theorem retain_licensed {ι : Type} {admitted : Query ι → Prop}
    {Ap Am : ℝ → ℝ} (old : Table) (i : Fin 200) (acc : ℤ)
    (bank : List Action)
    (hacc : Licensed admitted Ap Am true i acc)
    (hbank : ∀ a ∈ bank, i ∈ a.targets →
      Licensed admitted Ap Am true i (candidate old a)) :
    Licensed admitted Ap Am true i (bank.foldl (retain old i) acc) := by
  induction bank generalizing acc with
  | nil => exact hacc
  | cons a tail ih =>
    have ht : ∀ a' ∈ tail, i ∈ a'.targets →
        Licensed admitted Ap Am true i (candidate old a') := by
      intro a' ha' hi'
      exact hbank a' (by simp [ha']) hi'
    have ha : Licensed admitted Ap Am true i (retain old i acc a) := by
      unfold retain
      split
      · rename_i hi
        exact licensed_max hacc (hbank a (by simp) hi)
      · exact hacc
    exact ih (retain old i acc a) ha ht

/-- Conditional one-step semantic theorem for the literal integer map.
Every action hypothesis refers to old, never to the retention accumulator.
Actual analytic licenses and directed floors must prove hbase/hbank. -/
theorem step_sound {ι : Type} {admitted : Query ι → Prop}
    {Ap Am : ℝ → ℝ} (logs : Fin 200 → ℕ) (bank : List Action) (old : Table)
    (hbase : ∀ b i, Licensed admitted Ap Am b i (baseCell logs old b i))
    (hbank : ∀ a ∈ bank, ∀ i ∈ a.targets,
      Licensed admitted Ap Am true i (candidate old a)) :
    TableSound admitted Ap Am (step logs bank old) := by
  intro b i
  cases b with
  | false => exact hbase false i
  | true =>
    change Licensed admitted Ap Am true i (bank.foldl (retain old i) (baseCell logs old true i))
    exact retain_licensed old i (baseCell logs old true i) bank
      (hbase true i) (fun a ha hi => hbank a ha i hi)

/-- No array can license its own seed or an action in the same round. -/
theorem iterate_sound {ι : Type} {admitted : Query ι → Prop}
    {Ap Am : ℝ → ℝ} (logs : Fin 200 → ℕ) (bank : List Action)
    (hseed : TableSound admitted Ap Am seed)
    (hbase : ∀ old : Table, TableSound admitted Ap Am old →
      ∀ b i, Licensed admitted Ap Am b i (baseCell logs old b i))
    (hbank : ∀ old : Table, TableSound admitted Ap Am old →
      ∀ a ∈ bank, ∀ i ∈ a.targets,
        Licensed admitted Ap Am true i (candidate old a)) :
    ∀ n, TableSound admitted Ap Am (iterate logs bank n) := by
  intro n
  induction n with
  | zero => exact hseed
  | succ n ih =>
    exact step_sound logs bank (iterate logs bank n) (hbase _ ih) (hbank _ ih)

theorem archive_sound {ι : Type} {admitted : Query ι → Prop}
    {Ap Am : ℝ → ℝ} {archive valid : Table}
    (hv : TableSound admitted Ap Am valid)
    (hle : ∀ b i, archive b i≤valid b i) :
    TableSound admitted Ap Am archive := by
  intro b i
  exact licensed_weaken (hle b i) (hv b i)

/-- In general min of differences is not difference of independent
archive minima. The former is a weaker lower gain. -/
theorem min_difference_le (a b c d : ℤ) :
    min (c-a) (d-b) ≤ min c d-min a b := by
  apply (le_sub_iff_add_le).2
  apply le_min
  · linarith [min_le_left (c-a) (d-b),min_le_left a b]
  · linarith [min_le_right (c-a) (d-b),min_le_right a b]

theorem actual_knot_62_25 :
    min (27630367512842054000435:ℤ) 27213585151858137283796 -
      min 27629665206051917890618 27209941765990190696379 =
        3643385867946587417 ∧
    min ((27630367512842054000435:ℤ)-27629665206051917890618)
      (27213585151858137283796-27209941765990190696379) =
        702306790136109817 := by norm_num

#print axioms upper_suffix_start
#print axioms designated_upper
#print axioms common_threshold
#print axioms plateau_transfer
#print axioms iterate_sound
#print axioms archive_sound
#print axioms actual_knot_62_25
end
end ImbalancedChen.F082V4ClosedCell

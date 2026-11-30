import ImbalancedChen.P2HistoricSieveWindowCertificate

/-! Compact checkpoints for the first nonconstant strip.
Every intermediate node is reconstructed by at most one local run of
the exact historical scalar update. -/
namespace ImbalancedChen.P2HistoricSieveFirstStripCheckpoint

open P2HistoricSieveTableSemantics P2HistoricSieveWindowCertificate
open P2HistoricSieveCertifiedPrefix

def run (g start : ℕ) (seed : HistoricNode) : ℕ → HistoricNode
  | 0 => seed
  | k+1 => step g (start+k) (run g start seed k) initial initial

theorem run_eq_table {g maximum start k : ℕ} {seed : HistoricNode}
    (hg : 0 < g) (hstart : 0 < start)
    (hmax : start+k ≤ maximum*g+1) (hstrip : start+k ≤ 3*g+1)
    (hseed : seed = table g maximum (start-1)) :
    run g start seed k = table g maximum (start+k-1) := by
  induction k with
  | zero => simpa [run] using hseed
  | succ k ih =>
    have he : start+(k+1)-1 = start+k := by omega
    rw [he, run, ih (by omega) (by omega)]
    have hx : table g maximum (start+k-g-1) = initial :=
      table_eq_initial hg (by omega) (by omega)
    have hy : table g maximum (start+k-g) = initial :=
      table_eq_initial hg (by omega) (by omega)
    calc
      _ = step g (start+k) (table g maximum (start+k-1))
          (table g maximum (start+k-g-1)) (table g maximum (start+k-g)) := by
        rw [hx, hy]
      _ = update g (start+k) (table g maximum) := (update_eq_step _ _ _).symm
      _ = _ := (table_eq_update hg (by omega) (by omega)).symm

def check (g start stride : ℕ) (seed : HistoricNode) :
    List HistoricNode → Bool
  | [] => true
  | v::vs =>
    decide (v = run g start seed stride) &&
      check g (start+stride) stride v vs

theorem checked_step {g start stride : ℕ} {seed : HistoricNode}
    {vs : List HistoricNode} {k : ℕ} (hcheck : check g start stride seed vs = true)
    (hk : k < vs.length) :
    readNode vs k = run g (start+stride*k) (readNode (seed::vs) k) stride := by
  induction k generalizing start seed vs with
  | zero =>
    cases vs with
    | nil => simp at hk
    | cons v vs =>
      simp only [check, Bool.and_eq_true] at hcheck
      simpa [readNode] using (of_decide_eq_true hcheck.1 : v = run g start seed stride)
  | succ k ih =>
    cases vs with
    | nil => simp at hk
    | cons v vs =>
      simp only [check, Bool.and_eq_true] at hcheck
      have hs := ih hcheck.2 (by simpa using hk)
      have he : start+stride+stride*k = start+stride*(k+1) := by ring
      simpa only [readNode, List.getElem?_cons_succ, he] using hs

/-- The small checkpoint bank is enough to certify every interior node,
not only the boundary values. -/
theorem checked_interior {g maximum start stride : ℕ} {seed : HistoricNode}
    {vs : List HistoricNode} (hg : 0 < g) (hstart : 0 < start)
    (hmax : start+stride*vs.length ≤ maximum*g+1)
    (hstrip : start+stride*vs.length ≤ 3*g+1)
    (hseed : seed = table g maximum (start-1))
    (hcheck : check g start stride seed vs = true) :
    ∀ k < vs.length, ∀ r ≤ stride,
      run g (start+stride*k) (readNode (seed::vs) k) r =
        table g maximum (start+stride*k+r-1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk r hr
    have hp : readNode (seed::vs) k = table g maximum (start+stride*k-1) := by
      cases k with
      | zero => simpa [readNode] using hseed
      | succ j =>
        change readNode vs j = _
        rw [checked_step hcheck (by omega : j < vs.length)]
        have ht := ih j (by omega) (by omega) stride le_rfl
        rw [ht]
        congr 2
        ring
    apply run_eq_table hg (by omega) _ _ hp
    · have hm : stride*k+ r ≤ stride*vs.length := by
        calc
          _ ≤ stride*(k+1) := by rw [Nat.mul_succ]; omega
          _ ≤ _ := Nat.mul_le_mul_left stride (by omega)
      omega
    · have hm : stride*k+ r ≤ stride*vs.length := by
        calc
          _ ≤ stride*(k+1) := by rw [Nat.mul_succ]; omega
          _ ≤ _ := Nat.mul_le_mul_left stride (by omega)
      omega

theorem checked_endpoint {g maximum start stride : ℕ} {seed : HistoricNode}
    {vs : List HistoricNode} (hg : 0 < g) (hstart : 0 < start)
    (hmax : start+stride*vs.length ≤ maximum*g+1)
    (hstrip : start+stride*vs.length ≤ 3*g+1)
    (hseed : seed = table g maximum (start-1))
    (hcheck : check g start stride seed vs = true) {k : ℕ} (hk : k < vs.length) :
    readNode vs k = table g maximum (start+stride*(k+1)-1) := by
  rw [checked_step hcheck hk, checked_interior hg hstart hmax hstrip hseed hcheck k hk stride le_rfl,
    Nat.mul_succ, Nat.add_assoc]

end ImbalancedChen.P2HistoricSieveFirstStripCheckpoint

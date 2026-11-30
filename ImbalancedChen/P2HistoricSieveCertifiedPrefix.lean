import ImbalancedChen.P2HistoricSieveTableSemantics

/-! Equality of a finitely checked Q80 prefix with the historical
recurrence. Query evaluation can use the checked entries without reducing
the full persistent state at each lookup. -/

namespace ImbalancedChen.P2HistoricSieveCertifiedPrefix

open P2HistoricSieveTableSemantics
open Certificates.P2HistoricQ80DefectLookup (I80)

private theorem update_congr_before {g i : ℕ} (hg : 0 < g) {f t : ℕ → HistoricNode}
    (he : ∀ j < i, f j = t j) : update g i f = update g i t := by
  by_cases hi : i ≤ 2 * g
  · simp only [update, if_pos hi]
  · have hp : i - 1 < i := by omega
    have hq : i - g < i := by omega
    have hr : i - g - 1 < i := by omega
    simp only [update, if_neg hi, he _ hp, he _ hq, he _ hr]

private theorem state_succ (g k i : ℕ) :
    state g (k + 1) i = if i = k + 1 then update g (k + 1) (state g k) else state g k i := rfl

private theorem state_stable {g k i : ℕ} (hi : i ≤ k) : state g k i = state g i i := by
  induction k with
  | zero => simp only [Nat.le_zero.mp hi]
  | succ k ih =>
    by_cases he : i = k + 1
    · subst i
      rfl
    · rw [state_succ, if_neg he]
      exact ih (by omega)

/-- Each certificate entry is checked against its predecessor and the two
delayed entries. The complete table has the same prefix, regardless of the
size of the unused suffix. -/
theorem table_matches_prefix {g maximum n : ℕ} (hg : 0 < g) (hn : n ≤ maximum * g)
    (cert : ℕ → HistoricNode) (hzero : cert 0 = initial)
    (hstep : ∀ i, 0 < i → i ≤ n → cert i = update g i cert) {i : ℕ} (hi : i ≤ n) :
    cert i = table g maximum i := by
  have hchecked (j : ℕ) (hj : j ≤ n) : cert j = state g j j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => exact hzero
      | succ k =>
        rw [hstep _ (by omega) hj, state_succ, if_pos rfl]
        apply update_congr_before hg
        intro l hl
        exact (ih l hl (hl.le.trans hj)).trans (state_stable (by omega : l ≤ k)).symm
  exact (hchecked i hi).trans (state_stable (hi.trans hn)).symm

/-- An in-range query uses the historical rounding and interpolation with
the supplied prefix in place of the persistent total array. -/
def prefixPoint (g : ℕ) (a b : ℤ) (cert : ℕ → HistoricNode) : I80 :=
  if a ≤ 2 * b then ⟨0, 0⟩ else
  let p := numerator g a b (fun i => (cert i).ll) (fun i => (cert i).lh)
  ⟨p.lo * b / a, ceilDiv (p.hi * b) a⟩

/-- After checking the finite prefix, an in-range query may read its two
literal nodes and skip evaluation of the rest of the table. -/
theorem prefixPoint_eq_point {g maximum n : ℕ} (hg : 0 < g) (hn : n ≤ maximum * g)
    (cert : ℕ → HistoricNode) (hzero : cert 0 = initial)
    (hstep : ∀ i, 0 < i → i ≤ n → cert i = update g i cert) {a b : ℤ}
    (hmax : a ≤ (maximum : ℤ) * b) (hi : queryIndex g a b + 1 ≤ n) :
    prefixPoint g a b cert = point g maximum a b := by
  by_cases hzeroQuery : a ≤ 2 * b
  · simp only [prefixPoint, point, if_pos hzeroQuery]
  · have hq := table_matches_prefix hg hn cert hzero hstep ((Nat.le_succ _).trans hi)
    have hs := table_matches_prefix hg hn cert hzero hstep hi
    simp only [prefixPoint, point, if_neg hzeroQuery, not_lt.mpr hmax, if_false, numerator, hq, hs]

/-- A table entry obeys the original recurrence using the very same
completed table for all earlier reads. -/
theorem table_eq_update {g maximum i : ℕ} (hg : 0 < g)
    (hi : 0 < i) (hmax : i ≤ maximum * g) :
    table g maximum i = update g i (table g maximum) := by
  cases i with
  | zero => omega
  | succ k =>
    change state g (maximum * g) (k+1) = _
    rw [state_stable hmax, state_succ, if_pos rfl]
    apply update_congr_before hg
    intro j hj
    exact (state_stable (by omega : j ≤ k)).trans
      (state_stable (by omega : j ≤ maximum * g)).symm

theorem table_eq_initial {g maximum i : ℕ} (hg : 0 < g)
    (hmax : i ≤ maximum * g) (hi : i ≤ 2*g) :
    table g maximum i = initial := by
  by_cases hzero : i = 0
  · subst i
    exact state_stable (Nat.zero_le _)
  · rw [table_eq_update hg (Nat.pos_of_ne_zero hzero) hmax, update, if_pos hi]

end ImbalancedChen.P2HistoricSieveCertifiedPrefix

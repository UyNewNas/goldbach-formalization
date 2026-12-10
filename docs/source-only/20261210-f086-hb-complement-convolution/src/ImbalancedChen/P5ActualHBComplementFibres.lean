import ImbalancedChen.P5ActualHBSelectedTensor

namespace ImbalancedChen.P5Z.ActualHBComplementFibres
noncomputable section
open Classical
open scoped BigOperators
open LiteralHeathBrownOccurrenceWords

/-- Converse of the existing tuple specification, needed for surjectivity
of the actual occurrence reindexing. No quotient by repeated entries. -/
private theorem factorTuples_complete : ∀ r n : ℕ, ∀ ps : List ℕ,
    ps.length = r → ps.prod = n → (∀ p ∈ ps, 0 < p) →
    ps ∈ factorTuples r n := by
  intro r
  induction r with
  | zero =>
    intro n ps hl hp hpos
    have he : ps = [] := List.length_eq_zero_iff.mp hl
    subst ps
    have hn : n = 1 := by simpa using hp.symm
    subst n
    simp [factorTuples]
  | succ r ih =>
    intro n ps hl hp hpos
    cases ps with
    | nil => simp at hl
    | cons a qs =>
      have hlen : qs.length = r := by simpa using hl
      have hprod : a * qs.prod = n := by simpa only [List.prod_cons] using hp
      have htail : ∀ p ∈ qs, 0 < p := fun p h => hpos p (List.mem_cons_of_mem a h)
      have hn : n ≠ 0 := by
        rw [← hp]
        exact (List.prod_pos hpos).ne'
      apply Finset.mem_biUnion.mpr
      refine ⟨(a, qs.prod), Nat.mem_divisorsAntidiagonal.mpr ⟨hprod,hn⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨qs,ih qs.prod qs hlen rfl htail,rfl⟩

/-- Actual ordered HB tuple regrouping: insert the selected coordinate
at its original index. The divisor-antidiagonal and remaining ordered
factor tuples are in bijection with the original tuples. -/
theorem selected_factor_fibre_sum (r n i : ℕ) (hi : i ≤ r)
    (F : List ℕ → ℂ) :
    (∑ d ∈ n.divisorsAntidiagonal, ∑ qs ∈ factorTuples r d.2,
      F (qs.insertIdx i d.1)) =
    ∑ ps ∈ factorTuples (r+1) n, F ps := by
  rw [Finset.sum_sigma']
  apply Finset.sum_bij (fun (a : (d : ℕ × ℕ) × List ℕ) _ =>
    a.2.insertIdx i a.1.1)
  · intro a ha
    obtain ⟨hd,hq⟩ := Finset.mem_sigma.mp ha
    have hs := factorTuples_spec r a.1.2 a.2 hq
    have hanti := Nat.mem_divisorsAntidiagonal.mp hd
    have hiq : i ≤ a.2.length := by omega
    apply factorTuples_complete (r+1) n
    · rw [List.length_insertIdx_of_le_length hiq,hs.1]
    · rw [List.CommMonoid.prod_insertIdx hiq,hs.2.1]
      exact hanti.1
    · intro p hp
      rcases List.eq_or_mem_of_mem_insertIdx hp with he | hm
      · subst p
        exact Nat.pos_of_ne_zero (fun hz => hanti.2 (by rw [← hanti.1,hz,zero_mul]))
      · exact hs.2.2 p hm
  · intro a ha b hb he
    obtain ⟨hda,hqa⟩ := Finset.mem_sigma.mp ha
    obtain ⟨hdb,hqb⟩ := Finset.mem_sigma.mp hb
    have hsa := factorTuples_spec r a.1.2 a.2 hqa
    have hsb := factorTuples_spec r b.1.2 b.2 hqb
    have hq : a.2 = b.2 := by
      simpa only [List.eraseIdx_insertIdx_self] using congrArg (fun ps => ps.eraseIdx i) he
    have hsecond : a.1.2 = b.1.2 := hsa.2.1.symm.trans ((congrArg List.prod hq).trans hsb.2.1)
    have hna := Nat.mem_divisorsAntidiagonal.mp hda
    have hnb := Nat.mem_divisorsAntidiagonal.mp hdb
    have hpos : 0 < b.1.2 := by
      rw [← hsb.2.1]
      exact List.prod_pos hsb.2.2
    have hfirst : a.1.1 = b.1.1 := by
      have hh : a.1.1 * b.1.2 = b.1.1 * b.1.2 := by rw [← hsecond,hna.1,hsecond,hnb.1]
      exact Nat.eq_of_mul_eq_mul_right hpos hh
    exact Sigma.ext (Prod.ext hfirst hsecond) (heq_of_eq hq)
  · intro ps hp
    have hs := factorTuples_spec (r+1) n ps hp
    have hip : i < ps.length := by omega
    have hprod : ps[i] * (ps.eraseIdx i).prod = n :=
      (List.CommMonoid.mul_prod_eraseIdx hip).trans hs.2.1
    have hlen : (ps.eraseIdx i).length = r := by
      have h := List.length_eraseIdx_add_one hip
      omega
    have hpos : ∀ p ∈ ps.eraseIdx i, 0 < p :=
      fun p h => hs.2.2 p (List.eraseIdx_subset h)
    have hn : n ≠ 0 := by rw [← hs.2.1]; exact (List.prod_pos hs.2.2).ne'
    refine ⟨⟨(ps[i],(ps.eraseIdx i).prod),ps.eraseIdx i⟩, ?_, ?_⟩
    · exact Finset.mem_sigma.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hprod,hn⟩,
        factorTuples_complete r _ _ hlen rfl hpos⟩
    · exact List.insertIdx_eraseIdx_getElem hip
  · intro a ha
    rfl

open ActualRoughHeathBrownWords HBRightClosedDyadicRoles
open ActualHBDyadicOccurrenceFamily ActualHBMediumBranchPartition
open SmoothChartHBDyadicPartition ActualHBSelectedTensor

/-- Actual complement beta, with original roles and blocks at every
unselected occurrence. The finite convolution is exactly the original
selected chart coefficient, before any analytic estimation. -/
theorem selected_actual_convolution
    {S : Finset ℕ} {N j i : ℕ} {psi : ℝ → ℂ} {R z y A B : ℝ}
    {w : ℕ → ℂ} {bs : List Block}
    (hret : bs ∈ retained S N psi R z y w j)
    (hA : 1 < A) (hsel : firstMedium A B bs = some i) :
    ∃ (hi : i < bs.length) (hr : i < (roles j).length),
      ∀ n : ℕ, blockCoefficient z y j n bs =
        ∑ d ∈ n.divisorsAntidiagonal,
          blockValue z y (roles j)[i] bs[i] d.1 *
            (∑ qs ∈ factorTuples (2*(j+1)-1) d.2,
              assignedWeight z y ((roles j).eraseIdx i) (bs.eraseIdx i) qs) := by
  obtain ⟨hi,hr,k,_,_,_,htensor⟩ := selected_log_tensor hret hA hsel
  refine ⟨hi,hr,?_⟩
  intro n
  let r := 2*(j+1)-1
  have hrn : r+1 = 2*(j+1) := by dsimp [r]; omega
  have hir : i ≤ r := by rw [roles_length] at hr; dsimp [r]; omega
  unfold blockCoefficient
  change (∑ ps ∈ factorTuples (2*(j+1)) n,
    assignedWeight z y (roles j) bs ps) = _
  rw [← hrn, ← selected_factor_fibre_sum r n i hir]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro qs hqs
  have hqs' := factorTuples_spec r d.2 qs hqs
  have hanti := Nat.mem_divisorsAntidiagonal.mp hd
  have hiq : i ≤ qs.length := by omega
  have hp : (qs.insertIdx i d.1) ∈ factorTuples (2*(j+1)) n := by
    apply factorTuples_complete (2*(j+1)) n
    · rw [List.length_insertIdx_of_le_length hiq,hqs'.1,hrn]
    · rw [List.CommMonoid.prod_insertIdx hiq,hqs'.2.1]
      exact hanti.1
    · intro p hp
      rcases List.eq_or_mem_of_mem_insertIdx hp with he | hm
      · subst p
        exact Nat.pos_of_ne_zero (fun hz => hanti.2 (by rw [← hanti.1,hz,zero_mul]))
      · exact hqs'.2.2 p hm
  obtain ⟨hip,_,hsplit,_⟩ := htensor n (qs.insertIdx i d.1) hp
  simpa only [List.getElem_insertIdx_self, List.eraseIdx_insertIdx_self] using hsplit

end
end ImbalancedChen.P5Z.ActualHBComplementFibres

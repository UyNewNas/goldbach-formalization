import ImbalancedChen.P2EnhancedSingletonGateMesh
import ImbalancedChen.AffinePrimeWallReserve

/-!
The affine crossing rows of the native singleton sum have arbitrarily
small actual totient mass. The modulus here is the rough part of the
full modulus, including both the marked prefix and the inserted prime.
-/

namespace ImbalancedChen.P2EnhancedSingletonAffineGate

noncomputable section

open Finset Filter Wu2008DoubleSieve P2EnhancedTwentyOneSameQWeighted
open P2EnhancedNativeLowerResidualFactor
open scoped Classical Topology

private theorem primeSlots_prod {k r : ℕ} (b : Fin k → ℕ) (p : ℕ) (q : Fin r → ℕ) :
    (∏ i, primeSlots b p q i) = ((∏ i, b i) * p) * ∏ i, q i := by
  rw [Fin.prod_univ_add (a := k + 1) (b := r), Fin.prod_univ_castSucc]
  change ((∏ i, primeSlots b p q (oldSlot i)) * primeSlots b p q (insertedSlot k r)) *
    (∏ i, primeSlots b p q (roughSlot k i)) = _
  simp only [primeSlots_old, primeSlots_inserted, primeSlots_rough]

private theorem inv_totient_prod_le {d : ℕ} (P : Fin d → ℕ) (hP : ∀ i, (P i).Prime) :
    1 / (Nat.totient (∏ i, P i) : ℝ) ≤ ∏ i, 1 / ((P i : ℝ) - 1) := by
  have hmul : (∏ i, Nat.totient (P i)) ≤ Nat.totient (∏ i, P i) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      exact (Nat.mul_le_mul_left _ (ih (fun i => P i.succ) (fun i => hP i.succ))).trans
        (Nat.totient_super_multiplicative _ _)
  have hpos : 0 < (∏ i, Nat.totient (P i)) :=
    prod_pos fun i _ => Nat.totient_pos.mpr (hP i).pos
  have hrpos : 0 < ((∏ i, Nat.totient (P i)) : ℕ) := hpos
  have hrle : ((∏ i, Nat.totient (P i) : ℕ) : ℝ) ≤ (Nat.totient (∏ i, P i) : ℝ) := by
    exact_mod_cast hmul
  have hrec := one_div_le_one_div_of_le
    (show (0 : ℝ) < ((∏ i, Nat.totient (P i) : ℕ) : ℝ) by exact_mod_cast hrpos) hrle
  apply hrec.trans_eq
  push_cast
  rw [prod_div_distrib, prod_const_one]
  congr 1
  exact prod_congr rfl fun i _ => by
    rw [Nat.totient_prime (hP i), Nat.cast_sub (hP i).one_lt.le, Nat.cast_one]

/-- The reserve and the gate norms determine the mesh before the target
threshold. Any finer mesh works with that same threshold. -/
private theorem exists_wall_totient_mass_lt {k r : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (ell s₀ t eta : ℝ) (heta : 0 < eta) :
    ∃ n₀ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n ≥ n₀, ∀ N ≥ N₀,
      ∀ E : Finset (Slot k r → ℕ),
        (∀ P ∈ E, P ∈ actualPrimeBoxTuples N (fun _ => ρ) (fun _ => 1)) →
        (∀ P ∈ E, wallReserve (k := k) (r := r) n ρ ell s₀ t (actualPrimeTupleLog N P)) →
        (∑ P ∈ E, 1 / (Nat.totient (∏ i, P i) : ℝ)) < eta := by
  let proper := {g : Gate r // linear k s₀ t g ≠ 0}
  let e := Fintype.equivFin proper
  let L := fun j => linear k s₀ t (e.symm j).val
  let c := fun j => offset ρ ell (e.symm j).val
  obtain ⟨δ, hδ, N₀, hN₀, hmass⟩ := exists_actualPrimeAffineWallStrip_mass_lt
    hρ hρ₁ L c (fun j => (e.symm j).property) eta heta
  let C := 1 + ∑ g : Gate r, ‖linear k s₀ t g‖
  have hC : 0 < C := by dsimp [C]; positivity
  have htiny := (tendsto_logPrimeMeshStep 0 1).eventually (gt_mem_nhds (div_pos hδ hC))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp htiny
  refine ⟨n₀, N₀, hN₀, fun n hn N hN E hbox hwall => ?_⟩
  have hsub : E ⊆ (actualPrimeBoxTuples N (fun _ => ρ) (fun _ => 1)).filter
      (fun P => actualPrimeTupleLog N P ∈ primeAffineWallStrip L c δ) := by
    intro P hP
    obtain ⟨g, hg, hgx⟩ := hwall P hP
    refine mem_filter.mpr ⟨hbox P hP, ⟨e ⟨g, hg⟩, ?_⟩⟩
    have hgC : ‖linear k s₀ t g‖ ≤ C := by
      have hle := single_le_sum (f := fun g : Gate r => ‖linear k s₀ t g‖)
        (fun j _ => norm_nonneg _) (mem_univ g)
      dsimp [C]
      linarith
    have hstep : 0 ≤ logPrimeMeshStep 0 1 n := (logPrimeMeshStep_pos zero_lt_one n).le
    have hsmall : C * logPrimeMeshStep 0 1 n < δ := by
      rw [mul_comm]
      exact (lt_div_iff₀ hC).mp (hn₀ n hn)
    simpa only [L, c, Equiv.symm_apply_apply] using
      (hgx.trans ((mul_le_mul_of_nonneg_right hgC hstep).trans hsmall.le))
  calc
    (∑ P ∈ E, 1 / (Nat.totient (∏ i, P i) : ℝ)) ≤
        ∑ P ∈ E, ∏ i, 1 / ((P i : ℝ) - 1) :=
      sum_le_sum fun P hP => inv_totient_prod_le P
        (fun i => (mem_actualPrimeBoxTuples_iff.mp (hbox P hP) i).1)
    _ ≤ actualPrimeAffineWallStripMass N (fun _ => ρ) (fun _ => 1) L c δ := by
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ hP _ => actualPrimeBoxWeight_nonneg
        (mem_filter.mp hP).1)
    _ < eta := hmass N hN

/-- For a fixed native window and rank, the actual crossing rows cost
arbitrarily little rough totient mass, with modulus `(B*p)*d`. The
tuple map records each labelled row once. The only lower-size hypotheses
on the marked head and the inserted window are the common rough cutoff.
The assignment can be the very one used in `signed_rows_inner_plus_crossing`. -/
theorem exists_singleton_crossing_totient_mass_lt {k r : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (ell s₀ t : ℝ) (hs : 0 < s₀) (ht : 0 < t)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ n₀ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n ≥ n₀, ∀ N ≥ N₀, ∀ cap : ℕ,
      ∀ {ι : Type} (E : Finset ι) (b : ι → Fin k → ℕ) (p : ι → ℕ) (q : ι → Fin r → ℕ)
      (assign : ι → Grid k r n),
        Set.InjOn (fun j => primeSlots (b j) (p j) (q j)) E →
        (∀ j ∈ E, ∀ i, (b j i).Prime ∧ ¬b j i ∣ N ∧ (N : ℝ) ^ ρ ≤ (b j i : ℝ)) →
        (∀ j ∈ E, (p j).Prime) → (∀ j ∈ E, ∀ i, (q j i).Prime) →
        (∀ j ∈ E, let B := ∏ i, b j i
          let Q := (N : ℝ) ^ ell
          let z := cutoff Q B s₀
          (N : ℝ) ^ ρ ≤ z ∧ p j ∈ primeWindow (B * N) z (cutoff Q B t) ∧ StrictAnti (q j) ∧
            lowerRoughWeight ((B * p j) * N) cap ((N : ℝ) ^ ρ) z (Q / ((B * p j : ℕ) : ℝ))
              (∏ i, q j i) ≠ 0) →
        (∀ j ∈ E, actualPrimeTupleLog N (primeSlots (b j) (p j) (q j)) ∈
          logPrimeMeshCell 0 1 n (assign j)) →
        (∑ j ∈ E.filter (fun j => assign j ∉ innerCells k r n ρ ell s₀ t),
          1 / (Nat.totient (((∏ i, b j i) * p j) * ∏ i, q j i) : ℝ)) < eta := by
  obtain ⟨n₀, N₀, hN₀, hmass⟩ :=
    exists_wall_totient_mass_lt (k := k) (r := r) hρ hρ₁ ell s₀ t eta heta
  refine ⟨n₀, N₀, hN₀, fun n hn N hN cap ι E b p q assign hinj hb hp hq ha hm => ?_⟩
  have hN₁ : 1 < N := by omega
  let P := fun j => primeSlots (b j) (p j) (q j)
  let crossing := E.filter fun j => assign j ∉ innerCells k r n ρ ell s₀ t
  have hrow (j : ι) (hj : j ∈ E) :=
    (arithmetic_iff_region hN₁ (b j) (fun i => (hb j hj i).1.pos) (p j) (q j)
      (hp j hj) (hq j hj) ρ ell s₀ t).mp (ha j hj).2
  have hbox (j : ι) (hj : j ∈ E) : P j ∈ actualPrimeBoxTuples N (fun _ => ρ) (fun _ => 1) := by
    apply mem_actualPrimeBoxTuples_iff.mpr
    have hmesh := mem_logPrimeBox.mp (logPrimeMeshCell_subset_box zero_lt_one n (assign j) (hm j hj))
    have hpow (i : Slot k r) :=
      actualPrimeTupleLog_rpow hN₁ (P j)
        (primeSlots_pos _ _ _ (fun i => (hb j hj i).1.pos) (hp j hj).pos (fun i => (hq j hj i).pos)) i
    have hgt : (1 : ℝ) < N := by exact_mod_cast hN₁
    have hiP (i : Slot k r) :
        (P j i).Prime ∧ ¬P j i ∣ N ∧ (N : ℝ) ^ ρ ≤ (P j i : ℝ) := by
      refine Fin.addCases (fun v => ?_) (fun a => ?_) i
      · refine Fin.lastCases ?_ (fun a => ?_) v
        · change (P j (insertedSlot k r)).Prime ∧ ¬P j (insertedSlot k r) ∣ N ∧
            (N : ℝ) ^ ρ ≤ (P j (insertedSlot k r) : ℝ)
          simp only [P, primeSlots_inserted]
          refine ⟨hp j hj, ?_, (ha j hj).1.trans (mem_primeWindow.mp (ha j hj).2.1).2.2.1⟩
          intro hd
          have hd' : p j ∣ (∏ a, b j a) * N := hd.trans (dvd_mul_left _ _)
          exact (hp j hj).not_dvd_one (by
            simpa only [(hrow j hj).1.gcd_eq_one] using Nat.dvd_gcd (dvd_refl (p j)) hd')
        · change (P j (oldSlot a)).Prime ∧ ¬P j (oldSlot a) ∣ N ∧
            (N : ℝ) ^ ρ ≤ (P j (oldSlot a) : ℝ)
          simpa only [P, primeSlots_old] using hb j hj a
      · change (P j (roughSlot k a)).Prime ∧ ¬P j (roughSlot k a) ∣ N ∧
          (N : ℝ) ^ ρ ≤ (P j (roughSlot k a) : ℝ)
        refine ⟨by simpa only [P, primeSlots_rough] using hq j hj a, ?_, ?_⟩
        · simp only [P, primeSlots_rough]
          exact fun hd => ((hrow j hj).2.1 a).2 (hd.trans (dvd_mul_left _ _))
        · rw [← hpow]
          exact (Real.rpow_le_rpow_left_iff hgt).mpr ((hrow j hj).2.2.2.2.1 a).1
    intro i
    exact ⟨(hiP i).1, (hiP i).2.1, (hiP i).2.2,
      (hpow i).symm ▸ (Real.rpow_lt_rpow_left_iff hgt).mpr (hmesh i).2⟩
  have h := hmass n hn N hN (crossing.image P)
    (fun _ hP => by obtain ⟨j, hj, rfl⟩ := mem_image.mp hP; exact hbox j (mem_filter.mp hj).1)
    (fun _ hP => by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hP
      obtain ⟨hj, hc⟩ := mem_filter.mp hj
      exact outside_inner_has_wall hs ht (hm j hj) (hrow j hj).2.2 hc)
  rw [sum_image (fun _ hj _ hl he => hinj (mem_filter.mp hj).1 (mem_filter.mp hl).1 he)] at h
  simpa only [P, primeSlots_prod] using h

end
end ImbalancedChen.P2EnhancedSingletonAffineGate

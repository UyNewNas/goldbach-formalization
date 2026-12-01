import ImbalancedChen.RoughSquareException
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.ModEq
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Frozen analytic appendix, ana:clean-set / M-001. The same alpha
carrier, unit conditions and complex conjugation are retained. The
first coordinate is a positive multiple; the second is in a single
class modulo ell*p. Pay the harmonic unit separately from p^-2. -/
namespace ImbalancedChen.Part3
noncomputable section
open Classical Finset
open scoped BigOperators

private theorem residue_class_card_le (S : Finset ℕ) (M n k : ℕ)
    (hS : S ⊆ Icc 1 M) :
    ((S.filter (fun m => Nat.ModEq k n m)).card:ℝ)≤(M:ℝ)/(k:ℝ)+1 := by
  let F := S.filter (fun m => Nat.ModEq k n m)
  have hcard : F.card≤M/k+1 := by
    calc
      _ ≤ (range (M/k+1)).card := by
        apply card_le_card_of_injOn (fun m : ℕ => m/k)
        · intro m hm
          exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
            (mem_Icc.mp (hS (mem_filter.mp hm).1)).2))
        · intro m hm v hv he
          have hm' : m%k=n%k := (mem_filter.mp hm).2.symm
          have hv' : v%k=n%k := (mem_filter.mp hv).2.symm
          change m/k=v/k at he
          calc
            m=m%k+k*(m/k) := (Nat.mod_add_div m k).symm
            _=v%k+k*(v/k) := by rw [hm',hv',he]
            _=v := Nat.mod_add_div v k
      _ = _ := card_range _
  exact (show (F.card:ℝ)≤((M/k:ℕ):ℝ)+1 by exact_mod_cast hcard).trans
    (by linarith only [Nat.cast_div_le (m:=M) (n:=k) (α:=ℝ)])

private theorem fixed_prime_count (S : Finset ℕ) (M ell r s : ℕ)
    (hS : S⊆Icc 1 M) {p : ℕ} (hp : p.Prime) :
    (∑ n∈S,∑ m∈S,if Nat.ModEq ell n m ∧ Nat.Coprime n (ell*r) ∧
      Nat.Coprime m (ell*s) ∧ p∣n ∧ p∣m then (1:ℝ) else 0)≤
      ((M:ℝ)/(p:ℝ))*((M:ℝ)/((ell:ℝ)*(p:ℝ))+1) := by
  let F := S.filter (fun n => p∣n)
  have hF : (F.card:ℝ)≤(M:ℝ)/(p:ℝ) := by
    have hsub : F⊆positiveMultiplesUpTo M p := by
      intro n hn
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hS (mem_filter.mp hn).1)
      exact mem_positiveMultiplesUpTo.mpr ⟨h₁,h₂,(mem_filter.mp hn).2⟩
    exact (show (F.card:ℝ)≤((positiveMultiplesUpTo M p).card:ℝ) by
      exact_mod_cast card_le_card hsub).trans (positiveMultiplesUpTo_card_cast_le M hp.pos)
  have hrow (n : ℕ) (hn : n∈S) :
      (∑ m∈S,if Nat.ModEq ell n m ∧ Nat.Coprime n (ell*r) ∧
        Nat.Coprime m (ell*s) ∧ p∣n ∧ p∣m then (1:ℝ) else 0)≤
      if p∣n then (M:ℝ)/((ell:ℝ)*(p:ℝ))+1 else 0 := by
    by_cases hpn : p∣n
    · rw [if_pos hpn]
      calc
        _ ≤ ∑ m∈S,if Nat.ModEq (ell*p) n m then (1:ℝ) else 0 := by
          apply sum_le_sum
          intro m hm
          by_cases h : Nat.ModEq ell n m ∧ Nat.Coprime n (ell*r) ∧
            Nat.Coprime m (ell*s) ∧ p∣n ∧ p∣m
          · obtain ⟨he,hnc,hmc,hnp,hmp⟩ := h
            have hcop : p.Coprime ell := (hnc.of_dvd_left hnp).of_dvd_right (dvd_mul_right _ _)
            have hpmod : Nat.ModEq p n m := hnp.modEq_zero_nat.trans hmp.modEq_zero_nat.symm
            have hlcm := Nat.mod_lcm he hpmod
            rw [hcop.symm.lcm_eq_mul] at hlcm
            rw [if_pos (show Nat.ModEq ell n m ∧ Nat.Coprime n (ell*r) ∧ Nat.Coprime m (ell*s) ∧ p∣n ∧ p∣m from ⟨he,hnc,hmc,hnp,hmp⟩),if_pos hlcm]
          · rw [if_neg h]; split_ifs <;> norm_num
        _ = ((S.filter (fun m => Nat.ModEq (ell*p) n m)).card:ℝ) := by
          rw [←sum_filter]; simp
        _ ≤ _ := by simpa only [Nat.cast_mul] using residue_class_card_le S M n (ell*p) hS
    · rw [if_neg hpn]
      apply le_of_eq
      exact sum_eq_zero (fun m _ => if_neg (fun h => hpn h.2.2.2.1))
  calc
    _ ≤ ∑ n∈S,if p∣n then (M:ℝ)/((ell:ℝ)*(p:ℝ))+1 else 0 := sum_le_sum hrow
    _ = (F.card:ℝ)*((M:ℝ)/((ell:ℝ)*(p:ℝ))+1) := by
      rw [←sum_filter]; simp [F]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hF (by positivity)

/-- Complete weighted alpha common-prime deletion, including an arbitrary
further mask for disjoint cleaning, on the positive finite source. -/
theorem principal_alpha_common_pair_bound (S : Finset ℕ) (M ell r s L : ℕ)
    (hS : S⊆Icc 1 M) (hM : 1≤M) (hL : 2≤L)
    (alpha : ℕ→ℂ) (ha : ∀ n∈S,‖alpha n‖≤1) (keep : ℕ→ℕ→Prop) :
    ‖∑ n∈S,∑ m∈S,if Nat.ModEq ell n m ∧ Nat.Coprime n (ell*r) ∧
      Nat.Coprime m (ell*s) ∧ (∃ p : ℕ, p.Prime ∧ L≤p ∧ p∣n ∧ p∣m) ∧ keep n m
      then alpha n*star (alpha m) else 0‖≤
      (M:ℝ)*((M:ℝ)/((ell:ℝ)*((L:ℝ)-1))+(1+Real.log (M:ℝ))) := by
  let P := roughSquarePrimeCarrier M L
  let G := fun (p n m : ℕ) => if Nat.ModEq ell n m ∧ Nat.Coprime n (ell*r) ∧
    Nat.Coprime m (ell*s) ∧ p∣n ∧ p∣m then (1:ℝ) else 0
  have hterm (n m : ℕ) (hn : n∈S) (hm : m∈S) :
      ‖if Nat.ModEq ell n m ∧ Nat.Coprime n (ell*r) ∧ Nat.Coprime m (ell*s) ∧
        (∃ p : ℕ, p.Prime ∧ L≤p ∧ p∣n ∧ p∣m) ∧ keep n m
        then alpha n*star (alpha m) else 0‖≤∑ p∈P,G p n m := by
    by_cases h : Nat.ModEq ell n m ∧ Nat.Coprime n (ell*r) ∧ Nat.Coprime m (ell*s) ∧
        (∃ p : ℕ, p.Prime ∧ L≤p ∧ p∣n ∧ p∣m) ∧ keep n m
    · rw [if_pos h,norm_mul,norm_star]
      obtain ⟨he,hnc,hmc,⟨p,hp,hLp,hpn,hpm⟩,_⟩ := h
      have hpM := (Nat.le_of_dvd (mem_Icc.mp (hS hn)).1 hpn).trans
        (mem_Icc.mp (hS hn)).2
      have hpP : p∈P := mem_filter.mpr ⟨mem_Icc.mpr ⟨hLp,hpM⟩,hp⟩
      have hsingle := single_le_sum (f:=fun p=>G p n m) (fun p _=>by dsimp [G]; split_ifs <;> norm_num) hpP
      have hG : G p n m=1 := if_pos ⟨he,hnc,hmc,hpn,hpm⟩
      rw [hG] at hsingle
      exact (show ‖alpha n‖*‖alpha m‖≤1 by
        simpa using mul_le_mul (ha n hn) (ha m hm) (norm_nonneg _) zero_le_one).trans hsingle
    · rw [if_neg h,norm_zero]
      exact sum_nonneg (fun p _=>by dsimp [G]; split_ifs <;> norm_num)
  have hsum2 : (∑ p∈P,1/(p:ℝ)^2)≤1/((L:ℝ)-1) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _=>by positivity)).trans
      (reciprocalSquare_Icc_tail_le M hL)
  have hsum1 : (∑ p∈P,1/(p:ℝ))≤1+Real.log (M:ℝ) := by
    have hsub : P⊆Icc 1 M := by
      intro p hp
      exact mem_Icc.mpr ⟨by have hh := (mem_Icc.mp (mem_filter.mp hp).1).1; omega,
        (mem_Icc.mp (mem_filter.mp hp).1).2⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _=>by positivity)).trans ?_
    have hH : (∑ p∈Icc 1 M,1/(p:ℝ))=(harmonic M:ℝ) := by
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
    rw [hH]
    exact harmonic_le_one_add_log M
  calc
    _ ≤ ∑ n∈S,∑ m∈S,∑ p∈P,G p n m := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun n hn=>?_ )
      exact (norm_sum_le _ _).trans (sum_le_sum fun m hm=>hterm n m hn hm)
    _ = ∑ p∈P,∑ n∈S,∑ m∈S,G p n m := by
      calc
        _ = ∑ n∈S,∑ p∈P,∑ m∈S,G p n m := sum_congr rfl (fun n _=>sum_comm)
        _ = _ := sum_comm
    _ ≤ ∑ p∈P,((M:ℝ)/(p:ℝ))*((M:ℝ)/((ell:ℝ)*(p:ℝ))+1) :=
      sum_le_sum (fun p hp=>fixed_prime_count S M ell r s hS (mem_filter.mp hp).2)
    _ = (M:ℝ)*((M:ℝ)/(ell:ℝ)*(∑ p∈P,1/(p:ℝ)^2)+(∑ p∈P,1/(p:ℝ))) := by
      calc
        _ = ∑ p∈P,(M:ℝ)*((M:ℝ)/(ell:ℝ)*(1/(p:ℝ)^2)+1/(p:ℝ)) := by
          apply sum_congr rfl
          intro p _
          simp only [div_eq_mul_inv,mul_inv_rev,pow_two]
          ring
        _ = _ := by rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hsum2 (show 0≤(M:ℝ)/(ell:ℝ) by positivity)
      have h' := mul_le_mul_of_nonneg_left (add_le_add h hsum1) (show 0≤(M:ℝ) by positivity)
      refine h'.trans ?_
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring_nf
      exact le_rfl

end
end ImbalancedChen.Part3

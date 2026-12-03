import ImbalancedChen.Part3OriginalRegularGaussianOffDiagonal

/-! The exact complete Gaussian geometric energy of the original positive
same-cusp packet. The coefficient bound supplies absolute convergence of each
fixed pair by testing the original two-row estimate on two singleton rows. -/
noncomputable section

namespace ImbalancedChen.Part3.OriginalInfinitySwitchedGeometry20261113

def argument (m n k : ℕ+) : ℝ :=
  4 * Real.pi * Real.sqrt ((m.val : ℝ) * (n.val : ℝ)) / (k.val : ℝ)

end ImbalancedChen.Part3.OriginalInfinitySwitchedGeometry20261113

namespace ImbalancedChen.Part3.OriginalSameInfinityScalarGeometry20261113

open OriginalInfinitySwitchedGeometry20261113 (argument)
open OriginalSmoothPoissonTail (kloosterman)

local instance (k : ℕ+) : NeZero k.val := ⟨k.property.ne'⟩

def term (Φ : ℝ → ℂ) (q m n k : ℕ+) : ℂ :=
  if q.val ∣ k.val then (kloosterman k.val (m.val : ℤ) (n.val : ℤ) / (k.val : ℂ)) *
    Φ (argument m n k) else 0

end ImbalancedChen.Part3.OriginalSameInfinityScalarGeometry20261113

namespace ImbalancedChen.Part3.OriginalHolomorphicInfinityGram20261113

open Finset Complex
open scoped ComplexConjugate

def packet (M : ℕ) (a : ℕ → ℂ) (F : ℕ → ℕ → ℂ) : ℂ :=
  ∑ i ∈ range (M+1), ∑ k ∈ range (M+1), conj (a (M+i)) * a (M+k) * F (M+i) (M+k)

end ImbalancedChen.Part3.OriginalHolomorphicInfinityGram20261113

namespace ImbalancedChen.Part3.OriginalRegularCompactGram20261113

open Finset Complex Real
open scoped ComplexConjugate
open OriginalSameInfinityScalarGeometry20261113 (term)
open OriginalHolomorphicInfinityGram20261113 (packet)
open OriginalRegularPreKuznetsovAverage20261113 (gaussianOrbit)
open OriginalRegularGaussianOffDiagonal20261113 (entry gaussian_off_diagonal)
open OriginalRegularGaussianForms20261113 (numerator)
open OriginalHolomorphicPhysicalCosine20261113 (form scale)

def mark (m : ℕ) : ℕ+ := ⟨max 1 m, by omega⟩

theorem mark_of_pos {m : ℕ} (hm : 0 < m) : (mark m).val = m := max_eq_right hm

private def multiple (N : ℕ) [NeZero N] (l : ℕ) : ℕ+ :=
  ⟨N*(l+1), Nat.mul_pos (NeZero.pos N) (by omega)⟩

private theorem multiple_injective (N : ℕ) [NeZero N] : Function.Injective (multiple N) := by
  intro i j h
  have eq : N*(i+1)=N*(j+1) := congrArg (fun v : ℕ+ => (v:ℕ)) h
  have := Nat.eq_of_mul_eq_mul_left (NeZero.pos N) eq
  omega

local instance (q : ℕ+) : NeZero q.val := ⟨q.property.ne'⟩

private theorem positive_pair (q : ℕ+) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (K : ℝ) (l : ℕ) :
    term (gaussianOrbit K) q (mark m) (mark n) (multiple q.val l) =
      OriginalSmoothPoissonTail.kloosterman (q.val * (l+1)) (m:ℤ) (n:ℤ) /
        ((q.val * (l+1):ℕ):ℂ) *
        gaussianOrbit K (OriginalHolomorphicPhysicalCosine20261113.argument (q.val*(l+1)) m n) := by
  have cd : q.val ∣ q.val*(l+1) := dvd_mul_right _ _
  have ct : (multiple q.val l).val = q.val*(l+1) := rfl
  simp only [term,ct,if_pos cd,mark_of_pos hm,mark_of_pos hn,
    OriginalInfinitySwitchedGeometry20261113.argument,OriginalHolomorphicPhysicalCosine20261113.argument,
    scale,Real.sqrt_mul (Nat.cast_nonneg m)]
  congr 1
  ring_nf

private theorem block_eq (q : ℕ+) {M : ℕ} (hM : 0 < M) (a : ℕ → ℂ) (K : ℝ) (l : ℕ) :
    entry M q.val K (fun n => star (a n)) a l =
      packet M a (fun m n => term (gaussianOrbit K) q (mark m) (mark n) (multiple q.val l)) := by
  simp only [entry,numerator,form,packet,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [positive_pair q (by omega : 0 < M+i) (by omega : 0 < M+j)]
  simp only [← Complex.star_def]
  ring_nf

private def singletonRow (m : ℕ) (n : ℕ) : ℂ := if n = m then 1 else 0

private theorem singleton_entry (q : ℕ+) {M : ℕ} (hM : 0 < M) {i j : ℕ}
    (hi : i ∈ range (M+1)) (hj : j ∈ range (M+1)) (K : ℝ) (l : ℕ) :
    entry M q.val K (singletonRow (M+i)) (singletonRow (M+j)) l =
      term (gaussianOrbit K) q (mark (M+i)) (mark (M+j)) (multiple q.val l) := by
  dsimp only [entry,numerator,form]
  rw [positive_pair q (by omega : 0 < M+i) (by omega : 0 < M+j)]
  rw [sum_eq_single i]
  · rw [sum_eq_single j]
    · simp [singletonRow]
      ring_nf
    · intro k _ hne
      simp [singletonRow, hne]
    · exact fun h => (h hj).elim
  · intro k _ hne
    simp [singletonRow,hne]
  · exact fun h => (h hi).elim

theorem full_rows_ge_two {K : ℝ} (hK : 2 ≤ K) (q : ℕ+) {M : ℕ} (hM : 0 < M)
    (a : ℕ → ℂ) :
    HasSum (entry M q.val K (fun n => star (a n)) a)
      (packet M a (fun m n => ∑' c, term (gaussianOrbit K) q (mark m) (mark n) c)) := by
  let f := fun i j c => term (gaussianOrbit K) q (mark (M+i)) (mark (M+j)) c
  have H (i j : ℕ) (hi : i ∈ range (M+1)) (hj : j ∈ range (M+1)) :
      HasSum (fun l => f i j (multiple q.val l)) (∑' c, f i j c) := by
    have support : Function.support (f i j) ⊆ Set.range (multiple q.val) := by
      intro c hc
      by_cases d : q.val ∣ c.val
      · obtain ⟨v,hv⟩ := d
        cases v with
        | zero =>
            have cv : c.val = 0 := hv.trans (Nat.mul_zero _)
            exact (c.property.ne' cv).elim
        | succ l => exact ⟨l,Subtype.ext hv.symm⟩
      · exact (hc (by simp [f,term,d])).elim
    have summ := (gaussian_off_diagonal (show (0 : ℝ) < 1 by norm_num)
      M q.val hM q.property hK (singletonRow (M+i)) (singletonRow (M+j))).1.of_norm
    have row : Summable (fun l => f i j (multiple q.val l)) :=
      summ.congr (singleton_entry q hM hi hj K)
    rw [← (multiple_injective q.val).tsum_eq support]
    exact row.hasSum
  have packed := hasSum_sum (s:=range (M+1)) fun i hi => hasSum_sum (s:=range (M+1)) fun j hj =>
    (H i j hi hj).mul_left (conj (a (M+i)) * a (M+j))
  exact packed.congr_fun (fun l => by simpa only [packet,f] using block_eq q hM a K l)

end ImbalancedChen.Part3.OriginalRegularCompactGram20261113

namespace ImbalancedChen.Part3.OriginalRegularCompactEnergy20261113

open Finset Real Complex
open OriginalRegularCompactGram20261113 (mark full_rows_ge_two)
open OriginalRegularPreKuznetsovAverage20261113 (gaussianOrbit)
open OriginalSameInfinityScalarGeometry20261113 (term)
open OriginalHolomorphicInfinityGram20261113 (packet)
open OriginalRegularGaussianOffDiagonal20261113 (entry cost gaussian_off_diagonal)
open OriginalAllParameterKloosterman20261113 (dyadEnergy)
open OriginalHolomorphicShortOscillation20261113 (rowProduct)

private def tail (q : ℕ+) (M : ℕ) (a : ℕ → ℂ) (K : ℝ) :=
  packet M a (fun m n => ∑' c,term (gaussianOrbit K) q (mark m) (mark n) c)

def limitEnergy (q : ℕ+) (M : ℕ) (a : ℕ → ℂ) (K : ℝ) :=
  (π/4)*(Real.sqrt π*K^3/2)*dyadEnergy M a+(tail q M a K).re

theorem energy_bound {e K : ℝ} (he : 0 < e) (hK : 2 ≤ K) (q : ℕ+) {M : ℕ} (hM : 0 < M)
    (a : ℕ → ℂ) :
    limitEnergy q M a K ≤
      ((π*Real.sqrt π/8)*K^3+cost e*K*((M:ℝ)^(1+e)/q.val))*dyadEnergy M a := by
  have H := full_rows_ge_two hK q hM a
  have C := gaussian_off_diagonal he M q.val hM q.property hK (fun n => star (a n)) a
  have E : rowProduct M (fun n => star (a n)) a = dyadEnergy M a := by
    have a0 : 0 ≤ dyadEnergy M a := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have id : dyadEnergy M (fun n => star (a n)) = dyadEnergy M a := by simp [dyadEnergy]
    rw [rowProduct,id,←sq,sq_sqrt a0]
  obtain ⟨summ,cap⟩ := C
  rw [E] at cap
  have w : ‖tail q M a K‖ ≤ ∑' l,‖entry M q.val K (fun n => star (a n)) a l‖ := by
    rw [show tail q M a K=∑' l,entry M q.val K (fun n => star (a n)) a l from H.tsum_eq.symm]
    exact norm_tsum_le_tsum_norm summ
  have b := ((Complex.re_le_norm (tail q M a K)).trans w).trans cap
  dsimp only [limitEnergy]
  nlinarith only [b]

end ImbalancedChen.Part3.OriginalRegularCompactEnergy20261113
end

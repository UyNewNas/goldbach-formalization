import MathlibNt.AnalyticNumberTheory.LargeSieve.RankOneRectangularPrimitiveL1
import MathlibNt.AnalyticNumberTheory.LargeSieve.DyadicPrefixMaximal

/-! Sharp row-dependent prime-product intervals: exact dyadic prefix
decomposition with one left block and one right block per index at a
fixed depth. This is a direct two-variable large-sieve estimate, not
a replacement by a one-variable prime source. -/
namespace ImbalancedChen.P3BRowPrefixPrimitiveLS
noncomputable section
open Classical Finset AnalyticNumberTheory.LargeSieve
open scoped BigOperators
set_option maxHeartbeats 1500000

def row (a b : ℤ → ℂ) (Ma Mb : ℤ) (Na : ℕ) (Y : ℤ → ℕ)
    {d : ℕ} (χ : PrimitiveCharacter d) : ℂ :=
  ∑ m ∈ Icc (Ma+1) (Ma+Na), a m * χ.1 (m:ZMod d) *
    ∑ n ∈ Ioc 0 (Y m), b (Mb+n) * χ.1 ((Mb+n:ℤ):ZMod d)

def rowMean (a b : ℤ → ℂ) (Ma Mb : ℤ) (Na : ℕ) (Y : ℤ → ℕ)
    (S : Finset ℕ) : ℝ :=
  ∑ d ∈ S, ((d:ℝ)/d.totient) *
    ∑ χ : PrimitiveCharacter d, ‖row a b Ma Mb Na Y χ‖

def energy (a : ℤ → ℂ) (M : ℤ) (L : ℕ) : ℝ :=
  ∑ n ∈ Icc (M+1) (M+L), ‖a n‖^2

private def leftBlock (a : ℤ → ℂ) (Y : ℤ→ℕ) (k j : ℕ) (m : ℤ) : ℂ :=
  if (Y m/2^k)%2=1 ∧ j=2*(Y m/2^(k+1)) then a m else 0

private def rightBlock (b : ℤ → ℂ) (Mb : ℤ) (k j : ℕ) (n : ℤ) : ℂ :=
  if Mb+(j*2^k:ℕ)<n ∧ n ≤ Mb+((j+1)*2^k:ℕ) then b n else 0

private theorem chosenEnd_le {y Nb k : ℕ} (hy : y ≤ Nb) (hbit : (y/2^k)%2=1) :
    (2*(y/2^(k+1))+1)*2^k ≤ Nb := by
  have h := div_mod_two_eq y k
  rw [hbit] at h
  rw [←h]
  exact (Nat.div_mul_le_self _ _).trans hy

private theorem prefix_eq_blocks (b : ℤ→ℂ) (Mb : ℤ) (Nb y : ℕ)
    (hy : y ≤ Nb) {d : ℕ} (χ : PrimitiveCharacter d) :
    (∑ n ∈ Ioc 0 y, b (Mb+n)*χ.1 ((Mb+n:ℤ):ZMod d)) =
      ∑ k ∈ range (Nat.log2 Nb+1), ∑ j ∈ range (Nb+1),
        if (y/2^k)%2=1 ∧ j=2*(y/2^(k+1)) then
          ∑ n ∈ Icc (Mb+1) (Mb+Nb), rightBlock b Mb k j n*χ.1 (n:ZMod d)
        else 0 := by
  rw [decomp_eq y Nb hy, sum_filter]
  apply sum_congr rfl
  intro k hk
  by_cases hbit : (y/2^k)%2=1
  · rw [if_pos hbit]
    let j := 2*(y/2^(k+1))
    have hj : j ∈ range (Nb+1) := mem_range.mpr (decomp_j_lt y Nb k hy)
    rw [sum_eq_single_of_mem j hj]
    · simp only [hbit,true_and,show j=2*(y/2^(k+1)) from rfl,if_true]
      have hend : (j+1)*2^k ≤ Nb := chosenEnd_le hy hbit
      change (∑ n ∈ Ioc (j*2^k) (j*2^k+2^k),
        b (Mb+n)*χ.1 ((Mb+n:ℤ):ZMod d)) = _
      rw [show j*2^k+2^k=(j+1)*2^k by ring,
        sum_Ioc_nat_eq_sum_Icc_int Mb (j*2^k) ((j+1)*2^k) (fun n => b n*χ.1 (n:ZMod d))]
      change _ = ∑ n ∈ Icc (Mb+1) (Mb+Nb), rightBlock b Mb k j n*χ.1 (n:ZMod d)
      symm
      simp only [rightBlock,ite_mul,zero_mul,←sum_filter]
      congr 1
      ext n
      simp only [mem_filter,mem_Icc]
      have hj0 : (0:ℤ) ≤ (j*2^k:ℕ) := by positivity
      have hjend : (((j+1)*2^k:ℕ):ℤ) ≤ Nb := by exact_mod_cast hend
      omega
    · intro j' hj' hne
      have hne' : j'≠2*(y/2^(k+1)) := hne
      simp [hne']
  · rw [if_neg hbit]
    exact (sum_eq_zero fun j _ => if_neg (fun hh => hbit hh.1)).symm

private theorem row_eq_blocks (a b : ℤ→ℂ) (Ma Mb : ℤ) (Na Nb : ℕ)
    (Y : ℤ→ℕ) (hY : ∀ m ∈ Icc (Ma+1) (Ma+Na), Y m ≤ Nb)
    {d : ℕ} (χ : PrimitiveCharacter d) :
    row a b Ma Mb Na Y χ =
      ∑ k ∈ range (Nat.log2 Nb+1), ∑ j ∈ range (Nb+1),
        (∑ m ∈ Icc (Ma+1) (Ma+Na),leftBlock a Y k j m*χ.1 (m:ZMod d)) *
        (∑ n ∈ Icc (Mb+1) (Mb+Nb),rightBlock b Mb k j n*χ.1 (n:ZMod d)) := by
  unfold row
  calc
    _ = ∑ m ∈ Icc (Ma+1) (Ma+Na), a m*χ.1 (m:ZMod d)*
        (∑ k ∈ range (Nat.log2 Nb+1), ∑ j ∈ range (Nb+1),
          if (Y m/2^k)%2=1 ∧ j=2*(Y m/2^(k+1)) then
            ∑ n ∈ Icc (Mb+1) (Mb+Nb),rightBlock b Mb k j n*χ.1 (n:ZMod d)
          else 0) := by
      apply sum_congr rfl
      intro m hm
      rw [prefix_eq_blocks b Mb Nb (Y m) (hY m hm) χ]
    _ = _ := by
      conv_lhs => simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      rw [sum_mul]
      apply sum_congr rfl
      intro m hm
      unfold leftBlock
      split_ifs <;> simp

private theorem leftEnergy_le (a : ℤ→ℂ) (Ma : ℤ) (Na Nb k : ℕ) (Y : ℤ→ℕ) :
    ∑ j ∈ range (Nb+1), energy (leftBlock a Y k j) Ma Na ≤ energy a Ma Na := by
  unfold energy
  rw [sum_comm]
  apply sum_le_sum
  intro m hm
  by_cases hb : (Y m/2^k)%2=1 ∧ 2*(Y m/2^(k+1)) ∈ range (Nb+1)
  · let j := 2*(Y m/2^(k+1))
    rw [sum_eq_single_of_mem j hb.2]
    · simp [leftBlock,j,hb.1]
    · intro j' hj' hn
      have hn' : j'≠2*(Y m/2^(k+1)) := hn
      simp [leftBlock,hn']
  · have hzero : ∀ j ∈ range (Nb+1), leftBlock a Y k j m=0 := by
      intro j hj
      unfold leftBlock
      rw [if_neg]
      rintro ⟨hbit,rfl⟩
      exact hb ⟨hbit,hj⟩
    rw [sum_eq_zero]
    · positivity
    · intro j hj
      simp [hzero j hj]

private theorem rightEnergy_le (b : ℤ→ℂ) (Mb : ℤ) (Nb k : ℕ) :
    ∑ j ∈ range (Nb+1), energy (rightBlock b Mb k j) Mb Nb ≤ energy b Mb Nb := by
  unfold energy
  rw [sum_comm]
  apply sum_le_sum
  intro n hn
  let P : ℕ→Prop := fun j => Mb+(j*2^k:ℕ)<n ∧ n ≤ Mb+((j+1)*2^k:ℕ)
  have hu : ∀ j l : ℕ, P j → P l → j=l := by
    intro j l hj hl
    by_contra hne
    have hcross {j l : ℕ} (hjl : j<l) (hj : P j) (hl : P l) : False := by
      have hmul : (j+1)*2^k ≤ l*2^k := Nat.mul_le_mul_right _ hjl
      have hmulZ : (((j+1)*2^k:ℕ):ℤ) ≤ (l*2^k:ℕ) := by exact_mod_cast hmul
      exact (not_lt_of_ge (hj.2.trans (add_le_add_right hmulZ _))) hl.1
    rcases lt_or_gt_of_ne hne with h|h
    · exact hcross h hj hl
    · exact hcross h hl hj
  by_cases hex : ∃ j ∈ range (Nb+1), P j
  · obtain ⟨j,hj,hPj⟩ := hex
    rw [sum_eq_single_of_mem j hj]
    · have h := hPj
      change ‖if P j then b n else 0‖^2 ≤ ‖b n‖^2
      simp [h]
    · intro l hl hne
      have hnP : ¬P l := fun h => hne (hu l j h hPj)
      change ‖if P l then b n else 0‖^2=0
      simp [hnP]
  · have hzero : ∀ j ∈ range (Nb+1), rightBlock b Mb k j n=0 := by
      intro j hj
      change (if P j then b n else 0)=0
      rw [if_neg (fun h=>hex ⟨j,hj,h⟩)]
    rw [sum_eq_zero (fun j hj=>by simp [hzero j hj])]
    positivity

/-- Every fixed dyadic depth is paid by Cauchy--Schwarz across its
disjoint masked left and right blocks. No count of rows or rectangles
multiplies the primitive large sieve. -/
private theorem depthMean_le (a b : ℤ→ℂ) (Ma Mb : ℤ) (Na Nb Q k : ℕ)
    (Y : ℤ→ℕ) (hQ : 0<Q) (S : Finset ℕ) (hS : S ⊆ Icc 1 Q) :
    ∑ j ∈ range (Nb+1),
        rankOneRectangularWeightedPrimitiveMean
          (leftBlock a Y k j) (rightBlock b Mb k j) Ma Mb Na Nb S ≤ Real.sqrt (largeSieveBound Na (1/(Q:ℝ)^2)*energy a Ma Na) *
      Real.sqrt (largeSieveBound Nb (1/(Q:ℝ)^2)*energy b Mb Nb) := by
  let A := largeSieveBound Na (1/(Q:ℝ)^2)
  let B := largeSieveBound Nb (1/(Q:ℝ)^2)
  let E (j : ℕ) := A*energy (leftBlock a Y k j) Ma Na
  let F (j : ℕ) := B*energy (rightBlock b Mb k j) Mb Nb
  have hA : 0 ≤ A := by dsimp [A,largeSieveBound]; positivity
  have hB : 0 ≤ B := by dsimp [B,largeSieveBound]; positivity
  have he (j : ℕ) : 0 ≤ E j := by dsimp [E,energy]; positivity
  have hf (j : ℕ) : 0 ≤ F j := by dsimp [F,energy]; positivity
  have hsumE : ∑ j ∈ range (Nb+1), E j ≤ A*energy a Ma Na := by
    dsimp only [E]
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (leftEnergy_le a Ma Na Nb k Y) hA
  have hsumF : ∑ j ∈ range (Nb+1), F j ≤ B*energy b Mb Nb := by
    dsimp only [F]
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (rightEnergy_le b Mb Nb k) hB
  calc
    _ ≤ ∑ j ∈ range (Nb+1), Real.sqrt (E j)*Real.sqrt (F j) := by
      apply sum_le_sum
      intro j hj
      exact rankOneRectangularWeightedPrimitiveMean_le _ _ _ _ _ _ Q hQ S hS
    _ ≤ Real.sqrt (∑ j ∈ range (Nb+1), E j)*Real.sqrt (∑ j ∈ range (Nb+1), F j) := by
      apply (sq_le_sq₀ (sum_nonneg (fun j _=>by positivity)) (by positivity)).mp
      rw [mul_pow,Real.sq_sqrt (sum_nonneg (fun j _=>he j)),Real.sq_sqrt (sum_nonneg (fun j _=>hf j))]
      have h := sum_mul_sq_le_sq_mul_sq (range (Nb+1)) (fun j=>Real.sqrt (E j)) (fun j=>Real.sqrt (F j))
      simp only [Real.sq_sqrt (he _),Real.sq_sqrt (hf _)] at h
      exact h
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hsumE) (Real.sqrt_le_sqrt hsumF)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Unconditional primitive large-sieve L1 for a sharp row-dependent
prefix. Its sole loss over a rank-one rectangle is log2(Nb)+1. -/
theorem rowMean_le (a b : ℤ→ℂ) (Ma Mb : ℤ) (Na Nb Q : ℕ)
    (Y : ℤ→ℕ) (hY : ∀ m ∈ Icc (Ma+1) (Ma+Na), Y m ≤ Nb)
    (hQ : 0<Q) (S : Finset ℕ) (hS : S ⊆ Icc 1 Q) :
    rowMean a b Ma Mb Na Y S ≤ ((Nat.log2 Nb+1:ℕ):ℝ) *
      (Real.sqrt (largeSieveBound Na (1/(Q:ℝ)^2)*energy a Ma Na) *
       Real.sqrt (largeSieveBound Nb (1/(Q:ℝ)^2)*energy b Mb Nb)) := by
  unfold rowMean
  calc
    _ ≤ ∑ d ∈ S, ((d:ℝ)/d.totient) * ∑ χ : PrimitiveCharacter d,
      ∑ k ∈ range (Nat.log2 Nb+1), ∑ j ∈ range (Nb+1),
        ‖∑ m ∈ Icc (Ma+1) (Ma+Na),leftBlock a Y k j m*χ.1 (m:ZMod d)‖ *
        ‖∑ n ∈ Icc (Mb+1) (Mb+Nb),rightBlock b Mb k j n*χ.1 (n:ZMod d)‖ := by
      apply sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro χ hχ
      rw [row_eq_blocks a b Ma Mb Na Nb Y hY χ]
      refine (norm_sum_le _ _).trans ?_
      apply sum_le_sum
      intro k hk
      simpa only [norm_mul] using norm_sum_le (range (Nb+1)) (fun j=>
        (∑ m ∈ Icc (Ma+1) (Ma+Na),leftBlock a Y k j m*χ.1 (m:ZMod d))*
        (∑ n ∈ Icc (Mb+1) (Mb+Nb),rightBlock b Mb k j n*χ.1 (n:ZMod d)))
    _ = ∑ k ∈ range (Nat.log2 Nb+1), ∑ j ∈ range (Nb+1),
      rankOneRectangularWeightedPrimitiveMean (leftBlock a Y k j)
        (rightBlock b Mb k j) Ma Mb Na Nb S := by
      unfold rankOneRectangularWeightedPrimitiveMean
      simp only [mul_sum]
      let F (d : ℕ) (χ : PrimitiveCharacter d) (k j : ℕ) :=
        ((d:ℝ)/d.totient) *
          (‖∑ m ∈ Icc (Ma+1) (Ma+Na),leftBlock a Y k j m*χ.1 (m:ZMod d)‖ *
           ‖∑ n ∈ Icc (Mb+1) (Mb+Nb),rightBlock b Mb k j n*χ.1 (n:ZMod d)‖)
      change (∑ d ∈ S, ∑ χ : PrimitiveCharacter d, ∑ k ∈ range (Nat.log2 Nb+1),
        ∑ j ∈ range (Nb+1), F d χ k j) =
        ∑ k ∈ range (Nat.log2 Nb+1), ∑ j ∈ range (Nb+1),
        ∑ d ∈ S, ∑ χ : PrimitiveCharacter d, F d χ k j
      calc
        _ = ∑ d ∈ S, ∑ k ∈ range (Nat.log2 Nb+1), ∑ χ : PrimitiveCharacter d,
            ∑ j ∈ range (Nb+1), F d χ k j := by
          apply sum_congr rfl
          intro d _
          rw [sum_comm]
        _ = ∑ k ∈ range (Nat.log2 Nb+1), ∑ d ∈ S, ∑ χ : PrimitiveCharacter d,
            ∑ j ∈ range (Nb+1), F d χ k j := sum_comm
        _ = ∑ k ∈ range (Nat.log2 Nb+1), ∑ d ∈ S, ∑ j ∈ range (Nb+1),
            ∑ χ : PrimitiveCharacter d, F d χ k j := by
          apply sum_congr rfl
          intro k _
          apply sum_congr rfl
          intro d _
          rw [sum_comm]
        _ = _ := by
          apply sum_congr rfl
          intro k _
          rw [sum_comm]
    _ ≤ ∑ _k ∈ range (Nat.log2 Nb+1),
      Real.sqrt (largeSieveBound Na (1/(Q:ℝ)^2)*energy a Ma Na) *
      Real.sqrt (largeSieveBound Nb (1/(Q:ℝ)^2)*energy b Mb Nb) :=
      sum_le_sum fun k _=>depthMean_le a b Ma Mb Na Nb Q k Y hQ S hS
    _ = _ := by simp

end
end ImbalancedChen.P3BRowPrefixPrimitiveLS

import ImbalancedChen.Part3ActualYoungCuspCoefficients

/-! Young's original finite matrix on the initial half-plane, with the
literal primitive character oldforms as the left-hand vector. -/
namespace ImbalancedChen.Part3.ActualYoungCriticalD20261110

noncomputable section
open Matrix UpperHalfPlane
open scoped BigOperators UpperHalfPlane
open ActualCuspDenominatorClasses20261110 ActualYoungCuspCoefficients20261110
open ActualYoungDilationInverse20261110 OriginalCharacterPairDilation20261102s
local notation "Div" => ActualYoungDilationInverse20261110.Div

def dilation {L : ℕ} (hL : 0 < L) (b : Div L) : ℕ+ :=
  ⟨b.1,Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp b.2).1 hL⟩

theorem level_at_dilation {q L : ℕ} (b : Div L) : q^2*b.1 ∣ q^2*L :=
  Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp b.2).1

def lifted {q L : ℕ} (hq : 0 < q) (hL : 0 < L) (j : Div L) : Div (q^2*L) := by
  refine ⟨q*j.1,Nat.mem_divisors.mpr ⟨?_,mul_ne_zero (pow_ne_zero _ hq.ne') hL.ne'⟩⟩
  obtain ⟨k,hk⟩ := (Nat.mem_divisors.mp j.2).1
  refine ⟨q*k,?_⟩
  calc
    q ^ 2 * L = q ^ 2 * (j.1 * k) := congrArg (q ^ 2 * ·) hk
    _ = _ := by ring

@[simp] theorem lifted_val {q L : ℕ} (hq : 0 < q) (hL : 0 < L) (j : Div L) :
    (lifted hq hL j).1 = q*j.1 := rfl

private theorem lifted_supported {q L : ℕ} (hq : 0 < q) (hL : 0 < L) (j : Div L) :
    q ∣ band (q^2*L) (lifted hq hL j).1 := by
  obtain ⟨k,hk⟩ := (Nat.mem_divisors.mp j.2).1
  have hj := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp j.2).1 hL
  have H : q^2*L = (q*j.1)*(q*k) := by
    calc
      _ = q ^ 2 * (j.1 * k) := congrArg (q ^ 2 * ·) hk
      _ = _ := by ring
  rw [band,lifted_val,H,Nat.mul_div_cancel_left _ (Nat.mul_pos hq hj)]
  exact Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_right _ _)

private def bandEquiv {q L : ℕ} (hq : 0 < q) (hL : 0 < L) :
    Div L ≃ {f : Div (q^2*L) // q ∣ band (q^2*L) f.1} := by
  apply Equiv.ofBijective (fun j => ⟨lifted hq hL j,lifted_supported hq hL j⟩)
  constructor
  · intro a b he
    apply Subtype.ext
    have H := congrArg (fun f : {f : Div (q^2*L) // q ∣ band (q^2*L) f.1} => f.1.1) he
    exact Nat.eq_of_mul_eq_mul_left hq (by simpa only [lifted_val] using H)
  · rintro ⟨f,hf⟩
    obtain ⟨j,hj⟩ := hf.trans (Nat.gcd_dvd_left _ _)
    obtain ⟨k,hk⟩ := hf.trans (Nat.gcd_dvd_right _ _)
    have H := Nat.mul_div_cancel' (Nat.mem_divisors.mp f.2).1
    have H' : q^2*L = q^2*(j*k) := by
      calc
        _ = f.1*((q^2*L)/f.1) := H.symm
        _ = _ := by rw [hk,hj]; ring
    have hjL := Nat.eq_of_mul_eq_mul_left (pow_pos hq 2) H'
    refine ⟨⟨j,Nat.mem_divisors.mpr ⟨⟨k,hjL⟩,hL.ne'⟩⟩,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    simpa only [lifted_val] using hj.symm

private theorem cancel_conductor {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (s : ℂ) (a b : ℕ) : divisorKernel χ s (q*a) (q*b) = divisorKernel χ s a b := by
  simp only [divisorKernel,Nat.gcd_mul_left,Nat.mul_div_mul_left _ _ hq]

private theorem kernel_symm {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (a b : ℕ) :
    divisorKernel χ s a b = divisorKernel χ s b a := by
  simp only [divisorKernel,Nat.gcd_comm b a,mul_comm]

theorem original_oldform_matrix_system {q L : ℕ} (hq : 0 < q) (hL : 0 < L)
    (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : 1 < s.re) (z : ℍ) :
    letI : NeZero (q^2*L) := ⟨mul_ne_zero (pow_ne_zero _ hq.ne') hL.ne'⟩
    (fun b : Div L => characterLatticeOldform hq χ (dilation hL b) s z) =
      kernelMatrix χ s L *ᵥ (fun j : Div L => levelFactor (q^2*L) (q*j.1) s *
        D χ (lifted hq hL j) s z) := by
  classical
  let : NeZero (q^2*L) := ⟨mul_ne_zero (pow_ne_zero _ hq.ne') hL.ne'⟩
  funext b
  let N := q^2*L
  let S : Set (Div N) := {f | q ∣ band N f.1}
  let F : Div N → ℂ := fun f => levelFactor N f.1 s*divisorKernel χ s f.1 (q*b.1)*D χ f s z
  have hsup : Function.support F ⊆ S := by
    intro f hf
    apply kernel_conductor_support hq χ (dilation hL b) (level_at_dilation b)
      (Nat.mem_divisors.mp f.2).1 s
    intro he
    change divisorKernel χ s f.1 (q*b.1) = 0 at he
    exact hf (by simp only [F,he,mul_zero,zero_mul])
  have hpart : (∑' f : Div N,F f) = ∑ j : Div L,F (lifted hq hL j) := by
    calc
      _ = ∑' f : S,F f.1 := (tsum_subtype_eq_of_support_subset hsup).symm
      _ = ∑' j : Div L,F (lifted hq hL j) :=
        ((bandEquiv hq hL).tsum_eq (fun f => F f.1)).symm
      _ = _ := tsum_fintype _
  change characterLatticeOldform hq χ (dilation hL b) s z = _
  rw [original_oldform_eq_D_sum hq χ (dilation hL b) (level_at_dilation b) s hs z]
  change (∑' f : Div N,F f) = _
  rw [hpart]
  apply Finset.sum_congr rfl
  intro j _
  change levelFactor N (lifted hq hL j).1 s * divisorKernel χ s (lifted hq hL j).1 (q*b.1) * _ =
    divisorKernel χ s b.1 j.1 * _
  rw [lifted_val,cancel_conductor hq,kernel_symm χ s j.1 b.1]
  ring

/-- Cramer's rule applied to the same original system and its proved
nonvanishing determinant on the initial half-plane. -/
theorem original_D_eq_oldform_cramer {q L : ℕ} (hq : 0 < q) (hL : 0 < L)
    (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : 1 < s.re) (j : Div L) (z : ℍ) :
    letI : NeZero (q^2*L) := ⟨mul_ne_zero (pow_ne_zero _ hq.ne') hL.ne'⟩
    (kernelMatrix χ s L).cramer
      (fun b : Div L => characterLatticeOldform hq χ (dilation hL b) s z) j /
      ((kernelMatrix χ s L).det * levelFactor (q^2*L) (q*j.1) s) =
      D χ (lifted hq hL j) s z := by
  let : NeZero (q^2*L) := ⟨mul_ne_zero (pow_ne_zero _ hq.ne') hL.ne'⟩
  have hK := kernel_det_ne_zero χ (by linarith : 0 < s.re) L hL
  have hC : levelFactor (q^2*L) (q*j.1) s ≠ 0 := Complex.exp_ne_zero _
  rw [original_oldform_matrix_system hq hL χ s hs z, Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul]
  apply (div_eq_iff (mul_ne_zero hK hC)).mpr
  ring

end
end ImbalancedChen.Part3.ActualYoungCriticalD20261110

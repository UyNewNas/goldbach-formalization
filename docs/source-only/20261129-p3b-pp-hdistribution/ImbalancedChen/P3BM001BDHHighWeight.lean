import ImbalancedChen.P3BM001BDHCharacters
import Mathlib.NumberTheory.Harmonic.Bounds

/-! The high-conductor prefix mean in the existing supplier has weight
q/phi(q). The original filtered-BDH variance has weight 1/phi(q).
Partial summation below removes exactly the extra q, not the totient.
The analytic prefix mean itself is not asserted in this file. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators

private theorem prefix_succ (f : ℕ→ℝ) (n : ℕ) :
    (∑ q∈Icc 1 (n+1),f q)=(∑ q∈Icc 1 n,f q)+f (n+1) := by
  have h : Icc 1 (n+1)=insert (n+1) (Icc 1 n) := by
    ext q
    simp only [mem_Icc,mem_insert]
    omega
  rw [h,sum_insert (by simp)]
  ring

/-- Exact Abel summation of a linear weighted-prefix bound. The term
at 1 is retained, so the result also covers the smallest modulus. -/
private theorem weightedPrefix_to_harmonic (E : ℕ→ℝ) (H : ℕ)
    (C : ℝ) (hC : 0≤C) (hH : 0<H)
    (hp : ∀ n:ℕ, 0<n → n≤H →
      (∑ q∈Icc 1 n,(q:ℝ)*E q)≤C*(n:ℝ)) :
    (∑ q∈Icc 1 H,E q)≤C*(1+Real.log (H:ℝ)) := by
  let A := fun n : ℕ => ∑ q∈Icc 1 n,(q:ℝ)*E q
  let B := fun n : ℕ => ∑ q∈Icc 1 n,E q
  let h := fun n : ℕ => ∑ q∈Icc 1 n,1/(q:ℝ)
  have hA (n : ℕ) : A (n+1)=A n+((n+1:ℕ):ℝ)*E (n+1) :=
    prefix_succ (fun q=>(q:ℝ)*E q) n
  have hB (n : ℕ) : B (n+1)=B n+E (n+1) := prefix_succ E n
  have hh (n : ℕ) : h (n+1)=h n+1/((n+1:ℕ):ℝ) :=
    prefix_succ (fun q=>1/(q:ℝ)) n
  have haux (n : ℕ) : 0<n → n≤H → B n≤A n/(n:ℝ)+C*(h n-1) := by
    induction n with
    | zero => omega
    | succ n ih =>
      intro hn hnH
      by_cases hn0 : n=0
      · subst n
        simp [A,B,h]
      · have hnpos : 0<n := by omega
        have hnR : (0:ℝ)<n := by exact_mod_cast hnpos
        have hn1R : (0:ℝ)<(n+1:ℕ) := by exact_mod_cast Nat.succ_pos n
        have hpN : A n≤C*(n:ℝ) := hp n hnpos (by omega)
        have hp' := div_le_div_of_nonneg_right hpN
          (show 0<(n:ℝ)*((n+1:ℕ):ℝ) by positivity).le
        have hp'' : A n/((n:ℝ)*((n+1:ℕ):ℝ))≤C/((n+1:ℕ):ℝ) := by
          refine hp'.trans_eq ?_
          field_simp [hnR.ne',hn1R.ne']
        calc
          B (n+1) = B n+E (n+1) := hB n
          _ ≤ A n/(n:ℝ)+C*(h n-1)+E (n+1) :=
            add_le_add (ih hnpos (by omega)) le_rfl
          _ = A (n+1)/((n+1:ℕ):ℝ)+C*(h n-1)+A n/((n:ℝ)*((n+1:ℕ):ℝ)) := by
            rw [hA]
            push_cast
            field_simp [hnR.ne',show (n:ℝ)+1≠0 by positivity]
            <;> ring
          _ ≤ A (n+1)/((n+1:ℕ):ℝ)+C*(h n-1)+C/((n+1:ℕ):ℝ) :=
            add_le_add le_rfl hp''
          _ = A (n+1)/((n+1:ℕ):ℝ)+C*(h (n+1)-1) := by rw [hh]; ring
  have hHR : (0:ℝ)<H := by exact_mod_cast hH
  have hAb : A H/(H:ℝ)≤C := by
    apply (div_le_iff₀ hHR).mpr
    exact hp H hH le_rfl
  have hHarm : h H≤1+Real.log (H:ℝ) := by
    change (∑ q∈Icc 1 H,1/(q:ℝ))≤_
    have he : (∑ q∈Icc 1 H,1/(q:ℝ))=(harmonic H:ℝ) := by
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
    rw [he]
    exact harmonic_le_one_add_log H
  change B H≤_
  calc
    _ ≤ A H/(H:ℝ)+C*(h H-1) := haux H hH le_rfl
    _ ≤ C+C*(h H-1) := add_le_add hAb le_rfl
    _ = C*h H := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hHarm hC

/-- High-conductor part of the literal BDH energy. -/
def bdhHighEnergy (S : Finset ℕ) (alpha : ℕ→ℂ) (r ell R : ℕ) : ℝ :=
  (∑ chi∈(univ : Finset (DirichletCharacter ℂ ell)).filter
      (fun chi=>R<chi.conductor),‖bdhAmplitude S alpha r ell chi‖^2)/(ell.totient:ℝ)

/-- Remove the surplus physical q from the existing high-conductor
prefix estimate. Its exact logarithmic and power budget is retained.
All prefix cutoffs use the SAME coefficient and auxiliary sieve. -/
theorem bdhHighEnergy_of_weightedPrefix
    (S : Finset ℕ) (alpha : ℕ→ℂ) (r N H R : ℕ) (eta C : ℝ)
    (hN : 0<N) (hH : 0<H) (hR : 0<R) (heta : 0≤eta) (hC : 0≤C)
    (hp : ∀ Q:ℕ,0<Q → Q≤H →
      (∑ ell∈Icc 1 Q,((ell:ℝ)/(ell.totient:ℝ))*
        ∑ chi∈(univ : Finset (DirichletCharacter ℂ ell)).filter
          (fun chi=>R<chi.conductor),‖bdhAmplitude S alpha r ell chi‖^2)≤
        C*(1+Real.log (2*(N:ℝ)*(Q:ℝ)))^12*
          ((Q:ℝ)*(N:ℝ)^2/(R:ℝ)^(1-eta)+(Q:ℝ)^(2+eta)*(N:ℝ))) :
    (∑ ell∈Icc 1 H,bdhHighEnergy S alpha r ell R)≤
      C*(1+Real.log (2*(N:ℝ)*(H:ℝ)))^12*
        ((N:ℝ)^2/(R:ℝ)^(1-eta)+(H:ℝ)^(1+eta)*(N:ℝ))*(1+Real.log (H:ℝ)) := by
  let M := C*(1+Real.log (2*(N:ℝ)*(H:ℝ)))^12*
        ((N:ℝ)^2/(R:ℝ)^(1-eta)+(H:ℝ)^(1+eta)*(N:ℝ))
  have hNR : (1:ℝ)≤N := by exact_mod_cast hN
  have hHR : (1:ℝ)≤H := by exact_mod_cast hH
  have hlog : 0≤Real.log (2*(N:ℝ)*(H:ℝ)) :=
    Real.log_nonneg (by nlinarith only [mul_le_mul hNR hHR zero_le_one (by positivity : 0≤(N:ℝ))])
  have hM : 0≤M := by dsimp [M]; positivity
  apply weightedPrefix_to_harmonic _ H M hM hH
  intro Q hQ hQH
  have hQR : (1:ℝ)≤Q := by exact_mod_cast hQ
  have hQHR : (Q:ℝ)≤H := by exact_mod_cast hQH
  have hlogQ : 0≤Real.log (2*(N:ℝ)*(Q:ℝ)) :=
    Real.log_nonneg (by nlinarith only [mul_le_mul hNR hQR zero_le_one (by positivity : 0≤(N:ℝ))])
  have hlogle : Real.log (2*(N:ℝ)*(Q:ℝ))≤Real.log (2*(N:ℝ)*(H:ℝ)) :=
    Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left hQHR (by positivity))
  have hpow : (Q:ℝ)^(1+eta)≤(H:ℝ)^(1+eta) :=
    Real.rpow_le_rpow (by positivity) hQHR (by linarith)
  have hsplit : (Q:ℝ)^(2+eta)=(Q:ℝ)*(Q:ℝ)^(1+eta) := by
    rw [show 2+eta=1+(1+eta) by ring,Real.rpow_add (by positivity),Real.rpow_one]
  have he :
      (∑ ell∈Icc 1 Q,(ell:ℝ)*bdhHighEnergy S alpha r ell R)=
      ∑ ell∈Icc 1 Q,((ell:ℝ)/(ell.totient:ℝ))*
        ∑ chi∈(univ : Finset (DirichletCharacter ℂ ell)).filter
          (fun chi=>R<chi.conductor),‖bdhAmplitude S alpha r ell chi‖^2 := by
    apply sum_congr rfl
    intro ell _
    unfold bdhHighEnergy
    ring
  rw [he]
  calc
    _ ≤ C*(1+Real.log (2*(N:ℝ)*(Q:ℝ)))^12*
          ((Q:ℝ)*(N:ℝ)^2/(R:ℝ)^(1-eta)+(Q:ℝ)^(2+eta)*(N:ℝ)) :=
      hp Q hQ hQH
    _ = C*(1+Real.log (2*(N:ℝ)*(Q:ℝ)))^12*
          ((N:ℝ)^2/(R:ℝ)^(1-eta)+(Q:ℝ)^(1+eta)*(N:ℝ))*(Q:ℝ) := by
      rw [hsplit]
      ring
    _ ≤ M*(Q:ℝ) := by
      dsimp [M]
      gcongr

end
end ImbalancedChen.Part3.M001

import ImbalancedChen.P3BM001GramRestoration

/-! 1106 ana:gram / ana:principal-variance.
A single finite period gives the literal primitive density as a Gram
inner product. Its size is immaterial; no analytic estimate depends
on this period. Centering uses the original common ell, not lcm/gcd
of the two modulus labels. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators

private theorem coprime_count_period (n k : ℕ) :
    (∑ v∈range (n*k),if Nat.Coprime v n then (1:ℕ) else 0)=k*n.totient := by
  have base : (∑ v∈range n,if Nat.Coprime v n then (1:ℕ) else 0)=n.totient := by
    rw [←sum_filter]
    simp [Nat.totient_eq_card_coprime,Nat.coprime_comm]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    have he : (∑ v∈range n,if Nat.Coprime (n*k+v) n then (1:ℕ) else 0) =
        ∑ v∈range n,if Nat.Coprime v n then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro v _
      simp only [Nat.coprime_mul_left_add_left]
    rw [he,base,Nat.succ_mul]

/-- Primitive residue feature on the common period. -/
def gramFeature (ell r v : ℕ) : ℝ :=
  if Nat.Coprime v (ell*r) then 1/(Nat.totient (ell*r):ℝ) else 0

/-- The exact manuscript kernel c_ell, averaged over a single common
period. It suffices to choose a period divisible by ell*r*s, even
when r=s. No coprimality of r,s or ell is assumed. -/
theorem gramCenter_eq_period_average {ell r s L : ℕ}
    (hell : 0<ell) (hr : 0<r) (hs : 0<s) (hL : 0<L) (hdiv : ell*r*s∣L) :
    gramCenter ell r s =
      (∑ v∈range L,gramFeature ell r v*gramFeature ell s v)/(L:ℝ) := by
  obtain ⟨k,hk⟩ := hdiv
  have hN : 0<ell*r*s := Nat.mul_pos (Nat.mul_pos hell hr) hs
  have hk0 : 0<k := by
    by_contra hh
    have hz : k=0 := by omega
    simp [hk,hz] at hL
  have hφr : (Nat.totient (ell*r):ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos hell hr)).ne'
  have hφs : (Nat.totient (ell*s):ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos hell hs)).ne'
  have ht (v : ℕ) :
      gramFeature ell r v*gramFeature ell s v =
        (if Nat.Coprime v (ell*r*s) then (1:ℝ) else 0)/
          ((Nat.totient (ell*r):ℝ)*(Nat.totient (ell*s):ℝ)) := by
    unfold gramFeature
    have he : Nat.Coprime v (ell*r*s) ↔ Nat.Coprime v (ell*r) ∧ Nat.Coprime v (ell*s) := by
      constructor
      · intro h
        exact ⟨h.of_dvd_right (dvd_mul_right _ _),
          h.of_dvd_right (show ell*s∣ell*r*s by
            rw [show ell*r*s=ell*s*r by ac_rfl]
            exact dvd_mul_right _ _)⟩
      · rintro ⟨h1,h2⟩
        exact h1.mul_right (h2.of_dvd_right (dvd_mul_left _ _))
    by_cases h1 : Nat.Coprime v (ell*r)
    · by_cases h2 : Nat.Coprime v (ell*s)
      · rw [if_pos h1,if_pos h2,if_pos (he.mpr ⟨h1,h2⟩)]
        ring
      · rw [if_pos h1,if_neg h2,if_neg (fun h=>h2 (he.mp h).2),mul_zero,zero_div]
    · rw [if_neg h1,if_neg (fun h=>h1 (he.mp h).1),zero_mul,zero_div]
  have hsum : (∑ v∈range L,if Nat.Coprime v (ell*r*s) then (1:ℝ) else 0) =
      (k:ℝ)*(Nat.totient (ell*r*s):ℝ) := by
    have hh := congrArg (fun n : ℕ=>(n:ℝ)) (coprime_count_period (ell*r*s) k)
    push_cast at hh
    rw [hk]
    calc
      _ = (↑(∑ v∈range (ell*r*s*k),if Nat.Coprime v (ell*r*s) then (1:ℕ) else 0):ℝ) := by
        rw [Nat.cast_sum]
        apply sum_congr rfl
        intro v _
        split_ifs <;> norm_num
      _ = _ := by
        norm_cast
        exact coprime_count_period _ _
  simp only [ht,←sum_div,hsum]
  unfold gramCenter
  rw [hk,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  have hell' : (ell:ℝ)≠0 := by exact_mod_cast hell.ne'
  have hr' : (r:ℝ)≠0 := by exact_mod_cast hr.ne'
  have hs' : (s:ℝ)≠0 := by exact_mod_cast hs.ne'
  have hk' : (k:ℝ)≠0 := by exact_mod_cast hk0.ne'
  field_simp [hell',hr',hs',hk',hφr,hφs] <;> ring

private theorem gram_eq_phi_center (ell r s : ℕ) :
    gram ell r s=(ell.totient:ℝ)*gramCenter ell r s := by
  unfold gram gramCenter
  ring

/-- Positive semidefinite Gram form with the literal phi(ell)c_ell
weight, for arbitrary complex coefficients on the complete tail bank. -/
theorem gram_quadratic_nonneg (ell : ℕ) (R : Finset ℕ)
    (hell : 0<ell) (hR : ∀ r∈R,0<r) (z : ℕ→ℂ) :
    0≤(∑ r∈R,∑ s∈R,z r*star (z s)*(gram ell r s:ℂ)).re := by
  let P := ∏ r∈R,r
  let L := ell*P^2
  have hP : 0<P := prod_pos (fun r hr=>hR r hr)
  have hL : 0<L := Nat.mul_pos hell (pow_pos hP _)
  have hd (r s : ℕ) (hr : r∈R) (hs : s∈R) : ell*r*s∣L := by
    have h1 : r∣P := dvd_prod_of_mem (fun n : ℕ=>n) hr
    have h2 : s∣P := dvd_prod_of_mem (fun n : ℕ=>n) hs
    have h := mul_dvd_mul (dvd_refl ell) (mul_dvd_mul h1 h2)
    simpa only [L,pow_two,mul_assoc] using h
  let a := fun (r v : ℕ) => z r*(gramFeature ell r v:ℂ)
  let C := (ell.totient:ℝ)/(L:ℝ)
  have hC : 0≤C := by dsimp [C]; positivity
  have hterm (r s : ℕ) (hr : r∈R) (hs : s∈R) :
      z r*star (z s)*(gram ell r s:ℂ) =
      (C:ℂ)*∑ v∈range L,a r v*star (a s v) := by
    rw [gram_eq_phi_center,gramCenter_eq_period_average hell (hR r hr) (hR s hs) hL (hd r s hr hs)]
    push_cast
    rw [mul_sum]
    simp only [C,a,star_mul,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_div,Complex.ofReal_natCast]
    -- Factor the scalar and the original coefficients before distributing the sum.
    have h : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
    field_simp [h]
    simp only [mul_sum,sum_mul]
    apply sum_congr rfl
    intro v _
    field_simp [h]
  have he :
      (∑ r∈R,∑ s∈R,z r*star (z s)*(gram ell r s:ℂ)) =
        (C:ℂ)*∑ v∈range L,((‖∑ r∈R,a r v‖^2:ℝ):ℂ) := by
    calc
      _ = ∑ r∈R,∑ s∈R,(C:ℂ)*∑ v∈range L,a r v*star (a s v) :=
        sum_congr rfl (fun r hr=>sum_congr rfl (fun s hs=>hterm r s hr hs))
      _ = (C:ℂ)*∑ r∈R,∑ s∈R,∑ v∈range L,a r v*star (a s v) := by
        simp only [mul_sum]
      _ = (C:ℂ)*∑ v∈range L,∑ r∈R,∑ s∈R,a r v*star (a s v) := by
        congr 1
        calc
          _ = ∑ r∈R,∑ v∈range L,∑ s∈R,a r v*star (a s v) :=
            sum_congr rfl (fun r _=>sum_comm)
          _ = _ := sum_comm
      _ = _ := by
        congr 1
        apply sum_congr rfl
        intro v _
        rw [←sum_mul_sum,←star_sum,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [he,←Complex.ofReal_sum,←Complex.ofReal_mul,Complex.ofReal_re]
  exact mul_nonneg hC (sum_nonneg (fun v _=>sq_nonneg _))

end
end ImbalancedChen.Part3.M001

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators

/-- The actual centered variance, with all q,d,r,s and reduced
classes retained. The nonnegative outer majorant is the only
sign condition. -/
theorem varianceBlock_re_nonneg (S Q D R : Finset ℕ)
    (alpha : ℕ→ℂ) (eta : ℕ→ℕ→ℂ) (psi : ℕ→ℝ)
    (hQ : ∀ q∈Q,0<q) (hD : ∀ d∈D,0<d)
    (hR : ∀ r∈R,0<r) (hpsi : ∀ q∈Q,0≤psi q) :
    0≤(varianceBlock S Q D R alpha eta psi).re := by
  unfold varianceBlock
  rw [Complex.re_sum]
  apply sum_nonneg
  intro q hq
  rw [Complex.re_sum]
  apply sum_nonneg
  intro d hd
  let ell := q*d
  let z := fun (b r : ℕ) => eta d r*centeredMass S alpha ell r b
  have he :
      (∑ r∈R,∑ s∈R,(psi q:ℂ)*eta d r*star (eta d s)*(gram ell r s:ℂ)*
        (∑ b∈unitClasses ell,centeredMass S alpha ell r b*
          star (centeredMass S alpha ell s b))) =
      (psi q:ℂ)*∑ b∈unitClasses ell,∑ r∈R,∑ s∈R,
        z b r*star (z b s)*(gram ell r s:ℂ) := by
    calc
      _ = ∑ r∈R,∑ s∈R,∑ b∈unitClasses ell,
          (psi q:ℂ)*(z b r*star (z b s)*(gram ell r s:ℂ)) := by
        apply sum_congr rfl
        intro r _
        apply sum_congr rfl
        intro s _
        rw [mul_sum]
        apply sum_congr rfl
        intro b _
        dsimp only [z]
        rw [star_mul]
        ring
      _ = ∑ b∈unitClasses ell,∑ r∈R,∑ s∈R,
          (psi q:ℂ)*(z b r*star (z b s)*(gram ell r s:ℂ)) := by
        calc
          _ = ∑ r∈R,∑ b∈unitClasses ell,∑ s∈R,
              (psi q:ℂ)*(z b r*star (z b s)*(gram ell r s:ℂ)) :=
            sum_congr rfl (fun r _=>sum_comm)
          _ = _ := sum_comm
      _ = _ := by simp only [mul_sum]
  have hh : 0≤((∑ b∈unitClasses ell,∑ r∈R,∑ s∈R,
        z b r*star (z b s)*(gram ell r s:ℂ))).re := by
    rw [Complex.re_sum]
    exact sum_nonneg (fun b _=>gram_quadratic_nonneg ell R
      (Nat.mul_pos (hQ q hq) (hD d hd)) hR (z b))
  change 0≤(∑ r∈R,∑ s∈R,(psi q:ℂ)*eta d r*star (eta d s)*(gram ell r s:ℂ)*
        (∑ b∈unitClasses ell,centeredMass S alpha ell r b*
          star (centeredMass S alpha ell s b))).re
  rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (hpsi q hq) hh

/-- The common factor V*h0 preserves the real nonnegativity of the
centered variance in ana:principal-variance. -/
theorem scaled_varianceBlock_re_nonneg (S Q D R : Finset ℕ)
    (alpha : ℕ→ℂ) (eta : ℕ→ℕ→ℂ) (psi : ℕ→ℝ)
    (V h0 : ℝ) (hV : 0≤V) (hh0 : 0≤h0)
    (hQ : ∀ q∈Q,0<q) (hD : ∀ d∈D,0<d)
    (hR : ∀ r∈R,0<r) (hpsi : ∀ q∈Q,0≤psi q) :
    0≤(((V*h0:ℝ):ℂ)*varianceBlock S Q D R alpha eta psi).re := by
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (mul_nonneg hV hh0) (varianceBlock_re_nonneg S Q D R
    alpha eta psi hQ hD hR hpsi)

end
end ImbalancedChen.Part3.M001

import ImbalancedChen.Part3DistributionTargets
import ImbalancedChen.P3BM001FiniteZeroFrequency

/-! 1106 ana:clean-set / ana:principal-variance, M-001.
Apply the audited finite Gram restoration to the actual MediumAtom
interval. Recover the literal inverse-product clean kernel on the
original nonzero rough supports, and restore the common V*h0 factor.
The local dyadic Lambda coefficients and their licensed geometry must
come from the manuscript's preceding decomposition. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset Filter Topology
open scoped BigOperators

theorem eventually_actual_M001_restoration_logAccuracy
    (A : ℕ) {delta : ℝ} (hdelta : 0<delta) :
    ∀ᶠ x : ℝ in atTop, ∀ (a : MediumAtom) (D R : ℝ),
      a.scale=x → 1≤a.U → 1≤a.V → 1≤a.Q1 → 1≤D → 1≤R →
      a.Q1≤x → D≤x → R≤x → a.Q1*D≤a.U*x^(-delta) →
      ∀ (psi : ℕ→ℝ) (eta : ℕ→ℕ→ℂ),
      (∀ n∈a.alphaCarrier,‖a.alpha n‖≤1) →
      (∀ q∈factorCarrier a.Q1, |psi q|≤1) →
      (∀ d∈factorCarrier D,∀ r∈factorCarrier R,
        ‖eta d r‖≤(d.divisors.card:ℝ)*(r.divisors.card:ℝ)) →
      (∀ n∈a.alphaCarrier,a.alpha n≠0 → ∀ p : ℕ,p.Prime → p∣n →
        x^(1/(Real.log (Real.log x))^3)<(p:ℝ)) →
      (∀ d∈factorCarrier D,∀ s∈factorCarrier R,eta d s≠0 →
        ∀ p : ℕ,p.Prime → p∣s → x^(1/(Real.log (Real.log x))^3)<(p:ℝ)) →
      ∀ h0 : ℝ,
      let T := a.U/(Real.log x)^(A+24)
      let S := a.alphaCarrier
      let Qs := factorCarrier a.Q1
      let Ds := factorCarrier D
      let Rs := factorCarrier R
      let Z := ∑ q∈Qs,∑ d∈Ds,∑ r∈Rs,∑ s∈Rs,
        (psi q:ℂ)*eta d r*star (eta d s)*
          ((1/(((q*d:ℕ):ℝ)*(r:ℝ)*(s:ℝ))):ℂ)*
          pairMass S a.alpha (q*d) r s
            (fun n m=>Nat.Coprime (q*d*r) s ∧ Nat.Coprime n m ∧ ¬nearBad T n m)
      ‖((a.V*h0:ℝ):ℂ)*Z -
        ((a.V*h0:ℝ):ℂ)*(mainBlock S Qs Ds Rs a.alpha eta psi+
          varianceBlock S Qs Ds Rs a.alpha eta psi)‖≤
      a.V * |h0| *((9312*(3:ℝ)^24+160*(3:ℝ)^7)*a.U^2/(a.Q1*D*(Real.log x)^A)) := by
  filter_upwards [eventually_finite_M001_restoration_logAccuracy A hdelta] with x h
  intro a D R hx hU hV hQ hD hR hQx hDx hRx hmarg psi eta ha hpsi heta har her h0
  intro T S Qs Ds Rs Z
  have hS : a.alphaCarrier⊆factorCarrier a.U := by
    intro n hn
    exact (mem_filter.mp hn).1
  have hUx : a.U≤x := by
    rw [←hx,MediumAtom.scale]
    exact le_mul_of_one_le_right (by linarith) hV
  have hcarrier (X : ℝ) (hX : 1≤X) : ∀ n∈factorCarrier X,0<n := by
    intro n hn
    have hh : X≤(n:ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast (mem_Icc.mp hn).1)
    exact_mod_cast (show 0<(n:ℝ) by linarith)
  let L := Nat.ceil (x^(1/(Real.log (Real.log x))^3))
  have hal : ∀ n∈S,a.alpha n≠0 → ∀ p : ℕ,p.Prime → p∣n → L≤p := by
    intro n hn hnz p hp hpn
    exact Nat.ceil_le.mpr (har n hn hnz p hp hpn).le
  have hel : ∀ d∈Ds,∀ s∈Rs,eta d s≠0 →
      ∀ p : ℕ,p.Prime → p∣s → L≤p := by
    intro d hd s hs hne p hp hps
    exact Nat.ceil_le.mpr (her d hd s hs hne p hp hps).le
  have hclean : block S Qs Ds Rs a.alpha eta psi (cleanMask L T)=Z :=
    block_clean_eq_literal S Qs Ds Rs a.alpha eta psi
      (hcarrier _ hQ) (hcarrier _ hD) (hcarrier _ hR) L T hal hel
  have hbase : ‖Z-(mainBlock S Qs Ds Rs a.alpha eta psi+
       varianceBlock S Qs Ds Rs a.alpha eta psi)‖≤
      (9312*(3:ℝ)^24+160*(3:ℝ)^7)*a.U^2/(a.Q1*D*(Real.log x)^A) := by
    rw [←hclean]
    exact h a.U a.Q1 D R a.alphaCarrier a.alpha hU hS hQ hD hR
      hUx hQx hDx hRx hmarg psi eta ha hpsi heta
  rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (show 0≤a.V by linarith)]
  exact mul_le_mul_of_nonneg_left hbase (mul_nonneg (by linarith) (abs_nonneg h0))

end
end ImbalancedChen.Part3.M001

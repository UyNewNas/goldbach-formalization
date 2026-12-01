import ImbalancedChen.P3BM001AlphaPairCount
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! 1106 ana:gram / ana:clean-set. A sharper weight for the full
Gram kernel and its actual alpha common-prime deletion. The positive
finite source is the original alpha interval; the arbitrary keep
mask permits disjoint removal while preserving complex signs. -/
namespace ImbalancedChen.Part3
noncomputable section
open Classical Finset Filter Topology
open scoped BigOperators
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private abbrev tau (n : ℕ) : ℝ := (n.divisors.card:ℝ)
private abbrev carrier (X : ℝ) : Finset ℕ := Finset.Icc (Nat.ceil X) (Nat.floor (2*X))
private abbrev G (ell r s : ℕ) : ℝ :=
  ((Nat.totient ell:ℝ)*(Nat.totient (ell*r*s):ℝ)/
    ((ell:ℝ)*(r:ℝ)*(s:ℝ)*(Nat.totient (ell*r):ℝ)*(Nat.totient (ell*s):ℝ)))

/-- One-sided bound for the literal Gram kernel. The gcd factor in
the exact totient product is paid by tau(s), not by four independent
divisor losses. -/
theorem principalGramWeight_le_tail_divisor {ell r s : ℕ}
    (hl : 0<ell) (hr : 0<r) (hs : 0<s) :
    G ell r s ≤ tau s/((ell:ℝ)*(r:ℝ)*(s:ℝ)) := by
  let g := Nat.gcd (ell*r) s
  have hg : 0<g := Nat.gcd_pos_of_pos_left s (Nat.mul_pos hl hr)
  have hφg : 0<(Nat.totient g:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hg
  have hφr : 0<(Nat.totient (ell*r):ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hl hr)
  have hφs : 0<(Nat.totient (ell*s):ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hl hs)
  have ht : (Nat.totient g:ℝ)*(Nat.totient (ell*r*s):ℝ)=
      (Nat.totient (ell*r):ℝ)*(Nat.totient s:ℝ)*(g:ℝ) := by
    exact_mod_cast Nat.totient_gcd_mul_totient_mul (ell*r) s
  have hφ : (Nat.totient ell:ℝ)*(Nat.totient s:ℝ)≤(Nat.totient (ell*s):ℝ) := by
    exact_mod_cast Nat.totient_super_multiplicative ell s
  have hdiv : tau g≤tau s := by
    exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hs.ne' (Nat.gcd_dvd_right (ell*r) s))
  have hgt : (g:ℝ)≤(Nat.totient g:ℝ)*tau s := by
    have hh : (g:ℝ)≤(Nat.totient g:ℝ)*tau g := by
      have h := le_totient_mul_fouvryTau_two g
      rw [fouvryTau_two] at h
      exact_mod_cast h
    exact hh.trans (mul_le_mul_of_nonneg_left hdiv hφg.le)
  have hc : (Nat.totient ell:ℝ)*(Nat.totient (ell*r*s):ℝ)*(Nat.totient g:ℝ)≤
      ((Nat.totient (ell*r):ℝ)*(Nat.totient (ell*s):ℝ)*tau s)*(Nat.totient g:ℝ) := by
    calc
      _ = (Nat.totient (ell*r):ℝ)*((Nat.totient ell:ℝ)*(Nat.totient s:ℝ))*(g:ℝ) := by
        calc
          _ = (Nat.totient ell:ℝ)*((Nat.totient g:ℝ)*(Nat.totient (ell*r*s):ℝ)) := by ring
          _ = _ := by rw [ht]; ring
      _ ≤ (Nat.totient (ell*r):ℝ)*(Nat.totient (ell*s):ℝ)*(g:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ hφr.le) (Nat.cast_nonneg _)
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hgt (show 0≤(Nat.totient (ell*r):ℝ)*(Nat.totient (ell*s):ℝ) by positivity)
        nlinarith only [hh]
  have hnum := le_of_mul_le_mul_right hc hφg
  have hpos : 0<(ell:ℝ)*(r:ℝ)*(s:ℝ) := by positivity
  apply (div_le_div_iff₀ (by positivity : 0<(ell:ℝ)*(r:ℝ)*(s:ℝ)*(Nat.totient (ell*r):ℝ)*(Nat.totient (ell*s):ℝ)) hpos).mpr
  have hh := mul_le_mul_of_nonneg_right hnum hpos.le
  nlinarith only [hh]

private theorem positive_dyadic {X : ℝ} (hX : 1≤X) {n : ℕ} (hn : n∈carrier X) :
    0<n ∧ X≤(n:ℝ) := by
  have h := (Nat.le_ceil X).trans (show (Nat.ceil X:ℝ)≤n by exact_mod_cast (mem_Icc.mp hn).1)
  exact ⟨by exact_mod_cast (show 0<(n:ℝ) by linarith),h⟩

private theorem dyadic_moment {X : ℝ} (hX : 1≤X) (j : ℕ) :
    (∑ n∈carrier X,tau n^j)≤2*X*(1+Real.log (2*X))^(2^j-1) := by
  have hsub : carrier X⊆Ioc 0 (Nat.floor (2*X)) := by
    intro n hn
    exact mem_Ioc.mpr ⟨(positive_dyadic hX hn).1,(mem_Icc.mp hn).2⟩
  calc
    _ ≤ ∑ n∈Ioc 0 (Nat.floor (2*X)),tau n^j :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)
    _ ≤ _ := by
      simpa only [fouvryTau_two] using
        (sum_fouvryTau_pow_le_real (k:=2) (by norm_num) j (x:=2*X) (by linarith))

set_option maxHeartbeats 600000 in
/-- The full original Gram sum of the alpha common-prime terms.
The moment orders are 0,2,1,2, so the logarithmic loss is only 7.
The original interval and coprimalities are inside the actual sum. -/
theorem principal_alpha_common_gram_bound
    (S : Finset ℕ) (M L : ℕ) (Q D R : ℝ)
    (hS : S⊆Icc 1 M) (hM : 1≤M) (hL : 2≤L)
    (hQ : 1≤Q) (hD : 1≤D) (hR : 1≤R)
    (alpha : ℕ→ℂ) (psi : ℕ→ℝ) (eta : ℕ→ℕ→ℂ)
    (ha : ∀ n∈S,‖alpha n‖≤1)
    (hpsi : ∀ q∈carrier Q,|psi q|≤1)
    (heta : ∀ d∈carrier D,∀ r∈carrier R,‖eta d r‖≤tau d*tau r)
    (keep : ℕ→ℕ→ℕ→ℕ→ℕ→Prop) :
    ‖∑ q∈carrier Q,∑ d∈carrier D,∑ r∈carrier R,∑ s∈carrier R,
      (psi q:ℂ)*eta d r*star (eta d s)*(G (q*d) r s:ℂ)*
      (∑ n∈S,∑ m∈S,if Nat.ModEq (q*d) n m ∧
        Nat.Coprime n (q*d*r) ∧ Nat.Coprime m (q*d*s) ∧
        (∃ p : ℕ,p.Prime ∧ L≤p ∧ p∣n ∧ p∣m) ∧ keep (q*d) r s n m
        then alpha n*star (alpha m) else 0)‖ ≤
      16*(M:ℝ)*((M:ℝ)/(Q*D*((L:ℝ)-1))+(1+Real.log (M:ℝ)))*
        (1+Real.log (2*D))^3*(1+Real.log (2*R))^4 := by
  let H := fun (ell r s : ℕ) => ∑ n∈S,∑ m∈S,if Nat.ModEq ell n m ∧
        Nat.Coprime n (ell*r) ∧ Nat.Coprime m (ell*s) ∧
        (∃ p : ℕ,p.Prime ∧ L≤p ∧ p∣n ∧ p∣m) ∧ keep ell r s n m
        then alpha n*star (alpha m) else 0
  let F := fun (q d r s : ℕ) => (psi q:ℂ)*eta d r*star (eta d s)*(G (q*d) r s:ℂ)*H (q*d) r s
  let Z := (M:ℝ)*((M:ℝ)/(Q*D*((L:ℝ)-1))+(1+Real.log (M:ℝ)))
  let K := Z/(Q*D*R^2)
  have hLr : (2:ℝ)≤L := by exact_mod_cast hL
  have hLpos : 0<(L:ℝ)-1 := by linarith
  have hlogM : 0≤Real.log (M:ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hZ : 0≤Z := by dsimp [Z]; positivity
  have hK : 0≤K := by dsimp [K]; positivity
  have hpt (q d r s : ℕ) (hq : q∈carrier Q) (hd : d∈carrier D) (hr : r∈carrier R) (hs : s∈carrier R) :
      ‖F q d r s‖≤K*(tau d^2*tau r*tau s^2) := by
    obtain ⟨hq0,hq'⟩ := positive_dyadic hQ hq
    obtain ⟨hd0,hd'⟩ := positive_dyadic hD hd
    obtain ⟨hr0,hr'⟩ := positive_dyadic hR hr
    obtain ⟨hs0,hs'⟩ := positive_dyadic hR hs
    have he : Q*D≤((q*d:ℕ):ℝ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hq' hd' (by linarith) (Nat.cast_nonneg _)
    have hden : Q*D*R^2≤((q*d:ℕ):ℝ)*(r:ℝ)*(s:ℝ) := by
      have hh := mul_le_mul (mul_le_mul he hr' (by linarith) (Nat.cast_nonneg _))
        hs' (by linarith) (by positivity)
      simpa only [pow_two,mul_assoc] using hh
    have hgram : G (q*d) r s≤tau s/(Q*D*R^2) :=
      (principalGramWeight_le_tail_divisor (Nat.mul_pos hq0 hd0) hr0 hs0).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    have hmass : ‖H (q*d) r s‖≤Z := by
      refine (principal_alpha_common_pair_bound S M (q*d) r s L hS hM hL alpha ha
        (keep (q*d) r s)).trans ?_
      dsimp [Z]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have h := div_le_div_of_nonneg_left (show 0≤(M:ℝ) by positivity)
        (show 0<Q*D*((L:ℝ)-1) by positivity)
        (mul_le_mul_of_nonneg_right he (by linarith : 0≤(L:ℝ)-1))
      linarith only [h]
    have hg0 : 0≤G (q*d) r s := by positivity
    dsimp only [F]
    simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hg0]
    calc
      _ ≤ 1*(tau d*tau r)*(tau d*tau s)*(tau s/(Q*D*R^2))*Z := by
        gcongr <;> first | exact hpsi q hq | exact heta d hd r hr | exact heta d hd s hs
      _ = _ := by dsimp [K]; ring
  let JQ := carrier Q
  let JD := carrier D
  let JR := carrier R
  have hsum :
      ‖∑ q∈JQ,∑ d∈JD,∑ r∈JR,∑ s∈JR,F q d r s‖≤
      K*((JQ.card:ℝ)*(∑ d∈JD,tau d^2)*(∑ r∈JR,tau r)*(∑ s∈JR,tau s^2)) := by
    calc
      _ ≤ ∑ q∈JQ,∑ d∈JD,∑ r∈JR,∑ s∈JR,K*(tau d^2*tau r*tau s^2) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun q hq=>?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun d hd=>?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun r hr=>?_)
        exact (norm_sum_le _ _).trans (sum_le_sum fun s hs=>hpt q d r s hq hd hr hs)
      _ = _ := by
        let Sd := ∑ d∈JD,tau d^2
        let Sr := ∑ r∈JR,tau r
        let Ss := ∑ s∈JR,tau s^2
        change _=K*((JQ.card:ℝ)*Sd*Sr*Ss)
        have es (d r : ℕ) : (∑ s∈JR,K*(tau d^2*tau r*tau s^2)) =
            (K*tau d^2*tau r)*Ss := by
          rw [show Ss=∑ s∈JR,tau s^2 from rfl,mul_sum]
          apply sum_congr rfl
          intro s _
          ring
        have er (d : ℕ) : (∑ r∈JR,∑ s∈JR,K*(tau d^2*tau r*tau s^2)) =
            (K*tau d^2*Ss)*Sr := by
          rw [show Sr=∑ r∈JR,tau r from rfl,mul_sum]
          apply sum_congr rfl
          intro r _
          rw [es]
          ring
        have ed : (∑ d∈JD,∑ r∈JR,∑ s∈JR,K*(tau d^2*tau r*tau s^2)) =
            (K*Ss*Sr)*Sd := by
          rw [show Sd=∑ d∈JD,tau d^2 from rfl,mul_sum]
          apply sum_congr rfl
          intro d _
          rw [er]
          ring
        simp only [ed,sum_const,nsmul_eq_mul]
        ring
  have hq := dyadic_moment hQ 0
  have hd := dyadic_moment hD 2
  have hr := dyadic_moment hR 1
  have hs := dyadic_moment hR 2
  norm_num at hq hd hr hs
  have hlogD : 0≤Real.log (2*D) := Real.log_nonneg (by linarith)
  have hlogR : 0≤Real.log (2*R) := Real.log_nonneg (by linarith)
  change ‖∑ q∈JQ,∑ d∈JD,∑ r∈JR,∑ s∈JR,F q d r s‖≤_
  refine hsum.trans ?_
  calc
    _ ≤ K*((2*Q)*(2*D*(1+Real.log (2*D))^3)*
      (2*R*(1+Real.log (2*R)))*(2*R*(1+Real.log (2*R))^3)) := by
      have hqc : (JQ.card:ℝ)≤2*Q := by
        change ((carrier Q).card:ℝ)≤2*Q
        simpa only [carrier,Nat.card_Icc] using hq
      have hq0 : 0≤(JQ.card:ℝ) := Nat.cast_nonneg _
      have hd0 : 0≤(∑ d∈JD,tau d^2) := sum_nonneg (fun _ _=>by positivity)
      have hr0 : 0≤(∑ r∈JR,tau r) := sum_nonneg (fun _ _=>by positivity)
      have hs0 : 0≤(∑ s∈JR,tau s^2) := sum_nonneg (fun _ _=>by positivity)
      apply mul_le_mul_of_nonneg_left _ hK
      exact mul_le_mul (mul_le_mul (mul_le_mul hqc hd hd0 (by positivity))
        hr hr0 (by positivity)) hs hs0 (by positivity)
    _ = _ := by
      dsimp [K,Z]
      field_simp [show Q≠0 by linarith,show D≠0 by linarith,show R≠0 by linarith,
        show (L:ℝ)-1≠0 by linarith] <;> ring

end
end ImbalancedChen.Part3

namespace ImbalancedChen.Part3
noncomputable section
open Classical Finset Filter Topology
open scoped BigOperators

private theorem alphaGram_log_le {x X : ℝ} (hl : 1≤Real.log x)
    (hX : 1≤X) (hXx : X≤x) :
    1+Real.log (2*X)≤3*Real.log x := by
  have h := Real.log_le_log (by linarith : 0<X) hXx
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (by linarith : X≠0)]
  linarith

set_option maxHeartbeats 500000 in
/-- The common-prime alpha Gram deletion after paying the fixed seven
logarithm powers and the harmonic unit. The cutoff gate is precisely
the one already proved in eventually_roughCutoff_ceil_sub_one_ge_log_pow.
All thresholds precede the interval, weights, and additional mask. -/
theorem eventually_principal_alpha_common_gram_logAccuracy
    (A : ℕ) {delta : ℝ} (hdelta : 0<delta) :
    ∀ᶠ x : ℝ in atTop, ∀ (U Q D R : ℝ),
      1≤U → 1≤Q → 1≤D → 1≤R → U≤x → D≤x → R≤x →
      Q*D≤U*x^(-delta) →
      ∀ (S : Finset ℕ) (L : ℕ),
      S⊆Icc 1 (Nat.floor (2*U)) →
      (Real.log x)^(A+7)≤(L:ℝ)-1 →
      ∀ (alpha : ℕ→ℂ) (psi : ℕ→ℝ) (eta : ℕ→ℕ→ℂ),
      (∀ n∈S,‖alpha n‖≤1) →
      (∀ q∈carrier Q,|psi q|≤1) →
      (∀ d∈carrier D,∀ r∈carrier R,‖eta d r‖≤tau d*tau r) →
      ∀ (keep : ℕ→ℕ→ℕ→ℕ→ℕ→Prop),
      ‖∑ q∈carrier Q,∑ d∈carrier D,∑ r∈carrier R,∑ s∈carrier R,
        (psi q:ℂ)*eta d r*star (eta d s)*(G (q*d) r s:ℂ)*
        (∑ n∈S,∑ m∈S,if Nat.ModEq (q*d) n m ∧
          Nat.Coprime n (q*d*r) ∧ Nat.Coprime m (q*d*s) ∧
          (∃ p : ℕ,p.Prime ∧ L≤p ∧ p∣n ∧ p∣m) ∧ keep (q*d) r s n m
          then alpha n*star (alpha m) else 0)‖ ≤
        160*(3:ℝ)^7*U^2/(Q*D*(Real.log x)^A) := by
  have hdecay : Tendsto (fun x : ℝ => (Real.log x)^(A+8)/x^delta) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((A+8:ℕ):ℝ) hdelta).tendsto_div_nhds_zero
  have hsmall : ∀ᶠ x : ℝ in atTop, (Real.log x)^(A+8)/x^delta<1 :=
    hdecay.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hsmall,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (2:ℝ)] with x hs hl hx
  intro U Q D R hU hQ hD hR hUx hDx hRx hmargin S L hS hLlog alpha psi eta ha hpsi heta keep
  let l := Real.log x
  let M := Nat.floor (2*U)
  let W := U/(Q*D*l^(A+7))
  have hl1 : 1≤l := hl
  have hl0 : 0<l := by linarith
  have hx0 : 0<x := by linarith
  have hM : 1≤M := Nat.le_floor (by simp; linarith)
  have hM2 : (M:ℝ)≤2*U := Nat.floor_le (by linarith)
  have hMpos : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hLr : (2:ℝ)≤L := by
    have h1 : 1≤l^(A+7) := one_le_pow₀ hl1
    change l^(A+7)≤(L:ℝ)-1 at hLlog
    linarith
  have hL : 2≤L := by exact_mod_cast hLr
  have hLpos : 0<(L:ℝ)-1 := by linarith
  have hpow : l^(A+8)≤x^delta := by
    have hh := (div_lt_iff₀ (Real.rpow_pos_of_pos hx0 _)).mp hs
    simpa only [one_mul] using hh.le
  have hY : Q*D≤U/l^(A+8) := by
    calc
      _ ≤ U*x^(-delta) := hmargin
      _ = U/x^delta := by rw [Real.rpow_neg hx0.le]; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith) (pow_pos hl0 _) hpow
  have hWl : l≤W := by
    dsimp [W]
    apply (le_div_iff₀ (by positivity : 0<Q*D*l^(A+7))).mpr
    have hh := (le_div_iff₀ (pow_pos hl0 (A+8))).mp hY
    rw [show A+8=(A+7)+1 by omega,pow_succ] at hh
    nlinarith only [hh]
  have hW : 0≤W := by linarith
  have hlogM : 1+Real.log (M:ℝ)≤3*l := by
    have hh := Real.log_le_log hMpos hM2
    have h := alphaGram_log_le hl hU hUx
    linarith only [hh,h]
  have hlogD := alphaGram_log_le hl hD hDx
  have hlogR := alphaGram_log_le hl hR hRx
  have hd0 : 0≤Real.log (2*D) := Real.log_nonneg (by linarith)
  have hr0 : 0≤Real.log (2*R) := Real.log_nonneg (by linarith)
  have hm0 : 0≤Real.log (M:ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hinner : (M:ℝ)/(Q*D*((L:ℝ)-1))+(1+Real.log (M:ℝ))≤5*W := by
    have hpart : (M:ℝ)/(Q*D*((L:ℝ)-1))≤2*W := by
      calc
        _ ≤ (2*U)/(Q*D*((L:ℝ)-1)) :=
          div_le_div_of_nonneg_right hM2 (by positivity)
        _ ≤ (2*U)/(Q*D*l^(A+7)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hLlog (by positivity))
        _ = _ := by dsimp [W]; ring
    linarith only [hpart,hlogM,hWl]
  calc
    _ ≤ 16*(M:ℝ)*((M:ℝ)/(Q*D*((L:ℝ)-1))+(1+Real.log (M:ℝ)))*
        (1+Real.log (2*D))^3*(1+Real.log (2*R))^4 :=
      principal_alpha_common_gram_bound S M L Q D R hS hM hL hQ hD hR
        alpha psi eta ha hpsi heta keep
    _ ≤ 16*(2*U)*(5*W)*(3*l)^3*(3*l)^4 := by
      gcongr
    _ = _ := by
      dsimp [W]
      change _=160*(3:ℝ)^7*U^2/(Q*D*l^A)
      rw [pow_add]
      field_simp [show Q≠0 by linarith,show D≠0 by linarith,hl0.ne'] <;> ring

end
end ImbalancedChen.Part3

import ImbalancedChen.P3BRoughSquareCollisionBudget
import ImbalancedChen.ActualSmallRosser
import ImbalancedChen.Part3FactorFiberDivisor
import ImbalancedChen.Part3PolynomialResidueDivisorBound

/-! The finite collision invoice is paid on the literal complex medium
convolution, including the primitive mean and exact product equal to N.
No analytic medium estimate is used. -/
namespace ImbalancedChen.Part3
noncomputable section
open Classical Finset Filter
open scoped BigOperators Topology
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

/-- The actual source product lies in the full positive interval of length
4UV, not just the nominal dyadic scale UV. -/
theorem MediumAtom.product_mem_complete_prefix {d : MediumAtom}
    (hU : 1≤d.U) (hV : 1≤d.V) (M : ℕ) (hM : 4*d.scale≤(M:ℝ))
    {n m : ℕ} (hn : n∈d.alphaCarrier) (hm : m∈d.betaCarrier) :
    n*m∈Icc 1 M := by
  have hnI := mem_Icc.mp (mem_filter.mp hn).1
  have hmI := mem_Icc.mp hm
  have hn1 : 1≤n := by
    have h : (1:ℝ)≤(n:ℝ) := hU.trans ((Nat.le_ceil d.U).trans (by exact_mod_cast hnI.1))
    exact_mod_cast h
  have hm1 : 1≤m := by
    have h : (1:ℝ)≤(m:ℝ) := hV.trans ((Nat.le_ceil d.V).trans (by exact_mod_cast hmI.1))
    exact_mod_cast h
  have hn2 : (n:ℝ)≤2*d.U :=
    (show (n:ℝ)≤(Nat.floor (2*d.U):ℝ) by exact_mod_cast hnI.2).trans
      (Nat.floor_le (by linarith))
  have hm2 : (m:ℝ)≤2*d.V :=
    (show (m:ℝ)≤(Nat.floor (2*d.V):ℝ) by exact_mod_cast hmI.2).trans
      (Nat.floor_le (by linarith))
  refine mem_Icc.mpr ⟨Nat.mul_pos (by omega) (by omega),?_⟩
  have hp : (n:ℝ)*(m:ℝ)≤(2*d.U)*(2*d.V) :=
    mul_le_mul hn2 hm2 (Nat.cast_nonneg _) (by linarith)
  have hh : (n:ℝ)*(m:ℝ)≤(M:ℝ) := by
    unfold MediumAtom.scale at hM
    nlinarith only [hp,hM]
  exact_mod_cast hh

/-- On each original product fibre, the divisor multiplicity and the
original complementary coefficient cost at most tau(v)^(B+1). -/
theorem MediumAtom.discrepancy_norm_le_collision_invoice
    (d : MediumAtom) (N M B : ℕ) (hres : d.residue=(N:ℤ))
    (hU : 1≤d.U) (hV : 1≤d.V) (hM : 4*d.scale≤(M:ℝ))
    (ha : ∀ n∈d.alphaCarrier, ‖d.alpha n‖≤1)
    (hb : ∀ m∈d.betaCarrier, ‖d.beta m‖≤(m.divisors.card:ℝ)^B)
    (K : ℝ) (hK : 0≤K)
    (hdiv : ∀ v∈Icc 1 M, (v.divisors.card:ℝ)^(B+1)≤K)
    (q : ℕ) :
    ‖d.discrepancy q‖≤K*((M:ℝ)/(q:ℝ)+1+(M:ℝ)/(Nat.totient q:ℝ)) := by
  let T := d.alphaCarrier ×ˢ d.betaCarrier
  let prod : ℕ × ℕ → ℕ := fun t => t.1*t.2
  let I := Icc 1 M
  let F := fun v : ℕ => T.filter (fun t => prod t=v)
  let J := I.filter (fun v => Nat.ModEq q v N)
  let L := fun v : ℕ => (if Nat.ModEq q v N then (1:ℝ) else 0)+1/(Nat.totient q:ℝ)
  have hpos (t : ℕ × ℕ) (ht : t∈T) : prod t∈I :=
    d.product_mem_complete_prefix hU hV M hM (mem_product.mp ht).1 (mem_product.mp ht).2
  have hL (v : ℕ) : 0≤L v := by dsimp [L]; split_ifs <;> positivity
  have hcard (v : ℕ) (hv : v∈I) : (F v).card≤v.divisors.card := by
    have hv0 : 0<v := (mem_Icc.mp hv).1
    apply card_le_card_of_injOn Prod.fst
    · intro t ht
      have h := (mem_filter.mp ht).2
      exact Nat.mem_divisors.mpr ⟨by rw [←h]; exact dvd_mul_right _ _,hv0.ne'⟩
    · intro t ht u hu heq
      have ht' := (mem_filter.mp ht).2
      have hu' := (mem_filter.mp hu).2
      change t.1=u.1 at heq
      change t.1*t.2=v at ht'
      change u.1*u.2=v at hu'
      have hp : 0<t.1 := by
        by_contra hh
        have ht0 : t.1=0 := by omega
        rw [ht0,zero_mul] at ht'
        omega
      apply Prod.ext heq
      apply Nat.eq_of_mul_eq_mul_left hp
      rw [ht',heq,hu']
  have hw (v : ℕ) (hv : v∈I) (t : ℕ × ℕ) (ht : t∈F v) :
      ‖d.alpha t.1*d.beta t.2‖≤(v.divisors.card:ℝ)^B := by
    have h := mem_filter.mp ht
    have hmdiv : t.2∣v := by rw [←h.2]; exact dvd_mul_left _ _
    have hmono : (t.2.divisors.card:ℝ)≤v.divisors.card := by
      exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (by
        have := (mem_Icc.mp hv).1; omega) hmdiv)
    rw [norm_mul]
    calc
      _ ≤ 1*(t.2.divisors.card:ℝ)^B :=
        mul_le_mul (ha _ (mem_product.mp h.1).1) (hb _ (mem_product.mp h.1).2)
          (norm_nonneg _) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hmono _
  have hker (t : ℕ × ℕ) :
      ‖complexPrimitiveKernel d.residue q t.1 t.2‖≤L (prod t) := by
    have he : (((t.1*t.2:ℕ):ℤ) % (q:ℤ)=d.residue % (q:ℤ)) ↔
        Nat.ModEq q (prod t) N := by
      rw [hres]
      exact Int.natCast_modEq_iff
    unfold complexPrimitiveKernel L
    rw [show (if (((t.1*t.2:ℕ):ℤ) % (q:ℤ)=d.residue % (q:ℤ)) then (1:ℂ) else 0) =
      (if Nat.ModEq q (prod t) N then (1:ℂ) else 0) by
        by_cases h : Nat.ModEq q (prod t) N
        · rw [if_pos (he.mpr h),if_pos h]
        · rw [if_neg (fun hh => h (he.mp hh)),if_neg h]]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div]
    have h1 : ‖(if Nat.ModEq q (prod t) N then (1:ℂ) else 0)‖ =
        (if Nat.ModEq q (prod t) N then (1:ℝ) else 0) := by split_ifs <;> simp
    have h2 : ‖(if (t.1*t.2).Coprime q then (1:ℂ) else 0)‖≤1 := by
      split_ifs <;> simp
    rw [h1,Complex.norm_natCast]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _))
  have hfibre (v : ℕ) (hv : v∈I) :
      (∑ t ∈ F v, ‖d.alpha t.1*d.beta t.2*complexPrimitiveKernel d.residue q t.1 t.2‖)
        ≤K*L v := by
    calc
      _ ≤ ∑ _t ∈ F v, (v.divisors.card:ℝ)^B*L v := by
        apply sum_le_sum
        intro t ht
        rw [norm_mul]
        have hk := hker t
        rw [(mem_filter.mp ht).2] at hk
        exact mul_le_mul (hw v hv t ht) hk (norm_nonneg _) (by positivity)
      _ = (F v).card * (v.divisors.card:ℝ)^B*L v := by simp; ring
      _ ≤ (v.divisors.card:ℝ)^(B+1)*L v := by
        rw [pow_succ]
        have hc : ((F v).card:ℝ)≤v.divisors.card := by exact_mod_cast hcard v hv
        have hh := mul_le_mul_of_nonneg_right hc (by positivity : 0≤(v.divisors.card:ℝ)^B)
        exact mul_le_mul_of_nonneg_right (by simpa only [mul_comm] using hh) (hL v)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hdiv v hv) (hL v)
  have hJ : J.card≤M/q+1 := by
    calc
      _ ≤ (range (M/q+1)).card := by
        apply card_le_card_of_injOn (fun v : ℕ => v/q)
        · intro v hv
          exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.div_le_div_right
            (mem_Icc.mp (mem_filter.mp hv).1).2))
        · intro v hv u hu heq
          have hvR : v%q=N%q := (mem_filter.mp hv).2
          have huR : u%q=N%q := (mem_filter.mp hu).2
          change v/q=u/q at heq
          calc
            v=v%q+q*(v/q) := (Nat.mod_add_div v q).symm
            _=u%q+q*(u/q) := by rw [hvR,huR,heq]
            _=u := Nat.mod_add_div u q
      _ = _ := card_range _
  have hJR : (J.card:ℝ)≤(M:ℝ)/(q:ℝ)+1 :=
    (show (J.card:ℝ)≤((M/q:ℕ):ℝ)+1 by exact_mod_cast hJ).trans
      (by linarith only [Nat.cast_div_le (m:=M) (n:=q) (α:=ℝ)])
  have hsumL : (∑ v ∈ I,L v)≤(M:ℝ)/(q:ℝ)+1+(M:ℝ)/(Nat.totient q:ℝ) := by
    have hI : I.card=M := by simp [I]
    have hcount : (∑ v ∈ I, if Nat.ModEq q v N then (1:ℝ) else 0)=(J.card:ℝ) := by
      rw [←sum_filter]; simp [J]
    simp only [L,sum_add_distrib,hcount,sum_const,nsmul_eq_mul,hI]
    rw [mul_one_div]
    linarith only [hJR]
  have he : d.discrepancy q =
      ∑ t ∈ T, d.alpha t.1*d.beta t.2*complexPrimitiveKernel d.residue q t.1 t.2 := by
    rw [sum_product]
    rfl
  rw [he]
  calc
    _ ≤ ∑ t ∈ T, ‖d.alpha t.1*d.beta t.2*complexPrimitiveKernel d.residue q t.1 t.2‖ :=
      norm_sum_le _ _
    _ = ∑ v ∈ I, ∑ t ∈ F v, ‖d.alpha t.1*d.beta t.2*complexPrimitiveKernel d.residue q t.1 t.2‖ :=
      (sum_fiberwise_of_maps_to hpos _).symm
    _ ≤ ∑ v ∈ I, K*L v := sum_le_sum hfibre
    _ = K*∑ v ∈ I,L v := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsumL hK

end
end ImbalancedChen.Part3

namespace ImbalancedChen.Part3
noncomputable section
open Classical Finset Filter
open scoped BigOperators Topology
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

/-- Uniform payment for removing the global squarefree mask on the
literal grouped medium coefficients. The two divisor losses are
charged at eta/4 each: the source fibre, and the physical modulus
fibre. The active bad-support gate is proved separately from the
small/rough decomposition of the actual coefficient. -/
theorem eventually_medium_squarefree_removal_logAccuracy
    (B K A : ℕ) (hK : 1≤K) {eta : ℝ} (heta : 0<eta) :
    ∀ᶠ N : ℕ in atTop, ∀ (sigma kappa c0 : ℝ) (d : MediumAtom) (D : ℕ),
      MediumAdmissible B sigma kappa c0 d →
      d.residue=(N:ℤ) → 4*d.scale≤((K*N:ℕ):ℝ) → D≤N →
      (∀ q∈d.physicalFactorModuli, d.groupedFactorGamma q≠0 →
        ¬Squarefree q → q∈roughSquareExceptions D ((N:ℝ)^eta)) →
      ‖d.signedError - ∑ q∈d.physicalFactorModuli,
        if Squarefree q then d.groupedFactorGamma q*d.discrepancy q else 0‖
        ≤(N:ℝ)/(Real.log (N:ℝ))^A := by
  let delta := eta/4
  have hdelta : 0<delta := by dsimp [delta]; positivity
  obtain ⟨C1,hC1,hsource⟩ := PolynomialResidueDivisorBound.fouvryTau_le_const_rpow
    (k := 2^(B+1)) (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))) hdelta
  obtain ⟨C2,hC2,hgamma⟩ := PolynomialResidueDivisorBound.fouvryTau_le_const_rpow
    (k := 3) (by norm_num) hdelta
  let C0 := C1*(K:ℝ)^delta
  let C := C0*C2*(K:ℝ)
  have hKR : (1:ℝ)≤K := by exact_mod_cast hK
  have hC0 : 0<C0 := by dsimp [C0]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  have hg : ∀ᶠ N : ℕ in atTop, 2≤(N:ℝ)^eta :=
    ((tendsto_rpow_atTop heta).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  have hlog : ∀ᶠ N : ℕ in atTop, 1≤Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  have hs : ∀ᶠ N : ℕ in atTop,
      (Real.log (N:ℝ))^(A+1)/(N:ℝ)^(eta/2)<1/(40*C) :=
    (tendsto_nat_log_pow_div_rpow (A+1) (by positivity : 0<eta/2)).eventually
      (gt_mem_nhds (by positivity))
  filter_upwards [hg,hlog,hs,eventually_ge_atTop (2:ℕ)] with N hgN hl hsN hN
  intro sigma kappa c0 d D hd hres hM hDN hactive
  have hNpos : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hN1 : 1≤N := by omega
  have hlogpos : 0<Real.log (N:ℝ) := by linarith
  have hpowpos : 0<(N:ℝ)^(eta/2) := by positivity
  have hdeltaN : 0<(N:ℝ)^delta := by positivity
  let T := d.physicalFactorModuli.filter
    (fun q => ¬Squarefree q ∧ d.groupedFactorGamma q≠0)
  have hT : T⊆roughSquareExceptions D ((N:ℝ)^eta) := by
    intro q hq
    obtain ⟨hm,hn,hg⟩ := mem_filter.mp hq
    exact hactive q hm hg hn
  have hsourceDiv (v : ℕ) (hv : v∈Icc 1 (K*N)) :
      (v.divisors.card:ℝ)^(B+1)≤C0*(N:ℝ)^delta := by
    have hvpos : 0<v := (mem_Icc.mp hv).1
    have hvle : (v:ℝ)≤(K:ℝ)*(N:ℝ) := by exact_mod_cast (mem_Icc.mp hv).2
    calc
      _ ≤ (fouvryTau (2^(B+1)) v:ℝ) := by
        rw [←fouvryTau_two]
        exact_mod_cast fouvryTau_pow_le 2 (B+1) hvpos.ne'
      _ ≤ C1*(v:ℝ)^delta := hsource v hvpos
      _ ≤ C1*((K:ℝ)*(N:ℝ))^delta :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hvle hdelta.le) hC1.le
      _ = _ := by rw [Real.mul_rpow (Nat.cast_nonneg _) hNpos.le]; dsimp [C0]; ring
  let W := fun q : ℕ => (N:ℝ)/(q:ℝ)+1+(N:ℝ)/(Nat.totient q:ℝ)
  have hW (q : ℕ) : 0≤W q := by dsimp [W]; positivity
  have hdisc (q : ℕ) : ‖d.discrepancy q‖≤(C0*(N:ℝ)^delta)*(K:ℝ)*W q := by
    have hgate := hd
    obtain ⟨hU,hV,_,_,_,_,_,_,_,_,_,_,ha,_,hb,_,_,_⟩ := hgate
    refine (d.discrepancy_norm_le_collision_invoice N (K*N) B hres hU hV hM ha hb
      _ (by positivity) hsourceDiv q).trans ?_
    have hpoint : ((K*N:ℕ):ℝ)/(q:ℝ)+1+((K*N:ℕ):ℝ)/(Nat.totient q:ℝ)≤
        (K:ℝ)*W q := by
      dsimp [W]
      push_cast
      calc
        _ = (K:ℝ)*((N:ℝ)/(q:ℝ))+1+(K:ℝ)*((N:ℝ)/(Nat.totient q:ℝ)) := by ring
        _ ≤ _ := by nlinarith only [hKR]
    have hh := mul_le_mul_of_nonneg_left hpoint (by positivity : 0≤C0*(N:ℝ)^delta)
    simpa only [mul_assoc] using hh
  have hgam (q : ℕ) (hq : q∈T) : ‖d.groupedFactorGamma q‖≤C2*(N:ℝ)^delta := by
    have hh := mem_roughSquareExceptions.mp (hT hq)
    have hq0 : 0<q := hh.1
    have hqN : (q:ℝ)≤(N:ℝ) := by exact_mod_cast hh.2.1.trans hDN
    calc
      _ ≤ (fouvryTau 3 q:ℝ) := d.groupedFactorGamma_norm_le_tauThree hd q
      _ ≤ C2*(q:ℝ)^delta := hgamma q hq0
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hqN hdelta.le) hC2.le
  have hpower : (N:ℝ)^delta*(N:ℝ)^delta=(N:ℝ)^(eta/2) := by
    rw [←Real.rpow_add hNpos]; congr 1; dsimp [delta]; ring
  have hcost (q : ℕ) (hq : q∈T) :
      ‖d.groupedFactorGamma q*d.discrepancy q‖≤C*(N:ℝ)^(eta/2)*W q := by
    rw [norm_mul]
    calc
      _ ≤ (C2*(N:ℝ)^delta)*((C0*(N:ℝ)^delta)*(K:ℝ)*W q) :=
        mul_le_mul (hgam q hq) (hdisc q) (norm_nonneg _) (by positivity)
      _ = C*((N:ℝ)^delta*(N:ℝ)^delta)*W q := by dsimp [C]; ring
      _ = _ := by rw [hpower]
  have he :
      d.signedError - (∑ q∈d.physicalFactorModuli,
        if Squarefree q then d.groupedFactorGamma q*d.discrepancy q else 0) =
        ∑ q∈T,d.groupedFactorGamma q*d.discrepancy q := by
    rw [d.signedError_eq_groupedFactorGamma,←sum_sub_distrib]
    dsimp only [T]
    rw [sum_filter]
    apply sum_congr rfl
    intro q _
    by_cases hsf : Squarefree q <;> by_cases hz : d.groupedFactorGamma q=0 <;> simp [hsf,hz]
  have hsum : (∑ q∈T,W q)≤20*(N:ℝ)*(1+Real.log (N:ℝ))/(N:ℝ)^eta :=
    (sum_le_sum_of_subset_of_nonneg hT (fun q _ _ => hW q)).trans
      (roughSquare_collision_invoice_power N D hN1 hDN hgN)
  have hpowEta : (N:ℝ)^eta=(N:ℝ)^(eta/2)*(N:ℝ)^(eta/2) := by
    rw [←Real.rpow_add hNpos]; congr 1; ring
  have hpay : 40*C*(Real.log (N:ℝ))^(A+1)≤(N:ℝ)^(eta/2) := by
    have hh' := (lt_div_iff₀ (by positivity : 0<40*C)).mp (show
      (Real.log (N:ℝ))^(A+1)/(N:ℝ)^(eta/2)<1/(40*C) from hsN)
    rw [div_mul_eq_mul_div] at hh'
    have h' := (div_lt_iff₀ hpowpos).mp hh'
    nlinarith only [h']
  rw [he]
  calc
    _ ≤ ∑ q∈T,‖d.groupedFactorGamma q*d.discrepancy q‖ := norm_sum_le _ _
    _ ≤ ∑ q∈T,C*(N:ℝ)^(eta/2)*W q := sum_le_sum hcost
    _ = C*(N:ℝ)^(eta/2)*∑ q∈T,W q := (mul_sum _ _ _).symm
    _ ≤ C*(N:ℝ)^(eta/2)*(20*(N:ℝ)*(1+Real.log (N:ℝ))/(N:ℝ)^eta) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 20*C*(N:ℝ)*(1+Real.log (N:ℝ))/(N:ℝ)^(eta/2) := by
      rw [hpowEta]
      field_simp [hpowpos.ne']
    _ ≤ 40*C*(N:ℝ)*Real.log (N:ℝ)/(N:ℝ)^(eta/2) := by
      apply div_le_div_of_nonneg_right _ hpowpos.le
      have hh := mul_le_mul_of_nonneg_left (show 1+Real.log (N:ℝ)≤2*Real.log (N:ℝ) by linarith)
        (by positivity : 0≤20*C*(N:ℝ))
      nlinarith only [hh]
    _ ≤ _ := by
      apply (div_le_div_iff₀ hpowpos (pow_pos hlogpos _)).mpr
      rw [show 40*C*(N:ℝ)*Real.log (N:ℝ)*Real.log (N:ℝ)^A =
        (N:ℝ)*(40*C*Real.log (N:ℝ)^(A+1)) by rw [pow_succ]; ring]
      exact mul_le_mul_of_nonneg_left hpay hNpos.le

end
end ImbalancedChen.Part3

namespace ImbalancedChen.Part3
noncomputable section
open Classical Finset
open scoped BigOperators

/-- The support condition for the actual W tensor: the first two nonzero
factors are rough, and the third has one genuine squarefree small
Rosser factor and a rough factor. This forces every nonsquarefree
active complete modulus to have a repeated prime at or above w.
The grouping retains all complex signs. -/
theorem MediumAtom.grouped_nonsquarefree_mem_roughSquareExceptions
    (d : MediumAtom) (N cap D : ℕ) (w : ℝ)
    (h1 : ∀ q∈factorCarrier d.Q1, d.gamma1 q≠0 → RoughPrimeSupportedAt w q)
    (h2 : ∀ q∈factorCarrier d.Q2, d.gamma2 q≠0 → RoughPrimeSupportedAt w q)
    (h3 : ∀ q∈factorCarrier d.Q3, d.gamma3 q≠0 →
      ∃ s∈actualSmallRosserSupport N cap w, ∃ r : ℕ,
        q=s*r ∧ RoughPrimeSupportedAt w r)
    (hcap : ∀ q∈d.physicalFactorModuli, d.groupedFactorGamma q≠0 → q≤D)
    (q : ℕ) (hq : q∈d.physicalFactorModuli) (hnz : d.groupedFactorGamma q≠0)
    (hn : ¬Squarefree q) :
    q∈roughSquareExceptions D w := by
  obtain ⟨t,ht,htne⟩ : ∃ t∈d.physicalFactorFiber q, d.complexFactorGamma t≠0 := by
    by_contra h
    apply hnz
    unfold MediumAtom.groupedFactorGamma
    exact sum_eq_zero (fun t ht => by
      by_contra htne
      exact h ⟨t,ht,htne⟩)
  obtain ⟨htm,htq⟩ := mem_filter.mp ht
  obtain ⟨ht1,ht23⟩ := mem_product.mp htm
  obtain ⟨ht2,ht3⟩ := mem_product.mp ht23
  have htprod : d.gamma1 t.1*d.gamma2 t.2.1*d.gamma3 t.2.2≠0 := htne
  obtain ⟨ht12ne,ht3ne⟩ := mul_ne_zero_iff.mp htprod
  obtain ⟨ht1ne,ht2ne⟩ := mul_ne_zero_iff.mp ht12ne
  obtain ⟨s,hs,r,hrq,hrr⟩ := h3 _ ht3 ht3ne
  have hsSupp := actualSmallRosserSupport_smallPrimeSupportedAt N cap w hs
  have hsSF := actualSmallRosserSupport_squarefree N cap w hs
  have hr1 := h1 _ ht1 ht1ne
  have hr2 := h2 _ ht2 ht2ne
  have hmul {a b : ℕ} (ha : RoughPrimeSupportedAt w a)
      (hb : RoughPrimeSupportedAt w b) : RoughPrimeSupportedAt w (a*b) := by
    refine ⟨mul_ne_zero ha.1 hb.1,?_⟩
    intro p hp
    rw [Nat.primeFactors_mul ha.1 hb.1,mem_union] at hp
    exact hp.elim (ha.2 p) (hb.2 p)
  let R := t.1*t.2.1*r
  have hR : RoughPrimeSupportedAt w R := hmul (hmul hr1 hr2) hrr
  have hqeq : q=s*R := by
    rw [←htq]
    dsimp [complexFactorModulus,R]
    rw [hrq]
    ac_rfl
  have hcop := smallPrimeSupportedAt_coprime_roughPrimeSupportedAt hsSupp hR
  have hnsf : ¬Squarefree R := by
    intro h
    apply hn
    rw [hqeq]
    exact (Nat.squarefree_mul hcop).mpr ⟨hsSF,h⟩
  obtain ⟨p,hp,hp2⟩ : ∃ p : ℕ, p.Prime ∧ p^2∣R := by
    by_contra h
    apply hnsf
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hpdiv
    exact h ⟨p,hp,by simpa only [pow_two] using hpdiv⟩
  have hpd : p∣R :=
    (show p∣p^2 by rw [pow_two]; exact dvd_mul_right _ _).trans hp2
  have hpm : p∈R.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpd,hR.1⟩
  have hqpos : 0<q := by
    rw [hqeq]
    exact Nat.mul_pos (Nat.pos_of_ne_zero hsSupp.1) (Nat.pos_of_ne_zero hR.1)
  exact mem_roughSquareExceptions.mpr
    ⟨hqpos,hcap q hq hnz,p,hp,hR.2 p hpm,hp2.trans
      (by rw [hqeq]; exact dvd_mul_left _ _)⟩

end
end ImbalancedChen.Part3

namespace ImbalancedChen.Part3
noncomputable section
open Classical Finset Filter
open scoped BigOperators Topology

/-- The actual small/rough third-factor application of the collision
invoice. Only the original medium licences, size cap and literal
small/rough coefficient support remain as caller obligations. -/
theorem eventually_medium_squarefree_removal_actual_smallRosser
    (B K A : ℕ) (hK : 1≤K) {eta : ℝ} (heta : 0<eta) :
    ∀ᶠ N : ℕ in atTop, ∀ (sigma kappa c0 : ℝ) (d : MediumAtom) (D cap : ℕ),
      MediumAdmissible B sigma kappa c0 d →
      d.residue=(N:ℤ) → 4*d.scale≤((K*N:ℕ):ℝ) → D≤N →
      (∀ q∈factorCarrier d.Q1, d.gamma1 q≠0 → RoughPrimeSupportedAt ((N:ℝ)^eta) q) →
      (∀ q∈factorCarrier d.Q2, d.gamma2 q≠0 → RoughPrimeSupportedAt ((N:ℝ)^eta) q) →
      (∀ q∈factorCarrier d.Q3, d.gamma3 q≠0 →
        ∃ s∈actualSmallRosserSupport N cap ((N:ℝ)^eta), ∃ r : ℕ,
          q=s*r ∧ RoughPrimeSupportedAt ((N:ℝ)^eta) r) →
      (∀ q∈d.physicalFactorModuli, d.groupedFactorGamma q≠0 → q≤D) →
      ‖d.signedError - ∑ q∈d.physicalFactorModuli,
        if Squarefree q then d.groupedFactorGamma q*d.discrepancy q else 0‖
        ≤(N:ℝ)/(Real.log (N:ℝ))^A := by
  filter_upwards [eventually_medium_squarefree_removal_logAccuracy B K A hK heta]
    with N hN
  intro sigma kappa c0 d D cap hd hres hM hD h1 h2 h3 hcap
  exact hN sigma kappa c0 d D hd hres hM hD
    (fun q hq hnz hn => d.grouped_nonsquarefree_mem_roughSquareExceptions N cap D
      ((N:ℝ)^eta) h1 h2 h3 hcap q hq hnz hn)

end
end ImbalancedChen.Part3

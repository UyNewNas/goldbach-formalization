import ImbalancedChen.P3BActualBrunEligibleRetainedModes
import ImbalancedChen.P3BActualSingletonOneLong

/-! F043: reuse the original one-integer Brun estimate on an occupied
pair of HB blocks. The other selected slot is folded into the actual
short product, retaining both Mellin frequencies and the exact mean. -/
namespace ImbalancedChen.P3BActualWideOneBrunRetainedModes
noncomputable section
open Classical Finset Filter Part3 P4B
open scoped BigOperators Topology
open P3BActualTwoLongProfile P3BActualTwoLongFibres P3BActualTwoLongMass
open P3BActualSmoothBlockOrders P3BActualSmoothFourierInsertion
open P3BActualSmoothRoughCutoff P3BActualSmoothCarrierWidening
open P3BActualSmoothNoMediumGeometry P3BActualSmoothNoMediumReserves
open P3BSharpTwoLongMellin P3BActualMediumRoleProfile
open P5Z.ActualRoughHeathBrownWords P5Z.HBRightClosedDyadicRoles
open P5Z.ActualHBDyadicOccurrenceFamily P5Z.ActualHBDyadicProductWindow
open AnalyticNumberTheory.Mertens
open private weighted_nonzero_parts arithmetic_nonzero_rows chartRoughness_nonneg from ImbalancedChen.P3BActualSmoothCarrierWidening
open private dyadic_of_lower_gt_one jointError_scale from ImbalancedChen.P3BActualNoMediumRetainedModes
open private twoLongProductError_eq_sum_kernel twoLongDiscrepancyKernel from ImbalancedChen.Part3TwoLongBrunComparison
open private oneLongKernel eventually_modulated_oneLong from ImbalancedChen.P3BActualSingletonOneLong
open private lower_mul_erased card_selectedCarrier from ImbalancedChen.P3BActualTwoLongMass
open private norm_blockValue_le from ImbalancedChen.P3BActualHBBlockNorm

/-- The selected one/log role leaves short product at most N^(39/100).
This is checked on the original block lists; either group may supply it. -/
def wideOneBrunEligible (N : ℕ) (order : Fin 2 → Fin 3)
    (pair : List Block × List Block) : Prop :=
  ∃ (i₀ : Fin pair.1.length) (i₁ : Fin pair.2.length),
    let R := ((((pair.1.eraseIdx i₀.val).map lower).prod : ℕ):ℝ) *
      ((((pair.2.eraseIdx i₁.val).map lower).prod : ℕ):ℝ)
    (1 < lower (pair.1[i₀.val]'i₀.isLt) ∧
      ((roles (order 0).val)[i₀.val]? = some Role.one ∨
        (roles (order 0).val)[i₀.val]? = some Role.logarithm) ∧
      R * (lower (pair.2[i₁.val]'i₁.isLt):ℝ) ≤ (N:ℝ)^(39/100:ℝ)) ∨
    (1 < lower (pair.2[i₁.val]'i₁.isLt) ∧
      ((roles (order 1).val)[i₁.val]? = some Role.one ∨
        (roles (order 1).val)[i₁.val]? = some Role.logarithm) ∧
      R * (lower (pair.1[i₀.val]'i₀.isLt):ℝ) ≤ (N:ℝ)^(39/100:ℝ))

-- Exact compression of the other slot, including repeated physical products.
private theorem eventually_joint_oneLong_bound (A K : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ (Q S T P : Finset ℕ) (rho w f g : ℕ → ℂ) (L H z : ℕ),
      1 ≤ z → (z:ℝ) ≤ (N:ℝ)^(2/(Real.log (Real.log N))^3) →
      (∀ p∈P, p.Prime ∧ p≤z) →
      (∀ q∈Q, 0<q) → (∀ q∈Q, N.Coprime q) →
      ((∑ m∈S, ‖w m‖)*(∑ v∈T, ‖g v‖))*(∑ q∈Q, ‖rho q‖) ≤ (N:ℝ)^(199/200:ℝ) →
      ((∑ m∈S, ‖w m‖)*(∑ v∈T, ‖g v‖))*(H:ℝ)*
        (∑ q∈Q, ‖rho q‖/(q.totient:ℝ)) ≤ C*(N:ℝ)*Real.log N^K →
      ‖twoLongJointSignedError Q S (Ioc L H) T N rho
        (fun m n v => w m*(f n*(brunRoughIndicator P n:ℂ)*g v))‖ ≤
        intervalVariation L H f*((N:ℝ)/Real.log N^A) := by
  filter_upwards [eventually_modulated_oneLong (199/200) (by norm_num) A K C hC] with N h
  intro Q S T P rho w f g L H z hz hzx hP hq hcop hmass hmean
  let B := S ×ˢ T
  let prod (t : ℕ × ℕ) := t.1*t.2
  let B' := B.image prod
  let α := finiteProductMass B prod (fun t => w t.1*g t.2)
  have hFiber (F : ℕ → ℂ) :
      (∑ b∈B', α b*F b) = ∑ m∈S, ∑ v∈T, w m*g v*F (m*v) := by
    dsimp only [α,finiteProductMass]
    simp only [sum_mul]
    rw [sum_comm]
    have hR : (∑ t∈B, w t.1*g t.2*F (prod t)) =
        ∑ m∈S, ∑ v∈T, w m*g v*F (m*v) := by
      dsimp only [B,prod]
      rw [sum_product]
    rw [← hR]
    apply sum_congr rfl
    intro t ht
    rw [sum_eq_single_of_mem (prod t) (mem_image_of_mem prod ht)]
    · simp [prod]
    · intro b hb hne
      simp [if_neg (Ne.symm hne)]
  have hα : (∑ b∈B', ‖α b‖) ≤ (∑ m∈S, ‖w m‖)*(∑ v∈T, ‖g v‖) := by
    calc
      _ ≤ ∑ b∈B', ∑ t∈B, ‖if prod t=b then w t.1*g t.2 else 0‖ :=
        sum_le_sum fun b _ => norm_sum_le _ _
      _ = ∑ t∈B, ‖w t.1*g t.2‖ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro t ht
        rw [sum_eq_single_of_mem (prod t) (mem_image_of_mem prod ht)]
        · simp
        · intro b hb hne
          simp [if_neg (Ne.symm hne)]
      _ = _ := by
        dsimp only [B]
        rw [sum_product]
        simp only [norm_mul, ← mul_sum, ← sum_mul]
  have hEst := h B' Q P α rho L H z hz hzx hP hq hcop
    (le_trans (mul_le_mul_of_nonneg_right hα (sum_nonneg fun _ _ => norm_nonneg _)) hmass)
    (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _))
      (sum_nonneg fun _ _ => by positivity)) hmean) f
  have hKernel (n : ℕ) :
      oneLongKernel Q B' P N rho α n =
        ∑ q∈Q, rho q*∑ m∈S, ∑ v∈T,
          w m*g v*(finiteProductKernel q N (m*v*n)*(brunRoughIndicator P n:ℂ)) := by
    unfold oneLongKernel
    apply sum_congr rfl
    intro q _
    congr 1
    simpa only [mul_assoc] using hFiber (fun b => finiteProductKernel q N (b*n)*(brunRoughIndicator P n:ℂ))
  have hEq : (∑ n∈Ioc L H, f n*oneLongKernel Q B' P N rho α n) =
      twoLongJointSignedError Q S (Ioc L H) T N rho
        (fun m n v => w m*(f n*(brunRoughIndicator P n:ℂ)*g v)) := by
    simp only [hKernel,twoLongJointSignedError,twoLongJointError,twoLongProductError_eq_sum_kernel,mul_sum]
    rw [sum_comm (s:=Ioc L H) (t:=Q)]
    apply sum_congr rfl
    intro q _
    rw [sum_comm (s:=Ioc L H) (t:=S)]
    apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro v _
    have he : m*v*n=m*n*v := by ac_rfl
    rw [he]
    change _ = rho q*(w m*(f n*(brunRoughIndicator P n:ℂ)*g v)*finiteProductKernel q N (m*n*v))
    ring
  rwa [← hEq]

private theorem joint_swap (Q S T V : Finset ℕ) (N : ℕ) (rho : ℕ→ℂ)
    (w : ℕ→ℕ→ℕ→ℂ) :
    twoLongJointSignedError Q S T V N rho w =
    twoLongJointSignedError Q S V T N rho (fun m n v => w m v n) := by
  simp only [twoLongJointSignedError,twoLongJointError,twoLongProductError_eq_sum_kernel]
  apply sum_congr rfl
  intro q _
  congr 1
  apply sum_congr rfl
  intro m _
  rw [sum_comm (s:=T) (t:=V)]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro v _
  rw [show m*v*n=m*n*v by ac_rfl]

set_option maxHeartbeats 2000000 in
theorem eventually_occupied_wideOneBrunEligible_retainedMode_logAccuracy_of_modulus_support
    (K A : ℕ) {b kappa width alpha a zeta : ℝ}
    (hb : 0<b) (hwidth : 0<width) (hzeta : 0<zeta)
    (hshort : 18*zeta<a) (hgapExponent : a<alpha)
    (hgap : 2*width ≤ P4BOuterRampRoughness.baseline b kappa-alpha) :
    ∀ᶠ N : ℕ in atTop, ∀ (Q : Finset ℕ) (rho : ℕ→ℂ),
      Q ⊆ Ioc 0 (Nat.floor ((N:ℝ)^(3/5:ℝ))) →
      (∀ q∈Q, N.Coprime q) → (∀ q∈Q, ‖rho q‖≤1) →
      ∀ (j : Fin 2→ℕ) (order : Fin 2→Fin 3) (pair : List Block × List Block),
        pair∈blockPairBank N order →
        (∃ t : Fin 2→Fin (N+1), blockPairWeight K b kappa width N j order pair t≠0) →
        wideOneBrunEligible N order pair →
        ∀ xi : EuclideanSpace ℝ (Fin 2), ‖xi‖≤1+Real.log (N:ℝ) →
          ‖finiteProductSignedError (widenedCarrier width N) Q N rho
            (modeBlockMass K N j order pair xi)‖ ≤ (N:ℝ)/Real.log N^A := by
  have ha : 0<a := by linarith only [hzeta,hshort]
  have hgapA : 2*width ≤ P4BOuterRampRoughness.baseline b kappa-a := by linarith only [hgap,hgapExponent]
  let C : ℝ := 36*Real.exp width*2^10*16
  have hC : 0≤C := by dsimp [C]; positivity
  have ht : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (Part3.BrunScalarBounds.eventually_const_mul_log_rpow_le_rpow
      (18*2^10) 11 (1/200) (by norm_num)),
    eventually_modeBlockError_eq_twoLongJointSignedError K hb hwidth ha hgapA,
    eventually_occupied_chartRoughness_brun_budget K hb ha hwidth hgapA,
    eventually_joint_oneLong_bound (A+3) 12 C hC,
    ht.eventually (Real.tendsto_log_atTop.eventually_ge_atTop (2*(2+4*Real.pi))),
    eventually_ge_atTop (2:ℕ)] with N hPay hEq hRough hReserve hLog hN
  intro Q rho hQ hcop hρ j order pair hBank hOcc hBranch xi hXi
  obtain ⟨t,hOcc⟩ := hOcc
  obtain ⟨i₀,i₁,hBranch⟩ := hBranch
  obtain ⟨hBank₀,hBank₁⟩ := mem_product.mp hBank
  have h₀ := (blockWords_spec N _ pair.1 hBank₀).1
  have h₁ := (blockWords_spec N _ pair.2 hBank₁).1
  let b₀ := pair.1[i₀.val]'i₀.isLt
  let b₁ := pair.2[i₁.val]'i₁.isLt
  let r₀ := (roles (order 0).val)[i₀.val]'(by rw [roles_length,←h₀]; exact i₀.isLt)
  let r₁ := (roles (order 1).val)[i₁.val]'(by rw [roles_length,←h₁]; exact i₁.isLt)
  obtain ⟨hChart,hArith⟩ := weighted_nonzero_parts hOcc
  obtain ⟨hR₀,hR₁⟩ := arithmetic_nonzero_rows hArith
  let z := chartRoughness K j
  have hz : 0≤z := chartRoughness_nonneg K j
  have hc₀ : lower b₀ ≤ N := ((actual_block_product_window hz hR₀).2.2.2 _
    (List.getElem_mem i₀.isLt)).trans (Nat.le_of_lt_succ (t 0).isLt)
  have hc₁ : lower b₁ ≤ N := ((actual_block_product_window hz hR₁).2.2.2 _
    (List.getElem_mem i₁.isLt)).trans (Nat.le_of_lt_succ (t 1).isLt)
  let y (i : Fin 2) := (2*(2:ℝ)^j i)^(1/3:ℝ)
  let η₀ := modeFrequency xi 0
  let η₁ := modeFrequency xi 1
  let P := primesUpTo (Nat.floor z)
  let S := Icc 1 (N*N)
  let c := selectedShortCoefficient z (y 0) η₀ (order 0) pair.1 i₀
  let d := selectedShortCoefficient z (y 1) η₁ (order 1) pair.2 i₁
  let w := shortPairCoefficient N c d
  let f₀ := selectedLongCoefficient z (y 0) η₀ (order 0) pair.1 h₀ i₀
  let f₁ := selectedLongCoefficient z (y 1) η₁ (order 1) pair.2 h₁ i₁
  let J := ∑ m∈S, ‖w m‖
  let l := Real.log (N:ℝ)
  let R := ((((pair.1.eraseIdx i₀.val).map lower).prod:ℕ):ℝ) *
    ((((pair.2.eraseIdx i₁.val).map lower).prod:ℕ):ℝ)
  have hl1 : 1≤l := by linarith [Real.pi_pos]
  have hl : 0<l := zero_lt_one.trans_le hl1
  have h2l : 1+l≤2*l := by linarith only [hl1]
  have hx : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hx1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hJ : J≤9*(1+l)^10*R := by
    have h := selected_shortPair_mass_le N z (y 0) (y 1) η₀ η₁
      (order 0) (order 1) pair.1 pair.2 h₀ h₁ i₀ i₁
    change J≤9*(1+l)^10*_*_ at h
    dsimp only [R]
    linarith only [h]
  have hHV := occupied_shortPair_joint_mass_le K N hN hwidth j order pair t hOcc h₀ h₁ i₀ i₁ η₀ η₁
  dsimp only at hHV
  change J*(2*lower b₀:ℝ)*(2*lower b₁:ℝ) ≤ 36*Real.exp width*(N:ℝ)*(1+l)^10 at hHV
  have hJoint : J*(2*lower b₀:ℝ)*(2*lower b₁:ℝ) ≤
      (36*Real.exp width*2^10)*(N:ℝ)*l^10 := by
    refine hHV.trans ?_
    calc
      _ ≤ 36*Real.exp width*(N:ℝ)*(2*l)^10 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2l 10) (by positivity)
      _ = _ := by ring
  have hSlot (row : List Block) (o : Fin 3) (i : Fin row.length)
      (hlen : row.length=2*(o.val+1)) (η y' : ℝ) (hc : lower (row[i.val]'i.isLt)≤N) :
      (∑ n∈selectedCarrier (row[i.val]'i.isLt),
        ‖selectedLongCoefficient z y' η o row hlen i n‖) ≤
        (2*l)*(lower (row[i.val]'i.isLt):ℝ) := by
    let b' := row[i.val]'i.isLt
    let r := (roles o.val)[i.val]'(by rw [roles_length,←hlen]; exact i.isLt)
    have hterm (n : ℕ) (hn : n∈selectedCarrier b') :
        ‖selectedLongCoefficient z y' η o row hlen i n‖≤2*l := by
      have hOwn := mem_selectedCarrier.mp hn
      have hc' : lower b' ≤ N := hc
      have hn0 : 0<n := by
        cases hb : b' with
        | unit => rw [hb] at hOwn; change n=1 at hOwn; omega
        | dyadic k => rw [hb] at hOwn; exact (Nat.zero_le _).trans_lt hOwn.1
      have hnN : n≤2*N := by
        cases hb : b' with
        | unit => rw [hb] at hOwn; change n=1 at hOwn; omega
        | dyadic k =>
          rw [hb] at hOwn hc'
          change 2^k≤N at hc'
          have hh : n≤2^(k+1) := hOwn.2
          rw [pow_succ,mul_comm] at hh
          exact hh.trans (Nat.mul_le_mul_left 2 hc')
      have hlog : Real.log (n:ℝ)≤2*l := by
        have hh := Real.log_le_log (Nat.cast_pos.mpr hn0) (show (n:ℝ)≤2*(N:ℝ) by exact_mod_cast hnN)
        rw [Real.log_mul (by norm_num) hx.ne'] at hh
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
      have hph : ‖(n:ℂ)^(Complex.I*(η:ℂ))‖=1 := by
        simpa using Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn0) (Complex.I*(η:ℂ))
      simp only [selectedLongCoefficient,norm_mul,hph,mul_one]
      exact (norm_blockValue_le z y' (2*l) (by linarith) r b' n hlog).trans (by split_ifs <;> linarith)
    calc
      _ ≤ ∑ _n∈selectedCarrier b', (2*l) := sum_le_sum hterm
      _ = _ := by simp only [sum_const,nsmul_eq_mul,card_selectedCarrier]; ring
  have hG₀ : (∑ n∈selectedCarrier b₀, ‖f₀ n‖) ≤ (2*l)*(lower b₀:ℝ) :=
    hSlot pair.1 (order 0) i₀ h₀ η₀ (y 0) hc₀
  have hG₁ : (∑ n∈selectedCarrier b₁, ‖f₁ n‖) ≤ (2*l)*(lower b₁:ℝ) :=
    hSlot pair.2 (order 1) i₁ h₁ η₁ (y 1) hc₁
  have hQsum : (∑ q∈Q, ‖rho q‖)≤(N:ℝ)^(3/5:ℝ) := by
    calc
      _ ≤ ∑ _q∈Q, (1:ℝ) := sum_le_sum hρ
      _ ≤ (Nat.floor ((N:ℝ)^(3/5:ℝ)):ℝ) := by
        simp only [sum_const,nsmul_eq_mul,mul_one]
        have hcard := card_le_card hQ
        rw [Nat.card_Ioc, Nat.sub_zero] at hcard
        exact_mod_cast hcard
      _ ≤ _ := Nat.floor_le (by positivity)
  have hQN : Q⊆Icc 1 N := by
    intro q hq
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp (hQ hq)
    have hh := (Nat.cast_le.mpr hhi).trans
      ((Nat.floor_le (by positivity : 0≤(N:ℝ)^(3/5:ℝ))).trans
        (Real.rpow_le_self_of_one_le hx1 (by norm_num)))
    exact mem_Icc.mpr ⟨hlo,by exact_mod_cast hh⟩
  have hMeanρ : (∑ q∈Q, ‖rho q‖/(q.totient:ℝ))≤8*l := by
    refine (sum_le_sum fun q hq => div_le_div_of_nonneg_right (hρ q hq) (by positivity)).trans ?_
    have hh := sum_reciprocal_totient_subset_le_log Q N hQN
    rw [max_eq_right hx1] at hh
    exact hh.trans (by dsimp only [l]; linarith only [hl1])
  have hPay' : (18*2^10:ℝ)*l^11≤(N:ℝ)^(1/200:ℝ) := by
    rw [show Real.log (N:ℝ)^(11:ℝ)=Real.log (N:ℝ)^(11:ℕ) from Real.rpow_natCast _ 11] at hPay
    exact hPay
  have hShortMass (T : Finset ℕ) (g : ℕ→ℂ) (v : ℝ) (hv : 0≤v)
      (hg : (∑ n∈T, ‖g n‖)≤2*l*v) (hs : R*v≤(N:ℝ)^(39/100:ℝ)) :
      (J*(∑ n∈T, ‖g n‖))*(∑ q∈Q, ‖rho q‖)≤(N:ℝ)^(199/200:ℝ) := by
    have h0 : J*(∑ n∈T, ‖g n‖)≤(N:ℝ)^(79/200:ℝ) := by
      calc
        _ ≤ (9*(1+l)^10*R)*(2*l*v) :=
          mul_le_mul hJ hg (sum_nonneg fun _ _ => norm_nonneg _) (by positivity : 0≤9*(1+l)^10*R)
        _ = (18*(1+l)^10*l)*(R*v) := by ring
        _ ≤ (18*(2*l)^10*l)*(N:ℝ)^(39/100:ℝ) := by
          apply mul_le_mul _ hs (by positivity : 0≤R*v) (by positivity)
          gcongr
        _ = ((18*2^10:ℝ)*l^11)*(N:ℝ)^(39/100:ℝ) := by ring
        _ ≤ (N:ℝ)^(1/200:ℝ)*(N:ℝ)^(39/100:ℝ) :=
          mul_le_mul_of_nonneg_right hPay' (by positivity)
        _ = _ := by rw [←Real.rpow_add hx]; norm_num
    refine (mul_le_mul h0 hQsum (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)).trans_eq ?_
    rw [←Real.rpow_add hx]
    norm_num
  obtain ⟨hz1,hzx⟩ := hRough j t hChart
  have hP : ∀ p∈P, p.Prime ∧ p≤Nat.floor z := fun p hp => mem_primesUpTo.mp hp
  have hfreq (i : Fin 2) : |modeFrequency xi i|≤4*Real.pi*l := by
    calc
      _ ≤ 2*Real.pi*‖xi‖ := modeFrequency_abs_le xi i
      _ ≤ 2*Real.pi*(1+l) := mul_le_mul_of_nonneg_left hXi (by positivity)
      _ ≤ 2*Real.pi*(2*l) := mul_le_mul_of_nonneg_left h2l (by positivity)
      _ = _ := by ring
  have hMeanPay (T : Finset ℕ) (g : ℕ→ℂ) (u v : ℝ) (hu : 0≤u) (hv : 0≤v)
      (hg : (∑ n∈T, ‖g n‖)≤2*l*v)
      (hj : J*u*v≤(36*Real.exp width*2^10)*(N:ℝ)*l^10)
      (H : ℕ) (hH : (H:ℝ)=u) :
      (J*(∑ n∈T, ‖g n‖))*(H:ℝ)*(∑ q∈Q, ‖rho q‖/(q.totient:ℝ))≤
        C*(N:ℝ)*l^12 := by
    calc
      _ ≤ (J*(2*l*v))*(H:ℝ)*(8*l) := by
        apply mul_le_mul _ hMeanρ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hg (sum_nonneg fun _ _ => norm_nonneg _)) (Nat.cast_nonneg _)
      _ = (J*u*v)*(16*l^2) := by rw [hH]; ring
      _ ≤ (36*Real.exp width*2^10*(N:ℝ)*l^10)*(16*l^2) :=
        mul_le_mul_of_nonneg_right hj (by positivity)
      _ = _ := by dsimp [C]; ring
  have hEq' := hEq j order pair t hOcc h₀ h₁ i₀ i₁ xi Q rho
  change finiteProductSignedError (widenedCarrier width N) Q N rho (modeBlockMass K N j order pair xi) =
    centerPhase j xi * twoLongJointSignedError Q S (selectedCarrier b₀) (selectedCarrier b₁) N rho
      (fun m n v => w m*(f₀ n*f₁ v)) at hEq'
  have hFinal (V : ℂ) (k : ℕ) (r : Role) (i : Fin 2)
      (hk1 : (1:ℝ)<((2^k:ℕ):ℝ)) (hkN : 2^k≤N)
      (hV : ‖V‖ ≤ intervalVariation (2^k) (2^(k+1)) (longProfile k r (modeFrequency xi i))*
        ((N:ℝ)/l^(A+3))) :
      ‖(roleScalar ((2^k:ℕ):ℝ) r:ℂ)*V‖≤(N:ℝ)/l^A := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (roleScalar_pos hk1 r)]
    have hS := longRoleScalar_le_log N k r hk1 hkN hl1
    have hVar : intervalVariation (2^k) (2^(k+1)) (longProfile k r (modeFrequency xi i))≤(2+4*Real.pi)*l :=
      (longProfile_intervalVariation_le k r _ hk1).trans (by nlinarith only [hfreq i,hl1])
    calc
      _ ≤ (2*l)*(((2+4*Real.pi)*l)*((N:ℝ)/l^(A+3))) :=
        mul_le_mul hS (hV.trans (mul_le_mul_of_nonneg_right hVar (by positivity))) (norm_nonneg _) (by positivity)
      _ = (2*(2+4*Real.pi)/l)*((N:ℝ)/l^A) := by rw [pow_add]; field_simp
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right ((div_le_one hl).mpr hLog) (by positivity : 0≤(N:ℝ)/l^A)
  rw [hEq',norm_mul,show ‖centerPhase j xi‖=1 from Complex.norm_exp_ofReal_mul_I _,one_mul]
  rcases hBranch with ⟨hlo,hr,hsmall⟩|⟨hlo,hr,hsmall⟩
  · obtain ⟨k,hb',hk1⟩ := dyadic_of_lower_gt_one b₀ (by exact_mod_cast hlo)
    have hr' : r₀=.one ∨ r₀=.logarithm := by
      have hh : i₀.val < (roles (order 0).val).length := by rw [roles_length,←h₀]; exact i₀.isLt
      simpa only [List.getElem?_eq_getElem hh,Option.some.injEq,r₀] using hr
    have hkN : 2^k≤N := by rw [hb'] at hc₀; exact hc₀
    let F := longProfile k r₀ η₀
    have hMass := hShortMass (selectedCarrier b₁) f₁ (lower b₁:ℝ) (Nat.cast_nonneg _) hG₁ hsmall
    have hJ' : J*(2*lower b₀:ℝ)*(lower b₁:ℝ)≤36*Real.exp width*2^10*(N:ℝ)*l^10 := by
      refine le_trans ?_ hJoint
      gcongr
      linarith [Nat.cast_nonneg (α:=ℝ) (lower b₁)]
    have hH : ((2^(k+1):ℕ):ℝ) = 2*lower b₀ := by rw [hb']; simp [lower,pow_succ,mul_comm]
    have hMean := hMeanPay (selectedCarrier b₁) f₁ (2*lower b₀:ℝ) (lower b₁:ℝ)
      (by positivity) (Nat.cast_nonneg _) hG₁ hJ' (2^(k+1)) hH
    have hEst := hReserve Q S (selectedCarrier b₁) P rho w F f₁ (2^k) (2^(k+1))
      (Nat.floor z) hz1 hzx hP (fun q hq => (mem_Ioc.mp (hQ hq)).1) hcop hMass hMean
    rw [hb'] 
    change ‖twoLongJointSignedError Q S (Ioc (2^k) (2^(k+1))) (selectedCarrier b₁) N rho
      (fun m n v => w m*(f₀ n*f₁ v))‖≤_
    rw [jointError_scale Q S (Ioc (2^k) (2^(k+1))) (selectedCarrier b₁) N rho
      (fun m n v => w m*(f₀ n*f₁ v)) (fun m n v => w m*(F n*(brunRoughIndicator P n:ℂ)*f₁ v))
      (roleScalar ((2^k:ℕ):ℝ) r₀:ℂ) (by
        intro m hm n hn v hv
        rw [show f₀ n = _ from selectedLongCoefficient_eq_profile z (y 0) η₀ hz (order 0)
          pair.1 h₀ i₀ k hb' hk1 r₀ rfl hr' n hn]
        ring)]
    exact hFinal _ k r₀ 0 hk1 hkN hEst
  · obtain ⟨k,hb',hk1⟩ := dyadic_of_lower_gt_one b₁ (by exact_mod_cast hlo)
    have hr' : r₁=.one ∨ r₁=.logarithm := by
      have hh : i₁.val < (roles (order 1).val).length := by rw [roles_length,←h₁]; exact i₁.isLt
      simpa only [List.getElem?_eq_getElem hh,Option.some.injEq,r₁] using hr
    have hkN : 2^k≤N := by rw [hb'] at hc₁; exact hc₁
    let F := longProfile k r₁ η₁
    have hMass := hShortMass (selectedCarrier b₀) f₀ (lower b₀:ℝ) (Nat.cast_nonneg _) hG₀ hsmall
    have hJ' : J*(2*lower b₁:ℝ)*(lower b₀:ℝ)≤36*Real.exp width*2^10*(N:ℝ)*l^10 := by
      calc
        _ = J*(lower b₀:ℝ)*(2*lower b₁:ℝ) := by ring
        _ ≤ _ := by
          refine le_trans ?_ hJoint
          gcongr
          linarith [Nat.cast_nonneg (α:=ℝ) (lower b₀)]
    have hH : ((2^(k+1):ℕ):ℝ) = 2*lower b₁ := by rw [hb']; simp [lower,pow_succ,mul_comm]
    have hMean := hMeanPay (selectedCarrier b₀) f₀ (2*lower b₁:ℝ) (lower b₀:ℝ)
      (by positivity) (Nat.cast_nonneg _) hG₀ hJ' (2^(k+1)) hH
    have hEst := hReserve Q S (selectedCarrier b₀) P rho w F f₀ (2^k) (2^(k+1))
      (Nat.floor z) hz1 hzx hP (fun q hq => (mem_Ioc.mp (hQ hq)).1) hcop hMass hMean
    rw [joint_swap, hb']
    change ‖twoLongJointSignedError Q S (Ioc (2^k) (2^(k+1))) (selectedCarrier b₀) N rho
      (fun m n v => w m*(f₀ v*f₁ n))‖≤_
    rw [jointError_scale Q S (Ioc (2^k) (2^(k+1))) (selectedCarrier b₀) N rho
      (fun m n v => w m*(f₀ v*f₁ n)) (fun m n v => w m*(F n*(brunRoughIndicator P n:ℂ)*f₀ v))
      (roleScalar ((2^k:ℕ):ℝ) r₁:ℂ) (by
        intro m hm n hn v hv
        rw [show f₁ n = _ from selectedLongCoefficient_eq_profile z (y 1) η₁ hz (order 1)
          pair.2 h₁ i₁ k hb' hk1 r₁ rfl hr' n hn]
        ring)]
    exact hFinal _ k r₁ 1 hk1 hkN hEst

end
end ImbalancedChen.P3BActualWideOneBrunRetainedModes


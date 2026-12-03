import ImbalancedChen.P3BM001ActualSquareE2W4CauchyRatio
import ImbalancedChen.P3BM001ActualSquareE2W4PoissonDyadic
import Batteries.Tactic.OpenPrivate

/-! Assemble all retained nonzero Poisson modes of the original W4 block.
The actual nonzero beta support determines the signed dyadic charts, and
the kernel's common cutoff determines the frequency blocks. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset CommonIntervalFourier
open scoped BigOperators
open private source_output_bounds from ImbalancedChen.Part3LichtmanSignedDifferenceMultiplicity
open private f041Physical_atom_caps from ImbalancedChen.P3BM001ActualSquareE2PhysicalCaps

private theorem chart_length_iff {n j : ℕ} (hn : 0 < n) :
    ((2:ℝ)^j ≤ (n:ℝ) ∧ (n:ℝ) < 2*(2:ℝ)^j) ↔ Nat.log2 n = j := by
  rw [Nat.log2_eq_log_two]
  constructor
  · rintro ⟨hlo,hhi⟩
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · exact_mod_cast hlo
    · rw [pow_succ,Nat.mul_comm]
      exact_mod_cast hhi
  · intro h
    have hlo := Nat.pow_log_le_self 2 hn.ne'
    have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) n
    rw [h] at hlo hhi
    rw [pow_succ,Nat.mul_comm] at hhi
    exact ⟨by exact_mod_cast hlo,by exact_mod_cast hhi⟩

private theorem log_count_le_rpow {n : ℕ} {x M δ : ℝ}
    (hx : 1 ≤ x) (hM : 0 ≤ M) (hδ : 0 < δ) (hn : (n:ℝ) ≤ x^M) :
    ((Nat.log 2 n+1:ℕ):ℝ) ≤ (1+M/(δ*Real.log 2))*x^δ := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoeff : 0 ≤ M/Real.log 2 := by positivity
  have hpow : 1 ≤ x^δ := Real.one_le_rpow hx hδ.le
  have hlog : (Nat.log 2 n:ℝ) ≤ (M/Real.log 2)*Real.log x := by
    by_cases h : n = 0
    · subst n
      simp only [Nat.log_zero_right, Nat.cast_zero]
      exact mul_nonneg hcoeff (Real.log_nonneg hx)
    have hbase : (2:ℝ)^(Nat.log 2 n) ≤ (n:ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 h
    have hh := Real.log_le_log (show 0 < (2:ℝ)^(Nat.log 2 n) by positivity) (hbase.trans hn)
    rw [Real.log_pow,Real.log_rpow hx0] at hh
    calc
      _ ≤ (M*Real.log x)/(Real.log 2) := (le_div_iff₀ hlog2).mpr hh
      _ = _ := by ring
  have hrest := mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hx0.le hδ) hcoeff
  push_cast
  calc
    _ ≤ (M/Real.log 2)*Real.log x+1 := add_le_add hlog (le_refl (1:ℝ))
    _ ≤ (M/Real.log 2)*(x^δ/δ)+x^δ := add_le_add hrest hpow
    _ = _ := by ring

set_option maxHeartbeats 1400000 in
private theorem f041ActualBeta_rectangular_charts {δ : ℝ} (hδ : 0 < δ) :
    ∃ Kb : ℝ, 0 < Kb ∧
      ∀ {B : ℕ} {σ κ c₀ : ℝ} {a : MediumAtom}
        (_ha : MediumAdmissible B σ κ c₀ a) (_hσ : 0 < σ)
        {j k d w sep b₁ b₂ : ℕ} {i : Fin 3} {y : E2GridIndex → ℕ}
        {t : ZMod (f041FourierPeriod a)} {p₁ p₂ u₁ u₂ : ℕ × ℕ}
        (p : F041W4Block)
        (_hd : d ∈ dyadicCarrier j) (_hw : w ∈ dyadicCarrier k)
        (_hLam : actualDispersionLambda a d w ≠ 0)
        (_hSlice : f041W2RoughSlice a d k sep (actualSquareE2Cutoff a j k)
          i y b₁ b₂ t p₁ p₂ u₁ u₂ ≠ 0)
        (_hp : p ∈ f041W4RectangularOccupiedBlocks a d (2^u₁.2) (2^u₂.2) (2^u₂.1) i),
      let H := actualSquareE2Cutoff a j k
      let S := (2:ℕ)^u₁.1
      let β := f041ActualBeta a k S i y p₁ t H p
      let T := ((f041BetaImage a k S i y H p).filter (fun q => q.1 ≠ 0)).filter
        (fun q => a.residue.natAbs.Coprime q.2)
      ∃ charts : Finset (Bool × ℕ × ℕ),
        (charts.card:ℝ) ≤ 2*(Kb*a.scale^δ)^2 ∧
        (∀ s ∈ charts, (2:ℝ)^s.2.1 ≤ a.scale^(100:ℝ) ∧ (2:ℝ)^s.2.2 ≤ a.scale^(100:ℝ)) ∧
        ∀ f : F041BetaKey → ℂ,
          (∑ q ∈ T, β q*f q) = ∑ s ∈ charts,
            ∑ q ∈ f041SignedDyadicBetaCarrier a k S i y H p (2^s.2.1) (2^s.2.2) s.1,
              β q*f q := by
  let Kb := 1+100/(δ*Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Kb,by dsimp [Kb]; positivity,?_⟩
  intro B σ κ c₀ a ha hσ j k d w sep b₁ b₂ i y t p₁ p₂ u₁ u₂ p hd hw hLam hSlice hp
    H S β T
  let x := a.scale
  let P := (T.filter (fun q => β q ≠ 0))
  let chart (q : F041BetaKey) : Bool × ℕ × ℕ :=
    (decide (q.1 < 0), q.1.natAbs.log2, q.2.log2)
  let charts := P.image chart
  let U (s : Bool × ℕ × ℕ) := f041SignedDyadicBetaCarrier a k S i y H p (2^s.2.1) (2^s.2.2) s.1
  let dmax : ℕ := ⌊x^(100:ℝ)⌋₊
  let W := range (dmax.log2+1)
  let F : ℝ := 2^p.2.2
  obtain ⟨hx,hS,hH,hSc,hHc,hFc,_⟩ := f041Rectangular_physicalCaps ha hσ hd hw hLam hSlice hp
  obtain ⟨hx2,hUx,_,hQ2x,hQ3x⟩ := f041Physical_atom_caps ha hσ
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hSn : 1 ≤ (S:ℝ) := by exact_mod_cast hS
  have hF1 : 1 ≤ F := by dsimp [F]; exact one_le_pow₀ (by norm_num)
  have hkey (q : F041BetaKey) (hq : q ∈ P) :
      q.1 ≠ 0 ∧ 0 < q.2 ∧ (q.1.natAbs:ℝ) ≤ x^(100:ℝ) ∧ (q.2:ℝ) ≤ x^(100:ℝ) := by
    obtain ⟨hT,hβ⟩ := mem_filter.mp hq
    have hq1 := (mem_filter.mp (mem_filter.mp hT).1).2
    change f041ActualBeta a k S i y p₁ t H p q ≠ 0 at hβ
    rw [f041ActualBeta_eq_active] at hβ
    obtain ⟨v,hv,_⟩ := exists_ne_zero_of_sum_ne_zero hβ
    have hv' := mem_filter.mp hv
    have hgate := (mem_filter.mp hv'.1).2.1
    have hH1 : 1 ≤ H := by
      have hz := abs_pos.mpr hgate.2.1
      have hi : (1:ℤ) ≤ |f041W4H H v.1| := by omega
      exact (show (1:ℝ) ≤ |(f041W4H H v.1:ℝ)| by exact_mod_cast hi).trans hgate.2.2
    have htuple := f041BetaPositiveTuple_mem a k S i y H p v hv'.1 (by rw [hv'.2]; exact hq1)
    have hb := source_output_bounds hSn hH1 hF1 htuple
    rw [f041BetaPositiveTuple_output,hv'.2] at hb
    have hlow : (16:ℝ) ≤ x^(4:ℝ) := by
      rw [show x^(4:ℝ) = x^(4:ℕ) from Real.rpow_natCast x 4]
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hx2 4
      norm_num at hh
      exact hh
    have hSc' : (S:ℝ) ≤ x^(32:ℝ) := hSc
    have hFc' : F ≤ x^(32:ℝ) := hFc
    refine ⟨hq1,hb.1,?_,?_⟩
    · calc
        _ ≤ 8*F*H*S := hb.2.2.2.le
        _ = 8*(F*H*(S:ℝ)) := by ring
        _ ≤ x^(4:ℝ)*(x^(32:ℝ)*x^(32:ℝ)*x^(32:ℝ)) := by
          have h8 : (8:ℝ) ≤ x^(4:ℝ) := (by norm_num : (8:ℝ) ≤ 16).trans hlow
          gcongr
        _ = _ := by
          rw [← mul_assoc,← mul_assoc,← Real.rpow_add hx0,← Real.rpow_add hx0,← Real.rpow_add hx0]
          norm_num
    · calc
        _ ≤ 4*(S:ℝ)^2 := hb.2.2.1.le
        _ ≤ x^(4:ℝ)*(x^(32:ℝ)*x^(32:ℝ)) := by
          rw [pow_two]
          have h4 : (4:ℝ) ≤ x^(4:ℝ) := (by norm_num : (4:ℝ) ≤ 16).trans hlow
          gcongr
        _ ≤ _ := by
          rw [← mul_assoc,← Real.rpow_add hx0,← Real.rpow_add hx0]
          exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hfibre (s : Bool × ℕ × ℕ) :
      P.filter (fun q => chart q = s) = (U s).filter (fun q => β q ≠ 0) := by
    rcases s with ⟨sign,r,v⟩
    ext q
    constructor
    · intro hh
      obtain ⟨hq,hc⟩ := mem_filter.mp hh
      obtain ⟨hT,hβ⟩ := mem_filter.mp hq
      obtain ⟨hqn,hqc⟩ := mem_filter.mp hT
      obtain ⟨hqI,hne⟩ := mem_filter.mp hqn
      obtain ⟨_,hq0,_,_⟩ := hkey q hq
      have hs : decide (q.1 < 0) = sign := congrArg Prod.fst hc
      have hr : q.1.natAbs.log2 = r := congrArg (fun s => s.2.1) hc
      have hv : q.2.log2 = v := congrArg (fun s => s.2.2) hc
      have hsign : if sign then q.1 < 0 else 0 < q.1 := by
        cases sign
        · simp only [Bool.false_eq_true, if_false]
          have hh := of_decide_eq_false hs
          omega
        · simpa only [if_true] using of_decide_eq_true hs
      have hR := (chart_length_iff (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne))).mpr hr
      have hZ := (chart_length_iff hq0).mpr hv
      exact mem_filter.mpr
        ⟨mem_filter.mpr ⟨hqI,hne,hsign,hR.1,hR.2,hZ.1,hZ.2,hqc⟩,hβ⟩
    · intro hh
      obtain ⟨hU,hβ⟩ := mem_filter.mp hh
      obtain ⟨hqI,hne,hs,hlo,hhi,hzlo,hzhi,hqc⟩ := mem_filter.mp hU
      have hT : q ∈ T := mem_filter.mpr ⟨mem_filter.mpr ⟨hqI,hne⟩,hqc⟩
      have hqP : q ∈ P := mem_filter.mpr ⟨hT,hβ⟩
      have hq0 := (hkey q hqP).2.1
      have hr := (chart_length_iff (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne))).mp ⟨hlo,hhi⟩
      have hv := (chart_length_iff hq0).mp ⟨hzlo,hzhi⟩
      have hsign : decide (q.1 < 0) = sign := by
        cases sign
        · change 0 < q.1 at hs
          exact decide_eq_false (not_lt.mpr hs.le)
        · exact decide_eq_true (by simpa only [if_true] using hs)
      exact mem_filter.mpr ⟨hqP,by simp only [chart, hsign,hr,hv]⟩
  have hsumFilter (A : Finset F041BetaKey) (f : F041BetaKey → ℂ) :
      (∑ q ∈ A.filter (fun q => β q ≠ 0), β q*f q) = ∑ q ∈ A, β q*f q := by
    simp only [sum_filter]
    apply sum_congr rfl
    intro q _
    by_cases h : β q = 0 <;> simp [h]
  have hsum (f : F041BetaKey → ℂ) :
      (∑ q ∈ T, β q*f q) = ∑ s ∈ charts, ∑ q ∈ U s, β q*f q := by
    have hm (q : F041BetaKey) (hq : q ∈ P) : chart q ∈ charts := mem_image_of_mem chart hq
    have hh := (sum_fiberwise_of_maps_to hm (fun q => β q*f q)).symm
    simp only [hfibre,hsumFilter] at hh
    exact (hsumFilter T f).symm.trans hh
  have hchartSize : (charts.card:ℝ) ≤ 2*(Kb*x^δ)^2 := by
    have hsub : charts ⊆ (univ : Finset Bool) ×ˢ (W ×ˢ W) := by
      intro s hs
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hs
      obtain ⟨_,_,hr,hz⟩ := hkey q hq
      have hr' : q.1.natAbs ≤ dmax := Nat.le_floor hr
      have hz' : q.2 ≤ dmax := Nat.le_floor hz
      simp only [chart,mem_product,mem_univ,true_and,W,mem_range,Nat.lt_succ_iff,
        Nat.log2_eq_log_two]
      exact ⟨Nat.log_mono_right hr',Nat.log_mono_right hz'⟩
    have hW : (W.card:ℝ) ≤ Kb*x^δ := by
      dsimp only [W,Kb]
      rw [card_range,Nat.log2_eq_log_two]
      exact log_count_le_rpow hx (by norm_num) hδ (Nat.floor_le (by positivity))
    calc
      _ ≤ (((univ : Finset Bool) ×ˢ (W ×ˢ W)).card:ℝ) := by exact_mod_cast card_le_card hsub
      _ = 2*(W.card:ℝ)^2 := by simp only [card_product,Fintype.card_bool,card_univ,Nat.cast_mul,Nat.cast_ofNat,pow_two]
      _ ≤ _ := by gcongr
  refine ⟨charts,hchartSize,?_,hsum⟩
  intro s hs
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hs
  obtain ⟨hn,hz,huCap,hzCap⟩ := hkey q hq
  exact ⟨((chart_length_iff (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hn))).mpr rfl).1.trans huCap,
    ((chart_length_iff hz).mpr rfl).1.trans hzCap⟩

private theorem f041Rectangular_modulus_cap
    {B : ℕ} {σ κ c₀ : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B σ κ c₀ a) (hσ : 0 < σ)
    {d k sep b₁ b₂ : ℕ} {i : Fin 3} {y : E2GridIndex → ℕ} {H : ℝ}
    {t : ZMod (f041FourierPeriod a)} {p₁ p₂ u₁ u₂ : ℕ × ℕ}
    (p : F041W4Block) (hd : 0 < d)
    (hSlice : f041W2RoughSlice a d k sep H i y b₁ b₂ t p₁ p₂ u₁ u₂ ≠ 0)
    (hp : p ∈ f041W4RectangularOccupiedBlocks a d (2^u₁.2) (2^u₂.2) (2^u₂.1) i) :
    (2:ℝ)^p.2.1 ≤ a.scale^(8:ℝ) := by
  let x := a.scale
  let C : ℝ := 2^p.2.1
  obtain ⟨hx2,hUx,_,hQ2x,hQ3x⟩ := f041Physical_atom_caps ha hσ
  obtain ⟨_,_,z,hz,_,_⟩ := f041W2RoughSlice_nonzero_factors hSlice
  obtain ⟨hs,hr⟩ := mem_product.mp hz
  obtain ⟨hcR,hcS⟩ := f041OccupiedRoughBlock_cap a (2^u₂.2) (2^u₂.1)
    ⟨z.2,by simpa only [dyadicCarrier,pow_succ,Nat.mul_comm] using hr⟩
    ⟨z.1,by simpa only [dyadicCarrier,pow_succ,Nat.mul_comm] using hs⟩
  have hCbank := (f041RectangularOccupiedW4_caps ha d (2^u₁.2) (2^u₂.2) (2^u₂.1) i
    hd (by positivity) (by positivity) (by positivity) p hp).2.1
  have hRcx : ((2^u₂.2:ℕ):ℝ) ≤ 2*x :=
    hcR.trans (mul_le_mul_of_nonneg_left hQ3x (by norm_num))
  have hScx : ((2^u₂.1:ℕ):ℝ) ≤ 2*x :=
    hcS.trans (mul_le_mul_of_nonneg_left hQ2x (by norm_num))
  change C ≤ x^(8:ℝ)
  have hC : C ≤ x^(8:ℝ) := by
    have h32 : (32:ℝ) ≤ x^(5:ℕ) := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hx2 5
      norm_num at hh
      exact hh
    calc
      _ ≤ 8*a.U*((2^u₂.2:ℕ):ℝ)*((2^u₂.1:ℕ):ℝ) := hCbank
      _ ≤ 8*x*(2*x)*(2*x) := by gcongr
      _ = 32*x^3 := by ring
      _ ≤ x^5*x^3 := by gcongr
      _ = _ := by
        rw [show x^(8:ℝ) = x^(8:ℕ) from Real.rpow_natCast x 8]
        ring
  exact hC

set_option maxHeartbeats 1400000 in
private theorem f041ActualBeta_rectangular_retained_assembly {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {B : ℕ} {σ κ c₀ : ℝ} {a : MediumAtom}
        (_ha : MediumAdmissible B σ κ c₀ a) (_hσ : 0 < σ)
        {j k d w sep b₁ b₂ : ℕ} {i : Fin 3} {y : E2GridIndex → ℕ}
        {t : ZMod (f041FourierPeriod a)} {p₁ p₂ u₁ u₂ : ℕ × ℕ}
        (p : F041W4Block)
        (_hd : d ∈ dyadicCarrier j) (_hw : w ∈ dyadicCarrier k)
        (_hLam : actualDispersionLambda a d w ≠ 0)
        (_hSlice : f041W2RoughSlice a d k sep (actualSquareE2Cutoff a j k)
          i y b₁ b₂ t p₁ p₂ u₁ u₂ ≠ 0)
        (_hp : p ∈ f041W4RectangularOccupiedBlocks a d (2^u₁.2) (2^u₂.2) (2^u₂.1) i)
        (M : ℝ) (_hM : 0 ≤ M),
      let H := actualSquareE2Cutoff a j k
      let S := (2:ℕ)^u₁.1
      let β := f041ActualBeta a k S i y p₁ t H p
      let T := ((f041BetaImage a k S i y H p).filter (fun q => q.1 ≠ 0)).filter
        (fun q => a.residue.natAbs.Coprime q.2)
      let X := a.scale^η
      let J := f041CommonPoissonCutoff ((2:ℝ)^p.1) ((2:ℝ)^p.2.1) X
      let prefactor := a.U^2/(a.Q1^2*(2:ℝ)^u₁.2*(2:ℝ)^u₂.2*((2:ℝ)^u₁.1)^2*(2:ℝ)^u₂.1)
      let normalization := prefactor/(a.U^2/a.Q1)^2
      (∀ (u v r : ℕ) (negativeU negativeM : Bool),
        (commonBlock J r).Nonempty →
        normalization *
          ‖∑ q ∈ f041SignedDyadicBetaCarrier a k S i y H p (2^u) (2^v) negativeU,
            β q * f041BetaKernelSignedPoissonBlock a p q X r negativeM‖ ≤ M) →
      normalization * ‖∑ q ∈ T, β q * f041BetaKernelCommonNonzeroPoisson a p q X‖ ≤
        K*a.scale^ε*M := by
  let δ := ε/3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Kb,hKb,hcharts⟩ := f041ActualBeta_rectangular_charts hδ
  let Kf := 1+(η+8)/(δ*Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKf : 0 < Kf := by dsimp [Kf]; positivity
  refine ⟨4*Kb^2*Kf,by positivity,?_⟩
  intro B σ κ c₀ a ha hσ j k d w sep b₁ b₂ i y t p₁ p₂ u₁ u₂ p hd hw hLam hSlice hp M hM
    H S β T X J prefactor normalization hBlocks
  let x := a.scale
  obtain ⟨charts,hchartSize,_,hsum⟩ := hcharts ha hσ p hd hw hLam hSlice hp
  let U (s : Bool × ℕ × ℕ) := f041SignedDyadicBetaCarrier a k S i y H p (2^s.2.1) (2^s.2.2) s.1
  let frequencies := range (Nat.log 2 J+1)
  let C : ℝ := 2^p.2.1
  let D : ℝ := 2^p.1
  let g := normalization
  let retained (q : F041BetaKey) := f041BetaKernelCommonNonzeroPoisson a p q X
  let mode (r : ℕ) (s : Bool) := fun q => f041BetaKernelSignedPoissonBlock a p q X r s
  have hx : 1 ≤ x := one_le_mul_of_one_le_of_one_le ha.1 ha.2.1
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hD1 : 1 ≤ D := by dsimp [D]; exact one_le_pow₀ (by norm_num)
  have hg : 0 ≤ g := by dsimp [g,normalization,prefactor]; positivity
  have hfreqSize : (frequencies.card:ℝ) ≤ Kf*x^δ := by
    have hC : C ≤ x^(8:ℝ) := f041Rectangular_modulus_cap ha hσ p (dyadicCarrier_pos hd) hSlice hp
    have hJ : (J:ℝ) ≤ x^(η+8) := by
      change (⌊(C/D)*X⌋₊:ℝ) ≤ _
      calc
        _ ≤ (C/D)*X := Nat.floor_le (by positivity)
        _ ≤ C*X := mul_le_mul_of_nonneg_right (div_le_self (by dsimp [C]; positivity) hD1) hX
        _ ≤ x^(8:ℝ)*x^η := by dsimp only [X]; gcongr
        _ = _ := by rw [← Real.rpow_add hx0]; ring_nf
    dsimp only [frequencies,Kf]
    rw [card_range]
    exact log_count_le_rpow hx (by positivity) hδ hJ

  have hall (s : Bool × ℕ × ℕ) (r : ℕ) (e : Bool) :
      g*‖∑ q ∈ U s, β q * mode r e q‖ ≤ M := by
    by_cases hr : (commonBlock J r).Nonempty
    · exact hBlocks s.2.1 s.2.2 r s.1 e hr
    · have hh : commonBlock J r = ∅ := not_nonempty_iff_eq_empty.mp hr
      have hz (q : F041BetaKey) : mode r e q = 0 := by
        dsimp only [mode,f041BetaKernelSignedPoissonBlock]
        change (∑ c ∈ _, if q.2.Coprime c then _ * ∑ n ∈ commonBlock J r, _ else 0) = 0
        rw [hh]
        simp
      simp only [hz,mul_zero,sum_const_zero,norm_zero]
      exact hM
  have hchart (s : Bool × ℕ × ℕ) :
      g*‖∑ q ∈ U s, β q * retained q‖ ≤ (frequencies.card:ℝ)*(2*M) := by
    have hsplit :
        (∑ q ∈ U s, β q * retained q) =
          ∑ r ∈ frequencies, ((∑ q ∈ U s, β q*mode r false q) +
            ∑ q ∈ U s, β q*mode r true q) := by
      dsimp only [retained]
      simp_rw [f041BetaKernelCommonNonzeroPoisson_eq_sum_signed_dyadic, mul_sum, mul_add]
      rw [sum_comm]
      simp only [mode,frequencies,J,sum_add_distrib]
    rw [hsplit]
    calc
      _ ≤ g*∑ r ∈ frequencies,
          (‖∑ q ∈ U s, β q*mode r false q‖+‖∑ q ∈ U s, β q*mode r true q‖) := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_add_le _ _)) hg
      _ = ∑ r ∈ frequencies,
          (g*‖∑ q ∈ U s, β q*mode r false q‖+g*‖∑ q ∈ U s, β q*mode r true q‖) := by
        simp only [mul_sum,mul_add]
      _ ≤ ∑ _ ∈ frequencies, (2*M) := by
        apply sum_le_sum
        intro r _
        linarith only [hall s r false,hall s r true]
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  change g*‖∑ q ∈ T, β q*retained q‖ ≤ _
  rw [hsum retained]
  calc
    _ ≤ ∑ s ∈ charts, g*‖∑ q ∈ U s, β q*retained q‖ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hg
    _ ≤ ∑ _ ∈ charts, (frequencies.card:ℝ)*(2*M) := sum_le_sum fun s _ => hchart s
    _ = (charts.card:ℝ)*((frequencies.card:ℝ)*(2*M)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (2*(Kb*x^δ)^2)*((Kf*x^δ)*(2*M)) := by gcongr
    _ = (4*Kb^2*Kf)*(x^δ*x^δ*x^δ)*M := by ring
    _ = _ := by rw [← Real.rpow_add hx0,← Real.rpow_add hx0,show δ+δ+δ=ε by dsimp [δ]; ring]

/- The actual Eq25 bound for each retained block yields the full normalized
retained contribution of the original smooth W4 decomposition. -/
set_option maxHeartbeats 1400000 in
theorem f041ActualBeta_rectangular_retained_return {η ε σ κ : ℝ}
    (hη : 0 < η) (hε : 0 < ε) (hσ : 0 < σ) (hκ : 0 ≤ κ) :
    ∃ K x₀ : ℝ, 0 < K ∧ 1 < x₀ ∧
      ∀ {B : ℕ} {c₀ : ℝ} {a : MediumAtom}
        (_ha : MediumAdmissible B σ κ c₀ a)
        {j k d w sep b₁ b₂ : ℕ} {i : Fin 3} {y : E2GridIndex → ℕ}
        {t : ZMod (f041FourierPeriod a)} {p₁ p₂ u₁ u₂ : ℕ × ℕ}
        (p : F041W4Block)
        (_hd : d ∈ dyadicCarrier j) (_hw : w ∈ dyadicCarrier k)
        (_hLam : actualDispersionLambda a d w ≠ 0)
        (_hSlice : f041W2RoughSlice a d k sep (actualSquareE2Cutoff a j k)
          i y b₁ b₂ t p₁ p₂ u₁ u₂ ≠ 0)
        (_hp : p ∈ f041W4RectangularOccupiedBlocks a d (2^u₁.2) (2^u₂.2) (2^u₂.1) i)
        (_hRes : a.residue ≠ 0) (_hx : x₀ ≤ a.scale)
        (Kblock : ℝ) (_hKblock : 0 ≤ Kblock),
      let H := actualSquareE2Cutoff a j k
      let S := (2:ℕ)^u₁.1
      let β := f041ActualBeta a k S i y p₁ t H p
      let T := ((f041BetaImage a k S i y H p).filter (fun q => q.1 ≠ 0)).filter
        (fun q => a.residue.natAbs.Coprime q.2)
      let X := a.scale^η
      let J := f041CommonPoissonCutoff ((2:ℝ)^p.1) ((2:ℝ)^p.2.1) X
      let prefactor := a.U^2/(a.Q1^2*(2:ℝ)^u₁.2*(2:ℝ)^u₂.2*((2:ℝ)^u₁.1)^2*(2:ℝ)^u₂.1)
      let normalization := prefactor/(a.U^2/a.Q1)^2
      (∀ (u v r : ℕ) (negativeU negativeM : Bool),
        (commonBlock J r).Nonempty →
        let Tuv := f041SignedDyadicBetaCarrier a k S i y H p (2^u) (2^v) negativeU
        let Bν := fun ν => Real.sqrt (∑ q ∈ f041CoprimePacketFibre a Tuv ν, ‖β q‖^2)
        let Ball := Real.sqrt (∑ q ∈ Tuv, ‖β q‖^2)
        ‖∑ q ∈ Tuv, β q * f041BetaKernelSignedPoissonBlock a p q X r negativeM‖^2 ≤
          (Kblock*a.scale^(ε/2)) *
            SpectralReturn25.eq25Cost (a.residue.natAbs:ℝ) (2^u) (2^p.2.1) (2^p.1) (2^v)
              (7/32) (f041CoprimePacketIndices a Tuv) Bν Ball) →
      normalization * ‖∑ q ∈ T, β q * f041BetaKernelCommonNonzeroPoisson a p q X‖ ≤
        K*Real.sqrt Kblock*a.scale^(ε+(κ-15*σ)/2) := by
  let e := ε/2
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨Ksum,hKsum,hsum⟩ := f041ActualBeta_rectangular_retained_assembly hη he
  obtain ⟨Kr,x₀,hKr,hx₀,hratio⟩ := f041ActualBeta_rectangular_return_cauchyRatio he hσ hκ
  refine ⟨Ksum*Real.sqrt (384*Kr),x₀,by positivity,hx₀,?_⟩
  intro B c₀ a ha j k d w sep b₁ b₂ i y t p₁ p₂ u₁ u₂ p hd hw hLam hSlice hp hRes hx Kblock hKblock
    H S β T X J prefactor normalization hBlock
  let x := a.scale
  have hx0 : 0 < x := mul_pos (zero_lt_one.trans_le ha.1) (zero_lt_one.trans_le ha.2.1)
  let M := Real.sqrt Kblock*Real.sqrt (384*Kr)*x^(e+(κ-15*σ)/2)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hMsq : M^2 = (Kblock*x^e)*((384*Kr)*x^(e+κ-15*σ)) := by
    dsimp [M]
    rw [mul_pow,mul_pow,Real.sq_sqrt hKblock,Real.sq_sqrt (by positivity : 0 ≤ 384*Kr),
      ← Real.rpow_mul_natCast hx0.le]
    norm_num only [Nat.cast_ofNat]
    rw [show (e+(κ-15*σ)/2)*(2:ℝ) = e+(e+κ-15*σ) by ring, Real.rpow_add hx0]
    ring
  have hNorm : 0 ≤ normalization := by dsimp [normalization,prefactor]; positivity
  have hblockNorm (u v r : ℕ) (negativeU negativeM : Bool) (hr : (commonBlock J r).Nonempty) :
      normalization *
        ‖∑ q ∈ f041SignedDyadicBetaCarrier a k S i y H p (2^u) (2^v) negativeU,
          β q*f041BetaKernelSignedPoissonBlock a p q X r negativeM‖ ≤ M := by
    let Tuv := f041SignedDyadicBetaCarrier a k S i y H p (2^u) (2^v) negativeU
    let Bν := fun ν => Real.sqrt (∑ q ∈ f041CoprimePacketFibre a Tuv ν, ‖β q‖^2)
    let Ball := Real.sqrt (∑ q ∈ Tuv, ‖β q‖^2)
    let P := SpectralReturn25.eq25Cost (a.residue.natAbs:ℝ) (2^u) (2^p.2.1) (2^p.1) (2^v)
      (7/32) (f041CoprimePacketIndices a Tuv) Bν Ball
    let freq := ∑ q ∈ Tuv, β q*f041BetaKernelSignedPoissonBlock a p q X r negativeM
    have hW : ‖freq‖^2 ≤ (Kblock*x^e)*P := hBlock u v r negativeU negativeM hr
    have hR : prefactor^2*P/(a.U^2/a.Q1)^4 ≤ (384*Kr)*x^(e+κ-15*σ) := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using
        (hratio ha p (2^u) (2^v) negativeU hd hw hLam hSlice hp hRes (by positivity) (by positivity) hx).2
    apply (sq_le_sq₀ (mul_nonneg hNorm (norm_nonneg freq)) hM).mp
    rw [hMsq]
    calc
      (normalization*‖freq‖)^2 = (prefactor^2/(a.U^2/a.Q1)^4)*‖freq‖^2 := by
        dsimp only [normalization]
        ring
      _ ≤ (prefactor^2/(a.U^2/a.Q1)^4)*((Kblock*x^e)*P) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
      _ = (Kblock*x^e)*(prefactor^2*P/(a.U^2/a.Q1)^4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hR (by positivity)
  have hh := hsum ha hσ p hd hw hLam hSlice hp M hM hblockNorm
  calc
    _ ≤ Ksum*x^e*M := hh
    _ = (Ksum*Real.sqrt (384*Kr))*Real.sqrt Kblock*
        (x^e*x^(e+(κ-15*σ)/2)) := by dsimp only [M]; ring
    _ = _ := by
      rw [← Real.rpow_add hx0,show e+(e+(κ-15*σ)/2)=ε+(κ-15*σ)/2 by dsimp [e]; ring]

end
end ImbalancedChen.Part3.M001

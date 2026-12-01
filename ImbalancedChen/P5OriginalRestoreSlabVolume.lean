import ImbalancedChen.FinitePiIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! The exact weighted-box CDF used in the frozen fourth-restoration
certificate. Successive Fubini slices give finite differences of positive
powers; the result is the actual Lebesgue volume, not a surrogate. -/
namespace ImbalancedChen.RestoreSlabVolume

noncomputable section
open Set MeasureTheory
open scoped BigOperators Interval

def region {n : ℕ} (lo hi w : Fin n → ℝ) (s : ℝ) : Set (Fin n → ℝ) :=
  {t | (∀ i, t i ∈ Ioo (lo i) (hi i)) ∧ ∑ i,w i*t i < s}

def cdf {n : ℕ} (lo hi w : Fin n → ℝ) (s : ℝ) : ℝ :=
  ∫ _ in region lo hi w s, (1:ℝ)

theorem region_measurable {n : ℕ} (lo hi w : Fin n → ℝ) (s : ℝ) :
    MeasurableSet (region lo hi w s) := by
  have hbox : MeasurableSet (univ.pi fun i : Fin n => Ioo (lo i) (hi i)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hs : Continuous (fun t : Fin n → ℝ => ∑ i,w i*t i) := by fun_prop
  convert hbox.inter (isOpen_lt hs (continuous_const : Continuous (fun _ : Fin n → ℝ => s))).measurableSet using 1
  ext t
  simp [region]

theorem cdf_eq_volume {n : ℕ} (lo hi w : Fin n → ℝ) (s : ℝ) :
    cdf lo hi w s = volume.real (region lo hi w s) := by
  simp [cdf]

private theorem region_integrable {n : ℕ} (lo hi w : Fin n → ℝ) (s : ℝ) :
    Integrable ((region lo hi w s).indicator (fun _ => (1:ℝ))) := by
  apply (integrable_indicator_iff (region_measurable lo hi w s)).2
  have hcompact : IsCompact {t : Fin n → ℝ | ∀ i,t i ∈ Icc (lo i) (hi i)} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  apply (continuous_const.continuousOn.integrableOn_compact hcompact).mono_set
  intro t ht
  exact fun i => ⟨(ht.1 i).1.le,(ht.1 i).2.le⟩

private theorem region_cons {n : ℕ} (lo hi w : Fin (n+1) → ℝ)
    (s x : ℝ) (y : Fin n → ℝ) :
    Fin.cons x y ∈ region lo hi w s ↔ x ∈ Ioo (lo 0) (hi 0) ∧
      y ∈ region (fun i => lo i.succ) (fun i => hi i.succ) (fun i => w i.succ) (s-w 0*x) := by
  simp only [region,mem_ofPred_eq,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,
    Fin.sum_univ_succ]
  constructor
  · rintro ⟨⟨hx,hy⟩,hs⟩
    exact ⟨hx,hy,by linarith⟩
  · rintro ⟨hx,hy,hs⟩
    exact ⟨⟨hx,hy⟩,by linarith⟩

theorem cdf_succ {n : ℕ} (lo hi w : Fin (n+1) → ℝ) (s : ℝ) :
    cdf lo hi w s =
      ∫ x in Ioo (lo 0) (hi 0),
        cdf (fun i : Fin n => lo i.succ) (fun i => hi i.succ)
          (fun i => w i.succ) (s-w 0*x) := by
  unfold cdf
  rw [← integral_indicator (region_measurable lo hi w s),
    integral_fin_succ _ (region_integrable lo hi w s),
    ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ Ioo (lo 0) (hi 0)
  · rw [indicator_of_mem hx, ← integral_indicator (region_measurable _ _ _ _)]
    apply integral_congr_ae
    filter_upwards [] with y
    have he := region_cons lo hi w s x y
    by_cases hy : y ∈ region (fun i => lo i.succ) (fun i => hi i.succ)
          (fun i => w i.succ) (s-w 0*x)
    · rw [indicator_of_mem (he.mpr ⟨hx,hy⟩),indicator_of_mem hy]
    · rw [indicator_of_notMem (fun h => hy (he.mp h).2),indicator_of_notMem hy]
  · rw [indicator_of_notMem hx]
    have he : (fun y : Fin n → ℝ =>
      (region lo hi w s).indicator (fun _ => (1:ℝ)) (Fin.cons x y)) = 0 := by
      funext y
      exact indicator_of_notMem (fun h => hx ((region_cons lo hi w s x y).mp h).1) _
    rw [he]
    simp

theorem cdf_zero (lo hi w : Fin 0 → ℝ) (s : ℝ) :
    cdf lo hi w s = if 0<s then 1 else 0 := by
  unfold cdf
  rw [← integral_indicator (region_measurable lo hi w s),integral_fin_zero]
  by_cases hs : 0<s <;> simp [region,hs]

def diff (p : ℕ) (s : ℝ) : List ℝ → ℝ
  | [] => max s 0 ^ p
  | a::as => diff p s as - diff p (s-a) as

private theorem continuous_diff (p : ℕ) (ws : List ℝ) :
    Continuous (fun s => diff p s ws) := by
  induction ws with
  | nil => exact (continuous_id.max continuous_const).pow _
  | cons a as ih =>
      exact ih.sub (ih.comp (continuous_id.sub continuous_const))

private theorem integral_posPow {p : ℕ} (hp : 0<p) (a b : ℝ) (hab : a≤b) :
    (∫ x in a..b, max x 0 ^ p) =
      (max b 0 ^ (p+1) - max a 0 ^ (p+1))/((p:ℝ)+1) := by
  have hc : Continuous (fun x : ℝ => max x 0 ^ p) :=
    (continuous_id.max continuous_const).pow _
  by_cases hb : b ≤ 0
  · have he : (∫ x in a..b, max x 0 ^ p) = ∫ _ in a..b, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hab] at hx
      change max x 0 ^ p = 0
      rw [max_eq_right (hx.2.trans hb),zero_pow hp.ne']
    rw [he,max_eq_right hb,max_eq_right (hab.trans hb)]
    simp [hp.ne']
  · by_cases ha : 0≤a
    · have he : (∫ x in a..b, max x 0 ^ p) = ∫ x in a..b, x ^ p := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hab] at hx
        change max x 0 ^ p = x^p
        rw [max_eq_left (ha.trans hx.1)]
      rw [he,integral_pow,max_eq_left ha,max_eq_left (ha.trans hab)]
    · have ha' : a≤0 := le_of_not_ge ha
      have hb' : 0≤b := le_of_not_ge hb
      have hleft : (∫ x in a..(0:ℝ), max x 0 ^ p) = 0 := by
        calc
          _ = ∫ _ in a..(0:ℝ), (0:ℝ) := by
            apply intervalIntegral.integral_congr
            intro x hx
            rw [uIcc_of_le ha'] at hx
            change max x 0 ^ p = 0
            rw [max_eq_right hx.2,zero_pow hp.ne']
          _ = _ := by simp
      have hright : (∫ x in (0:ℝ)..b, max x 0 ^ p) = ∫ x in (0:ℝ)..b, x^p := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hb'] at hx
        change max x 0 ^ p = x^p
        rw [max_eq_left hx.1]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable a 0) (hc.intervalIntegrable 0 b),hleft,hright,
        integral_pow,max_eq_left hb',max_eq_right ha']
      simp

private theorem integral_diff {p : ℕ} (hp : 0<p) (ws : List ℝ)
    (s a b w : ℝ) (hab : a≤b) (hw : 0<w) :
    (∫ x in Ioo a b, diff p (s-w*x) ws) =
      (diff (p+1) (s-w*a) ws - diff (p+1) (s-w*b) ws)/(w*((p:ℝ)+1)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  induction ws generalizing s with
  | nil =>
      change (∫ x in a..b, (fun y : ℝ => max y 0 ^ p) (s-w*x)) = _
      rw [intervalIntegral.integral_comp_sub_mul (fun y : ℝ => max y 0 ^ p) hw.ne' s,
        integral_posPow hp _ _ (by nlinarith [mul_le_mul_of_nonneg_left hab hw.le])]
      simp only [diff,smul_eq_mul]
      field_simp [hw.ne', show (p:ℝ)+1≠0 by positivity]
  | cons d ds ih =>
      change (∫ x in a..b, diff p (s-w*x) ds - diff p (s-w*x-d) ds) = _
      have h1 : Continuous (fun x => diff p (s-w*x) ds) :=
        (continuous_diff p ds).comp (by fun_prop)
      have h2 : Continuous (fun x => diff p (s-w*x-d) ds) :=
        (continuous_diff p ds).comp (by fun_prop)
      rw [intervalIntegral.integral_sub (h1.intervalIntegrable a b) (h2.intervalIntegrable a b)]
      have he : (fun x => diff p (s-w*x-d) ds) =
          (fun x => diff p ((s-d)-w*x) ds) := by
        funext x
        congr 1
        ring
      rw [he,ih s,ih (s-d)]
      simp only [diff]
      have ha : s-d-w*a=s-w*a-d := by ring
      have hb : s-d-w*b=s-w*b-d := by ring
      rw [ha,hb]
      ring

/-- Exact weighted clipped Cartesian volume in every positive finite
dimension. Only Fubini and the positive-power primitive are used. -/
theorem cdf_eq_diff (n : ℕ) (lo hi w : Fin (n+1) → ℝ) (s : ℝ)
    (hbox : ∀ i,lo i≤hi i) (hw : ∀ i,0<w i) :
    cdf lo hi w s =
      diff (n+1) (s-∑ i,w i*lo i) (List.ofFn fun i => w i*(hi i-lo i)) /
        (((n+1).factorial:ℝ)*∏ i,w i) := by
  induction n generalizing s with
  | zero =>
      rw [cdf_succ]
      simp_rw [cdf_zero]
      have he : (fun x : ℝ => if 0<s-w 0*x then (1:ℝ) else 0) =
          (Iio (s/w 0)).indicator (fun _ => (1:ℝ)) := by
        funext x
        have hiff : 0<s-w 0*x ↔ x<s/w 0 := by
          rw [lt_div_iff₀ (hw 0)]
          constructor <;> intro h <;> linarith
        by_cases h : x<s/w 0 <;> simp [h,hiff]
      rw [he,setIntegral_indicator measurableSet_Iio]
      have hset : Ioo (lo 0) (hi 0) ∩ Iio (s/w 0) = Ioo (lo 0) (min (hi 0) (s/w 0)) := by
        ext x
        simp only [mem_inter_iff,mem_Ioo,mem_Iio,lt_min_iff]
        tauto
      rw [hset,setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioo]
      change max (min (hi 0) (s/w 0)-lo 0) 0 = diff 1 (s-∑ i : Fin 1,w i*lo i) (List.ofFn fun i : Fin 1 => w i*(hi i-lo i)) / (((1:ℕ).factorial:ℝ)*∏ i : Fin 1,w i)
      simp [diff]
      rcases le_or_gt (s/w 0) (lo 0) with h|h
      · have hs : s≤w 0*lo 0 := by
          have hh := (div_le_iff₀ (hw 0)).mp h
          linarith
        have hsh : s≤w 0*hi 0 := hs.trans (mul_le_mul_of_nonneg_left (hbox 0) (hw 0).le)
        rw [min_eq_right (h.trans (hbox 0)),max_eq_right (by linarith),
          max_eq_right (by linarith),max_eq_right (by linarith),sub_self,zero_div]
      · rcases le_or_gt (s/w 0) (hi 0) with h'|h'
        · have hs := (lt_div_iff₀ (hw 0)).mp h
          have hsh := (div_le_iff₀ (hw 0)).mp h'
          rw [min_eq_right h',max_eq_left (by linarith),max_eq_left (by linarith),
            max_eq_right (by linarith)]
          field_simp [(hw 0).ne']
          ring
        · have hs := (lt_div_iff₀ (hw 0)).mp h
          have hsh := (lt_div_iff₀ (hw 0)).mp h'
          rw [min_eq_left h'.le,max_eq_left (sub_nonneg.mpr (hbox 0)),
            max_eq_left (by linarith),max_eq_left (by linarith)]
          field_simp [(hw 0).ne']
          ring
  | succ n ih =>
      rw [cdf_succ]
      simp_rw [ih (fun i => lo i.succ) (fun i => hi i.succ) (fun i => w i.succ) _ (fun i => hbox i.succ) (fun i => hw i.succ)]
      have hshift (x : ℝ) : s-w 0*x-(∑ i : Fin (n+1),w i.succ*lo i.succ) = s-(∑ i : Fin (n+1),w i.succ*lo i.succ)-w 0*x := by ring
      simp_rw [hshift]
      rw [integral_div]
      rw [integral_diff (by omega : 0<n+1) _ _ _ _ _ (hbox 0) (hw 0)]
      let B : ℝ := ∑ i : Fin (n+1),w i.succ*lo i.succ
      let W : ℝ := ∏ i : Fin (n+1),w i.succ
      let ws : List ℝ := List.ofFn (fun i : Fin (n+1) => w i.succ*(hi i.succ-lo i.succ))
      have hsum : (∑ i : Fin (n+1+1),w i*lo i) = w 0*lo 0+B := Fin.sum_univ_succ _
      have hprod : (∏ i : Fin (n+1+1),w i) = w 0*W := Fin.prod_univ_succ _
      have hlist : List.ofFn (fun i : Fin (n+1+1) => w i*(hi i-lo i)) =
        w 0*(hi 0-lo 0)::ws := List.ofFn_succ
      rw [hsum,hprod,hlist,Nat.factorial_succ (n+1)]
      change (diff (n+1+1) (s-B-w 0*lo 0) ws - diff (n+1+1) (s-B-w 0*hi 0) ws) /
          (w 0*(((n+1:ℕ):ℝ)+1)) / (((n+1).factorial:ℝ)*W) =
        (diff (n+1+1) (s-(w 0*lo 0+B)) ws -
          diff (n+1+1) (s-(w 0*lo 0+B)-w 0*(hi 0-lo 0)) ws) /
          ((((n+1+1)* (n+1).factorial:ℕ):ℝ)*(w 0*W))
      have ha : s-B-w 0*lo 0 = s-(w 0*lo 0+B) := by ring
      have hb : s-B-w 0*hi 0 = s-(w 0*lo 0+B)-w 0*(hi 0-lo 0) := by ring
      rw [ha,hb]
      push_cast
      field_simp [(hw 0).ne', show (n:ℝ)+1+1≠0 by positivity,
        show ((n+1).factorial:ℝ)≠0 by positivity,
        show W≠0 from Finset.prod_ne_zero_iff.mpr (fun i _ => (hw i.succ).ne')]

end
end ImbalancedChen.RestoreSlabVolume


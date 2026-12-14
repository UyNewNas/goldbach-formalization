import ImbalancedChen.F043V4AllGroupLiveWindow

/-!
F043.11.rev1 / F043.6.roles. SOURCE CANDIDATE ONLY.
Frozen coefficient-appendix.tex 252--280 and medium checks 300--308.
After the original fixed zeta, common beta, rank and Fourier order,
assemble ONE N threshold for all live original medium fibres.
No frequencywise elimination of zero-profile fibres. No PP claim.
-/
namespace ImbalancedChen.P5Z.F043V4UniformLiveMedium
noncomputable section
open Classical Filter
open scoped BigOperators
open ImbalancedChen
open ActualAllRankOccurrenceFourierBridge
open AdmissibleAllRankIntegerGeometricFamily
open ActualHBPostModulusLogCutoff (completeProduct)
open HBRightClosedDyadicRoles (Block)
open ActualHBDyadicProductWindow (lower)
open P4BOriginalHighRankComplementBlocks (fibre)
open ActualHBMediumBranchPartition (firstMedium)
open OriginalChartRoughCutoff (argument chartCutoff roughF)
open F043V4AllGroupLiveWindow F043V4AllGroupMediumSW

/-- Absorb every fixed local threshold and the original residue
comparison simultaneously, with trim chosen in the frozen order. -/
theorem uniform_trimmed_scale_threshold (B C kappa trim : ℝ)
    (hC : 0 < C) (hk : 0 < kappa) (ht : 0 < trim)
    (htrim : trim < kappa/(4*(1+kappa))) :
    ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N ≥ N0, ∀ x : ℝ,
      (1/4:ℝ)*(N:ℝ)^(1-trim) ≤ x → x ≤ C*N →
      B ≤ x ∧ 1 < x ∧ C⁻¹*x ≤ N ∧ (N:ℝ) ≤ x^(1+kappa) := by
  have hp : 0 < 1+kappa := by linarith
  have hm := (lt_div_iff₀ (show 0 < 4*(1+kappa) by positivity)).mp htrim
  have hgap : 0 < (1-trim)*(1+kappa)-1 := by nlinarith
  have ht' : 0 < 1-trim := by
    by_contra hn
    have h := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hp.le
    linarith
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_rpow_atTop ht').eventually_ge_atTop (4*max B 2))
  obtain ⟨S,hS⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_rpow_atTop hgap).eventually_ge_atTop ((4:ℝ)^(1+kappa)))
  refine ⟨max 2 (max ⌈T⌉₊ ⌈S⌉₊),le_max_left _ _,?_⟩
  intro N hN x hlo hhi
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hNp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hTN : T ≤ (N:ℝ) := (Nat.le_ceil T).trans (by exact_mod_cast
    (((le_max_left ⌈T⌉₊ ⌈S⌉₊).trans (le_max_right 2 _)).trans hN))
  have hSN : S ≤ (N:ℝ) := (Nat.le_ceil S).trans (by exact_mod_cast
    (((le_max_right ⌈T⌉₊ ⌈S⌉₊).trans (le_max_right 2 _)).trans hN))
  have hBx : max B 2 ≤ x := by linarith [hT (N:ℝ) hTN]
  have hx : 1<x := by linarith [le_max_right B (2:ℝ)]
  have hr : (N:ℝ) ≤ x^(1+kappa) := by
    have hh := mul_le_mul_of_nonneg_right (hS (N:ℝ) hSN) hNp.le
    have hpow : (N:ℝ)^((1-trim)*(1+kappa)-1)*(N:ℝ) =
        (N:ℝ)^((1-trim)*(1+kappa)) := by
      calc
        _ = (N:ℝ)^((1-trim)*(1+kappa)-1)*(N:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hNp]; congr 1 <;> ring
    rw [hpow] at hh
    have h4 : 0 < (4:ℝ)^(1+kappa) := by positivity
    calc
      (N:ℝ) = ((4:ℝ)^(1+kappa))⁻¹ * (((4:ℝ)^(1+kappa))*(N:ℝ)) := by
        rw [←mul_assoc,inv_mul_cancel₀ h4.ne',one_mul]
      _ ≤ ((4:ℝ)^(1+kappa))⁻¹ * (N:ℝ)^((1-trim)*(1+kappa)) :=
        mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr h4.le)
      _ = ((1/4:ℝ)*(N:ℝ)^(1-trim))^(1+kappa) := by
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hNp.le _),
          ← Real.rpow_mul hNp.le, show (1/4:ℝ)=4⁻¹ by norm_num,
          Real.inv_rpow (by norm_num : (0:ℝ)≤4)]
      _ ≤ x^(1+kappa) := Real.rpow_le_rpow (by positivity) hlo hp.le
  refine ⟨(le_max_left _ _).trans hBx,hx,?_,hr⟩
  calc
    C⁻¹*x ≤ C⁻¹*(C*N) := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hC.le)
    _ = N := by rw [←mul_assoc,inv_mul_cancel₀ hC.ne',one_mul]

/-- The same global threshold is valid for every actual occupied
complementary fibre, every original first-medium slot and retained mode.
The caller still supplies actual atlas ownership, ambient support, fixed
rank and the retained frequency bound; no arbitrary replacement tensor. -/
theorem exists_uniform_live_medium_geometry (K L : ℕ) (C0 zeta kappa trim : ℝ)
    (hC : 0<C0) (hz : 0<zeta) (hz' : zeta≤1/128)
    (hk : 0<kappa) (hk' : kappa≤1) (ht : 0<trim)
    (htrim : trim<kappa/(4*(1+kappa))) :
    ∃ N0 : ℕ, 2≤N0 ∧ ∀ N≥N0, ∀ {kStar t : ℕ} (F : Family kStar)
      (k : Fin (kStar+1)), k.val≤K →
      ∀ (own : Fin t → Fin k.val) (R : Fin k.val → ℝ),
      (∀ j, 0<R j) →
      ∀ (bs : Fin t → Block) (i : Fin t) (C : Block) (y : Fin t → ℕ),
      y∈fibre bs i C → integerChartWeight F N k own R trim y≠0 →
      (completeProduct y:ℝ)≤C0*N →
      firstMedium ((∏ j,R j)^(3*zeta)) ((∏ j,R j)^(1/3+zeta/4))
        (List.ofFn bs)=some i.val →
      ∀ xi : ℝ, |xi|≤(Real.log (N:ℝ))^L →
      let x := localX bs i C
      let U := (lower (bs i):ℝ)
      let Rs := List.ofFn R
      1<x ∧ C0⁻¹*x≤N ∧ (N:ℝ)≤x^(1+kappa) ∧
        1<U ∧ x^(2*zeta)≤U ∧ U≤x^(1/3+zeta/2) ∧ 2*U≤x ∧
        |xi|≤(Real.log x)^(L+1) ∧
        x≤argument K Rs ∧ argument K Rs≤x^2 ∧
        roughF x≤chartCutoff K Rs ∧
        chartCutoff K Rs≤x^(2/(Real.log (Real.log x))^3) := by
  obtain ⟨a,ha,H⟩ := eventually_medium_local_window K hz hz'
  let B := max a (max ((2:ℝ)^(14*K+3)) (max (Real.exp ((2:ℝ)^L))
    (Real.exp (Real.exp 3))))
  obtain ⟨N0,hN0,HN⟩ := uniform_trimmed_scale_threshold B C0 kappa trim hC hk ht htrim
  refine ⟨N0,hN0,?_⟩
  intro N hN kStar t F k hr own R hR bs i C y hy hw hamb hfirst xi hxi
  have hNN : 1<N := by omega
  obtain ⟨hlo,hhi,hXlo,hXhi⟩ := live_allGroup_scale F
    (show 0<N by omega) k hr own R trim C0 hR hy hw hamb
  obtain ⟨hB,hx,hreslo,hres⟩ := HN N hN (localX bs i C) hlo hhi
  have ha' : a≤localX bs i C := (le_max_left _ _).trans hB
  have hlarge : (2:ℝ)^(14*K+3)≤localX bs i C :=
    ((le_max_left _ _).trans (le_max_right a _)).trans hB
  have hf : Real.exp ((2:ℝ)^L)≤localX bs i C :=
    ((le_max_left _ _).trans ((le_max_right ((2:ℝ)^(14*K+3)) _).trans
      (le_max_right a _))).trans hB
  have hrough : Real.exp (Real.exp 3)≤localX bs i C :=
    ((le_max_right _ _).trans ((le_max_right ((2:ℝ)^(14*K+3)) _).trans
      (le_max_right a _))).trans hB
  have hlog := Real.log_le_log (Real.exp_pos _) hf
  rw [Real.log_exp] at hlog
  have hlog' := Real.log_le_log (Real.exp_pos _) hrough
  rw [Real.log_exp] at hlog'
  have hlog'' := Real.log_le_log (Real.exp_pos _) hlog'
  rw [Real.log_exp] at hlog''
  obtain ⟨hUlo,hUhi⟩ := first_original_medium_window bs i (∏ j,R j) zeta hfirst
  have hXp : 0<(∏ j,R j) := Finset.prod_pos (fun j _ => hR j)
  obtain ⟨hU1,hu1,hu2,hu3⟩ := H (localX bs i C) ha' (∏ j,R j)
    (lower (bs i):ℝ) hXp hXlo hXhi hUlo hUhi
  obtain ⟨hv,hv'⟩ := live_chart_argument R hr hR hx hXlo hXhi hlarge
  obtain ⟨hroughlo,hroughhi⟩ := allGroup_rough_cutoff_bounds K (List.ofFn R)
    hx hlog'' hv hv'
  exact ⟨hx,hreslo,hres,hU1,hu1,hu2,hu3,
    retained_frequency_local L hNN hx hk' hres hlog hxi,hv,hv',hroughlo,hroughhi⟩

#print axioms uniform_trimmed_scale_threshold
#print axioms exists_uniform_live_medium_geometry
end
end ImbalancedChen.P5Z.F043V4UniformLiveMedium

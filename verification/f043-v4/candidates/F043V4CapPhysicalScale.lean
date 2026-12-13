import ImbalancedChen.F043V4CapConcreteChart
import ImbalancedChen.F043V4CapAsymptotic
import ImbalancedChen.F043V4CapDiagonalAsymptotic

/-! F043.9.rev1: physical-scale specialization of the cap payment.
An integer C >= 1 is a fixed upper envelope of the licensed complete
product, not a change to its support. No claim about smooth cutoff
construction or the actual frozen marked source is made here.
Candidate pending dependency replay and compilation. -/
namespace ImbalancedChen.Part3.F043V4
noncomputable section
open Classical Finset Filter
open scoped BigOperators Topology

def capPhysicalLogOrder (k J m : ℕ) : ℕ :=
  m+k+capMomentLogOrder k J

def capPhysicalConstant (C k J m : ℕ) (c M Cρ : ℝ) : ℝ :=
  Real.sqrt (((2/Real.log 2+1)^k * (4+1/c) * (5:ℝ)^k *
    (C:ℝ)) * M^2 * (5*Cρ^2*(C:ℝ)*3^(capMomentLogOrder k J)))

/-- All chart and mixed-moment logarithms are absorbed before selecting
the relative cap width. The constant C is fixed and does not depend on N. -/
theorem capPhysicalScaleEnvelope (C k J m N : ℕ) (hC : 1 ≤ C)
    (hN : C+1 ≤ N) (hlog : 1 ≤ Real.log (N:ℝ))
    {c a M Cρ Δ : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hCρ : 0 ≤ Cρ)
    (hΔ : 0 ≤ Δ) :
    Real.sqrt (((capChartHeight (C*N):ℝ)^k *
      ((4*Δ+1/(c*(N:ℝ)^a))*((5:ℝ)^k*(C*N:ℕ)))) *
      (M*(Real.log (N:ℝ))^m)^2 *
      (5*Cρ^2*((C*N:ℕ):ℝ)*
        (1+Real.log ((C*N:ℕ):ℝ))^(capMomentLogOrder k J))) ≤
      capPhysicalConstant C k J m c M Cρ*(N:ℝ)*
        (Real.log (N:ℝ))^(capPhysicalLogOrder k J m)*
        Real.sqrt (Δ+(N:ℝ)^(-a)) := by
  let l := Real.log (N:ℝ)
  let H := capMomentLogOrder k J
  let D := (2/Real.log 2+1)
  let j := capPhysicalLogOrder k J m
  have hl : 1 ≤ l := hlog
  have hl0 : 0 ≤ l := zero_le_one.trans hl
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hcR : (0:ℝ) < C := by exact_mod_cast (show 0<C by omega)
  have hc1 : (1:ℝ) ≤ C := by exact_mod_cast hC
  have hCN : (C:ℝ)+1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hD : 0 ≤ D := by
    dsimp [D]
    have := Real.log_pos (show (1:ℝ)<2 by norm_num)
    positivity
  have hceil : Nat.ceil ((C:ℝ)*(N:ℝ)) = C*N := by
    rw [← Nat.cast_mul,Nat.ceil_natCast]
  have hheight : (capChartHeight (C*N):ℝ) ≤ D*l := by
    have h := ProperPowerLogSaving.log_ceil_linear_le (C:=(C:ℝ))
      hcR (show 1≤N by omega) hCN
    rw [hceil] at h
    unfold capChartHeight
    push_cast
    dsimp [D,l] at *
    nlinarith only [h,hlog]
  have hlogX : 1+Real.log ((C*N:ℕ):ℝ) ≤ 3*l := by
    rw [Nat.cast_mul,Real.log_mul hcR.ne' hn.ne']
    have h := Real.log_le_log hcR (show (C:ℝ)≤N by linarith)
    dsimp [l] at *
    linarith
  have hlogX0 : 0 ≤ 1+Real.log ((C*N:ℕ):ℝ) := by
    have h := Real.log_nonneg (show (1:ℝ)≤((C*N:ℕ):ℝ) by
      rw [Nat.cast_mul]
      exact one_le_mul_of_one_le_of_one_le hc1 (by exact_mod_cast (show 1≤N by omega)))
    linarith
  let t := (N:ℝ)^(-a)
  have ht : 0 ≤ t := Real.rpow_nonneg hn.le _
  have ht0 : 0 < (N:ℝ)^a := Real.rpow_pos_of_pos hn _
  have hrec : 1/(c*(N:ℝ)^a) = (1/c)*t := by
    dsimp [t]
    rw [Real.rpow_neg hn.le]
    field_simp [hc.ne',ht0.ne']
  have hwidth : 4*Δ+1/(c*(N:ℝ)^a) ≤ (4+1/c)*(Δ+t) := by
    rw [hrec]
    have h1 : 0 ≤ (1/c)*Δ := mul_nonneg (by positivity) hΔ
    nlinarith only [h1,ht]
  have hwidth0 : 0 ≤ 4*Δ+1/(c*(N:ℝ)^a) := by positivity
  have hchartPow := pow_le_pow_left₀ (Nat.cast_nonneg (capChartHeight (C*N))) hheight k
  have hlogPow := pow_le_pow_left₀ hlogX0 hlogX H
  let E : ℝ := (D^k*(4+1/c)*(5:ℝ)^k*(C:ℝ)) *
    M^2 * (5*Cρ^2*(C:ℝ)*3^H)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hK :
      (capChartHeight (C*N):ℝ)^k *
        ((4*Δ+1/(c*(N:ℝ)^a))*((5:ℝ)^k*(C*N:ℕ))) ≤
      (D*l)^k * (((4+1/c)*(Δ+t))*((5:ℝ)^k*(C*N:ℕ))) :=
    mul_le_mul hchartPow (mul_le_mul_of_nonneg_right hwidth (by positivity))
      (by positivity) (by positivity)
  have hG :
      5*Cρ^2*((C*N:ℕ):ℝ)*(1+Real.log ((C*N:ℕ):ℝ))^H ≤
      5*Cρ^2*((C*N:ℕ):ℝ)*(3*l)^H :=
    mul_le_mul_of_nonneg_left hlogPow (by positivity)
  have horder : k+2*m+H ≤ 2*j := by
    dsimp [j,capPhysicalLogOrder,H]
    omega
  have hpow := pow_le_pow_right₀ hl horder
  have hsq :
      ((capChartHeight (C*N):ℝ)^k *
        ((4*Δ+1/(c*(N:ℝ)^a))*((5:ℝ)^k*(C*N:ℕ)))) *
        (M*l^m)^2 *
        (5*Cρ^2*((C*N:ℕ):ℝ)*(1+Real.log ((C*N:ℕ):ℝ))^H) ≤
      E*(N:ℝ)^2*l^(2*j)*(Δ+t) := by
    calc
      _ ≤ ((D*l)^k * (((4+1/c)*(Δ+t))*((5:ℝ)^k*(C*N:ℕ)))) *
          (M*l^m)^2 * (5*Cρ^2*((C*N:ℕ):ℝ)*(3*l)^H) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hK (sq_nonneg _))
          hG (by positivity) (by positivity)
      _ = E*(N:ℝ)^2*l^(k+2*m+H)*(Δ+t) := by
        dsimp [E]
        rw [Nat.cast_mul]
        simp only [mul_pow,pow_add,pow_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by positivity)) (add_nonneg hΔ ht)
  have hroot :
      Real.sqrt (E*(N:ℝ)^2*l^(2*j)*(Δ+t)) =
      Real.sqrt E*(N:ℝ)*l^j*Real.sqrt (Δ+t) := by
    rw [Real.sqrt_mul (show 0≤E*(N:ℝ)^2*l^(2*j) by positivity),
      Real.sqrt_mul (show 0≤E*(N:ℝ)^2 by positivity),
      Real.sqrt_mul hE, Real.sqrt_sq hn.le,
      show 2*j=j*2 by omega, pow_mul, Real.sqrt_sq (pow_nonneg hl0 _)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq hroot

/-- One threshold for every licensed member of the original family.
A positive cutoff radius is retained, but no cutoff construction or
derivative estimate is asserted by this theorem. The width is fixed
before the threshold, chart, rho or eventual Mellin height. -/
theorem eventually_capOriginal_physicalScale
    (C k J m A : ℕ) (hC : 1≤C)
    {c a θ M Cρ : ℝ} (hc : 0<c) (ha : 0<a)
    (hθ0 : 0≤θ) (hθ1 : θ<1) (hM : 0≤M) (hCρ : 0≤Cρ)
    (ψ : ℝ→ℝ) (ψlo : ∀ s≤1, ψ s=1) (ψhi : ∀ s≥2, ψ s=0)
    (epsilon : ℝ) (hepsilon : 0<epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ P : ℕ, ∀ Q : Finset ℕ, ∀ rho : ℕ→ℝ,
      ∀ i : Fin k, ∀ R : ℝ, ∀ χ : ℝ→ℝ, ∀ W : (Fin k→Fin (P+1))→ℝ,
      0≤R →
      (∀ x < R-capRelativeWidth A (capPhysicalLogOrder k J m) N*R, χ x=1) →
      (∀ x > R+capRelativeWidth A (capPhysicalLogOrder k J m) N*R, χ x=0) →
      (∀ x, χ x ∈ Set.Icc (0:ℝ) 1) →
      Q ⊆ Ioc 0 (Nat.floor ((N:ℝ)^θ)) →
      (∀ q∈Q, |rho q|≤Cρ*(q.divisors.card:ℝ)^J) →
      (∀ t, |W t|≤M*(Real.log (N:ℝ))^m) →
      (∀ t∈labelledPrimeTuples k P, W t≠0 →
        (∀ s, c*(N:ℝ)^a≤((t s).val:ℝ)) ∧ labelledProduct t≤C*N) →
      |primeProductSignedError k P N Q rho (fun t=>W t*capSharp i R t) -
        primeProductSignedError k P N Q rho (fun t=>W t*χ ((t i).val:ℝ))| ≤
        epsilon*(N:ℝ)/(Real.log (N:ℝ))^A := by
  let j := capPhysicalLogOrder k J m
  let D := capPhysicalConstant C k J m c M Cρ
  have hlog2 : ∀ᶠ N : ℕ in atTop, 2≤Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [eventually_capScalar_le_logAccuracy D a (Real.sqrt_nonneg _)
    ha A j (epsilon/2) (half_pos hepsilon),
    eventually_capDiagonal_le_logAccuracy k J m A hθ0 hθ1 hCρ hM
      (epsilon/2) (half_pos hepsilon),
    hlog2, eventually_ge_atTop (C+1)] with N hoff hdiag hl2 hN
  intro P Q rho i R χ W hR hlo hhi hχ hQ hρ hW hgeom
  let Δ := capRelativeWidth A j N
  have hlog : 1≤Real.log (N:ℝ) := by linarith
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hΔ : 0≤Δ := by dsimp [Δ,capRelativeWidth]; positivity
  have hΔhi : Δ≤1/2 := by
    dsimp [Δ,capRelativeWidth]
    have he : 1≤2*capWidthHalfOrder A j := by unfold capWidthHalfOrder; omega
    have hp : (2:ℝ)≤(Real.log (N:ℝ))^(2*capWidthHalfOrder A j) := by
      calc
        _ ≤ Real.log (N:ℝ) := hl2
        _ = (Real.log (N:ℝ))^1 := by ring
        _ ≤ _ := pow_le_pow_right₀ hlog he
    apply (div_le_iff₀ (pow_pos (by linarith : 0<Real.log (N:ℝ)) _)).mpr
    linarith
  have hNX : N≤C*N := by simpa using Nat.mul_le_mul_right N hC
  have hQX : Q⊆Ioc 0 (C*N) := by
    intro q hq
    obtain ⟨hp,hq'⟩ := Finset.mem_Ioc.mp (hQ hq)
    have hfloor : (q:ℝ)≤(N:ℝ)^θ :=
      (by exact_mod_cast hq' : (q:ℝ)≤(Nat.floor ((N:ℝ)^θ):ℝ)).trans
        (Nat.floor_le (Real.rpow_nonneg hn.le _))
    have hpow : (N:ℝ)^θ≤N := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 hθ1.le
    exact Finset.mem_Ioc.mpr ⟨hp,(Nat.cast_le.mp (hfloor.trans hpow)).trans hNX⟩
  have hfinite := capOriginal_concreteChart_payment k P N (C*N) J Q rho i R Δ χ ψ W
    (by omega) hNX hR hΔ hΔhi hlo hhi hχ ψlo ψhi
    (show 0≤M*(Real.log (N:ℝ))^m by positivity) hCρ
    (show 0<c*(N:ℝ)^a by positivity) hW hQX hρ hgeom
  have hscale := capPhysicalScaleEnvelope C k J m N hC hN hlog hc hM hCρ hΔ
    (a:=a)
  have hdiag' := hdiag Q (fun q => (rho q:ℂ)) hQ
    (fun q hq => by simpa [Real.norm_eq_abs] using hρ q hq)
  calc
    _ ≤ _ := hfinite
    _ ≤ (epsilon/2)*(N:ℝ)/(Real.log (N:ℝ))^A +
        (epsilon/2)*(N:ℝ)/(Real.log (N:ℝ))^A :=
      add_le_add (hscale.trans hoff) hdiag'
    _ = _ := by ring

#print axioms capPhysicalScaleEnvelope
#print axioms eventually_capOriginal_physicalScale
end
end ImbalancedChen.Part3.F043V4

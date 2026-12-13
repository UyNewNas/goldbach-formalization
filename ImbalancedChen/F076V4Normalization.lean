import ImbalancedChen.F076V4EulerBinding
import PrimeNumberTheoremAnd.Consequences
import Mathlib.Tactic

/-! F076.2: original logarithmic integral and exact normalization.
The integral uses the fixed lower endpoint 2; a fixed additive
normalization has no effect on its limiting ratio. -/
namespace ImbalancedChen.F076V4Normalization
open Filter Topology Asymptotics MeasureTheory
open F076V4EulerBinding
open scoped BigOperators
noncomputable section

def trueLi (x : ℝ) : ℝ := ∫ t in Set.Icc 2 x, 1 / Real.log t

theorem li_ratio_real :
    Tendsto (fun x : ℝ => trueLi x * Real.log x / x) atTop (nhds 1) := by
  have hne : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne'
  have ht := (isEquivalent_iff_tendsto_one hne).mp integral_log_inv_isEquivalent
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hx0 : x ≠ 0 := by linarith
  have hl : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  unfold trueLi
  field_simp [hx0,hl]

theorem li_ratio_nat :
    Tendsto (fun N : ℕ => trueLi (N:ℝ) * Real.log (N:ℝ) / (N:ℝ))
      atTop (nhds 1) :=
  li_ratio_real.comp tendsto_natCast_atTop_atTop

/-- Literal marked summand, after the exact common-level identity
log(Q/B)=L log N. No asymptotic substitution in the arithmetic weight. -/
theorem normalized_marked_term (N : ℕ) (S : Finset ℕ) (sigma L : ℝ)
    (hN : 1<N) (hL : 0<L)
    (hp : ∀ p ∈ S, Nat.Prime p) (ho : ∀ p ∈ S, 2<p) :
    (4*trueLi (N:ℝ)*(sigma*singularSeries (primeProduct S*N) /
      ((Nat.totient (primeProduct S):ℝ)*(L*Real.log (N:ℝ))))) /
        singularNormalization N =
    4*(trueLi (N:ℝ)*Real.log (N:ℝ)/(N:ℝ))*
      (sigma/L*(∏ p ∈ S,markedPrimeFactor N p)) := by
  have hN0 : N ≠ 0 := by omega
  have hNR : (1:ℝ)<(N:ℝ) := by exact_mod_cast hN
  have hlog := (Real.log_pos hNR).ne'
  have hn : (N:ℝ) ≠ 0 := by positivity
  have hphi : (Nat.totient (primeProduct S):ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr
      (Nat.pos_of_ne_zero (primeProduct_ne_zero S hp))).ne'
  have hC := (singularSeries_pos N).ne'
  have hprod := marked_product_formula S N hN0 hp ho
  have hseries := (div_eq_iff hphi).mp hprod
  rw [hseries]
  unfold singularNormalization
  field_simp [hphi,hC,hlog,hn,hL.ne']
  <;> ring

/-- Once the actual fixed-domain reciprocal-prime mass has a limit,
the factor 4 and the original logarithmic integral give its exact
normalized limit. The domain convergence is not asserted here. -/
theorem normalized_mass_limit (mass : ℕ → ℝ) (m : ℝ)
    (hm : Tendsto mass atTop (nhds m)) :
    Tendsto (fun N : ℕ => 4*(trueLi (N:ℝ)*Real.log (N:ℝ)/(N:ℝ))*mass N)
      atTop (nhds (4*m)) := by
  simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (4:ℝ))
    atTop (nhds 4)).mul li_ratio_nat).mul hm

#print axioms li_ratio_real
#print axioms normalized_marked_term
#print axioms normalized_mass_limit
end
end ImbalancedChen.F076V4Normalization

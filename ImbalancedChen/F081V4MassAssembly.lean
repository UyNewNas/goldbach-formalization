import Mathlib.Tactic

/-! F081.5.rev3 / F081.6 / F081.7: normalization and complete
finite signed price assembly. The input mass inequality must hold for
the whole actual marked family, not an individual prime prefix.
The Euler-factor, PNT and actual F045 licenses remain to bind. -/
namespace ImbalancedChen.F081V4MassAssembly

open scoped BigOperators

theorem normalization_identity {K N li CN CBN B phi L lg r : ℝ}
    (hB : B ≠ 0) (hphi : phi ≠ 0) (hL : L ≠ 0)
    (hlg : lg ≠ 0) (hli : li ≠ 0)
    (hE : CBN*B*r = CN*phi) :
    (K/4)*(4*li*CBN/(phi*L*lg))*(N/(li*lg))*r =
      K*CN*N/(B*L*lg^2) := by
  have hratio : CBN*r/phi=CN/B := by
    apply (div_eq_div_iff hphi hB).2
    linear_combination hE
  calc
    _ = K*N/(L*lg^2)*(CBN*r/phi) := by
      field_simp [hphi,hL,hlg,hli]
    _ = K*CN*N/(B*L*lg^2) := by
      rw [hratio]
      field_simp [hB,hL,hlg]

/-- Each coprime large-prime Euler correction is at most one.
The entire finite product therefore does not enlarge an upper price. -/
theorem correction_product_bounds (ps : List ℝ)
    (hp : ∀ p ∈ ps, 2 ≤ p) :
    0 ≤ (ps.map fun p => 1-2/p).prod ∧
      (ps.map fun p => 1-2/p).prod ≤ 1 := by
  induction ps with
  | nil => simp
  | cons p tail ih =>
    have h2 : 2 ≤ p := hp p (by simp)
    have hp0 : 0 < p := by linarith
    have hc0 : 0 ≤ 1-2/p := by
      have h : (2 : ℝ)/p ≤ 1 := (div_le_iff₀ hp0).2 (by simpa using h2)
      linarith
    have hc1 : 1-2/p ≤ 1 := by
      have h : 0 ≤ 2/p := by positivity
      linarith
    have ht := ih (by
      intro x hx
      exact hp x (by simp [hx]))
    simp only [List.map_cons,List.prod_cons]
    exact ⟨mul_nonneg hc0 ht.1, by
      calc
        _ ≤ 1 * (tail.map fun p => 1-2/p).prod :=
          mul_le_mul_of_nonneg_right hc1 ht.1
        _ ≤ 1 := by simpa using ht.2⟩

theorem normalized_upper {m K t r ε : ℝ}
    (hm : 0≤m) (hK : 0≤K) (ht : 0≤t)
    (hr : r≤1) (htt : t≤1+ε) :
    (K/4)*m*t*r ≤ (K/4)*m*(1+ε) := by
  have hk : 0≤(K/4)*m := by positivity
  calc
    _ ≤ ((K/4)*m*t)*1 :=
      mul_le_mul_of_nonneg_left hr (mul_nonneg hk ht)
    _ = (K/4)*m*t := mul_one _
    _ ≤ _ := mul_le_mul_of_nonneg_left htt hk

/-- The mass estimate is on the whole induced family. No assertion
about the sifted count of a single fixed label is an input. -/
theorem aggregate_upper {ι : Type*} (labels : Finset ι)
    (m nonunit unit cap : ι → ℝ) (K count error : ℝ)
    (hK : 0≤K) (hm : ∀ i ∈ labels, 0≤m i)
    (hcap : ∀ i ∈ labels, nonunit i+unit i≤cap i)
    (hcount : count≤(K/4)*(∑ i ∈ labels, m i*(nonunit i+unit i))+error) :
    count≤(K/4)*(∑ i ∈ labels,m i*cap i)+error := by
  have hs : (∑ i ∈ labels,m i*(nonunit i+unit i)) ≤
      ∑ i ∈ labels,m i*cap i := by
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hcap i hi) (hm i hi)
  have hk : 0 ≤ K/4 := by positivity
  exact hcount.trans (add_le_add_left (mul_le_mul_of_nonneg_left hs hk) error)

/-- All Gamma9..21 are represented by the same thirteen indices.
Zero unit terms are justified separately for 9..19, not presumed
for the two last terms. -/
def switchPrices (nonunit unit : Fin 13 → ℝ) : ℝ :=
  ∑ i, (nonunit i+unit i)

theorem switchPrices_split (nonunit unit : Fin 13 → ℝ) :
    switchPrices nonunit unit = (∑ i,nonunit i)+(∑ i,unit i) := by
  exact Finset.sum_add_distrib

/-- One multiplication by K/4, one final division by 5. The savings
in Gamma9..19 alter only the already paid nonunit prices. -/
theorem directed_price_gain {K base nonunit unit saving : ℝ} :
    (base-(K/4)*(nonunit-saving+unit))/5 =
      (base-(K/4)*(nonunit+unit))/5+K*saving/20 := by ring

/-- Sum the actual three negative singletons and four good pairs with
their directed defect signs; the bad pair and all switched costs are
paid outside the feedback. -/
theorem w2_complete {Phi a0 a1 A A0 A1 H0 H1 bad Ubad switched K theta
    e0 e1 eBad eSwitch eWeight : ℝ}
    (neg B h eNeg : Fin 3 → ℝ)
    (good U H eGood : Fin 4 → ℝ)
    (nonunit unit : Fin 13 → ℝ)
    (hw : 5*Phi ≤ 4*a0+a1-(∑ i,neg i)+(∑ i,good i)+bad+switched+eWeight)
    (ha0 : a0≤(A0-H0)*theta+e0)
    (ha1 : a1≤(A1-H1)*theta+e1)
    (hn : ∀ i,(B i+h i)*theta-eNeg i≤neg i)
    (hg : ∀ i,good i≤(U i-H i)*theta+eGood i)
    (hb : bad≤Ubad*theta+eBad)
    (hs : switched≤K/4*switchPrices nonunit unit*theta+eSwitch) :
    Phi≤(A-
      (5*A-4*A0-A1+(∑ i,B i)-(∑ i,U i)-Ubad-K/4*switchPrices nonunit unit)/5-
      (4*H0+H1+(∑ i,h i)+(∑ i,H i))/5)*theta+
      (4*e0+e1+(∑ i,eNeg i)+(∑ i,eGood i)+eBad+eSwitch+eWeight)/5 := by
  have hN := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hn i)
  have hG := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hg i)
  simp only [add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul] at hN hG
  nlinarith only [hw,ha0,ha1,hN,hG,hb,hs]

#print axioms normalization_identity
#print axioms correction_product_bounds
#print axioms normalized_upper
#print axioms aggregate_upper
#print axioms directed_price_gain
#print axioms w2_complete
end ImbalancedChen.F081V4MassAssembly

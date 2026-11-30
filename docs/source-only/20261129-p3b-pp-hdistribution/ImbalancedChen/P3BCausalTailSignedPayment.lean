import ImbalancedChen.P3BCausalTailBV
import ImbalancedChen.P3BSubhalfLowGlobal

/-! F042: use the proved sub-half PP at A=3 on the literal corrected
coefficient, and split off exactly its remaining active physical
moduli. No change of density carrier, residue, sign or PP source. -/
namespace ImbalancedChen.P3BCausalTailBV
noncomputable section
open Classical Finset Filter
open scoped BigOperators Topology List
open P3BSubhalfLowGlobal P4BLabelledPairDictionary

def moduli (e h epsilon : ℝ) (mesh N : ℕ) (cap : ℕ → ℕ) : Finset ℕ :=
  actualSmallRoughModuli (policy e h mesh N false) N (cap N)
    ((N:ℝ)^(epsilon^2)) ((N:ℝ)^thirdPrefixRho)

def subhalfCut (N : ℕ) : ℕ := ⌊(N:ℝ)^(191/384:ℝ)⌋₊

def paidModuli (e h epsilon : ℝ) (mesh N : ℕ) (cap : ℕ → ℕ) : Finset ℕ :=
  (moduli e h epsilon mesh N cap).filter (fun q => q ≤ subhalfCut N)

def remainingModuli (e h epsilon : ℝ) (mesh N : ℕ) (cap : ℕ → ℕ) : Finset ℕ :=
  (moduli e h epsilon mesh N cap).filter
    (fun q => subhalfCut N < q ∧ rho e h epsilon mesh N cap q ≠ 0)

/-- Zero coefficients may be discarded only in the distribution sum.
The physical density and majorant retain the original carrier. -/
theorem physicalError_eq_paid_add_remaining
    (b kappa e h epsilon : ℝ) (mesh N : ℕ) (cap : ℕ→ℕ) :
    realPhysicalDistributionError b N (manuscriptHalfProductCutoff kappa N)
      (moduli e h epsilon mesh N cap) (rho e h epsilon mesh N cap) =
    realPhysicalDistributionError b N (manuscriptHalfProductCutoff kappa N)
      (paidModuli e h epsilon mesh N cap) (rho e h epsilon mesh N cap) +
    realPhysicalDistributionError b N (manuscriptHalfProductCutoff kappa N)
      (remainingModuli e h epsilon mesh N cap) (rho e h epsilon mesh N cap) := by
  let S := moduli e h epsilon mesh N cap
  let r := rho e h epsilon mesh N cap
  let F (q : ℕ) := r q *
    (realHalfProductCongruenceMass b N (manuscriptHalfProductCutoff kappa N) q -
      realHalfProductCoprimeMass b N (manuscriptHalfProductCutoff kappa N) q/(q.totient:ℝ))
  change (∑ q ∈ S,F q) =
    (∑ q ∈ S.filter (fun q=>q ≤ subhalfCut N),F q) +
      ∑ q ∈ S.filter (fun q=>subhalfCut N<q ∧ r q≠0),F q
  have hs := sum_filter_add_sum_filter_not S (fun q=>q ≤ subhalfCut N) F
  rw [←hs]
  congr 1
  symm
  apply sum_subset
  · intro q hq
    obtain ⟨hq',hcut,_⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hq',not_le.mpr hcut⟩
  · intro q hq hn
    obtain ⟨hq',hc⟩ := mem_filter.mp hq
    have hzero : r q=0 := by
      by_contra hne
      exact hn (mem_filter.mpr ⟨hq',lt_of_not_ge hc,hne⟩)
    simp [F,hzero]

/-- P3's unconditional sub-half theorem applies to every actual
corrected paid modulus, uniformly in the density parameters. -/
theorem exists_paid_signed_PP (A : ℕ) (b kappa : ℝ) (hb : 0<b) (hk : kappa<1) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (e h epsilon : ℝ) (mesh : ℕ) (cap : ℕ→ℕ),
      |realPhysicalDistributionError b N (manuscriptHalfProductCutoff kappa N)
        (paidModuli e h epsilon mesh N cap) (rho e h epsilon mesh N cap)| ≤ C*(N:ℝ)/Real.log (N:ℝ)^A := by
  obtain ⟨C,hC,hPP⟩ := exists_actual_subhalf_PP A b kappa hb hk
  refine ⟨C,hC,?_⟩
  filter_upwards [hPP] with N hN
  intro e h epsilon mesh cap
  let S := paidModuli e h epsilon mesh N cap
  have hS : S ⊆ Icc 1 (subhalfCut N) := by
    intro q hq
    obtain ⟨hm,hcut⟩ := mem_filter.mp hq
    have hs := actualSmallRoughModuli_squarefree _ _ _ _ _ hm
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hs.ne_zero,hcut⟩
  have hcop : ∀ q ∈ S,N.Coprime q := by
    intro q hq
    exact (actualSmallRoughModuli_coprime_target _ _ _ _ _
      (mem_filter.mp hq).1).symm
  have hrho : ∀ q ∈ S,|rho e h epsilon mesh N cap q| ≤ 1 := by
    intro q _
    exact actualSmallRoughRho_abs_le_one _ _ _ _ _ _ _
  have hcut : (subhalfCut N:ℝ) ≤ (N:ℝ)^(191/384:ℝ) := Nat.floor_le (by positivity)
  have hraw := hN (subhalfCut N) hcut S hS (rho e h epsilon mesh N cap) hcop hrho
  rw [primeProductSignedError_eq_realPhysicalDistributionError] at hraw
  exact hraw

/-- The actual P4B consumer needs A=3 only. Its paid part is o(H_N),
with parameters chosen independently of N and the positive tolerance. -/
theorem eventually_paid_error_le_normalization (b kappa : ℝ)
    (hb : 0<b) (hk : kappa<1) (delta : ℝ) (hd : 0<delta) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (e h epsilon : ℝ) (mesh : ℕ) (cap : ℕ→ℕ),
      |realPhysicalDistributionError b N (manuscriptHalfProductCutoff kappa N)
        (paidModuli e h epsilon mesh N cap) (rho e h epsilon mesh N cap)| ≤ delta*singularNormalization N := by
  obtain ⟨C,hC,hPP⟩ := exists_paid_signed_PP 3 b kappa hb hk
  have htc := twinPrimeConstant_pos
  have hlog : ∀ᶠ N : ℕ in atTop, C/(delta*twinPrimeConstant) ≤ Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [hPP,hlog,eventually_ge_atTop (2:ℕ)] with N hPPN hl hN
  intro e h epsilon mesh cap
  have hN' : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hl0 := Real.log_pos hN'
  have hle : C ≤ delta*twinPrimeConstant*Real.log (N:ℝ) :=
    (div_le_iff₀ (mul_pos hd htc)).mp hl |>.trans_eq (by ring)
  calc
    _ ≤ C*(N:ℝ)/Real.log (N:ℝ)^3 := hPPN e h epsilon mesh cap
    _ ≤ (delta*twinPrimeConstant*Real.log (N:ℝ))*(N:ℝ)/Real.log (N:ℝ)^3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity)
    _ = delta*(twinPrimeConstant*(N:ℝ)/Real.log (N:ℝ)^2) := by
      field_simp [hl0.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (singularNormalization_lower N) hd.le

/-- A tail history is never among the remaining physical moduli.
The boundary at the floor is included in the paid subfamily. -/
theorem remaining_not_tail
    (e h epsilon : ℝ) (mesh N : ℕ) (cap : ℕ→ℕ)
    (hN : 1<N) (heps : epsilon ≤ 1/384) {q : ℕ}
    (hq : q ∈ remainingModuli e h epsilon mesh N cap) :
    ∃ (s : ℕ) (history : List ℕ),
      q=s*history.prod ∧ (s:ℝ)<(N:ℝ)^epsilon ∧
      history.Pairwise (· < ·) ∧ (∀ p ∈ history,p.Prime) ∧
      FirstExitValidSelection (policy e h mesh N) [] true history.reverse ∧
      ¬isTail h N history := by
  obtain ⟨_,hc,hne⟩ := mem_filter.mp hq
  obtain ⟨s,H,hprod,hs,hord,hp,hvalid,htail⟩ :=
    rho_nonzero_history e h epsilon mesh N cap hN heps hne
  refine ⟨s,H,hprod,hs,hord,hp,hvalid,?_⟩
  intro ht
  exact (not_le_of_gt hc) (Nat.le_floor (htail ht).le)

end
end ImbalancedChen.P3BCausalTailBV

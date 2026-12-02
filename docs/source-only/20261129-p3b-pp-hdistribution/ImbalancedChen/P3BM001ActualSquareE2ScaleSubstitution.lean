import ImbalancedChen.P3BM001ActualSquareE2W4Subpower

/-!
F041, frozen 1106 ana:scale-substitution and ana:norm-insertion.
Bind the original cutoff to an occupied smooth/rough product block.
The witness below retains the original product owner; this file does not
assert the still separate global endpoint/polarization assembly.
-/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset Filter
open scoped BigOperators
open private f041Z f041Y f041SmoothPairs from
  ImbalancedChen.P3BM001ActualSquareE2Factors
open private canonicalFactors_mem_lambdaFactorTuples from
  ImbalancedChen.P3BM001ActualLambda

/-- A literal occupied product block. The rough product and its two
factor intervals belong to the same pair. -/
def f041ScaleBlock (a : MediumAtom) (j k d R S : ℕ) : Prop :=
  d ∈ dyadicCarrier j ∧
  (∃ p ∈ f041SmoothPairs a, p.1*p.2 = d) ∧
  ∃ s ∈ actualRoughSupport (f041Z a) a.Q2 ∩ Ico S (2*S),
    ∃ r ∈ actualRoughSupport (f041Z a) a.Q3 ∩ Ico R (2*R),
    s*r ∈ dyadicCarrier k


/-- The occupied supports place both original owners in their actual
finite bank. No polynomial-scale or bank premise is assumed. -/
theorem f041ScaleBlock_indexBounds (a : MediumAtom) (j k d R S : ℕ)
    (h : f041ScaleBlock a j k d R S) :
    j ∈ dyadicIndexCarrier (actualProductCap a) ∧
      k ∈ dyadicIndexCarrier (actualProductCap a) := by
  obtain ⟨hd,⟨p,hp,he⟩,s,hs,r,hr,hk⟩ := h
  have hp' := mem_product.mp hp
  have hdcap : d ≤ actualProductCap a := by
    rw [← he]
    exact Nat.mul_le_mul (mem_Icc.mp (mem_filter.mp hp'.1).1).2
      (mem_Icc.mp (mem_filter.mp hp'.2).1).2
  have hrcap : s*r ≤ actualProductCap a :=
    Nat.mul_le_mul (mem_Icc.mp (mem_filter.mp (mem_inter.mp hs).1).1).2
      (mem_Icc.mp (mem_filter.mp (mem_inter.mp hr).1).1).2
  constructor
  · have h' := log2_mem_dyadicIndexCarrier (dyadicCarrier_pos hd) hdcap
    rwa [(mem_dyadicCarrier_iff_log2 (dyadicCarrier_pos hd)).mp hd] at h'
  · have h' := log2_mem_dyadicIndexCarrier (dyadicCarrier_pos hk) hrcap
    rwa [(mem_dyadicCarrier_iff_log2 (dyadicCarrier_pos hk)).mp hk] at h'

/-- The exact original lambda tuple supplies the scale witness, with
unique half-open dyadic owners for both rough factors. -/
theorem f041ScaleBlock_of_lambdaFactorTuple
    (a : MediumAtom) (j k : ℕ) (v : (ℕ × ℕ) × (ℕ × ℕ))
    (hv : v ∈ lambdaFactorTuples a (dyadicCarrier j) (dyadicCarrier k)
      (actualSmoothSupport (f041Z a) (f041Y a) a.Q2)
      (actualSmoothSupport (f041Z a) (f041Y a) a.Q3)
      (actualRoughSupport (f041Z a) a.Q2)
      (actualRoughSupport (f041Z a) a.Q3)) :
    f041ScaleBlock a j k (v.1.1*v.1.2)
      (2^Nat.log2 v.2.2) (2^Nat.log2 v.2.1) := by
  obtain ⟨hv,hd,hk,_⟩ := mem_filter.mp hv
  obtain ⟨hp,huv⟩ := mem_product.mp hv
  obtain ⟨hs,hr⟩ := mem_product.mp huv
  have hs0 : 0 < v.2.1 := (mem_Icc.mp (mem_filter.mp hs).1).1
  have hr0 : 0 < v.2.2 := (mem_Icc.mp (mem_filter.mp hr).1).1
  have hsdy := (mem_dyadicCarrier_iff_log2 hs0).mpr rfl
  have hrdy := (mem_dyadicCarrier_iff_log2 hr0).mpr rfl
  refine ⟨hd,⟨v.1,hp,rfl⟩,v.2.1,mem_inter.mpr ⟨hs,?_⟩,
    v.2.2,mem_inter.mpr ⟨hr,?_⟩,hk⟩
  · simpa only [dyadicCarrier,pow_succ,Nat.mul_comm] using hsdy
  · simpa only [dyadicCarrier,pow_succ,Nat.mul_comm] using hrdy

/-- No split witness is assumed for an original selected modulus pair:
its canonical prime-power factors construct the occupied scale block. -/
theorem f041ScaleBlock_of_selectedModuli
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a) (j k : ℕ) (q : ℕ × ℕ)
    (hq : q ∈ selectedModuli a (f041Z a) (dyadicCarrier j) (dyadicCarrier k)
      (actualSmoothSupport (f041Z a) (f041Y a) a.Q2)
      (actualSmoothSupport (f041Z a) (f041Y a) a.Q3)
      (actualRoughSupport (f041Z a) a.Q2)
      (actualRoughSupport (f041Z a) a.Q3)) :
    f041ScaleBlock a j k (smoothPart (f041Z a) q.1 * smoothPart (f041Z a) q.2)
      (2^Nat.log2 (roughPart (f041Z a) q.2))
      (2^Nat.log2 (roughPart (f041Z a) q.1)) := by
  exact f041ScaleBlock_of_lambdaFactorTuple a j k (canonicalFactors (f041Z a) q)
    (canonicalFactors_mem_lambdaFactorTuples a (f041Z a) _ _ _ _ _ _
      ha.2.2.2.1 ha.2.2.2.2.1 hq)

def f041H0 (a : MediumAtom) (R S : ℕ) : ℝ :=
  a.Q1*(R:ℝ)^2*(S:ℝ)^2/a.V

def f041D0 (a : MediumAtom) (R S : ℕ) : ℝ :=
  a.U^2*(R:ℝ)^2*(S:ℝ)/a.scale

private theorem f041ScaleBlock_bounds (a : MediumAtom) (j k d R S : ℕ)
    (h : f041ScaleBlock a j k d R S) :
    0 < R ∧ 0 < S ∧ (2:ℝ)^j ≤ (f041Y a)^2 ∧
      (2:ℝ)^k ≤ 4*(R:ℝ)*S ∧ (R:ℝ) ≤ 2*a.Q3 ∧ (S:ℝ) ≤ 2*a.Q2 := by
  obtain ⟨hd,⟨p,hp,he⟩,s,hs,r,hr,hk⟩ := h
  have hsI := mem_Ico.mp (mem_inter.mp hs).2
  have hrI := mem_Ico.mp (mem_inter.mp hr).2
  have hR : 0 < R := by omega
  have hS : 0 < S := by omega
  have hp' := mem_product.mp hp
  have hp1 : (p.1:ℝ) ≤ f041Y a := (mem_filter.mp hp'.1).2.2
  have hp2 : (p.2:ℝ) ≤ f041Y a := (mem_filter.mp hp'.2).2.2
  have hdY : (d:ℝ) ≤ (f041Y a)^2 := by
    rw [← he,Nat.cast_mul,pow_two]
    exact mul_le_mul hp1 hp2 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hp1)
  have hprod : ((s*r:ℕ):ℝ) ≤ 4*(R:ℝ)*S := by
    have hs' : (s:ℝ) ≤ 2*S := by exact_mod_cast hsI.2.le
    have hr' : (r:ℝ) ≤ 2*R := by exact_mod_cast hrI.2.le
    calc
      _ = (s:ℝ)*r := by push_cast; rfl
      _ ≤ (2*(S:ℝ))*(2*(R:ℝ)) := by gcongr
      _ = _ := by ring
  obtain ⟨hRcap,hScap⟩ := f041OccupiedRoughBlock_cap a R S ⟨r,hr⟩ ⟨s,hs⟩
  exact ⟨hR,hS,(dyadicCarrier_real_bounds hd).1.trans hdY,
    (dyadicCarrier_real_bounds hk).1.trans hprod,hRcap,hScap⟩

/-- The exact finite cutoff comparison. The factor 320 is 20 times
the square of the fourfold rough-product interval enlargement. -/
theorem f041ActualCutoff_le_smoothCost
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a) (j k d R S : ℕ)
    (h : f041ScaleBlock a j k d R S) :
    actualSquareE2Cutoff a j k ≤
      320*(f041Y a)^2*(Real.log a.scale)^5*f041H0 a R S := by
  obtain ⟨hR,hS,hj,hk,_,_⟩ := f041ScaleBlock_bounds a j k d R S h
  have hx : 1 ≤ a.scale := by
    exact one_le_mul_of_one_le_of_one_le ha.1 ha.2.1
  have hl : 0 ≤ Real.log a.scale := Real.log_nonneg hx
  have hV : 0 < a.V := zero_lt_one.trans_le ha.2.1
  have hQ : 0 ≤ a.Q1 := zero_le_one.trans ha.2.2.1
  unfold actualSquareE2Cutoff f041H0
  calc
    _ ≤ 20*a.Q1*(f041Y a)^2*(4*(R:ℝ)*S)^2*(Real.log a.scale)^5/a.V := by
      gcongr
    _ = _ := by ring

private theorem f041SmoothCost_eventually {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᶠ x : ℝ in atTop,
      320*(x^(1/Real.log (Real.log x)))^2*(Real.log x)^5 ≤ x^epsilon := by
  have hel : 0 < epsilon/2 := by positivity
  have hl := (isLittleO_log_rpow_rpow_atTop (5:ℝ) hel).bound
    (show (0:ℝ) < 1/320 by norm_num)
  filter_upwards [eventually_e1SplitScale_reserve he,hl,eventually_ge_atTop (1:ℝ)]
    with x hy hl hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogpow : (Real.log x)^5 ≤ (1/320:ℝ)*x^(epsilon/2) := by
    simpa only [Real.rpow_ofNat,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hlog 5),
      abs_of_pos (Real.rpow_pos_of_pos hx0 _)] using hl
  calc
    _ = (x^(1/Real.log (Real.log x)))^2*(320*(Real.log x)^5) := by ring
    _ ≤ x^(epsilon/2)*x^(epsilon/2) :=
      mul_le_mul hy.1 (by nlinarith only [hlogpow]) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx0]; congr 1; ring

/-- The source identity relating the physical frequency ratio to D0. -/
theorem f041H0_div_S {a : MediumAtom} (hU : 0 < a.U) (hV : 0 < a.V)
    (R S : ℕ) (hS : 0 < S) :
    f041H0 a R S / (S:ℝ) = (a.Q1/a.U)*f041D0 a R S := by
  unfold f041H0 f041D0 MediumAtom.scale
  field_simp [hU.ne',hV.ne',(Nat.cast_pos.mpr hS : (0:ℝ) < S).ne']

/-- One threshold precedes all moving atoms and their occupied blocks.
This is the frozen H <= x^epsilon H0 substitution for the actual cutoff. -/
theorem f041ActualCutoff_scaleSubstitution {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ x0 : ℝ, 1 < x0 ∧
      ∀ {B : ℕ} {sigma kappa c0 : ℝ} (a : MediumAtom)
        (_ha : MediumAdmissible B sigma kappa c0 a) (j k d R S : ℕ)
        (_h : f041ScaleBlock a j k d R S) (_hlarge : x0 ≤ a.scale),
      actualSquareE2Cutoff a j k ≤ a.scale^epsilon*f041H0 a R S ∧
      actualSquareE2Cutoff a j k/(S:ℝ) ≤
        a.scale^epsilon*(a.Q1/a.U)*f041D0 a R S := by
  obtain ⟨x0,hx0⟩ := (f041SmoothCost_eventually he).exists_forall_of_atTop
  refine ⟨max 2 x0,lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  intro B sigma kappa c0 a ha j k d R S h hlarge
  have hc := hx0 a.scale ((le_max_right _ _).trans hlarge)
  have hU : 0 < a.U := zero_lt_one.trans_le ha.1
  have hV : 0 < a.V := zero_lt_one.trans_le ha.2.1
  have hS : 0 < S := (f041ScaleBlock_bounds a j k d R S h).2.1
  have hH0 : 0 ≤ f041H0 a R S := by
    unfold f041H0
    have hQ : 0 ≤ a.Q1 := zero_le_one.trans ha.2.2.1
    positivity
  have hh : actualSquareE2Cutoff a j k ≤ a.scale^epsilon*f041H0 a R S :=
    (f041ActualCutoff_le_smoothCost ha j k d R S h).trans
      (mul_le_mul_of_nonneg_right hc hH0)
  refine ⟨hh,?_⟩
  calc
    _ ≤ (a.scale^epsilon*f041H0 a R S)/(S:ℝ) :=
      div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)
    _ = _ := by rw [mul_div_assoc,f041H0_div_S hU hV R S hS]; ring

/-- The original medium geometry supplies the D0 margin on an occupied
rough block; its fixed interval constants are paid explicitly. -/
theorem f041ScaleBlock_D0_le
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a) (j k d R S : ℕ)
    (h : f041ScaleBlock a j k d R S) :
    f041D0 a R S ≤ 8*a.scale^(-8*sigma) := by
  obtain ⟨_,_,_,_,hR,hS⟩ := f041ScaleBlock_bounds a j k d R S h
  obtain ⟨hU,hV,_,hQ2,hQ3,_,_,_,_,hg,_⟩ := ha
  have hx : 0 < a.scale := mul_pos (zero_lt_one.trans_le hU) (zero_lt_one.trans_le hV)
  have hp : a.scale^(1-8*sigma)/a.scale = a.scale^(-8*sigma) := by
    rw [show 1-8*sigma = -8*sigma+1 by ring,Real.rpow_add hx,Real.rpow_one]
    field_simp
  unfold f041D0
  calc
    _ ≤ a.U^2*(2*a.Q3)^2*(2*a.Q2)/a.scale := by gcongr
    _ = 8*(a.U^2*a.Q2*a.Q3^2/a.scale) := by ring
    _ ≤ 8*(a.scale^(1-8*sigma)/a.scale) := by gcongr
    _ = _ := by rw [hp]

/-- The physical ratio is genuinely below one for the medium atoms,
uniformly in all occupied blocks. No H/S premise is added to the caller. -/
theorem f041ActualCutoff_ratio_lt_one {sigma : ℝ} (hσ : 0 < sigma) :
    ∃ x0 : ℝ, 1 < x0 ∧
      ∀ {B : ℕ} {kappa c0 : ℝ} (a : MediumAtom)
        (_ha : MediumAdmissible B sigma kappa c0 a) (j k d R S : ℕ)
        (_h : f041ScaleBlock a j k d R S) (_hlarge : x0 ≤ a.scale),
      actualSquareE2Cutoff a j k/(S:ℝ) < 1 := by
  obtain ⟨x1,hx1,hsub⟩ := f041ActualCutoff_scaleSubstitution hσ
  obtain ⟨x2,hx2⟩ := ((tendsto_rpow_atTop (show 0 < 8*sigma by positivity)).eventually_gt_atTop
    (8:ℝ)).exists_forall_of_atTop
  refine ⟨max x1 x2,hx1.trans_le (le_max_left _ _),?_⟩
  intro B kappa c0 a ha j k d R S h hlarge
  have hx : 0 < a.scale := mul_pos (zero_lt_one.trans_le ha.1) (zero_lt_one.trans_le ha.2.1)
  have hU : 0 < a.U := zero_lt_one.trans_le ha.1
  have hq : a.Q1/a.U ≤ a.scale^(-sigma) :=
    (div_le_iff₀ hU).mpr (by simpa only [mul_comm] using ha.2.2.2.2.2.2.2.2.1.le)
  have hD0 : 0 ≤ f041D0 a R S := by unfold f041D0; positivity
  have hD := f041ScaleBlock_D0_le ha j k d R S h
  have hsmall : 8*a.scale^(-8*sigma) < 1 := by
    have hh := hx2 a.scale ((le_max_right _ _).trans hlarge)
    rw [show -8*sigma = -(8*sigma) by ring,Real.rpow_neg hx.le]
    exact (div_lt_one (Real.rpow_pos_of_pos hx _)).mpr hh
  calc
    _ ≤ a.scale^sigma*(a.Q1/a.U)*f041D0 a R S :=
      (hsub a ha j k d R S h ((le_max_left _ _).trans hlarge)).2
    _ ≤ a.scale^sigma*a.scale^(-sigma)*(8*a.scale^(-8*sigma)) := by gcongr
    _ = 8*a.scale^(-8*sigma) := by rw [← Real.rpow_add hx]; simp
    _ < _ := hsmall

#print axioms f041ScaleBlock_of_selectedModuli
#print axioms f041ActualCutoff_scaleSubstitution
#print axioms f041ActualCutoff_ratio_lt_one
end
end ImbalancedChen.Part3.M001


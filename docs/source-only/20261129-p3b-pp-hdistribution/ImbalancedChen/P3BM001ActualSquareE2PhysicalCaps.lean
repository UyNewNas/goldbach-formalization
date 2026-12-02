import ImbalancedChen.P3BM001ActualSquareE2W4MultiplicitySubpower
import ImbalancedChen.P3BM001ActualSquareE2W4Diagonal
import ImbalancedChen.P3BM001ActualSquareE2W4Subpower

/-!
F041, frozen ana:multiplicity-bound and ana:W4-expansion.  The actual
medium atom, dyadic index bank, occupied rough supports and occupied W4
image supply the polynomial scale bounds used by both arithmetic budgets.
The absolute exponent 32 is fixed before the atom.  This module does not
assert the remaining spectral estimate or the global F041 recombination.
-/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open private f041Z from ImbalancedChen.P3BM001ActualSquareE2Factors
open private f041W3ActualF f041CongFamily f041RowF from
  ImbalancedChen.P3BM001ActualSquareE2W3Count
open private f041RowF_natAbs from ImbalancedChen.P3BM001ActualSquareE2W4Fiber
open private f041BetaActiveFibre from
  ImbalancedChen.P3BM001ActualSquareE2W4Multiplicity

private theorem f041Physical_atom_caps
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a) (hσ : 0 < sigma) :
    2 ≤ a.scale ∧ a.U ≤ a.scale ∧ a.Q1 ≤ a.scale ∧
      a.Q2 ≤ a.scale ∧ a.Q3 ≤ a.scale := by
  obtain ⟨hU,hV,hQ1,hQ2,hQ3,hx,_,_,hq,hg,_⟩ := ha
  have hx2 : 2 ≤ a.scale := by
    have he := Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 1)
    have he' := Real.add_one_le_exp (Real.exp 1)
    linarith
  have hx1 : 1 ≤ a.scale := by linarith
  have hUx : a.U ≤ a.scale := by
    unfold MediumAtom.scale
    nlinarith [mul_nonneg (show 0 ≤ a.U by linarith)
      (show 0 ≤ a.V-1 by linarith)]
  have hQ1x : a.Q1 ≤ a.scale := by
    have hp : a.scale^(-sigma) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1
        (show -sigma ≤ 0 by linarith)
    exact hq.le.trans ((mul_le_mul_of_nonneg_left hp (by linarith)).trans
      (by simpa using hUx))
  have hprod : a.U^2*a.Q2*a.Q3^2 ≤ a.scale := by
    refine hg.le.trans ?_
    simpa using Real.rpow_le_rpow_of_exponent_le hx1
      (show 1-8*sigma ≤ 1 by linarith)
  have hQ2x : a.Q2 ≤ a.scale := by
    calc
      _ = (1:ℝ)^2*a.Q2*1^2 := by ring
      _ ≤ a.U^2*a.Q2*a.Q3^2 := by gcongr
      _ ≤ _ := hprod
  have hQ3x : a.Q3 ≤ a.scale := by
    calc
      _ ≤ a.Q3^2 := by
        nlinarith [mul_nonneg (show 0 ≤ a.Q3 by linarith)
          (show 0 ≤ a.Q3-1 by linarith)]
      _ = (1:ℝ)^2*1*a.Q3^2 := by ring
      _ ≤ a.U^2*a.Q2*a.Q3^2 := by gcongr
      _ ≤ _ := hprod
  exact ⟨hx2,hUx,hQ1x,hQ2x,hQ3x⟩

private theorem f041Physical_dyadic_cap
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a) (hσ : 0 < sigma)
    {j : ℕ} (hj : j ∈ dyadicIndexCarrier (actualProductCap a)) :
    (2:ℝ)^j ≤ a.scale^4 := by
  obtain ⟨hx,hU,hQ1,hQ2,hQ3⟩ := f041Physical_atom_caps ha hσ
  have hQ20 : 0 ≤ 2*a.Q2 := by linarith [ha.2.2.2.1]
  have hQ30 : 0 ≤ 2*a.Q3 := by linarith [ha.2.2.2.2.1]
  have hcap0 : 0 < actualProductCap a := by
    unfold actualProductCap
    exact Nat.mul_pos (Nat.floor_pos.mpr (by linarith [ha.2.2.2.1]))
      (Nat.floor_pos.mpr (by linarith [ha.2.2.2.2.1]))
  have hj' : j ≤ Nat.log2 (actualProductCap a) :=
    Nat.le_of_lt_succ (mem_range.mp hj)
  have hjcap : (2:ℕ)^j ≤ actualProductCap a :=
    (Nat.le_log2 hcap0.ne').mp hj'
  have hcap : (actualProductCap a:ℝ) ≤ (2*a.scale)*(2*a.scale) := by
    unfold actualProductCap
    push_cast
    exact mul_le_mul
      ((Nat.floor_le hQ20).trans (by linarith))
      ((Nat.floor_le hQ30).trans (by linarith)) (by positivity) (by linarith)
  have h2 : (2:ℝ)^2 ≤ a.scale^2 := by gcongr
  calc
    _ ≤ (actualProductCap a:ℝ) := by exact_mod_cast hjcap
    _ ≤ (2*a.scale)*(2*a.scale) := hcap
    _ = 4*a.scale^2 := by ring
    _ ≤ a.scale^2*a.scale^2 := by nlinarith [sq_nonneg a.scale]
    _ = _ := by ring

/-- The literal retained cutoff is polynomially bounded on the original
finite dyadic bank.  The factor twenty and the fifth logarithm power are
paid explicitly; no height hypothesis is supplied by the caller. -/
theorem f041ActualSquareE2Cutoff_polyCap
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a) (hσ : 0 < sigma)
    {j k : ℕ} (hj : j ∈ dyadicIndexCarrier (actualProductCap a))
    (hk : k ∈ dyadicIndexCarrier (actualProductCap a)) :
    0 < actualSquareE2Cutoff a j k ∧
      actualSquareE2Cutoff a j k ≤ a.scale^23 := by
  obtain ⟨hx,hU,hQ1,hQ2,hQ3⟩ := f041Physical_atom_caps ha hσ
  have hx0 : 0 < a.scale := by linarith
  have hV : 1 ≤ a.V := ha.2.1
  have hQ : 1 ≤ a.Q1 := ha.2.2.1
  have hl0 : 0 < Real.log a.scale := Real.log_pos (by linarith)
  have hl : Real.log a.scale ≤ a.scale :=
    (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have h20 : 20 ≤ a.scale^5 := by
    have h : (2:ℝ)^5 ≤ a.scale^5 := by gcongr
    norm_num at h
    linarith
  have hjc := f041Physical_dyadic_cap ha hσ hj
  have hkc := f041Physical_dyadic_cap ha hσ hk
  constructor
  · unfold actualSquareE2Cutoff
    positivity
  · unfold actualSquareE2Cutoff
    calc
      _ ≤ 20*a.Q1*(2:ℝ)^j*((2:ℝ)^k)^2*(Real.log a.scale)^5 :=
        div_le_self (by positivity) hV
      _ ≤ a.scale^5*a.scale*a.scale^4*(a.scale^4)^2*a.scale^5 := by gcongr
      _ = _ := by ring

/-- Every occupied signed f block has its lower dyadic endpoint below
the original finite spacing cap, including the half-Q1 cell. -/
theorem f041OccupiedW4_frequency_cap
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    (d R S : ℕ) (i : Fin 3) (hd : 0 < d)
    (p : F041W4Block) (hp : p ∈ f041W4OccupiedBlocks a d R S i) :
    (2:ℝ)^p.2.2 ≤ 4*a.U/a.Q1 := by
  have hU : 1 ≤ a.U := ha.1
  have hQ : 1 ≤ a.Q1 := ha.2.2.1
  have hcell : a.Q1/2 ≤ actualSquareE3CellQScale a i := by
    fin_cases i <;> simp [actualSquareE3CellQScale] <;> linarith
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hden : a.Q1/2 ≤ actualSquareE3CellQScale a i*(d:ℝ) := by
    calc
      _ ≤ actualSquareE3CellQScale a i := hcell
      _ = actualSquareE3CellQScale a i*1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd1 (by linarith)
  have hdenpos : 0 < actualSquareE3CellQScale a i*(d:ℝ) := by linarith
  have hU0 : 0 ≤ a.U := by linarith
  have hF : (f041W3ActualF a d i:ℝ) ≤ 4*a.U/a.Q1 := by
    unfold f041W3ActualF
    refine (Nat.floor_le (div_nonneg (by positivity) hdenpos.le)).trans ?_
    apply (div_le_div_iff₀ hdenpos (by linarith : 0 < a.Q1)).2
    nlinarith [mul_nonneg hU0
      (show 0 ≤ actualSquareE3CellQScale a i*(d:ℝ)-a.Q1/2 by linarith)]
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  have hmag : v.1.1 ∈ Icc 1 (f041W3ActualF a d i) :=
    (mem_sigma.mp (mem_product.mp (mem_filter.mp hv).1).1).1
  have hpos : 0 < v.1.1 := (mem_Icc.mp hmag).1
  have hpow : (2:ℝ)^(Nat.log2 v.1.1) ≤ (v.1.1:ℝ) :=
    (dyadicCarrier_real_bounds ((mem_dyadicCarrier_iff_log2 hpos).mpr rfl)).1
  change (2:ℝ)^(Nat.log2 (f041RowF v).natAbs) ≤ 4*a.U/a.Q1
  rw [f041RowF_natAbs]
  calc
    _ ≤ (v.1.1:ℝ) := hpow
    _ ≤ (f041W3ActualF a d i:ℝ) := by exact_mod_cast (mem_Icc.mp hmag).2
    _ ≤ _ := hF

/-- All polynomial premises of the actual beta and diagonal budgets
follow from the original physical carriers with one absolute exponent. -/
theorem f041ActualSquareE2_physicalCaps
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a) (hσ : 0 < sigma)
    (j k d R S : ℕ) (i : Fin 3)
    (hj : j ∈ dyadicIndexCarrier (actualProductCap a))
    (hk : k ∈ dyadicIndexCarrier (actualProductCap a)) (hd : 0 < d)
    (hR : (actualRoughSupport (f041Z a) a.Q3 ∩ Ico R (2*R)).Nonempty)
    (hS : (actualRoughSupport (f041Z a) a.Q2 ∩ Ico S (2*S)).Nonempty)
    (p : F041W4Block) (hp : p ∈ f041W4OccupiedBlocks a d R S i) :
    1 ≤ a.scale ∧ 0 < S ∧ 0 < actualSquareE2Cutoff a j k ∧
      (S:ℝ) ≤ a.scale^(32:ℝ) ∧
      actualSquareE2Cutoff a j k ≤ a.scale^(32:ℝ) ∧
      (2:ℝ)^p.2.2 ≤ a.scale^(32:ℝ) ∧
      ((2*S*⌊actualSquareE2Cutoff a j k⌋₊:ℕ):ℝ) ≤ a.scale^(32:ℝ) := by
  obtain ⟨hx,hU,hQ1,hQ2,hQ3⟩ := f041Physical_atom_caps ha hσ
  have hx1 : 1 ≤ a.scale := by linarith
  obtain ⟨hH0,hH⟩ := f041ActualSquareE2Cutoff_polyCap ha hσ hj hk
  have hS0 : 0 < S := by
    obtain ⟨s,hs⟩ := hS
    have hs' := mem_Ico.mp (mem_inter.mp hs).2
    omega
  have hScap := (f041OccupiedRoughBlock_cap a R S hR hS).2
  have hSc : (S:ℝ) ≤ a.scale^2 := by
    calc
      _ ≤ 2*a.scale := hScap.trans (by linarith)
      _ ≤ _ := by nlinarith
  have hFc : (2:ℝ)^p.2.2 ≤ a.scale^3 := by
    have h2 : (2:ℝ)^2 ≤ a.scale^2 := by gcongr
    calc
      _ ≤ 4*a.U/a.Q1 := f041OccupiedW4_frequency_cap ha d R S i hd p hp
      _ ≤ 4*a.U := div_le_self (by linarith [ha.1]) ha.2.2.1
      _ ≤ 4*a.scale := by linarith
      _ ≤ _ := by nlinarith
  have hdiag : ((2*S*⌊actualSquareE2Cutoff a j k⌋₊:ℕ):ℝ) ≤ a.scale^26 := by
    push_cast
    calc
      _ ≤ a.scale*a.scale^2*a.scale^23 := by
        gcongr
        exact (Nat.floor_le hH0.le).trans hH
      _ = _ := by ring
  have hmon (n : ℕ) (hn : n ≤ 32) : a.scale^n ≤ a.scale^(32:ℝ) := by
    calc
      _ = a.scale^(n:ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by exact_mod_cast hn)
  exact ⟨hx1,hS0,hH0,hSc.trans (hmon 2 (by norm_num)),
    hH.trans (hmon 23 (by norm_num)),hFc.trans (hmon 3 (by norm_num)),
    hdiag.trans (hmon 26 (by norm_num))⟩

/-- Below unit height the actual beta has no active nonzero integral
frequency.  This removes an otherwise unnecessary height hypothesis. -/
theorem f041ActualBetaL2_eq_zero_of_lt_one
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a))
    (H : ℝ) (p : F041W4Block) (nu : ℕ) (hH : H < 1) :
    f041ActualBetaL2 a k S i y p₁ t H p nu = 0 := by
  have hgate (l : ℕ × ℕ) : ¬ f041W4ActiveGate a H l := by
    intro hg
    have hh : |f041W4H H l| < (1:ℤ) := by
      exact_mod_cast (hg.2.2.trans_lt hH)
    obtain ⟨hlo,hhi⟩ := abs_lt.mp hh
    apply hg.2.1
    omega
  have hb (z : F041BetaKey) : f041ActualBeta a k S i y p₁ t H p z = 0 := by
    rw [f041ActualBeta_eq_active]
    apply sum_eq_zero
    intro v hv
    exact False.elim (hgate v.1 (mem_filter.mp (mem_filter.mp hv).1).2.1)
  unfold f041ActualBetaL2
  apply sum_eq_zero
  intro z _
  rw [hb z]
  norm_num

/-- The literal beta L2 budget at the actual retained cutoff and on an
occupied physical block.  The constant is uniform in all moving labels;
the caller supplies no polynomial bound or unit-height assumption. -/
theorem f041ActualBetaL2_physical_subpower {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ K : ℝ, 0 < K ∧ ∀ {B : ℕ} {sigma kappa c0 : ℝ} (a : MediumAtom)
      (_ha : MediumAdmissible B sigma kappa c0 a) (_hσ : 0 < sigma)
      (j k d R S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ) (p₁ : ℕ × ℕ)
      (t : ZMod (f041FourierPeriod a)) (p : F041W4Block) (nu : ℕ)
      (_hj : j ∈ dyadicIndexCarrier (actualProductCap a))
      (_hk : k ∈ dyadicIndexCarrier (actualProductCap a)) (_hd : 0 < d)
      (_hR : (actualRoughSupport (f041Z a) a.Q3 ∩ Ico R (2*R)).Nonempty)
      (_hS : (actualRoughSupport (f041Z a) a.Q2 ∩ Ico S (2*S)).Nonempty)
      (_hp : p ∈ f041W4OccupiedBlocks a d R S i) (_hnu : 0 < nu),
      f041ActualBetaL2 a k S i y p₁ t (actualSquareE2Cutoff a j k) p nu ≤
        K*a.scale^epsilon*(1+actualSquareE2Cutoff a j k/S)*
          (actualSquareE2Cutoff a j k*S)^2*(2:ℝ)^p.2.2/(nu:ℝ) := by
  obtain ⟨K,hK,hbound⟩ := f041ActualBetaL2_subpower he (by norm_num : (0:ℝ) < 32)
  refine ⟨K,hK,?_⟩
  intro B sigma kappa c0 a ha hσ j k d R S i y p₁ t p nu hj hk hd hR hS hp hnu
  obtain ⟨hx,hS0,hH0,hSc,hHc,hFc,hdiag⟩ :=
    f041ActualSquareE2_physicalCaps ha hσ j k d R S i hj hk hd hR hS p hp
  by_cases hH : 1 ≤ actualSquareE2Cutoff a j k
  · exact hbound a ha k S i y p₁ t (actualSquareE2Cutoff a j k) p nu
      hS0 hH hnu hx hSc hHc hFc
  · rw [f041ActualBetaL2_eq_zero_of_lt_one a k S i y p₁ t
      (actualSquareE2Cutoff a j k) p nu (lt_of_not_ge hH)]
    positivity

/-- The literal zero-difference W4 budget consumes its actual physical
polynomial cap.  Both f signs, the crossed s labels and the original
smooth reciprocal kernel remain those of ana:W4-expansion. -/
theorem f041ActualW4Diagonal_physical_subpower {epsilon M : ℝ}
    (he : 0 < epsilon) (hM : 0 < M) :
    ∃ K : ℝ, 0 < K ∧ ∀ {B : ℕ} {sigma kappa c0 : ℝ} (a : MediumAtom)
      (_ha : MediumAdmissible B sigma kappa c0 a) (_hσ : 0 < sigma)
      (j k d R S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ) (p₁ : ℕ × ℕ)
      (t : ZMod (f041FourierPeriod a)) (psi : ℝ → ℝ) (p : F041W4Block)
      (_hj : j ∈ dyadicIndexCarrier (actualProductCap a))
      (_hk : k ∈ dyadicIndexCarrier (actualProductCap a)) (_hd : 0 < d)
      (_hR : (actualRoughSupport (f041Z a) a.Q3 ∩ Ico R (2*R)).Nonempty)
      (_hS : (actualRoughSupport (f041Z a) a.Q2 ∩ Ico S (2*S)).Nonempty)
      (_hp : p ∈ f041W4OccupiedBlocks a d R S i)
      (_hpsi : ∀ u : ℝ, |psi u| ≤ M),
      ‖f041ActualW4Diagonal a k S i y p₁ t (actualSquareE2Cutoff a j k) psi p‖ ≤
        K*a.scale^epsilon*actualSquareE2Cutoff a j k*(S:ℝ)*
          (2:ℝ)^p.1*(2:ℝ)^p.2.2*(2:ℝ)^p.2.1 := by
  obtain ⟨K,hK,hbound⟩ :=
    f041ActualW4Diagonal_subpower he (by norm_num : (0:ℝ) < 32) hM
  refine ⟨K,hK,?_⟩
  intro B sigma kappa c0 a ha hσ j k d R S i y p₁ t psi p hj hk hd hR hS hp hpsi
  obtain ⟨hx,hS0,hH0,hSc,hHc,hFc,hdiag⟩ :=
    f041ActualSquareE2_physicalCaps ha hσ j k d R S i hj hk hd hR hS p hp
  exact hbound a ha k S i y p₁ t (actualSquareE2Cutoff a j k) psi p
    hS0 hH0.le hx hdiag hpsi

#print axioms f041ActualSquareE2Cutoff_polyCap
#print axioms f041OccupiedW4_frequency_cap
#print axioms f041ActualSquareE2_physicalCaps
#print axioms f041ActualBetaL2_eq_zero_of_lt_one
#print axioms f041ActualBetaL2_physical_subpower
#print axioms f041ActualW4Diagonal_physical_subpower

end
end ImbalancedChen.Part3.M001

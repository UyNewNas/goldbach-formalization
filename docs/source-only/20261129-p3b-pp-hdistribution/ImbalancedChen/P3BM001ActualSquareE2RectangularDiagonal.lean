import ImbalancedChen.P3BM001ActualSquareE2RectangularW4

/-!
F041, frozen ana:W4-expansion and ana:scale-substitution. Consume the
literal diagonal budget on the independent-owner W4 blocks reached from
the actual W2 slice. All physical caps come from the original occupied
Lambda and actual slice, with the original half-Q1 frequency constant.
-/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open private f041Z f041Y from ImbalancedChen.P3BM001ActualSquareE2Factors
open private f041W3ActualF f041RowF from ImbalancedChen.P3BM001ActualSquareE2W3Count
open private f041RowF_natAbs from ImbalancedChen.P3BM001ActualSquareE2W4Fiber
open private f041W4RectangularImage_geometry from
  ImbalancedChen.P3BM001ActualSquareE2RectangularW4
open private f041Physical_atom_caps from ImbalancedChen.P3BM001ActualSquareE2PhysicalCaps

/-- The original nonzero Lambda places both original dyadic indices in
their physical finite bank. No separate index-cap premise is required. -/
theorem f041OccupiedLambda_indexBounds
    {a : MediumAtom} {j k d w : ℕ}
    (hd : d ∈ dyadicCarrier j) (hw : w ∈ dyadicCarrier k)
    (hLam : actualDispersionLambda a d w ≠ 0) :
    j ∈ dyadicIndexCarrier (actualProductCap a) ∧
      k ∈ dyadicIndexCarrier (actualProductCap a) := by
  obtain ⟨p,hp,z,hz,hp1,hp2,hz1,hz2,_,_⟩ :=
    literalLambda_nonzero_factors a _ _ _ _ d w hLam
  have hdprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
  have hwprod := (Nat.mem_divisorsAntidiagonal.mp hz).1
  have hdcap : d ≤ actualProductCap a := by
    rw [← hdprod]
    exact Nat.mul_le_mul (mem_Icc.mp (mem_filter.mp hp1).1).2
      (mem_Icc.mp (mem_filter.mp hp2).1).2
  have hwcap : w ≤ actualProductCap a := by
    rw [← hwprod]
    exact Nat.mul_le_mul (mem_Icc.mp (mem_filter.mp hz1).1).2
      (mem_Icc.mp (mem_filter.mp hz2).1).2
  constructor
  · have h := log2_mem_dyadicIndexCarrier (dyadicCarrier_pos hd) hdcap
    rwa [(mem_dyadicCarrier_iff_log2 (dyadicCarrier_pos hd)).mp hd] at h
  · have h := log2_mem_dyadicIndexCarrier (dyadicCarrier_pos hw) hwcap
    rwa [(mem_dyadicCarrier_iff_log2 (dyadicCarrier_pos hw)).mp hw] at h

/-- Every actual rectangular W4 owner retains its separate B,C lengths
and the original signed-frequency length, including the half-Q1 cell. -/
theorem f041RectangularOccupiedW4_caps
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    (d R1 R2 S2 : ℕ) (i : Fin 3) (hd : 0 < d)
    (hR1 : 0 < R1) (hR2 : 0 < R2) (hS2 : 0 < S2)
    (p : F041W4Block)
    (hp : p ∈ f041W4RectangularOccupiedBlocks a d R1 R2 S2 i) :
    (2:ℝ)^p.1 ≤ 4*a.U*R1 ∧ (2:ℝ)^p.2.1 ≤ 8*a.U*R2*S2 ∧
      (2:ℝ)^p.2.2 ≤ 4*a.U/a.Q1 := by
  have hcell : a.Q1/2 ≤ actualSquareE3CellQScale a i := by
    fin_cases i <;> simp [actualSquareE3CellQScale] <;> linarith [ha.2.2.1]
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hden : a.Q1/2 ≤ actualSquareE3CellQScale a i*(d:ℝ) := by
    calc
      _ ≤ actualSquareE3CellQScale a i := hcell
      _ = actualSquareE3CellQScale a i*1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd1 (by linarith [ha.2.2.1])
  have hdenpos : 0 < actualSquareE3CellQScale a i*(d:ℝ) := by linarith [ha.2.2.1]
  have hF : (f041W3ActualF a d i:ℝ) ≤ 4*a.U/a.Q1 := by
    unfold f041W3ActualF
    refine (Nat.floor_le (div_nonneg (by linarith [ha.1]) hdenpos.le)).trans ?_
    apply (div_le_div_iff₀ hdenpos (by linarith [ha.2.2.1] : 0 < a.Q1)).2
    nlinarith [mul_nonneg (show 0 ≤ a.U by linarith [ha.1])
      (show 0 ≤ actualSquareE3CellQScale a i*(d:ℝ)-a.Q1/2 by linarith)]
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
  obtain ⟨hb,hc,hf,_⟩ :=
    f041W4RectangularImage_geometry a d R1 R2 S2 i ha.1 hR1 hR2 hS2 w hw
  obtain ⟨v,hv,hvw⟩ := mem_image.mp hw
  have hbound := f041W4RectangularKey_bounds a d (f041W3ActualF a d i)
    R1 R2 S2 ha.1 v hv
  rw [hvw] at hbound
  refine ⟨(dyadicCarrier_real_bounds ((mem_dyadicCarrier_iff_log2 hb).mpr rfl)).1.trans hbound.1,
    (dyadicCarrier_real_bounds ((mem_dyadicCarrier_iff_log2 hc).mpr rfl)).1.trans hbound.2,?_⟩
  have hmag : v.1.1 ∈ Icc 1 (f041W3ActualF a d i) :=
    (mem_sigma.mp (mem_product.mp (mem_filter.mp hv).1).1).1
  have hfpow := (dyadicCarrier_real_bounds
    ((mem_dyadicCarrier_iff_log2 hf).mpr rfl)).1
  change (2:ℝ)^(Nat.log2 w.2.2.natAbs) ≤ _
  refine hfpow.trans ?_
  rw [← hvw]
  change ((f041RowF v).natAbs:ℝ) ≤ _
  rw [f041RowF_natAbs]
  exact (show (v.1.1:ℝ) ≤ (f041W3ActualF a d i:ℝ) by
    exact_mod_cast (mem_Icc.mp hmag).2).trans hF

/-- The actual slice supplies all polynomial premises shared by the
literal beta-norm and diagonal budgets on its rectangular occupied W4. -/
theorem f041Rectangular_physicalCaps
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a) (hσ : 0 < sigma)
    {j k d w sep b1 b2 : ℕ} {i : Fin 3} {y : E2GridIndex → ℕ}
    {t : ZMod (f041FourierPeriod a)} {p1 p2 u1 u2 : ℕ × ℕ} {p : F041W4Block}
    (hd : d ∈ dyadicCarrier j) (hw : w ∈ dyadicCarrier k)
    (hLam : actualDispersionLambda a d w ≠ 0)
    (hSlice : f041W2RoughSlice a d k sep (actualSquareE2Cutoff a j k)
      i y b1 b2 t p1 p2 u1 u2 ≠ 0)
    (hp : p ∈ f041W4RectangularOccupiedBlocks a d (2^u1.2) (2^u2.2) (2^u2.1) i) :
    1 ≤ a.scale ∧ 0 < (2:ℕ)^u1.1 ∧ 0 < actualSquareE2Cutoff a j k ∧
      ((2^u1.1:ℕ):ℝ) ≤ a.scale^(32:ℝ) ∧
      actualSquareE2Cutoff a j k ≤ a.scale^(32:ℝ) ∧
      (2:ℝ)^p.2.2 ≤ a.scale^(32:ℝ) ∧
      ((2*(2^u1.1)*⌊actualSquareE2Cutoff a j k⌋₊:ℕ):ℝ) ≤ a.scale^(32:ℝ) := by
  obtain ⟨hx,hU,_,hQ2,_⟩ := f041Physical_atom_caps ha hσ
  have hx1 : 1 ≤ a.scale := by linarith
  obtain ⟨hj,hk⟩ := f041OccupiedLambda_indexBounds hd hw hLam
  obtain ⟨hH0,hH⟩ := f041ActualSquareE2Cutoff_polyCap ha hσ hj hk
  obtain ⟨z1,hz1,_,_,_,_⟩ := f041W2RoughSlice_nonzero_factors hSlice
  have hs := mem_inter.mp (mem_product.mp hz1).1
  have hScap : ((2^u1.1:ℕ):ℝ) ≤ 2*a.Q2 := by
    calc
      _ ≤ (z1.1:ℝ) := by exact_mod_cast (mem_Ico.mp hs.2).1
      _ ≤ (⌊2*a.Q2⌋₊:ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hs.1).1).2
      _ ≤ _ := Nat.floor_le (by linarith [ha.2.2.2.1])
  have hSc : ((2^u1.1:ℕ):ℝ) ≤ a.scale^2 := by
    calc
      _ ≤ 2*a.scale := hScap.trans (by linarith)
      _ ≤ _ := by nlinarith
  have hFc : (2:ℝ)^p.2.2 ≤ a.scale^3 := by
    have hF := (f041RectangularOccupiedW4_caps ha d (2^u1.2) (2^u2.2)
      (2^u2.1) i (dyadicCarrier_pos hd) (by positivity) (by positivity)
      (by positivity) p hp).2.2
    have h2 : (2:ℝ)^2 ≤ a.scale^2 := by gcongr
    calc
      _ ≤ 4*a.U/a.Q1 := hF
      _ ≤ 4*a.U := div_le_self (by linarith [ha.1]) ha.2.2.1
      _ ≤ 4*a.scale := by linarith
      _ ≤ _ := by nlinarith
  have hdiag : ((2*(2^u1.1)*⌊actualSquareE2Cutoff a j k⌋₊:ℕ):ℝ) ≤ a.scale^26 := by
    push_cast
    have hSc' : (2:ℝ)^u1.1 ≤ a.scale^2 := by exact_mod_cast hSc
    calc
      _ ≤ a.scale*a.scale^2*a.scale^23 := by
        gcongr
        exact (Nat.floor_le hH0.le).trans hH
      _ = _ := by ring
  have hmon (n : ℕ) (hn : n ≤ 32) : a.scale^n ≤ a.scale^(32:ℝ) := by
    calc
      _ = a.scale^(n:ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by exact_mod_cast hn)
  exact ⟨hx1,by positivity,hH0,hSc.trans (hmon 2 (by norm_num)),
    hH.trans (hmon 23 (by norm_num)),hFc.trans (hmon 3 (by norm_num)),
    hdiag.trans (hmon 26 (by norm_num))⟩

/-- The literal diagonal on the actual independent-owner slice has the
original D0 normalization. The second product scale cancels exactly. -/
theorem f041ActualW4Diagonal_rectangular_normalized {epsilon M : ℝ}
    (he : 0 < epsilon) (hM : 0 < M) :
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, 1 < x0 ∧
      ∀ {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
        (_ha : MediumAdmissible B sigma kappa c0 a) (_hσ : 0 < sigma)
        {j k d w sep b1 b2 : ℕ} {i : Fin 3} {y : E2GridIndex → ℕ}
        {t : ZMod (f041FourierPeriod a)} {p1 p2 u1 u2 : ℕ × ℕ}
        (psi : ℝ → ℝ) (p : F041W4Block)
        (_hd : d ∈ dyadicCarrier j) (_hw : w ∈ dyadicCarrier k)
        (_hLam : actualDispersionLambda a d w ≠ 0)
        (_hSlice : f041W2RoughSlice a d k sep (actualSquareE2Cutoff a j k)
          i y b1 b2 t p1 p2 u1 u2 ≠ 0)
        (_hp : p ∈ f041W4RectangularOccupiedBlocks a d (2^u1.2) (2^u2.2) (2^u2.1) i)
        (_hpsi : ∀ u : ℝ, |psi u| ≤ M) (_hlarge : x0 ≤ a.scale),
      (a.U^2/(a.Q1^2*(2:ℝ)^u1.2*(2:ℝ)^u2.2*((2:ℝ)^u1.1)^2*(2:ℝ)^u2.1)) *
        ‖f041ActualW4Diagonal a k (2^u1.1) i y p1 t (actualSquareE2Cutoff a j k) psi p‖ ≤
        K*a.scale^epsilon*(a.U^2/a.Q1)^2*f041D0 a (2^u1.2) (2^u1.1) := by
  have hehalf : 0 < epsilon/2 := by positivity
  obtain ⟨K,hK,hdiag⟩ := f041ActualW4Diagonal_subpower hehalf
    (by norm_num : (0:ℝ) < 32) hM
  obtain ⟨x0,hx0,hcut⟩ := f041W2RoughSlice_cutoff_scaleSubstitution hehalf
  refine ⟨128*K,by positivity,x0,hx0,?_⟩
  intro B sigma kappa c0 a ha hσ j k d w sep b1 b2 i y t p1 p2 u1 u2
    psi p hd hw hLam hSlice hp hpsi hlarge
  obtain ⟨hx,hS,hH,hSc,hHc,hFc,hcap⟩ :=
    f041Rectangular_physicalCaps ha hσ hd hw hLam hSlice hp
  have hraw := hdiag a ha k (2^u1.1) i y p1 t (actualSquareE2Cutoff a j k)
    psi p hS hH.le hx hcap hpsi
  have hHsub := (hcut ha hd hw hLam hlarge hSlice).1
  obtain ⟨hBc,hCc,hF⟩ := f041RectangularOccupiedW4_caps ha d (2^u1.2)
    (2^u2.2) (2^u2.1) i (dyadicCarrier_pos hd) (by positivity)
    (by positivity) (by positivity) p hp
  have hU : 0 < a.U := zero_lt_one.trans_le ha.1
  have hV : 0 < a.V := zero_lt_one.trans_le ha.2.1
  have hQ : 0 < a.Q1 := zero_lt_one.trans_le ha.2.2.1
  have hx0 : 0 < a.scale := mul_pos hU hV
  have hH0 : 0 ≤ f041H0 a (2^u1.2) (2^u1.1) := by
    unfold f041H0
    positivity
  have hexp : a.scale^(epsilon/2)*a.scale^(epsilon/2) = a.scale^epsilon := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have hraw' :
      ‖f041ActualW4Diagonal a k (2^u1.1) i y p1 t (actualSquareE2Cutoff a j k) psi p‖ ≤
      K*(a.scale^(epsilon/2)*a.scale^(epsilon/2))*
        f041H0 a (2^u1.2) (2^u1.1)*((2^u1.1:ℕ):ℝ)*
        (4*a.U*((2^u1.2:ℕ):ℝ))*(4*a.U/a.Q1)*
        (8*a.U*((2^u2.2:ℕ):ℝ)*((2^u2.1:ℕ):ℝ)) := by
    calc
      _ ≤ K*a.scale^(epsilon/2)*actualSquareE2Cutoff a j k*((2^u1.1:ℕ):ℝ)*
          (2:ℝ)^p.1*(2:ℝ)^p.2.2*(2:ℝ)^p.2.1 := hraw
      _ ≤ K*a.scale^(epsilon/2)*(a.scale^(epsilon/2)*f041H0 a (2^u1.2) (2^u1.1))*
          ((2^u1.1:ℕ):ℝ)*(4*a.U*((2^u1.2:ℕ):ℝ))*(4*a.U/a.Q1)*
          (8*a.U*((2^u2.2:ℕ):ℝ)*((2^u2.1:ℕ):ℝ)) := by gcongr
      _ = _ := by ring
  rw [hexp] at hraw'
  refine (mul_le_mul_of_nonneg_left hraw' (by positivity)).trans_eq ?_
  unfold f041H0 f041D0 MediumAtom.scale
  norm_num only [Nat.cast_pow,Nat.cast_ofNat]
  field_simp [hU.ne',hV.ne',hQ.ne',
    (pow_pos (by norm_num : (0:ℝ) < 2) u1.1).ne',
    (pow_pos (by norm_num : (0:ℝ) < 2) u1.2).ne',
    (pow_pos (by norm_num : (0:ℝ) < 2) u2.1).ne',
    (pow_pos (by norm_num : (0:ℝ) < 2) u2.2).ne']
  ring

#print axioms f041OccupiedLambda_indexBounds
#print axioms f041RectangularOccupiedW4_caps
#print axioms f041Rectangular_physicalCaps
#print axioms f041ActualW4Diagonal_rectangular_normalized
end
end ImbalancedChen.Part3.M001

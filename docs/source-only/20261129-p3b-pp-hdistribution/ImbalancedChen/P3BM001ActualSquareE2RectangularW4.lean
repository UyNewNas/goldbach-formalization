import ImbalancedChen.P3BM001ActualSquareE2RectangularCauchy
import ImbalancedChen.P3BM001ActualSquareE2PhysicalCaps
import ImbalancedChen.P3BM001ActualSquareE2RoughReindex
import ImbalancedChen.P3BM001ActualSquareE2OwnedScale

/-!
F041, frozen ana:second-Cauchy. Complete the positive square on the
independent outer intervals R1,R2,S2, retaining S1 in the actual inner sum.
The same (b,c,f) map, ordered divisor multiplicities, smooth profile and
literal W4 sum are reused. Physical caps on the owners are explicit;
no rough-support membership is inferred from an enlarged W3 row.
-/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open ImbalancedChen.Part3.FactorFiber
open private f041RowF f041W3ActualF f041CongFamily f041CongPairs from
  ImbalancedChen.P3BM001ActualSquareE2W3Count
open private f041W4FactorLabels f041RowF_natAbs from
  ImbalancedChen.P3BM001ActualSquareE2W4Fiber
open private f041W4Owner_mem_smooth f041W4Owner_weight_ge_one from
  ImbalancedChen.P3BM001ActualSquareE2W4Smooth
open private residueSubpower_fouvryTau_le_const_rpow from
  ImbalancedChen.P3BM001ResidueSubpower
open private f041Physical_atom_caps from
  ImbalancedChen.P3BM001ActualSquareE2PhysicalCaps
open private f041Z from ImbalancedChen.P3BM001ActualSquareE2Factors

private theorem f041W3RectangularRow_magnitude_pos
    {a : MediumAtom} {d F R1 R2 S2 : ℕ} {v : F041W3Row}
    (hv : v ∈ f041W3RectangularRows a d F R1 R2 S2) : 0 < v.1.1 := by
  have hh := (mem_product.mp (mem_filter.mp hv).1).1
  exact (mem_Icc.mp (mem_sigma.mp hh).1).1

private theorem f041W4RectangularFactorLabels_injOn
    (a : MediumAtom) (d F R1 R2 S2 : ℕ) (w : F041W4Key) :
    Set.InjOn f041W4FactorLabels
      (↑((f041W3RectangularRows a d F R1 R2 S2).filter (fun v => f041W4Key v = w)) : Set F041W3Row) := by
  intro v hv v' hv' he
  have hv0 := f041W3RectangularRow_magnitude_pos (mem_filter.mp (mem_coe.mp hv)).1
  have hv'0 := f041W3RectangularRow_magnitude_pos (mem_filter.mp (mem_coe.mp hv')).1
  have hf := congrArg (fun p : F041W4Key => p.2.2)
    ((mem_filter.mp (mem_coe.mp hv)).2.trans (mem_filter.mp (mem_coe.mp hv')).2.symm)
  change f041RowF v = f041RowF v' at hf
  have hm := congrArg Int.natAbs hf
  simp only [f041RowF_natAbs] at hm
  have hb := congrArg Prod.fst he
  have hc := tripleToConvolution_injective (congrArg Prod.snd he)
  rcases v with ⟨⟨j,⟨n₁,n₂⟩⟩,⟨r₁,r₂,s₂⟩,sgn⟩
  rcases v' with ⟨⟨j',⟨n₁',n₂'⟩⟩,⟨r₁',r₂',s₂'⟩,sgn'⟩
  simp only [f041W4FactorLabels, Prod.mk.injEq] at hb
  simp only [Prod.mk.injEq] at hc
  change j = j' at hm
  obtain ⟨rfl,rfl⟩ := hb
  obtain ⟨rfl,rfl,rfl⟩ := hc
  change 0 < j at hv0
  change 0 < j' at hv'0
  subst j'
  cases sgn <;> cases sgn' <;> simp [f041RowF] at hf ⊢ <;> omega

/-- The actual multiplicity of a fixed signed (b,c,f) is bounded by the
ordinary divisor count of b times the ordered third divisor count of c. -/
theorem f041W3RectangularFiber_card_le
    (a : MediumAtom) (d F R1 R2 S2 : ℕ) (w : F041W4Key)
    (hb : w.1 ≠ 0) (hc : w.2.1 ≠ 0) :
    ((f041W3RectangularRows a d F R1 R2 S2).filter (fun v => f041W4Key v = w)).card ≤
      w.1.divisors.card * fouvryTau 3 w.2.1 := by
  have hcard (n : ℕ) : n.divisorsAntidiagonal.card = n.divisors.card := by
    rw [← Nat.map_div_right_divisors]
    exact card_map _
  rw [← hcard, ← card_orderedThreeFactors, ← card_product]
  apply card_le_card_of_injOn f041W4FactorLabels
  · intro v hv
    have hk := (mem_filter.mp hv).2
    have hb' := congrArg Prod.fst hk
    have hc' := congrArg (fun p : F041W4Key => p.2.1) hk
    change v.1.2.2*v.2.1.1 = w.1 at hb'
    change v.1.2.1*(v.2.1.2.2*v.2.1.2.1) = w.2.1 at hc'
    apply mem_product.mpr
    refine ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hb',hb⟩,?_⟩
    apply mem_sigma.mpr
    refine ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨?_,hc⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,?_⟩⟩
    · simpa only [f041W4FactorLabels,tripleToConvolution,mul_comm v.2.1.2.1 v.2.1.2.2] using hc'
    · intro hz
      change v.2.1.2.1*v.2.1.2.2 = 0 at hz
      apply hc
      rw [← hc', mul_comm v.2.1.2.2 v.2.1.2.1, hz, mul_zero]
  · exact f041W4RectangularFactorLabels_injOn a d F R1 R2 S2 w

/-- Product image of the actual rectangular W3 carrier. -/
def f041W4RectangularImage (a : MediumAtom) (d R1 R2 S2 : ℕ) (i : Fin 3) :
    Finset F041W4Key :=
  (f041W3RectangularRows a d (f041W3ActualF a d i) R1 R2 S2).image f041W4Key

def f041W4RectangularOccupiedBlocks (a : MediumAtom) (d R1 R2 S2 : ℕ)
    (i : Fin 3) : Finset F041W4Block :=
  (f041W4RectangularImage a d R1 R2 S2 i).image f041W4Owner

private theorem f041W4RectangularKey_nonzero
    (a : MediumAtom) (d F R1 R2 S2 : ℕ) (hU : 1 ≤ a.U) (hR1 : 0 < R1) (hR2 : 0 < R2) (hS2 : 0 < S2)
    (v : F041W3Row) (hv : v ∈ f041W3RectangularRows a d F R1 R2 S2) :
    (f041W4Key v).1 ≠ 0 ∧ (f041W4Key v).2.1 ≠ 0 := by
  have hp := mem_product.mp (mem_filter.mp hv).1
  have hn := mem_sigma.mp (mem_sigma.mp hp.1).2
  have hn₁ := (mem_Icc.mp hn.1).1
  have hn₂ := (mem_Icc.mp (mem_filter.mp hn.2).1).1
  have hceil : 1 ≤ Nat.ceil a.U := by exact_mod_cast hU.trans (Nat.le_ceil a.U)
  have hr := mem_product.mp (mem_product.mp hp.2).1
  have hr₁ := (mem_Ico.mp hr.1).1
  have hr₂ := (mem_Ico.mp (mem_product.mp hr.2).1).1
  have hs₂ := (mem_Ico.mp (mem_product.mp hr.2).2).1
  change v.1.2.2*v.2.1.1 ≠ 0 ∧ v.1.2.1*(v.2.1.2.2*v.2.1.2.1) ≠ 0
  exact ⟨(Nat.mul_pos (by omega) (by omega)).ne',
    (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))).ne'⟩

/-- The actual W3 square is bounded by the divisor-weighted W4 square.
No phase or inner arithmetic condition is discarded in this step. -/
theorem f041W3RectangularBlock_le_weighted_W4Image
    (a : MediumAtom) (d k R1 R2 S1 S2 : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (hU : 1 ≤ a.U) (hR1 : 0 < R1) (hR2 : 0 < R2) (hS2 : 0 < S2) :
    f041W3RectangularBlock a d k R1 R2 S1 S2 i y p₁ t H ≤
      ∑ w ∈ f041W4RectangularImage a d R1 R2 S2 i,
        (w.1.divisors.card : ℝ) * (fouvryTau 3 w.2.1 : ℝ) *
          ‖f041W4Inner a k S1 i y p₁ t H w‖^2 := by
  let E := f041W3RectangularRows a d (f041W3ActualF a d i) R1 R2 S2
  let W := f041W4RectangularImage a d R1 R2 S2 i
  let J (w : F041W4Key) : ℝ := ‖f041W4Inner a k S1 i y p₁ t H w‖^2
  have hmap : ∀ v ∈ E, f041W4Key v ∈ W := fun v hv => mem_image_of_mem _ hv
  calc
    _ = ∑ v ∈ E, J (f041W4Key v) := by
      apply sum_congr rfl
      intro v _
      rw [f041W3BlockInner_eq_W4Inner]
    _ = ∑ w ∈ W, ∑ v ∈ E.filter (fun v => f041W4Key v = w), J (f041W4Key v) :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro w hw
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
      have hpos := f041W4RectangularKey_nonzero a d (f041W3ActualF a d i) R1 R2 S2 hU hR1 hR2 hS2 v hv
      have heq : (∑ u ∈ E.filter (fun u => f041W4Key u = f041W4Key v), J (f041W4Key u)) =
          ((E.filter (fun u => f041W4Key u = f041W4Key v)).card:ℝ)*J (f041W4Key v) := by
        rw [← nsmul_eq_mul, ← sum_const]
        apply sum_congr rfl
        intro u hu
        rw [(mem_filter.mp hu).2]
      rw [heq]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast f041W3RectangularFiber_card_le a d (f041W3ActualF a d i) R1 R2 S2
        (f041W4Key v) hpos.1 hpos.2
private theorem f041W4RectangularImage_geometry
    (a : MediumAtom) (d R1 R2 S2 : ℕ) (i : Fin 3)
    (hU : 1 ≤ a.U) (hR1 : 0 < R1) (hR2 : 0 < R2) (hS2 : 0 < S2)
    (w : F041W4Key) (hw : w ∈ f041W4RectangularImage a d R1 R2 S2 i) :
    0 < w.1 ∧ 0 < w.2.1 ∧ 0 < w.2.2.natAbs ∧ w.1.Coprime w.2.1 := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  obtain ⟨hb,hc⟩ := f041W4RectangularKey_nonzero a d (f041W3ActualF a d i) R1 R2 S2 hU hR1 hR2 hS2 v hv
  refine ⟨Nat.pos_of_ne_zero hb,Nat.pos_of_ne_zero hc,?_,?_⟩
  · change 0 < (f041RowF v).natAbs
    rw [f041RowF_natAbs]
    exact f041W3RectangularRow_magnitude_pos hv
  · exact (mem_filter.mp hv).2

/-- The two composite variables retain their distinct physical scales. -/
theorem f041W4RectangularKey_bounds
    (a : MediumAtom) (d F R1 R2 S2 : ℕ) (hU : 1 ≤ a.U)
    (v : F041W3Row) (hv : v ∈ f041W3RectangularRows a d F R1 R2 S2) :
    ((f041W4Key v).1:ℝ) ≤ 4*a.U*R1 ∧
      ((f041W4Key v).2.1:ℝ) ≤ 8*a.U*R2*S2 := by
  have hp := mem_product.mp (mem_filter.mp hv).1
  have hn := mem_sigma.mp (mem_sigma.mp hp.1).2
  have hn₁ : (v.1.2.1:ℝ) ≤ 2*a.U :=
    (show (v.1.2.1:ℝ) ≤ (⌊2*a.U⌋₊:ℝ) by exact_mod_cast (mem_Icc.mp hn.1).2).trans
      (Nat.floor_le (by linarith))
  have hn₂ : (v.1.2.2:ℝ) ≤ 2*a.U :=
    (show (v.1.2.2:ℝ) ≤ (⌊2*a.U⌋₊:ℝ) by
      exact_mod_cast (mem_Icc.mp (mem_filter.mp hn.2).1).2).trans
      (Nat.floor_le (by linarith))
  have hr := mem_product.mp (mem_product.mp hp.2).1
  have hr₁ : (v.2.1.1:ℝ) ≤ 2*R1 := by exact_mod_cast (mem_Ico.mp hr.1).2.le
  have hr₂ : (v.2.1.2.1:ℝ) ≤ 2*R2 := by
    exact_mod_cast (mem_Ico.mp (mem_product.mp hr.2).1).2.le
  have hs₂ : (v.2.1.2.2:ℝ) ≤ 2*S2 := by
    exact_mod_cast (mem_Ico.mp (mem_product.mp hr.2).2).2.le
  change ((v.1.2.2*v.2.1.1:ℕ):ℝ) ≤ _ ∧
    ((v.1.2.1*(v.2.1.2.2*v.2.1.2.1):ℕ):ℝ) ≤ _
  push_cast
  constructor
  · calc
      _ ≤ (2*a.U)*(2*R1) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ (2*a.U)*((2*S2)*(2*R2)) := by gcongr
      _ = _ := by ring

private theorem f041W4RectangularImage_scale_cap
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a) (hσ : 0 < sigma)
    (d R1 R2 S2 : ℕ) (i : Fin 3)
    (hR1cap : (R1:ℝ) ≤ 2*a.Q3) (hR2cap : (R2:ℝ) ≤ 2*a.Q3)
    (hS2cap : (S2:ℝ) ≤ 2*a.Q2)
    (w : F041W4Key) (hw : w ∈ f041W4RectangularImage a d R1 R2 S2 i) :
    (w.1:ℝ) ≤ 32*a.scale^3 ∧ (w.2.1:ℝ) ≤ 32*a.scale^3 := by
  obtain ⟨hx2,hU,_,hQ2,hQ3⟩ := f041Physical_atom_caps ha hσ
  have hx : 1 ≤ a.scale := by linarith
  have hR1x : (R1:ℝ) ≤ 2*a.scale := hR1cap.trans (by linarith)
  have hR2x : (R2:ℝ) ≤ 2*a.scale := hR2cap.trans (by linarith)
  have hS2x : (S2:ℝ) ≤ 2*a.scale := hS2cap.trans (by linarith)
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  obtain ⟨hb,hc⟩ := f041W4RectangularKey_bounds a d (f041W3ActualF a d i)
    R1 R2 S2 ha.1 v hv
  constructor
  · calc
      _ ≤ 4*a.U*R1 := hb
      _ ≤ 4*a.scale*(2*a.scale) := by gcongr
      _ ≤ 32*a.scale^3 := by
        nlinarith [mul_nonneg (sq_nonneg a.scale) (show 0 ≤ a.scale-1 by linarith)]
  · calc
      _ ≤ 8*a.U*R2*S2 := hc
      _ ≤ 8*a.scale*(2*a.scale)*(2*a.scale) := by gcongr
      _ = _ := by ring

/-- Uniform x^epsilon payment of the actual W3 fibre multiplicities before
the final dyadic/majorant W4 enlargement. The constant is independent of
the atom, cell, physical block and inner-frequency parameters. -/
theorem f041W3RectangularBlock_le_subpower_W4Image {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ K : ℝ, 0 < K ∧ ∀ {B : ℕ} {sigma kappa c0 : ℝ} (a : MediumAtom)
      (_ha : MediumAdmissible B sigma kappa c0 a) (_hσ : 0 < sigma)
      (d k R1 R2 S1 S2 : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
      (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
      (_hR1 : 0 < R1) (_hR2 : 0 < R2) (_hS2 : 0 < S2)
      (_hR1cap : (R1:ℝ) ≤ 2*a.Q3) (_hR2cap : (R2:ℝ) ≤ 2*a.Q3)
      (_hS2cap : (S2:ℝ) ≤ 2*a.Q2),
      f041W3RectangularBlock a d k R1 R2 S1 S2 i y p₁ t H ≤
        K*a.scale^epsilon * ∑ w ∈ f041W4RectangularImage a d R1 R2 S2 i,
          ‖f041W4Inner a k S1 i y p₁ t H w‖^2 := by
  let eta := epsilon/6
  have heta : 0 < eta := by dsimp [eta]; linarith
  obtain ⟨K2,hK2,hτ2⟩ := residueSubpower_fouvryTau_le_const_rpow (k:=2) (by omega) heta
  obtain ⟨K3,hK3,hτ3⟩ := residueSubpower_fouvryTau_le_const_rpow (k:=3) (by omega) heta
  refine ⟨K2*K3*(32:ℝ)^(eta+eta),by positivity,?_⟩
  intro B sigma kappa c0 a ha hσ d k R1 R2 S1 S2 i y p₁ t H hR1 hR2 hS2 hR1cap hR2cap hS2cap
  have hx : 0 < a.scale :=
    mul_pos (zero_lt_one.trans_le ha.1) (zero_lt_one.trans_le ha.2.1)
  have hpow : (32*a.scale^3)^eta * (32*a.scale^3)^eta =
      (32:ℝ)^(eta+eta)*a.scale^epsilon := by
    rw [← Real.rpow_add (by positivity), Real.mul_rpow (by norm_num) (by positivity)]
    rw [← Real.rpow_natCast a.scale 3, ← Real.rpow_mul hx.le]
    congr 1
    dsimp [eta]
    ring
  calc
    _ ≤ ∑ w ∈ f041W4RectangularImage a d R1 R2 S2 i,
        (w.1.divisors.card:ℝ)*(fouvryTau 3 w.2.1:ℝ)*
          ‖f041W4Inner a k S1 i y p₁ t H w‖^2 :=
      f041W3RectangularBlock_le_weighted_W4Image a d k R1 R2 S1 S2 i y p₁ t H ha.1 hR1 hR2 hS2
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro w hw
      obtain ⟨v,hv,heq⟩ := mem_image.mp hw
      have hpos := f041W4RectangularKey_nonzero a d (f041W3ActualF a d i) R1 R2 S2 ha.1 hR1 hR2 hS2 v hv
      rw [heq] at hpos
      obtain ⟨hb,hc⟩ := f041W4RectangularImage_scale_cap ha hσ d R1 R2 S2 i
        hR1cap hR2cap hS2cap w hw
      have hb' := hτ2 w.1 (Nat.pos_of_ne_zero hpos.1)
      rw [fouvryTau_two] at hb'
      have hc' := hτ3 w.2.1 (Nat.pos_of_ne_zero hpos.2)
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      calc
        _ ≤ (K2*(w.1:ℝ)^eta)*(K3*(w.2.1:ℝ)^eta) := by gcongr
        _ ≤ (K2*(32*a.scale^3)^eta)*(K3*(32*a.scale^3)^eta) := by
          gcongr
        _ = K2*K3*((32*a.scale^3)^eta*(32*a.scale^3)^eta) := by ring
        _ = _ := by rw [hpow]; ring
/-- Enlargement of a nonnegative square, with an explicit actual owner
partition and one common smooth profile. No free W4 bound is assumed. -/
theorem f041W4RectangularImage_le_smoothBlocks
    (a : MediumAtom) (d k R1 R2 S1 S2 : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (psi : ℝ → ℝ) (hpsi0 : ∀ x, 0 ≤ psi x)
    (hpsi : ∀ x : ℝ, 1 ≤ x → x ≤ 2 → 1 ≤ psi x)
    (hU : 1 ≤ a.U) (hR1 : 0 < R1) (hR2 : 0 < R2) (hS2 : 0 < S2) :
    (∑ w ∈ f041W4RectangularImage a d R1 R2 S2 i, ‖f041W4Inner a k S1 i y p₁ t H w‖^2) ≤
      ∑ p ∈ f041W4RectangularOccupiedBlocks a d R1 R2 S2 i, f041W4SmoothBlock a k S1 i y p₁ t H psi p := by
  let E := f041W4RectangularImage a d R1 R2 S2 i
  let P := f041W4RectangularOccupiedBlocks a d R1 R2 S2 i
  let J (w : F041W4Key) : ℝ := ‖f041W4Inner a k S1 i y p₁ t H w‖^2
  have hm : ∀ w ∈ E, f041W4Owner w ∈ P := fun w hw => mem_image_of_mem _ hw
  calc
    _ = ∑ p ∈ P, ∑ w ∈ E.filter (fun w => f041W4Owner w = p), J w :=
      (sum_fiberwise_of_maps_to hm J).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro p _
      have hsub : E.filter (fun w => f041W4Owner w = p) ⊆ f041W4SmoothCarrier p := by
        intro w hw
        obtain ⟨hb,hc,hf,hcop⟩ := f041W4RectangularImage_geometry a d R1 R2 S2 i hU hR1 hR2 hS2 w (mem_filter.mp hw).1
        rw [← (mem_filter.mp hw).2]
        exact f041W4Owner_mem_smooth w hb hc hf hcop
      calc
        _ ≤ ∑ w ∈ E.filter (fun w => f041W4Owner w = p), f041W4SmoothWeight psi p w * J w := by
          apply sum_le_sum
          intro w hw
          obtain ⟨hb,hc,_,_⟩ := f041W4RectangularImage_geometry a d R1 R2 S2 i hU hR1 hR2 hS2 w (mem_filter.mp hw).1
          have h1 := f041W4Owner_weight_ge_one psi hpsi w hb hc
          rw [(mem_filter.mp hw).2] at h1
          simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖f041W4Inner a k S1 i y p₁ t H w‖)
        _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg hsub
          intro w _ _
          exact mul_nonneg (mul_nonneg (hpsi0 _) (hpsi0 _)) (sq_nonneg _)

/-- Original second Cauchy with the full actual smooth W4 block sum,
before the spectral estimate and global W2 assembly. -/
theorem f041W3RectangularBlock_le_smoothW4 {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ K : ℝ, 0 < K ∧ ∀ {B : ℕ} {sigma kappa c0 : ℝ} (a : MediumAtom)
      (_ha : MediumAdmissible B sigma kappa c0 a) (_hσ : 0 < sigma)
      (d k R1 R2 S1 S2 : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
      (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
      (psi : ℝ → ℝ) (_hpsi0 : ∀ x, 0 ≤ psi x)
      (_hpsi : ∀ x : ℝ, 1 ≤ x → x ≤ 2 → 1 ≤ psi x)
      (_hR1 : 0 < R1) (_hR2 : 0 < R2) (_hS2 : 0 < S2)
      (_hR1cap : (R1:ℝ) ≤ 2*a.Q3) (_hR2cap : (R2:ℝ) ≤ 2*a.Q3)
      (_hS2cap : (S2:ℝ) ≤ 2*a.Q2),
      f041W3RectangularBlock a d k R1 R2 S1 S2 i y p₁ t H ≤
        K*a.scale^epsilon * ∑ p ∈ f041W4RectangularOccupiedBlocks a d R1 R2 S2 i,
          f041W4SmoothBlock a k S1 i y p₁ t H psi p := by
  obtain ⟨K,hK,hbound⟩ := f041W3RectangularBlock_le_subpower_W4Image he
  refine ⟨K,hK,?_⟩
  intro B sigma kappa c0 a ha hσ d k R1 R2 S1 S2 i y p₁ t H psi hpsi0 hpsi hR1 hR2 hS2 hR1cap hR2cap hS2cap
  have hx : 0 < a.scale := mul_pos (zero_lt_one.trans_le ha.1) (zero_lt_one.trans_le ha.2.1)
  exact (hbound a ha hσ d k R1 R2 S1 S2 i y p₁ t H hR1 hR2 hS2 hR1cap hR2cap hS2cap).trans
    (mul_le_mul_of_nonneg_left
      (f041W4RectangularImage_le_smoothBlocks a d k R1 R2 S1 S2 i y p₁ t H psi hpsi0 hpsi ha.1 hR1 hR2 hS2)
      (by positivity))

/-- Both Cauchy steps now apply to the literal four-owner W2 slice.
All physical owner caps are extracted from its actual nonzero coefficients;
zero slices are handled directly. The RHS is the existing actual smooth
W4 sum, with its original S1 inner coefficient and both frequency signs. -/
theorem f041W2RoughSlice_le_smoothW4 {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ K : ℝ, 0 < K ∧ ∀ {B : ℕ} {sigma kappa c0 : ℝ} (a : MediumAtom)
      (_ha : MediumAdmissible B sigma kappa c0 a) (_hσ : 0 < sigma)
      (d k sep Q b1 b2 : ℕ) (H : ℝ) (i : Fin 3) (y : E2GridIndex → ℕ)
      (t : ZMod (f041FourierPeriod a)) (p1 p2 u1 u2 : ℕ × ℕ)
      (psi : ℝ → ℝ) (_hpsi0 : ∀ x, 0 ≤ psi x)
      (_hpsi : ∀ x : ℝ, 1 ≤ x → x ≤ 2 → 1 ≤ psi x)
      (_hd : 0 < d) (_hQ : 0 < Q)
      (_hq : Q ≤ actualSquareE3CellLo a k i (.inl 0)),
      ‖f041W2RoughSlice a d k sep H i y b1 b2 t p1 p2 u1 u2‖^2 ≤
        (K*a.scale^epsilon*a.U^2*Real.log a.scale/
          ((Q:ℝ)^2*(2:ℝ)^u1.2*(2:ℝ)^u2.2*((2:ℝ)^u1.1)^2*(2:ℝ)^u2.1)) *
        ∑ p ∈ f041W4RectangularOccupiedBlocks a d (2^u1.2) (2^u2.2) (2^u2.1) i,
          f041W4SmoothBlock a k (2^u1.1) i y p1 t H psi p := by
  obtain ⟨K,hK,hbound⟩ := f041W3RectangularBlock_le_smoothW4 he
  refine ⟨132*K,by positivity,?_⟩
  intro B sigma kappa c0 a ha hσ d k sep Q b1 b2 H i y t p1 p2 u1 u2
    psi hpsi0 hpsi hd hQ hq
  have hx : 0 < a.scale :=
    mul_pos (zero_lt_one.trans_le ha.1) (zero_lt_one.trans_le ha.2.1)
  have hlog : 0 ≤ Real.log a.scale := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le ha.1 ha.2.1)
  have hW4 (p : F041W4Block) :
      0 ≤ f041W4SmoothBlock a k (2^u1.1) i y p1 t H psi p := by
    apply sum_nonneg
    intro w _
    exact mul_nonneg (mul_nonneg (hpsi0 _) (hpsi0 _)) (sq_nonneg _)
  by_cases hz : f041W2RoughSlice a d k sep H i y b1 b2 t p1 p2 u1 u2 = 0
  · rw [hz,norm_zero,zero_pow (by norm_num : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (sum_nonneg (fun p _ => hW4 p))
  obtain ⟨z1,hz1,z2,hz2,_,_⟩ := f041W2RoughSlice_nonzero_factors hz
  have hcap (u z : ℕ × ℕ) (hz : z ∈ f041RoughOwnedPairs a u) :
      ((2^u.2:ℕ):ℝ) ≤ 2*a.Q3 ∧ ((2^u.1:ℕ):ℝ) ≤ 2*a.Q2 := by
    obtain ⟨hs,hr⟩ := mem_product.mp hz
    apply f041OccupiedRoughBlock_cap a (2^u.2) (2^u.1)
    · refine ⟨z.2,?_⟩
      simpa only [dyadicCarrier,pow_succ,Nat.mul_comm] using hr
    · refine ⟨z.1,?_⟩
      simpa only [dyadicCarrier,pow_succ,Nat.mul_comm] using hs
  have hc1 := hcap u1 z1 hz1
  have hc2 := hcap u2 z2 hz2
  have hfirst := f041W2RoughSlice_first_cauchy ha d k sep Q b1 b2 H i y t
    p1 p2 u1 u2 hd hQ hq
  have hsecond := hbound a ha hσ d k
    (2^u1.2) (2^u2.2) (2^u1.1) (2^u2.1) i y p1 t H psi hpsi0 hpsi
    (by positivity) (by positivity) (by positivity) hc1.1 hc2.1 hc2.2
  calc
    _ ≤ (132*a.U^2*Real.log a.scale/
          ((Q:ℝ)^2*(2:ℝ)^u1.2*(2:ℝ)^u2.2*((2:ℝ)^u1.1)^2*(2:ℝ)^u2.1)) *
        f041W3RectangularBlock a d k
          (2^u1.2) (2^u2.2) (2^u1.1) (2^u2.1) i y p1 t H := hfirst
    _ ≤ (132*a.U^2*Real.log a.scale/
          ((Q:ℝ)^2*(2:ℝ)^u1.2*(2:ℝ)^u2.2*((2:ℝ)^u1.1)^2*(2:ℝ)^u2.1)) *
        (K*a.scale^epsilon *
          ∑ p ∈ f041W4RectangularOccupiedBlocks a d (2^u1.2) (2^u2.2) (2^u2.1) i,
            f041W4SmoothBlock a k (2^u1.1) i y p1 t H psi p) :=
      mul_le_mul_of_nonneg_left hsecond (by positivity)
    _ = _ := by ring

#print axioms f041W3RectangularFiber_card_le
#print axioms f041W3RectangularBlock_le_weighted_W4Image
#print axioms f041W4RectangularKey_bounds
#print axioms f041W3RectangularBlock_le_smoothW4
#print axioms f041W2RoughSlice_le_smoothW4
end
end ImbalancedChen.Part3.M001

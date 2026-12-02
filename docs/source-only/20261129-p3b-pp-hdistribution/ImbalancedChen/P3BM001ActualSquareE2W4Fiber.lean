
import ImbalancedChen.P3BM001ActualSquareE2W3Count
import ImbalancedChen.Part3FactorFiberDivisor

/-! F041, ana:second-Cauchy: group the actual nonnegative W3 square by
(b,c,f), with the ordered two- and three-factor multiplicities. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open ImbalancedChen.Part3.FactorFiber
open private f041RowF f041W3ActualF f041CongFamily f041CongPairs from
  ImbalancedChen.P3BM001ActualSquareE2W3Count
open private f041Z from ImbalancedChen.P3BM001ActualSquareE2Factors
open private f041W2HCarrier f041W2InnerTerm from ImbalancedChen.P3BM001ActualSquareE2W2
open private reciprocalAt from ImbalancedChen.Part3E3FixedDTransport

abbrev F041W4Key := ℕ × ℕ × ℤ

def f041W4Key (v : F041W3Row) : F041W4Key :=
  (v.1.2.2*v.2.1.1, v.1.2.1*(v.2.1.2.2*v.2.1.2.1), f041RowF v)

private def f041W4FactorLabels (v : F041W3Row) :
    (ℕ × ℕ) × (Σ _ : ℕ × ℕ, ℕ × ℕ) :=
  ((v.1.2.2,v.2.1.1), tripleToConvolution (v.1.2.1,v.2.1.2.1,v.2.1.2.2))

private theorem f041W3Row_magnitude_pos
    {a : MediumAtom} {d F R S : ℕ} {v : F041W3Row}
    (hv : v ∈ f041W3Rows a d F R S) : 0 < v.1.1 := by
  have hh := (mem_product.mp (mem_filter.mp hv).1).1
  exact (mem_Icc.mp (mem_sigma.mp hh).1).1

private theorem f041RowF_natAbs (v : F041W3Row) :
    (f041RowF v).natAbs = v.1.1 := by
  unfold f041RowF
  split_ifs <;> simp

private theorem f041W4FactorLabels_injOn
    (a : MediumAtom) (d F R S : ℕ) (w : F041W4Key) :
    Set.InjOn f041W4FactorLabels
      (↑((f041W3Rows a d F R S).filter (fun v => f041W4Key v = w)) : Set F041W3Row) := by
  intro v hv v' hv' he
  have hv0 := f041W3Row_magnitude_pos (mem_filter.mp (mem_coe.mp hv)).1
  have hv'0 := f041W3Row_magnitude_pos (mem_filter.mp (mem_coe.mp hv')).1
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
theorem f041W3Fiber_card_le
    (a : MediumAtom) (d F R S : ℕ) (w : F041W4Key)
    (hb : w.1 ≠ 0) (hc : w.2.1 ≠ 0) :
    ((f041W3Rows a d F R S).filter (fun v => f041W4Key v = w)).card ≤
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
  · exact f041W4FactorLabels_injOn a d F R S w

/-- The true squared inner sum depends only on b,c and the signed f. -/
def f041W4Inner (a : MediumAtom) (k S : ℕ)
    (i : Fin 3) (y : E2GridIndex → ℕ) (p₁ : ℕ × ℕ)
    (t : ZMod (f041FourierPeriod a)) (H : ℝ) (w : F041W4Key) : ℂ :=
  ∑ s ∈ (actualRoughSupport (f041Z a) a.Q2 ∩ Ico S (2*S)),
    ∑ j ∈ f041W2HCarrier a k i y,
      let h : ℤ := -(⌊H⌋₊:ℤ)+(j:ℤ)
      if s.Coprime (a.residue.natAbs*w.2.1) ∧ h ≠ 0 ∧ |(h:ℝ)| ≤ H then
        f041W2Lambda a p₁ S t s * reciprocalAt w.2.1 (w.1*s) (a.residue*h*w.2.2)
      else 0

theorem f041W3BlockInner_eq_W4Inner
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ) (v : F041W3Row) :
    f041W3BlockInner a k S i y p₁ t H v =
      f041W4Inner a k S i y p₁ t H (f041W4Key v) := by
  unfold f041W3BlockInner f041W4Inner
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro j _
  simp only [f041W2InnerTerm, f041W4Key]
  rw [show a.residue.natAbs*v.1.2.1*v.2.1.2.1*v.2.1.2.2 =
      a.residue.natAbs*(v.1.2.1*(v.2.1.2.2*v.2.1.2.1)) by ring]
  rw [show v.1.2.2*(s*v.2.1.1) = v.1.2.2*v.2.1.1*s by ring]
  rfl

/-- Actual product image prior to enlargement to all coprime b,c. -/
def f041W4Image (a : MediumAtom) (d R S : ℕ) (i : Fin 3) : Finset F041W4Key :=
  (f041W3Rows a d (f041W3ActualF a d i) R S).image f041W4Key

private theorem f041W4Key_nonzero
    (a : MediumAtom) (d F R S : ℕ) (hU : 1 ≤ a.U) (hR : 0 < R) (hS : 0 < S)
    (v : F041W3Row) (hv : v ∈ f041W3Rows a d F R S) :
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
theorem f041W3FixedBlock_le_weighted_W4Image
    (a : MediumAtom) (d k R S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (hU : 1 ≤ a.U) (hR : 0 < R) (hS : 0 < S) :
    f041W3FixedBlock a d k R S i y p₁ t H ≤
      ∑ w ∈ f041W4Image a d R S i,
        (w.1.divisors.card : ℝ) * (fouvryTau 3 w.2.1 : ℝ) *
          ‖f041W4Inner a k S i y p₁ t H w‖^2 := by
  let E := f041W3Rows a d (f041W3ActualF a d i) R S
  let W := f041W4Image a d R S i
  let J (w : F041W4Key) : ℝ := ‖f041W4Inner a k S i y p₁ t H w‖^2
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
      have hpos := f041W4Key_nonzero a d (f041W3ActualF a d i) R S hU hR hS v hv
      have heq : (∑ u ∈ E.filter (fun u => f041W4Key u = f041W4Key v), J (f041W4Key u)) =
          ((E.filter (fun u => f041W4Key u = f041W4Key v)).card:ℝ)*J (f041W4Key v) := by
        rw [← nsmul_eq_mul, ← sum_const]
        apply sum_congr rfl
        intro u hu
        rw [(mem_filter.mp hu).2]
      rw [heq]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast f041W3Fiber_card_le a d (f041W3ActualF a d i) R S
        (f041W4Key v) hpos.1 hpos.2

end
end ImbalancedChen.Part3.M001


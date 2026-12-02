import ImbalancedChen.P3BM001ActualSquareE2RectangularCauchy
import ImbalancedChen.P3BM001ActualSquareE2RoughOwners

/-!
Exact F041 W2 rough-slice reindexing. All four rough owners and both
smooth factor labels remain independent. The full finite class below is
constructed from the actual supports; no unproved class-cover premise is
supplied to the caller.
-/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators
open private f041Z f041RoughPairs from
  ImbalancedChen.P3BM001ActualSquareE2Factors
open private f041W2Coeff f041W2Gate f041W2InnerTerm
  f041W2OuterRectangle f041W2HCarrier f041W2FCarrier from
  ImbalancedChen.P3BM001ActualSquareE2W2
open private f041CongFamily f041CongPairs f041RowF f041W3ActualF
  f041W2BlockCoeff from ImbalancedChen.P3BM001ActualSquareE2W3Count

/-- The actual finite pair image used for the full, unsplit class. -/
def f041W2FullClass (a : MediumAtom) : Finset (ℕ × ℕ) :=
  (factorCarrier a.U ×ˢ (f041RoughPairs a ×ˢ a.alphaCarrier)).image
    (fun v => (v.1*(v.2.1.1*v.2.1.2),v.2.2))

private abbrev F041W2OriginalRow :=
  (E2GridIndex → ℕ) × (ℕ × ℕ) × ℕ × ℕ × ℤ

private def f041W2RoughRowMap (w : F041W2OriginalRow) : F041W3Row :=
  (⟨w.2.2.2.2.natAbs,⟨w.1 (.inl 3),w.2.2.2.1⟩⟩,
    (w.2.2.1,w.2.1.2,w.2.1.1),decide (0 < w.2.2.2.2))

private def f041W2RoughRowBack (a : MediumAtom) (k : ℕ) (i : Fin 3)
    (v : F041W3Row) : F041W2OriginalRow :=
  (Function.update (actualSquareE3CellLo a k i) (.inl 3) v.1.2.1,
    (v.2.1.2.2,v.2.1.2.1),v.2.1.1,v.1.2.2,f041RowF v)

private theorem f041W2RoughRowMap_frequency (w : F041W2OriginalRow)
    (hf : w.2.2.2.2 ≠ 0) :
    f041RowF (f041W2RoughRowMap w) = w.2.2.2.2 := by
  unfold f041RowF f041W2RoughRowMap
  dsimp only
  by_cases h : 0 < w.2.2.2.2
  · simp [h,abs_of_pos h]
  · have hn : w.2.2.2.2 < 0 := by omega
    simp [h,abs_of_neg hn]

private theorem f041W2OuterRectangle_update
    (a : MediumAtom) (k : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (v : E2GridIndex → ℕ) (hv : v ∈ f041W2OuterRectangle a k i y) :
    Function.update (actualSquareE3CellLo a k i) (.inl 3) (v (.inl 3)) = v := by
  have hv' := RectangularAbel.mem_rectangle.mp hv
  funext z
  by_cases hz : z = (.inl 3 : E2GridIndex)
  · subst z
    simp
  · have hu : v z ≤ actualSquareE3CellLo a k i z := by
      have h := hv'.2 z
      rcases z with j | u
      · fin_cases j <;> simp_all [f041W2OuterRectangle,Function.update]
      · cases u
        simpa [f041W2OuterRectangle,Function.update] using h
    have he : v z = actualSquareE3CellLo a k i z :=
      le_antisymm hu (hv'.1 z)
    simpa [Function.update_of_ne hz] using he.symm

private theorem f041W2RoughRowBack_map
    (a : MediumAtom) (k : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (w : F041W2OriginalRow)
    (hv : w.1 ∈ f041W2OuterRectangle a k i y) (hf : w.2.2.2.2 ≠ 0) :
    f041W2RoughRowBack a k i (f041W2RoughRowMap w) = w := by
  have hV := f041W2OuterRectangle_update a k i y w.1 hv
  have hF := f041W2RoughRowMap_frequency w hf
  simp only [f041W2RoughRowBack,f041W2RoughRowMap] at hF ⊢
  rw [hV]
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl hF)))

private theorem f041W2RoughRowMap_back
    (a : MediumAtom) (k : ℕ) (i : Fin 3)
    (v : F041W3Row) (hv : 0 < v.1.1) :
    f041W2RoughRowMap (f041W2RoughRowBack a k i v) = v := by
  rcases v with ⟨⟨j,⟨n1,n2⟩⟩,⟨r1,r2,s2⟩,sgn⟩
  change 0 < j at hv
  cases sgn <;>
    simp [f041W2RoughRowMap,f041W2RoughRowBack,f041RowF,hv]

private def f041W2RoughSourceRows (a : MediumAtom) (d k : ℕ) (i : Fin 3)
    (y : E2GridIndex → ℕ) (u1 u2 : ℕ × ℕ) : Finset F041W2OriginalRow :=
  f041W2OuterRectangle a k i y ×ˢ
    (f041RoughOwnedPairs a u2 ×ˢ
      ((actualRoughSupport (f041Z a) a.Q3 ∩ dyadicCarrier u1.2) ×ˢ
        (a.alphaCarrier ×ˢ f041W2FCarrier a d i)))

private def f041W2RoughSourceTerm (a : MediumAtom) (d k sep : ℕ) (H : ℝ)
    (i : Fin 3) (y : E2GridIndex → ℕ) (b1 b2 : ℕ)
    (t : ZMod (f041FourierPeriod a)) (p1 p2 u1 : ℕ × ℕ)
    (w : F041W2OriginalRow) : ℂ :=
  f041W2Coeff a d k sep (2^u1.1) b1 b2 i y p1 p2 t
    (w.1 (.inl 3)) w.2.2.2.1 w.2.2.1 w.2.1.2 w.2.1.1 w.2.2.2.2 *
    f041W3BlockInner a k (2^u1.1) i y p1 t H (f041W2RoughRowMap w)

private theorem f041W2RoughSource_to_row
    (a : MediumAtom) (d k sep : ℕ) (i : Fin 3)
    (y : E2GridIndex → ℕ) (b1 b2 : ℕ)
    (t : ZMod (f041FourierPeriod a)) (p1 p2 u1 u2 : ℕ × ℕ)
    (w : F041W2OriginalRow)
    (hw : w ∈ f041W2RoughSourceRows a d k i y u1 u2)
    (hcoeff : f041W2Coeff a d k sep (2^u1.1) b1 b2 i y p1 p2 t
      (w.1 (.inl 3)) w.2.2.2.1 w.2.2.1 w.2.1.2 w.2.1.1 w.2.2.2.2 ≠ 0) :
    f041W2RoughRowMap w ∈ f041W3RectangularRows a d (f041W3ActualF a d i)
      (2^u1.2) (2^u2.2) (2^u2.1) ∧
    f041W2BlockCoeff a d k sep (2^u1.1) b1 b2 i y p1 p2 t
      (f041W2FullClass a) (f041W2RoughRowMap w) =
    f041W2Coeff a d k sep (2^u1.1) b1 b2 i y p1 p2 t
      (w.1 (.inl 3)) w.2.2.2.1 w.2.2.1 w.2.1.2 w.2.1.1 w.2.2.2.2 := by
  obtain ⟨hV,hZ,hR,hN,hF⟩ := by
    simpa only [f041W2RoughSourceRows,mem_product] using hw
  have hg : p1.1*p1.2 = d ∧ f041W2Gate a d k sep i y
      (w.1 (.inl 3)) w.2.2.2.1 w.2.2.1 w.2.1.2 w.2.1.1 w.2.2.2.2 := by
    by_contra hn
    exact hcoeff (by simp [f041W2Coeff,hn])
  have hn1 := hg.2.2.2.2
  have hn1' : w.1 (.inl 3) ∈ factorCarrier a.U := (mem_filter.mp hn1).1
  have hn2' : w.2.2.2.1 ∈ factorCarrier a.U := (mem_filter.mp hN).1
  have hfe := mem_erase.mp hF
  have hfne : w.2.2.2.2 ≠ 0 := hfe.1
  have hfint := mem_Icc.mp hfe.2
  have hmag : w.2.2.2.2.natAbs ∈ Icc 1 (f041W3ActualF a d i) := by
    have hpos := Int.natAbs_pos.mpr hfne
    have hcast := Int.natCast_natAbs w.2.2.2.2
    change -(f041W3ActualF a d i:ℤ) ≤ w.2.2.2.2 ∧
      w.2.2.2.2 ≤ (f041W3ActualF a d i:ℤ) at hfint
    rw [mem_Icc]
    by_cases hsign : 0 ≤ w.2.2.2.2
    · rw [abs_of_nonneg hsign] at hcast
      omega
    · rw [abs_of_neg (by omega)] at hcast
      omega
  obtain ⟨hs2,hr2⟩ := mem_product.mp hZ
  have hr1I : w.2.2.1 ∈ Ico (2^u1.2) (2*(2^u1.2)) := by
    simpa only [dyadicCarrier,pow_succ,Nat.mul_comm] using (mem_inter.mp hR).2
  have hr2I : w.2.1.2 ∈ Ico (2^u2.2) (2*(2^u2.2)) := by
    simpa only [dyadicCarrier,pow_succ,Nat.mul_comm] using (mem_inter.mp hr2).2
  have hs2I : w.2.1.1 ∈ Ico (2^u2.1) (2*(2^u2.1)) := by
    simpa only [dyadicCarrier,pow_succ,Nat.mul_comm] using (mem_inter.mp hs2).2
  have hzrough : w.2.1 ∈ f041RoughPairs a :=
    mem_product.mpr ⟨(mem_inter.mp hs2).1,(mem_inter.mp hr2).1⟩
  have hfull : (w.1 (.inl 3)*(w.2.1.1*w.2.1.2),w.2.2.2.1) ∈
      f041W2FullClass a :=
    mem_image.mpr ⟨(w.1 (.inl 3),w.2.1,w.2.2.2.1),
      mem_product.mpr ⟨hn1',mem_product.mpr ⟨hzrough,hN⟩⟩,rfl⟩
  constructor
  · apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨?_,mem_product.mpr
      ⟨mem_product.mpr ⟨hr1I,mem_product.mpr ⟨hr2I,hs2I⟩⟩,mem_univ _⟩⟩,?_⟩
    · apply mem_sigma.mpr
      refine ⟨hmag,mem_sigma.mpr ⟨hn1',mem_filter.mpr ⟨hn2',?_⟩⟩⟩
      exact (f041W2Gate_modEq a d k sep i y (w.1 (.inl 3)) w.2.2.2.1
        w.2.2.1 w.2.1.2 w.2.1.1 w.2.2.2.2 hg.2).symm
    · exact f041W2Gate_coprime a d k sep i y (w.1 (.inl 3)) w.2.2.2.1
        w.2.2.1 w.2.1.2 w.2.1.1 w.2.2.2.2 hg.2
  · have hV' : Function.update (actualSquareE3CellLo a k i) (.inl 3)
        (w.1 (.inl 3)) ∈ f041W2OuterRectangle a k i y := by
      rw [f041W2OuterRectangle_update a k i y w.1 hV]
      exact hV
    have hfreq := f041W2RoughRowMap_frequency w hfne
    change (if w.2.2.2.1 ∈ a.alphaCarrier ∧
        Function.update (actualSquareE3CellLo a k i) (.inl 3) (w.1 (.inl 3)) ∈
          f041W2OuterRectangle a k i y ∧
        w.2.2.1 ∈ actualRoughSupport (f041Z a) a.Q3 ∧
        w.2.1 ∈ f041RoughPairs a ∧
        (w.1 (.inl 3)*(w.2.1.1*w.2.1.2),w.2.2.2.1) ∈ f041W2FullClass a then
      f041W2Coeff a d k sep (2^u1.1) b1 b2 i y p1 p2 t
        (w.1 (.inl 3)) w.2.2.2.1 w.2.2.1 w.2.1.2 w.2.1.1
        (f041RowF (f041W2RoughRowMap w)) else 0) = _
    rw [if_pos ⟨hN,hV',(mem_inter.mp hR).1,hzrough,hfull⟩,hfreq]


private theorem f041W2Row_to_roughSource
    (a : MediumAtom) (d k sep : ℕ) (i : Fin 3)
    (y : E2GridIndex → ℕ) (b1 b2 : ℕ)
    (t : ZMod (f041FourierPeriod a)) (p1 p2 u1 u2 : ℕ × ℕ)
    (v : F041W3Row)
    (hv : v ∈ f041W3RectangularRows a d (f041W3ActualF a d i)
      (2^u1.2) (2^u2.2) (2^u2.1))
    (hcoeff : f041W2BlockCoeff a d k sep (2^u1.1) b1 b2 i y p1 p2 t
      (f041W2FullClass a) v ≠ 0) :
    f041W2RoughRowBack a k i v ∈ f041W2RoughSourceRows a d k i y u1 u2 ∧
    f041W2Coeff a d k sep (2^u1.1) b1 b2 i y p1 p2 t
      ((f041W2RoughRowBack a k i v).1 (.inl 3))
      (f041W2RoughRowBack a k i v).2.2.2.1
      (f041W2RoughRowBack a k i v).2.2.1
      (f041W2RoughRowBack a k i v).2.1.2
      (f041W2RoughRowBack a k i v).2.1.1
      (f041W2RoughRowBack a k i v).2.2.2.2 =
    f041W2BlockCoeff a d k sep (2^u1.1) b1 b2 i y p1 p2 t
      (f041W2FullClass a) v := by
  have hm : v.1.2.2 ∈ a.alphaCarrier ∧
      Function.update (actualSquareE3CellLo a k i) (.inl 3) v.1.2.1 ∈
        f041W2OuterRectangle a k i y ∧
      v.2.1.1 ∈ actualRoughSupport (f041Z a) a.Q3 ∧
      (v.2.1.2.2,v.2.1.2.1) ∈ f041RoughPairs a ∧
      (v.1.2.1*(v.2.1.2.2*v.2.1.2.1),v.1.2.2) ∈ f041W2FullClass a := by
    by_contra hn
    exact hcoeff (by simp [f041W2BlockCoeff,hn])
  have hp := mem_product.mp (mem_filter.mp hv).1
  have hmag := mem_Icc.mp (mem_sigma.mp hp.1).1
  have hr := mem_product.mp (mem_product.mp hp.2).1
  have hr1 : v.2.1.1 ∈ dyadicCarrier u1.2 := by
    simpa only [dyadicCarrier,pow_succ,Nat.mul_comm] using hr.1
  have hr2 : v.2.1.2.1 ∈ dyadicCarrier u2.2 := by
    simpa only [dyadicCarrier,pow_succ,Nat.mul_comm] using (mem_product.mp hr.2).1
  have hs2 : v.2.1.2.2 ∈ dyadicCarrier u2.1 := by
    simpa only [dyadicCarrier,pow_succ,Nat.mul_comm] using (mem_product.mp hr.2).2
  have hzrough := mem_product.mp hm.2.2.2.1
  have hF : f041RowF v ∈ f041W2FCarrier a d i := by
    change f041RowF v ∈ (Icc (-(f041W3ActualF a d i:ℤ))
      (f041W3ActualF a d i:ℤ)).erase 0
    apply mem_erase.mpr
    unfold f041RowF
    split_ifs <;> constructor
    · omega
    · apply mem_Icc.mpr
      constructor <;> omega
    · omega
    · apply mem_Icc.mpr
      constructor <;> omega
  constructor
  · exact mem_product.mpr ⟨hm.2.1,mem_product.mpr
      ⟨mem_product.mpr ⟨mem_inter.mpr ⟨hzrough.1,hs2⟩,
        mem_inter.mpr ⟨hzrough.2,hr2⟩⟩,
      mem_product.mpr ⟨mem_inter.mpr ⟨hm.2.2.1,hr1⟩,
        mem_product.mpr ⟨hm.1,hF⟩⟩⟩⟩
  · simp only [f041W2RoughRowBack,Function.update_self,f041W2BlockCoeff,if_pos hm]

set_option maxHeartbeats 800000 in
/-- Exact actual-slice bridge. Signed f is encoded by its positive
magnitude and sign, and the original n1 rectangle is encoded by its only
unfixed coordinate. Zero extension uses the original W2 gate itself. -/
theorem f041W2RoughSlice_eq_rectangularBlock
    (a : MediumAtom) (d k sep : ℕ) (H : ℝ)
    (i : Fin 3) (y : E2GridIndex → ℕ) (b1 b2 : ℕ)
    (t : ZMod (f041FourierPeriod a)) (p1 p2 u1 u2 : ℕ × ℕ) :
    f041W2RoughSlice a d k sep H i y b1 b2 t p1 p2 u1 u2 =
      f041W2RectangularBlock a d k sep
        (2^u1.2) (2^u2.2) (2^u1.1) (2^u2.1) b1 b2 i y p1 p2 t H
        (f041W2FullClass a) := by
  let E := f041W2RoughSourceRows a d k i y u1 u2
  let T := f041W3RectangularRows a d (f041W3ActualF a d i)
    (2^u1.2) (2^u2.2) (2^u2.1)
  let f := f041W2RoughSourceTerm a d k sep H i y b1 b2 t p1 p2 u1
  let g := fun v => f041W2BlockCoeff a d k sep (2^u1.1) b1 b2 i y p1 p2 t
    (f041W2FullClass a) v * f041W3BlockInner a k (2^u1.1) i y p1 t H v
  have hsource : f041W2RoughSlice a d k sep H i y b1 b2 t p1 p2 u1 u2 =
      ∑ w ∈ E, f w := by
    unfold f041W2RoughSlice
    dsimp only
    simp only [E,f041W2RoughSourceRows,sum_product]
    apply sum_congr rfl
    intro v hV
    apply sum_congr rfl
    intro z hZ
    apply sum_congr rfl
    intro r hR
    apply sum_congr rfl
    intro n hN
    apply sum_congr rfl
    intro q hq
    have hfreq := f041W2RoughRowMap_frequency (v,z,r,n,q) (mem_erase.mp hq).1
    dsimp only [f,f041W2RoughSourceTerm]
    apply congrArg (fun z0 : ℂ =>
      f041W2Coeff a d k sep (2^u1.1) b1 b2 i y p1 p2 t
        (v (.inl 3)) n r z.2 z.1 q * z0)
    unfold f041W3BlockInner
    have hdy : Ico (2^u1.1) (2*(2^u1.1)) = dyadicCarrier u1.1 := by
      simp only [dyadicCarrier,pow_succ,Nat.mul_comm]
    rw [hdy]
    apply sum_congr rfl
    intro s hs
    apply sum_congr rfl
    intro j hj
    change f041W2InnerTerm a p1 (2^u1.1) t H (v (.inl 3)) n r z.2 z.1 s q j =
      f041W2InnerTerm a p1 (2^u1.1) t H (v (.inl 3)) n r z.2 z.1 s
        (f041RowF (f041W2RoughRowMap (v,z,r,n,q))) j
    rw [hfreq]
  rw [hsource]
  change (∑ w ∈ E, f w) = ∑ v ∈ T, g v
  refine sum_bij_ne_zero (fun w _ _ => f041W2RoughRowMap w) ?_ ?_ ?_ ?_
  · intro w hw hn
    exact (f041W2RoughSource_to_row a d k sep i y b1 b2 t p1 p2 u1 u2
      w hw (mul_ne_zero_iff.mp hn).1).1
  · intro w hw _ w' hw' _ he
    have hV := (mem_product.mp hw).1
    have hV' := (mem_product.mp hw').1
    have hF := (mem_product.mp (mem_product.mp (mem_product.mp (mem_product.mp hw).2).2).2).2
    have hF' := (mem_product.mp (mem_product.mp (mem_product.mp (mem_product.mp hw').2).2).2).2
    have hh := congrArg (f041W2RoughRowBack a k i) he
    rwa [f041W2RoughRowBack_map a k i y w hV (mem_erase.mp hF).1,
      f041W2RoughRowBack_map a k i y w' hV' (mem_erase.mp hF').1] at hh
  · intro v hv hn
    obtain ⟨hw,hcoeff⟩ := f041W2Row_to_roughSource a d k sep i y b1 b2 t
      p1 p2 u1 u2 v hv (mul_ne_zero_iff.mp hn).1
    have hj : 0 < v.1.1 :=
      (mem_Icc.mp (mem_sigma.mp (mem_product.mp (mem_filter.mp hv).1).1).1).1
    have hback := f041W2RoughRowMap_back a k i v hj
    have hterm : f (f041W2RoughRowBack a k i v) = g v := by
      dsimp only [f,f041W2RoughSourceTerm,g]
      rw [hcoeff,hback]
    refine ⟨f041W2RoughRowBack a k i v,hw,?_,hback⟩
    intro hz
    apply hn
    rw [← hterm,hz]
  · intro w hw hn
    have hcoeff := (f041W2RoughSource_to_row a d k sep i y b1 b2 t
      p1 p2 u1 u2 w hw (mul_ne_zero_iff.mp hn).1).2
    dsimp only [f,f041W2RoughSourceTerm,g]
    rw [hcoeff]

/-- The actual independent-owner W2 slice now consumes first Cauchy,
without any hypothetical reindexing or same-owner premise. -/
theorem f041W2RoughSlice_first_cauchy
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    (d k sep Q b1 b2 : ℕ) (H : ℝ)
    (i : Fin 3) (y : E2GridIndex → ℕ)
    (t : ZMod (f041FourierPeriod a)) (p1 p2 u1 u2 : ℕ × ℕ)
    (hd : 0 < d) (hQ : 0 < Q)
    (hq : Q ≤ actualSquareE3CellLo a k i (.inl 0)) :
    ‖f041W2RoughSlice a d k sep H i y b1 b2 t p1 p2 u1 u2‖^2 ≤
      (132*a.U^2*Real.log a.scale/
        ((Q:ℝ)^2*(2:ℝ)^u1.2*(2:ℝ)^u2.2*((2:ℝ)^u1.1)^2*(2:ℝ)^u2.1)) *
      f041W3RectangularBlock a d k
        (2^u1.2) (2^u2.2) (2^u1.1) (2^u2.1) i y p1 t H := by
  rw [f041W2RoughSlice_eq_rectangularBlock]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    f041W2RectangularBlock_first_cauchy ha d k sep
      (2^u1.2) (2^u2.2) (2^u1.1) (2^u2.1) Q b1 b2 i y p1 p2 t H
      (f041W2FullClass a) hd (by positivity) hQ
      (by positivity) (by positivity) (by positivity) hq

#print axioms f041W2RoughSlice_eq_rectangularBlock
#print axioms f041W2RoughSlice_first_cauchy

end
end ImbalancedChen.Part3.M001


import ImbalancedChen.P3BM001ActualSquareE2

/-!
The actual q window is split into the three rectangles required for the
native E3 variation theorem. The original frequency offset and bare
coefficient are used at every prefix.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators FourierTransform SchwartzMap

private def e3CellIndex (Q : ℝ) (q : ℕ) : Fin 3 :=
  if (q:ℝ) ≤ Q then 0 else if (q:ℝ) ≤ 2*Q then 1 else 2

private def e3CellQlo (Q : ℝ) (i : Fin 3) : ℕ :=
  ![⌈Q/2⌉₊, ⌊Q⌋₊+1, ⌊2*Q⌋₊+1] i

private def e3CellQhi (Q : ℝ) (i : Fin 3) : ℕ :=
  ![⌊Q⌋₊, ⌊2*Q⌋₊, ⌊5*Q/2⌋₊] i

/-- The three positive q scales used before applying native variation. -/
def actualSquareE3CellQScale (a : MediumAtom) (i : Fin 3) : ℝ :=
  ![a.Q1/2, a.Q1, 2*a.Q1] i

private theorem e3CellIndex_zero_iff (Q : ℝ) (q : ℕ) :
    e3CellIndex Q q = 0 ↔ (q:ℝ) ≤ Q := by
  by_cases h₁ : (q:ℝ)≤Q
  · simp [e3CellIndex,h₁]
  · by_cases h₂ : (q:ℝ)≤2*Q <;> simp [e3CellIndex,h₁,h₂]

private theorem e3CellIndex_one_iff (Q : ℝ) (q : ℕ) :
    e3CellIndex Q q = 1 ↔ Q < (q:ℝ) ∧ (q:ℝ) ≤ 2*Q := by
  by_cases h₁ : (q:ℝ)≤Q
  · simp [e3CellIndex,h₁,not_lt_of_ge h₁]
  · by_cases h₂ : (q:ℝ)≤2*Q <;> simp [e3CellIndex,h₁,h₂,lt_of_not_ge h₁]

private theorem e3CellIndex_two_iff {Q : ℝ} (hQ : 0 ≤ Q) (q : ℕ) :
    e3CellIndex Q q = 2 ↔ 2*Q < (q:ℝ) := by
  by_cases h₂ : (q:ℝ)≤2*Q
  · by_cases h₁ : (q:ℝ)≤Q <;> simp [e3CellIndex,h₁,h₂,not_lt_of_ge h₂]
  · have h₁ : ¬(q:ℝ)≤Q := by linarith
    simp [e3CellIndex,h₁,h₂,lt_of_not_ge h₂]

private theorem e3Cell_q_mem_iff {Q : ℝ} (hQ : 0 ≤ Q) (i : Fin 3) (q : ℕ) :
    q ∈ Icc (e3CellQlo Q i) (e3CellQhi Q i) ↔
      q ∈ smoothMajorantCarrier Q ∧ e3CellIndex Q q = i := by
  have hWindow : q ∈ smoothMajorantCarrier Q ↔ Q/2 ≤ (q:ℝ) ∧ (q:ℝ) ≤ 5*Q/2 := by
    rw [smoothMajorantCarrier,mem_Icc,Nat.ceil_le,Nat.le_floor_iff (by positivity)]
  rw [hWindow]
  fin_cases i
  · change q ∈ Icc ⌈Q/2⌉₊ ⌊Q⌋₊ ↔
      (Q/2≤(q:ℝ) ∧ (q:ℝ)≤5*Q/2) ∧ e3CellIndex Q q = 0
    rw [e3CellIndex_zero_iff,mem_Icc,Nat.ceil_le,Nat.le_floor_iff hQ]
    exact ⟨fun h => ⟨⟨h.1,by linarith [h.2]⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩
  · change q ∈ Icc (⌊Q⌋₊+1) ⌊2*Q⌋₊ ↔
      (Q/2≤(q:ℝ) ∧ (q:ℝ)≤5*Q/2) ∧ e3CellIndex Q q = 1
    rw [e3CellIndex_one_iff,mem_Icc,Nat.succ_le_iff,Nat.floor_lt hQ,Nat.le_floor_iff (by positivity)]
    exact ⟨fun h => ⟨⟨by linarith [h.1],by linarith [h.2]⟩,h⟩, And.right⟩
  · change q ∈ Icc (⌊2*Q⌋₊+1) ⌊5*Q/2⌋₊ ↔
      (Q/2≤(q:ℝ) ∧ (q:ℝ)≤5*Q/2) ∧ e3CellIndex Q q = 2
    rw [e3CellIndex_two_iff hQ,mem_Icc,Nat.succ_le_iff,Nat.floor_lt (by positivity),
      Nat.le_floor_iff (by positivity)]
    exact ⟨fun h => ⟨⟨by linarith [h.1],h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

private def e3UpdateQ
    (q : ℕ) (f : E2GridIndex → ℕ) (i : E2GridIndex) : ℕ :=
  if i = Sum.inl (0:Fin 4) then q else f i

/-- Lower limits of a q-cell, with all non-q positions unchanged. -/
def actualSquareE3CellLo (a : MediumAtom) (k : ℕ) (i : Fin 3) : E2GridIndex → ℕ :=
  e3UpdateQ (e3CellQlo a.Q1 i) (actualSquareE3BoxLo a k)

/-- Upper limits of a q-cell, retaining the original signed frequency offset. -/
def actualSquareE3CellHi (a : MediumAtom) (k : ℕ) (H : ℝ) (i : Fin 3) : E2GridIndex → ℕ :=
  e3UpdateQ (e3CellQhi a.Q1 i) (actualSquareE3BoxHi a k H)

private theorem actualSquareE3_cell_rectangle
    (a : MediumAtom) (k : ℕ) (H : ℝ) (hQ : 0 ≤ a.Q1) (i : Fin 3) :
    (RectangularAbel.rectangle (actualSquareE3BoxLo a k) (actualSquareE3BoxHi a k H)).filter
      (fun y => e3CellIndex a.Q1 (y (.inl 0)) = i) =
    RectangularAbel.rectangle (actualSquareE3CellLo a k i) (actualSquareE3CellHi a k H i) := by
  ext y
  rw [mem_filter]
  constructor
  · rintro ⟨hy,hi⟩
    obtain ⟨hlo,hhi⟩ := RectangularAbel.mem_rectangle.mp hy
    have hq : y (.inl 0) ∈ smoothMajorantCarrier a.Q1 :=
      mem_Icc.mpr ⟨hlo (.inl 0),hhi (.inl 0)⟩
    obtain ⟨hqlo,hqhi⟩ := mem_Icc.mp ((e3Cell_q_mem_iff hQ i _).mpr ⟨hq,hi⟩)
    apply RectangularAbel.mem_rectangle.mpr
    constructor <;> intro t <;> by_cases ht : t = Sum.inl (0 : Fin 4)
    · subst t
      simpa [actualSquareE3CellLo,e3UpdateQ] using hqlo
    · simpa [actualSquareE3CellLo,e3UpdateQ,ht] using hlo t
    · subst t
      simpa [actualSquareE3CellHi,e3UpdateQ] using hqhi
    · simpa [actualSquareE3CellHi,e3UpdateQ,ht] using hhi t
  · intro hy
    obtain ⟨hlo,hhi⟩ := RectangularAbel.mem_rectangle.mp hy
    have hq : y (.inl 0) ∈ Icc (e3CellQlo a.Q1 i) (e3CellQhi a.Q1 i) := by
      apply mem_Icc.mpr
      exact ⟨by simpa [actualSquareE3CellLo,e3UpdateQ] using hlo (.inl 0),
        by simpa [actualSquareE3CellHi,e3UpdateQ] using hhi (.inl 0)⟩
    obtain ⟨hq,hi⟩ := (e3Cell_q_mem_iff hQ i _).mp hq
    refine ⟨RectangularAbel.mem_rectangle.mpr ⟨?_,?_⟩,hi⟩
    · intro t
      by_cases ht : t = Sum.inl (0:Fin 4)
      · subst t
        exact (mem_Icc.mp hq).1
      · simpa [actualSquareE3CellLo,e3UpdateQ,ht] using hlo t
    · intro t
      by_cases ht : t = Sum.inl (0:Fin 4)
      · subst t
        exact (mem_Icc.mp hq).2
      · simpa [actualSquareE3CellHi,e3UpdateQ,ht] using hhi t

/-- The actual fixed-d native source restricted to one q rectangle. -/
def actualSquareE3CellSource (a : MediumAtom) (d k : ℕ) (T H : ℝ) (i : Fin 3) : ℂ :=
  E3Finite.source (actualSquareE3CellLo a k i) (actualSquareE3CellHi a k H i)
    a.alphaCarrier d a.residue (-(⌊H⌋₊:ℤ)) a.Q1 a.V H T
    (⇑GevreyCutoff.cutoffSchwartz) (⇑(𝓕 GevreyCutoff.cutoffSchwartz : 𝓢(ℝ,ℂ)))
    (actualSquareE3BoxCoefficient a d)

/-- Partition the exact native E3 formula into the three actual q cells. -/
theorem actualSquareRetainedE3FixedD_eq_sum_cells
    (a : MediumAtom) (d k : ℕ) (T H : ℝ) (hQ : 0 ≤ a.Q1) :
    actualSquareRetainedE3FixedD a d k T H = ∑ i : Fin 3, actualSquareE3CellSource a d k T H i := by
  rw [actualSquareRetainedE3FixedD_eq_nativeSource]
  unfold actualSquareE3CellSource
  simp only [E3Finite.source]
  rw [←sum_fiberwise_of_maps_to
    (s := RectangularAbel.rectangle (actualSquareE3BoxLo a k) (actualSquareE3BoxHi a k H))
    (t := (univ : Finset (Fin 3))) (g := fun y => e3CellIndex a.Q1 (y (.inl 0)))
    (fun _ _ => mem_univ _) _]
  exact sum_congr rfl (fun i _ => by rw [actualSquareE3_cell_rectangle a k H hQ i])

private theorem actualE3CellQ_bounds (a : MediumAtom) (hQ : 1 ≤ a.Q1)
    (i : Fin 3) (q : ℕ) (hq : q ∈ Icc (e3CellQlo a.Q1 i) (e3CellQhi a.Q1 i)) :
    actualSquareE3CellQScale a i ≤ (q:ℝ) ∧ (q:ℝ) ≤ 2*actualSquareE3CellQScale a i := by
  have hQ0 : 0 ≤ a.Q1 := by linarith
  obtain ⟨hwindow,hindex⟩ := (e3Cell_q_mem_iff hQ0 i q).mp hq
  obtain ⟨hlo,hhi⟩ := smoothMajorantCarrier_bounds hQ hwindow
  fin_cases i
  · change e3CellIndex a.Q1 q = 0 at hindex
    change a.Q1/2 ≤ (q:ℝ) ∧ (q:ℝ) ≤ 2*(a.Q1/2)
    exact ⟨hlo,by linarith [(e3CellIndex_zero_iff a.Q1 q).mp hindex]⟩
  · change e3CellIndex a.Q1 q = 1 at hindex
    change a.Q1 ≤ (q:ℝ) ∧ (q:ℝ) ≤ 2*a.Q1
    exact ⟨((e3CellIndex_one_iff a.Q1 q).mp hindex).1.le,
      ((e3CellIndex_one_iff a.Q1 q).mp hindex).2⟩
  · change e3CellIndex a.Q1 q = 2 at hindex
    change 2*a.Q1 ≤ (q:ℝ) ∧ (q:ℝ) ≤ 2*(2*a.Q1)
    exact ⟨((e3CellIndex_two_iff hQ0 q).mp hindex).le,by linarith⟩

private theorem actualE3CellQ_scale_sides (a : MediumAtom) (hQ : 1 ≤ a.Q1) (i : Fin 3) :
    0 < actualSquareE3CellQScale a i ∧
      actualSquareE3CellQScale a i ≤ 2*a.Q1 ∧ a.Q1/actualSquareE3CellQScale a i ≤ 2 := by
  have hQ0 : 0 < a.Q1 := by linarith
  have hA : a.Q1/2 ≤ actualSquareE3CellQScale a i := by
    fin_cases i
    · exact le_rfl
    · change a.Q1/2 ≤ a.Q1
      linarith
    · change a.Q1/2 ≤ 2*a.Q1
      linarith
  have hB : actualSquareE3CellQScale a i ≤ 2*a.Q1 := by
    fin_cases i
    · change a.Q1/2 ≤ 2*a.Q1
      linarith
    · change a.Q1 ≤ 2*a.Q1
      linarith
    · exact le_rfl
  have hpos : 0 < actualSquareE3CellQScale a i := (half_pos hQ0).trans_le hA
  exact ⟨hpos,hB,(div_le_iff₀ hpos).mpr (by linarith)⟩

private theorem actualE3Cell_rough_bounds (k n : ℕ)
    (hlo : 2^k ≤ n) (hhi : n ≤ 2^(k+1)-1) :
    (2:ℝ)^k ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*(2:ℝ)^k := by
  have hb : (n:ℝ) ≤ (2:ℝ)^(k+1) := by
    exact_mod_cast hhi.trans (Nat.sub_le _ _)
  exact ⟨by exact_mod_cast hlo, by simpa only [pow_succ,mul_comm] using hb⟩

private theorem actualE3Cell_position_bounds
    (a : MediumAtom) (k : ℕ) (H : ℝ) (i : Fin 3)
    (hQ : 1 ≤ a.Q1) (hU : 1 ≤ a.U) (l : Fin 4) (n : ℕ)
    (hn : n ∈ Set.Icc (actualSquareE3CellLo a k i (.inl l))
      (actualSquareE3CellHi a k H i (.inl l))) :
    e2PositiveScales (actualSquareE3CellQScale a i) ((2:ℝ)^k) a.U l ≤ (n:ℝ) ∧
      (n:ℝ) ≤ 2*e2PositiveScales (actualSquareE3CellQScale a i) ((2:ℝ)^k) a.U l := by
  fin_cases l
  · change actualSquareE3CellQScale a i ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*actualSquareE3CellQScale a i
    apply actualE3CellQ_bounds a hQ i n
    refine mem_Icc.mpr ⟨?_,?_⟩
    · simpa [actualSquareE3CellLo,e3UpdateQ] using hn.1
    · simpa [actualSquareE3CellHi,e3UpdateQ] using hn.2
  · change (2:ℝ)^k ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*(2:ℝ)^k
    apply actualE3Cell_rough_bounds k n
    · simpa [actualSquareE3CellLo,e3UpdateQ,actualSquareE3BoxLo] using hn.1
    · simpa [actualSquareE3CellHi,e3UpdateQ,actualSquareE3BoxHi] using hn.2
  · change (2:ℝ)^k ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*(2:ℝ)^k
    apply actualE3Cell_rough_bounds k n
    · simpa [actualSquareE3CellLo,e3UpdateQ,actualSquareE3BoxLo] using hn.1
    · simpa [actualSquareE3CellHi,e3UpdateQ,actualSquareE3BoxHi] using hn.2
  · change a.U ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*a.U
    have hlo : ⌈a.U⌉₊ ≤ n := by
      simpa [actualSquareE3CellLo,e3UpdateQ,actualSquareE3BoxLo] using hn.1
    have hhi : n ≤ ⌊2*a.U⌋₊ := by
      simpa [actualSquareE3CellHi,e3UpdateQ,actualSquareE3BoxHi] using hn.2
    exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast hlo),
      (show (n:ℝ)≤(⌊2*a.U⌋₊:ℝ) by exact_mod_cast hhi).trans (Nat.floor_le (by positivity))⟩

private def actualE3SignedStart (H : ℝ) : ℤ := -(⌊H⌋₊:ℤ)

private theorem actualE3Cell_frequency_bounds
    (a : MediumAtom) (k : ℕ) (H : ℝ) (i : Fin 3) (hH : 0 ≤ H) (n : ℕ)
    (hn : n ∈ Set.Icc (actualSquareE3CellLo a k i (.inr ()))
      (actualSquareE3CellHi a k H i (.inr ()))) :
    |(actualE3SignedStart H:ℝ) + (n:ℝ)| ≤ H := by
  have hhi : n ≤ 2*⌊H⌋₊ := by
    simpa [actualSquareE3CellHi,e3UpdateQ,actualSquareE3BoxHi] using hn.2
  have hNr : (n:ℝ) ≤ 2*(⌊H⌋₊:ℝ) := by exact_mod_cast hhi
  have hJ := Nat.floor_le hH
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  simp only [actualE3SignedStart,Int.cast_neg,Int.cast_natCast]
  apply abs_le.mpr
  exact ⟨by linarith,by linarith⟩

/-- The exact finite maximum of the original native bare prefixes in one
actual q rectangle. It is zero for an empty rectangle. -/
def actualSquareE3BarePrefixMax (a : MediumAtom) (d k : ℕ) (T H : ℝ) (i : Fin 3) : ℝ :=
  (((RectangularAbel.rectangle (actualSquareE3CellLo a k i) (actualSquareE3CellHi a k H i)).sup
    (fun y => (‖∑ x ∈ RectangularAbel.rectangle (actualSquareE3CellLo a k i) y,
      E3Finite.bareCoefficient a.alphaCarrier d a.residue (-(⌊H⌋₊:ℤ)) H T
        (actualSquareE3BoxCoefficient a d) x‖₊ : NNReal)) : NNReal) : ℝ)

private theorem actualSquareE3BarePrefixMax_nonneg (a : MediumAtom) (d k : ℕ) (T H : ℝ) (i : Fin 3) :
    0 ≤ actualSquareE3BarePrefixMax a d k T H i := by
  unfold actualSquareE3BarePrefixMax
  positivity

private theorem actualSquareE3_prefix_le_max
    (a : MediumAtom) (d k : ℕ) (T H : ℝ) (i : Fin 3) {y : E2GridIndex → ℕ}
    (hy : y ∈ RectangularAbel.rectangle (actualSquareE3CellLo a k i) (actualSquareE3CellHi a k H i)) :
    ‖∑ x ∈ RectangularAbel.rectangle (actualSquareE3CellLo a k i) y,
      E3Finite.bareCoefficient a.alphaCarrier d a.residue (-(⌊H⌋₊:ℤ)) H T
        (actualSquareE3BoxCoefficient a d) x‖ ≤ actualSquareE3BarePrefixMax a d k T H i := by
  unfold actualSquareE3BarePrefixMax
  exact_mod_cast (Finset.le_sup
    (f := fun y => ‖∑ x ∈ RectangularAbel.rectangle (actualSquareE3CellLo a k i) y,
      E3Finite.bareCoefficient a.alphaCarrier d a.residue (-(⌊H⌋₊:ℤ)) H T
        (actualSquareE3BoxCoefficient a d) x‖₊) hy)

/-- The existing native variation estimate applies to every actual q cell
at the fixed Gevrey cutoff. Its right hand side is the literal finite bare
prefix maximum, whose spectral size remains a separate estimate. -/
theorem exists_actualSquareE3CellSource_norm_le_barePrefixMax
    {kappa eps : ℝ} (hkappa : 0 ≤ kappa) (heps : 0 < eps) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B : ℕ) (sigma c0 : ℝ) (a : MediumAtom),
        MediumAdmissible B sigma kappa c0 a →
        ∀ (j k d : ℕ), d ∈ dyadicCarrier j → ∀ (T : ℝ) (i : Fin 3),
          ‖actualSquareE3CellSource a d k T (actualSquareE2Cutoff a j k) i‖ ≤
            C*a.scale^(5*kappa+eps)*
              actualSquareE3BarePrefixMax a d k T (actualSquareE2Cutoff a j k) i := by
  obtain ⟨C,hC,hNative⟩ := E3Finite.exists_source_rectangular_rpow
    hkappa heps (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)≤20)
    GevreyCutoff.cutoffSchwartz (𝓕 GevreyCutoff.cutoffSchwartz)
  refine ⟨C,hC,?_⟩
  intro B sigma c0 a hAdm j k d hd T i
  obtain ⟨hU,hV,hQ,_,_,hx,_,hres,_⟩ := hAdm
  let H := actualSquareE2Cutoff a j k
  let lo := actualSquareE3CellLo a k i
  let hi := actualSquareE3CellHi a k H i
  let q₀ := actualSquareE3CellQScale a i
  let D : ℝ := 20*(2:ℝ)^j
  let R : ℝ := (2:ℝ)^k
  have hx' : 1 < a.scale := (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans hx
  have hlog : 0 < Real.log a.scale := Real.log_pos hx'
  have hHpos : 0 < H := by dsimp only [H,actualSquareE2Cutoff]; positivity
  have hx1 : 1 ≤ a.scale := hx'.le
  have hd0 := dyadicCarrier_pos hd
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd0
  have hDratio : D/(d:ℝ) ≤ 20 := by
    apply (div_le_iff₀ hdR).mpr
    dsimp only [D]
    linarith [(dyadicCarrier_real_bounds hd).1]
  have hWidth : H ≤ a.Q1*D*R^2*(Real.log a.scale)^5/a.V := by
    dsimp only [H,D,R,actualSquareE2Cutoff]
    exact le_of_eq (by ring)
  have hAbs : |(a.residue:ℝ)| ≤ a.scale^(1+kappa) := by
    rwa [←Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
  have ⟨hqpos,hqhi,hqratio⟩ := actualE3CellQ_scale_sides a hQ i
  by_cases hbox : lo ≤ hi
  · exact hNative a.scale a.V a.U a.Q1 D R q₀ H T d a.residue (actualE3SignedStart H)
      hx1 rfl (by linarith) (by linarith) (by linarith)
      (by positivity) (by positivity) hqpos hd0 hHpos hqhi hqratio hDratio hWidth hAbs
      lo hi hbox (actualE3Cell_position_bounds a k H i hQ hU)
      (actualE3Cell_frequency_bounds a k H i hHpos.le)
      a.alphaCarrier (actualSquareE3BoxCoefficient a d) (actualSquareE3BarePrefixMax a d k T H i)
      (actualSquareE3BarePrefixMax_nonneg a d k T H i)
      (fun _ hy => actualSquareE3_prefix_le_max a d k T H i hy)
  · have hempty : RectangularAbel.rectangle lo hi = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hbox ((RectangularAbel.mem_rectangle.mp hy).1.trans
        (RectangularAbel.mem_rectangle.mp hy).2)
    have hz : actualSquareE3CellSource a d k T H i = 0 := by
      unfold actualSquareE3CellSource E3Finite.source
      change (∑ _ ∈ RectangularAbel.rectangle lo hi, _) = 0
      rw [hempty,sum_empty]
    rw [hz]
    rw [norm_zero]
    exact mul_nonneg (by positivity) (actualSquareE3BarePrefixMax_nonneg a d k T H i)

/-- The actual retained CRT sum after the proven variation loss.
Only the size of the finite native bare prefixes remains to be estimated. -/
theorem exists_actualSquareRetainedCRT_norm_le_barePrefixMax
    {kappa eps : ℝ} (hkappa : 0 ≤ kappa) (heps : 0 < eps) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B : ℕ) (sigma c0 : ℝ) (a : MediumAtom),
        MediumAdmissible B sigma kappa c0 a →
        ∀ (j k : ℕ) (T : ℝ),
          ‖actualSquareRetainedCRT a j k T (actualSquareE2Cutoff a j k)‖ ≤
            C*a.scale^(5*kappa+eps) *
              ∑ d ∈ dyadicCarrier j, (a.V/(d:ℝ)) *
                ∑ i : Fin 3, actualSquareE3BarePrefixMax a d k T (actualSquareE2Cutoff a j k) i := by
  obtain ⟨C,hC,hCell⟩ := exists_actualSquareE3CellSource_norm_le_barePrefixMax hkappa heps
  refine ⟨C,hC,?_⟩
  intro B sigma c0 a hAdm j k T
  let H := actualSquareE2Cutoff a j k
  let K := C*a.scale^(5*kappa+eps)
  let P (d : ℕ) := ∑ i : Fin 3, actualSquareE3BarePrefixMax a d k T H i
  have hQ : 0 ≤ a.Q1 := by linarith [hAdm.2.2.1]
  have hV : 0 ≤ a.V := by linarith [hAdm.2.1]
  have hx : 1 ≤ a.scale := by
    unfold MediumAtom.scale
    exact one_le_mul_of_one_le_of_one_le hAdm.1 hAdm.2.1
  have hlog : 0 ≤ Real.log a.scale := Real.log_nonneg hx
  have hH : 0 ≤ H := by dsimp only [H,actualSquareE2Cutoff]; positivity
  have hdPrefix (d : ℕ) (hd : d ∈ dyadicCarrier j) :
      ‖actualSquareRetainedE3FixedD a d k T H‖ ≤ K * P d := by
    rw [actualSquareRetainedE3FixedD_eq_sum_cells a d k T H hQ]
    dsimp only [P]
    rw [mul_sum]
    exact (norm_sum_le _ _).trans
      (sum_le_sum fun i _ => hCell B sigma c0 a hAdm j k d hd T i)
  change ‖actualSquareRetainedCRT a j k T H‖ ≤
    K * ∑ d ∈ dyadicCarrier j, (a.V/(d:ℝ))*P d
  rw [actualSquareRetainedCRT_eq_E3FixedD a j k T H hH hAdm]
  calc
    _ ≤ ∑ d ∈ dyadicCarrier j, (a.V/(d:ℝ)) * ‖actualSquareRetainedE3FixedD a d k T H‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hV (Nat.cast_nonneg _))]
      exact le_rfl
    _ ≤ ∑ d ∈ dyadicCarrier j, (a.V/(d:ℝ))*(K*P d) :=
      sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hdPrefix d hd) (by positivity)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      ring

end
end ImbalancedChen.Part3.M001

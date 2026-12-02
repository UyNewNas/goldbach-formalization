import ImbalancedChen.P3BM001ActualSquareE2
import ImbalancedChen.P3BM001SignedSpacing
import ImbalancedChen.Part3E1MediumMargins

/-!
The actual q window is split into the three rectangles required for the
native E3 variation theorem. The original frequency offset and bare
coefficient are used at every prefix.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators FourierTransform SchwartzMap
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry (reciprocalPhase)
open private reciprocalAt reciprocalAt_eq signedFrequency from ImbalancedChen.Part3E3FixedDTransport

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

/-- Exact cancellation of the physical q*d in the original bare phase.
The signed residue, frequency and spacing and the original clean gate remain. -/
theorem actualE3Spacing_reciprocalAt_of_cleanGate
    {q d r s n₁ n₂ : ℕ} {a h : ℤ} {H T : ℝ}
    (hn₁pos : 0 < n₁) (hspos : 0 < s)
    (hg : E3Finite.cleanGate d a H T q r s n₁ n₂ h) :
    reciprocalAt (n₁*s) (n₂*q*d*r) (a*h*((n₁:ℤ)-n₂)) =
      reciprocalAt (n₁*s) (n₂*r) (a*h*actualE3Spacing q d n₁ n₂) := by
  let _ : NeZero (n₁*s) := ⟨(Nat.mul_pos hn₁pos hspos).ne'⟩
  have hn₁cop : n₁.Coprime (n₂*q*d*r) := hg.2.2.2.2.1
  have hn₂cop : n₂.Coprime (n₁*q*d*s) := hg.2.2.2.2.2.1
  have hScop : s.Coprime (q*d*r) :=
    (hg.2.2.1).coprime_dvd_right ⟨a.natAbs, by ring⟩
  have hn₂s : n₂.Coprime s := hn₂cop.coprime_dvd_right (dvd_mul_left _ _)
  have hbs : (n₂*q*d*r).Coprime s := by
    simpa only [mul_assoc] using hn₂s.mul_left hScop.symm
  have hbNat : (n₂*q*d*r).Coprime (n₁*s) := hn₁cop.symm.mul_right hbs
  have hcNat : (n₂*r).Coprime (n₁*s) := hbNat.of_dvd_left ⟨q*d, by ring⟩
  have hbUnit : IsUnit ((n₂*q*d*r:ℕ):ZMod (n₁*s)) :=
    (ZMod.isUnit_iff_coprime (n₂*q*d*r) (n₁*s)).mpr hbNat
  have hcUnit : IsUnit ((n₂*r:ℕ):ZMod (n₁*s)) :=
    (ZMod.isUnit_iff_coprime (n₂*r) (n₁*s)).mpr hcNat
  have hcancel := actualE3Spacing_zmod_inverse_cancel
    (L := n₁*s) hg.2.2.2.1 a h
    ((n₂*q*d*r:ℕ):ZMod (n₁*s)) ((n₂*r:ℕ):ZMod (n₁*s))
    hbUnit hcUnit (by push_cast; ring)
  simp only [reciprocalAt_eq, reciprocalPhase, if_pos hbUnit, if_pos hcUnit]
  exact congrArg (fun z : ZMod (n₁*s) => ZMod.stdAddChar z) hcancel

private theorem actualE3_sum_rectangle_q
    (lo hi : E2GridIndex → ℕ) (g : (E2GridIndex → ℕ) → ℂ) :
    (∑ x ∈ RectangularAbel.rectangle lo hi, g x) =
      ∑ v ∈ RectangularAbel.rectangle lo
          (Function.update hi (.inl (0:Fin 4)) (lo (.inl 0))),
        ∑ q ∈ Icc (lo (.inl 0)) (hi (.inl 0)),
          g (Function.update v (.inl (0:Fin 4)) q) := by
  let t : E2GridIndex := .inl (0:Fin 4)
  change (∑ x ∈ RectangularAbel.rectangle lo hi, g x) =
    ∑ v ∈ RectangularAbel.rectangle lo (Function.update hi t (lo t)),
      ∑ q ∈ Icc (lo t) (hi t), g (Function.update v t q)
  rw [← sum_product (f := fun p : (E2GridIndex → ℕ) × ℕ =>
    g (Function.update p.1 t p.2))]
  refine sum_bij' (fun x _ => (Function.update x t (lo t), x t))
    (fun p _ => Function.update p.1 t p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hx' := RectangularAbel.mem_rectangle.mp hx
    refine mem_product.mpr ⟨RectangularAbel.mem_rectangle.mpr ⟨?_,?_⟩,
      mem_Icc.mpr ⟨hx'.1 t,hx'.2 t⟩⟩
    · intro z
      by_cases hz : z = t
      · subst z
        simp
      · simpa [Function.update,hz] using hx'.1 z
    · intro z
      by_cases hz : z = t
      · subst z
        simp
      · simpa [Function.update,hz] using hx'.2 z
  · intro p hp
    obtain ⟨hv,hq⟩ := mem_product.mp hp
    have hv' := RectangularAbel.mem_rectangle.mp hv
    have hq' := mem_Icc.mp hq
    apply RectangularAbel.mem_rectangle.mpr
    constructor <;> intro z <;> by_cases hz : z = t
    · subst z
      simpa using hq'.1
    · simpa [Function.update,hz] using hv'.1 z
    · subst z
      simpa using hq'.2
    · simpa [Function.update,hz] using hv'.2 z
  · intro x _
    funext z
    by_cases hz : z = t
    · subst z
      simp
    · simp [Function.update,hz]
  · intro p hp
    have hv' := RectangularAbel.mem_rectangle.mp (mem_product.mp hp).1
    have hfixed : p.1 t = lo t :=
      le_antisymm (by simpa using hv'.2 t) (hv'.1 t)
    apply Prod.ext
    · funext z
      by_cases hz : z = t
      · subst z
        simp [hfixed]
      · simp [Function.update,hz]
    · simp
  · intro x _
    congr 1
    funext z
    by_cases hz : z = t
    · subst z
      simp
    · simp [Function.update,hz]

private theorem actualE3_sum_q_gate_eq_signed_spacing
    (Q : Finset ℕ) (F d n₁ n₂ : ℕ)
    (hd : 0 < d) (hQ : ∀ q ∈ Q, 0 < q)
    (G : ℕ → Prop) [DecidablePred G]
    (hmod : ∀ q ∈ Q, G q → Nat.ModEq (q*d) n₁ n₂)
    (hne : ∀ q ∈ Q, G q → n₁ ≠ n₂)
    (hF : ∀ q ∈ Q, G q → (actualE3Spacing q d n₁ n₂).natAbs ≤ F)
    (c : ℕ → ℤ → ℂ) :
    (∑ q ∈ Q, if G q then c q (actualE3Spacing q d n₁ n₂) else 0) =
      ∑ f ∈ (Icc (-(F : ℤ)) (F : ℤ)).erase 0,
        let qf := ((n₁ : ℤ)-n₂).natAbs / (d*f.natAbs)
        if qf ∈ Q ∧ ((qf*d : ℕ) : ℤ)*f = (n₁ : ℤ)-n₂ ∧ G qf then
          c qf f
        else 0 := by
  classical
  let sp : ℕ → ℤ := fun q => actualE3Spacing q d n₁ n₂
  let qf : ℤ → ℕ := fun f => ((n₁ : ℤ)-n₂).natAbs / (d*f.natAbs)
  let S : Finset ℤ := (Icc (-(F : ℤ)) (F : ℤ)).erase 0
  let P : ℤ → Prop := fun f =>
    qf f ∈ Q ∧ ((qf f*d : ℕ) : ℤ)*f = (n₁ : ℤ)-n₂ ∧ G (qf f)
  have hrecover (q : ℕ) (hq : q ∈ Q.filter G) : qf (sp q) = q := by
    obtain ⟨hqQ, hg⟩ := mem_filter.mp hq
    exact (actualE3Spacing_nonzero_recover_q_of_modEq
      (hmod q hqQ hg) hd (hne q hqQ hg)).2.symm
  have hto (q : ℕ) (hq : q ∈ Q.filter G) : sp q ∈ S.filter P := by
    obtain ⟨hqQ, hg⟩ := mem_filter.mp hq
    have hnz : sp q ≠ 0 := (actualE3Spacing_nonzero_recover_q_of_modEq
      (hmod q hqQ hg) hd (hne q hqQ hg)).1
    have hbN : (sp q).natAbs ≤ F := hF q hqQ hg
    have hb : |sp q| ≤ (F : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hbN
    refine mem_filter.mpr ⟨?_, ?_⟩
    · exact mem_erase.mpr ⟨hnz, mem_Icc.mpr (abs_le.mp hb)⟩
    · dsimp only [P]
      rw [hrecover q (mem_filter.mpr ⟨hqQ, hg⟩)]
      exact ⟨hqQ, actualE3Spacing_mul_of_modEq (hmod q hqQ hg), hg⟩
  have hfrom (f : ℤ) (hf : f ∈ S.filter P) : qf f ∈ Q.filter G := by
    have hp : P f := (mem_filter.mp hf).2
    exact mem_filter.mpr ⟨hp.1, hp.2.2⟩
  have hinverse (f : ℤ) (hf : f ∈ S.filter P) : sp (qf f) = f := by
    have hp : P f := (mem_filter.mp hf).2
    have hqd : ((qf f*d : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos (hQ (qf f) hp.1) hd).ne'
    apply mul_left_cancel₀ hqd
    exact (actualE3Spacing_mul_of_modEq
      (hmod (qf f) hp.1 hp.2.2)).trans hp.2.1.symm
  change (∑ q ∈ Q, if G q then c q (sp q) else 0) =
    ∑ f ∈ S, if P f then c (qf f) f else 0
  calc
    _ = ∑ q ∈ Q.filter G, c q (sp q) := by rw [sum_filter]
    _ = ∑ f ∈ S.filter P, c (qf f) f := by
      refine sum_bij' (fun q _ => sp q) (fun f _ => qf f) hto hfrom ?_ ?_ ?_
      · intro q hq
        exact hrecover q hq
      · intro f hf
        exact hinverse f hf
      · intro q hq
        rw [hrecover q hq]
    _ = _ := by rw [sum_filter]

/-- The first signed-spacing substitution on an actual anchored q-line.
The recovered q is still in this same prefix, and its exact integer
equation and the full original clean gate are retained. -/
theorem actualSquareE3_prefix_q_reindex_signedSpacing
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (hAdm : MediumAdmissible B sigma kappa c0 a)
    {j k d : ℕ} (hd : d ∈ dyadicCarrier j) {T H : ℝ} (hT : 0 < T)
    (i : Fin 3) (y v : E2GridIndex → ℕ)
    (hy : y ∈ RectangularAbel.rectangle
      (actualSquareE3CellLo a k i) (actualSquareE3CellHi a k H i))
    (hv : v ∈ RectangularAbel.rectangle (actualSquareE3CellLo a k i) y) :
    let t : E2GridIndex := .inl (0:Fin 4)
    let lo := actualSquareE3CellLo a k i
    let r := v (.inl 1)
    let s := v (.inl 2)
    let n₁ := v (.inl 3)
    let h : ℤ := -(⌊H⌋₊:ℤ) + (v (.inr ()):ℤ)
    let F : ℕ := ⌊2*a.U/(actualSquareE3CellQScale a i*(d:ℝ))⌋₊
    (∑ q ∈ Icc (lo t) (y t),
      E3Finite.bareCoefficient a.alphaCarrier d a.residue (-(⌊H⌋₊:ℤ)) H T
        (actualSquareE3BoxCoefficient a d) (Function.update v t q)) =
      ∑ n₂ ∈ a.alphaCarrier, ∑ f ∈ (Icc (-(F:ℤ)) (F:ℤ)).erase 0,
        let qf := ((n₁:ℤ)-n₂).natAbs/(d*f.natAbs)
        if qf ∈ Icc (lo t) (y t) ∧ ((qf*d:ℕ):ℤ)*f = (n₁:ℤ)-n₂ ∧
            E3Finite.cleanGate d a.residue H T qf r s n₁ n₂ h then
          (actualSquareE3BoxCoefficient a d (Function.update v t qf) n₂ /
            ((qf*r*s:ℕ):ℂ)) * reciprocalAt (n₁*s) (n₂*r) (a.residue*h*f)
        else 0 := by
  dsimp only
  let t : E2GridIndex := .inl (0:Fin 4)
  let lo := actualSquareE3CellLo a k i
  let Q : Finset ℕ := Icc (lo t) (y t)
  let r := v (.inl 1)
  let s := v (.inl 2)
  let n₁ := v (.inl 3)
  let h : ℤ := -(⌊H⌋₊:ℤ) + (v (.inr ()):ℤ)
  let q₀ := actualSquareE3CellQScale a i
  let F : ℕ := ⌊2*a.U/(q₀*(d:ℝ))⌋₊
  let G (n₂ q : ℕ) : Prop := E3Finite.cleanGate d a.residue H T q r s n₁ n₂ h
  let c (n₂ q : ℕ) (f : ℤ) : ℂ :=
    (actualSquareE3BoxCoefficient a d (Function.update v t q) n₂ /
      ((q*r*s:ℕ):ℂ)) * reciprocalAt (n₁*s) (n₂*r) (a.residue*h*f)
  have hU : 1 ≤ a.U := hAdm.1
  have hQ : 1 ≤ a.Q1 := hAdm.2.2.1
  have hd0 : 0 < d := dyadicCarrier_pos hd
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd0
  have hq₀ : 0 < q₀ := (actualE3CellQ_scale_sides a hQ i).1
  have hy' := RectangularAbel.mem_rectangle.mp hy
  have hv' := RectangularAbel.mem_rectangle.mp hv
  have hbounds (l : Fin 4) (n : ℕ)
      (hn : n ∈ Icc (lo (.inl l)) (y (.inl l))) :
      e2PositiveScales q₀ ((2:ℝ)^k) a.U l ≤ (n:ℝ) ∧
        (n:ℝ) ≤ 2*e2PositiveScales q₀ ((2:ℝ)^k) a.U l :=
    actualE3Cell_position_bounds a k H i hQ hU l n
      ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2.trans (hy'.2 _)⟩
  have hvbounds (l : Fin 4) :=
    hbounds l (v (.inl l)) (mem_Icc.mpr ⟨hv'.1 _,hv'.2 _⟩)
  have hn₁B : a.U ≤ (n₁:ℝ) ∧ (n₁:ℝ) ≤ 2*a.U := by
    exact hvbounds 3
  have hn₁pos : 0 < n₁ := Nat.cast_pos.mp ((zero_lt_one.trans_le hU).trans_le hn₁B.1)
  have hsB : (2:ℝ)^k ≤ (s:ℝ) := by
    exact (hvbounds 2).1
  have hspos : 0 < s := Nat.cast_pos.mp ((pow_pos (by norm_num : (0:ℝ)<2) k).trans_le hsB)
  have hqB (q : ℕ) (hq : q ∈ Q) : q₀ ≤ (q:ℝ) ∧ (q:ℝ) ≤ 2*q₀ := by
    simpa only [e2PositiveScales,Matrix.cons_val_zero] using hbounds 0 q hq
  have hqpos (q : ℕ) (hq : q ∈ Q) : 0 < q :=
    Nat.cast_pos.mp (hq₀.trans_le (hqB q hq).1)
  have hbare (q : ℕ) :
      E3Finite.bareCoefficient a.alphaCarrier d a.residue (-(⌊H⌋₊:ℤ)) H T
        (actualSquareE3BoxCoefficient a d) (Function.update v t q) =
      ∑ n₂ ∈ a.alphaCarrier, if G n₂ q then c n₂ q (actualE3Spacing q d n₁ n₂) else 0 := by
    change (∑ n₂ ∈ a.alphaCarrier,
      if G n₂ q then
        (actualSquareE3BoxCoefficient a d (Function.update v t q) n₂ / ((q*r*s:ℕ):ℂ)) *
          reciprocalAt (n₁*s) (n₂*q*d*r) (a.residue*h*((n₁:ℤ)-n₂))
      else 0) = _
    apply sum_congr rfl
    intro n₂ _
    by_cases hg : G n₂ q
    · simp only [if_pos hg,c]
      rw [actualE3Spacing_reciprocalAt_of_cleanGate hn₁pos hspos hg]
    · simp only [if_neg hg]
  change (∑ q ∈ Q,
    E3Finite.bareCoefficient a.alphaCarrier d a.residue (-(⌊H⌋₊:ℤ)) H T
      (actualSquareE3BoxCoefficient a d) (Function.update v t q)) =
    ∑ n₂ ∈ a.alphaCarrier, ∑ f ∈ (Icc (-(F:ℤ)) (F:ℤ)).erase 0,
      let qf := ((n₁:ℤ)-n₂).natAbs/(d*f.natAbs)
      if qf ∈ Q ∧ ((qf*d:ℕ):ℤ)*f = (n₁:ℤ)-n₂ ∧ G n₂ qf then c n₂ qf f else 0
  calc
    _ = ∑ q ∈ Q, ∑ n₂ ∈ a.alphaCarrier,
        if G n₂ q then c n₂ q (actualE3Spacing q d n₁ n₂) else 0 :=
      sum_congr rfl (fun q _ => hbare q)
    _ = ∑ n₂ ∈ a.alphaCarrier, ∑ q ∈ Q,
        if G n₂ q then c n₂ q (actualE3Spacing q d n₁ n₂) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro n₂ hn₂
      have hn₂B : a.U ≤ (n₂:ℝ) ∧ (n₂:ℝ) ≤ 2*a.U :=
        e1FactorCarrier_bounds (zero_le_one.trans hU) ((filter_subset _ _) hn₂)
      apply actualE3_sum_q_gate_eq_signed_spacing Q F d n₁ n₂ hd0 hqpos (G n₂) (c := c n₂)
      · intro q _ hg
        exact hg.2.2.2.1
      · intro q _ hg heq
        have hsep : T ≤ |(n₁:ℝ)-n₂| := hg.2.2.2.2.2.2.1
        have hz : T ≤ 0 := by simpa only [heq,sub_self,abs_zero] using hsep
        exact (not_le_of_gt hT) hz
      · intro q hq hg
        have hden : 0 < (q:ℝ)*(d:ℝ) := mul_pos (by exact_mod_cast hqpos q hq) hdR
        have hden₀ : 0 < q₀*(d:ℝ) := mul_pos hq₀ hdR
        have hsBound := (actualE3Spacing_abs_bounds_of_modEq
          (hqpos q hq) hd0 hg.2.2.2.1 hn₁B hn₂B hg.2.2.2.2.2.2.1).2
        apply (Nat.le_floor_iff (by positivity : 0 ≤ 2*a.U/(q₀*(d:ℝ)))).mpr
        apply (le_div_iff₀ hden₀).mpr
        have hm := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hqB q hq).1 hdR.le)
          (Nat.cast_nonneg (actualE3Spacing q d n₁ n₂).natAbs : (0:ℝ) ≤ _)
        exact (hm.trans ((le_div_iff₀ hden).mp hsBound)).trans (by linarith)

/-- The exact signed-spacing form of every actual bare prefix at the
original E2 cutoff and the original positive logarithmic separation.
Only the q coordinate is replaced; every recovered q remains in the
same anchored prefix and every clean condition remains inside the sum. -/
theorem actualSquareE3_prefix_eq_signedSpacing
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (hAdm : MediumAdmissible B sigma kappa c0 a)
    {j k d : ℕ} (hd : d ∈ dyadicCarrier j)
    (sep : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (hy : y ∈ RectangularAbel.rectangle (actualSquareE3CellLo a k i)
      (actualSquareE3CellHi a k (actualSquareE2Cutoff a j k) i)) :
    let H := actualSquareE2Cutoff a j k
    let T := a.U/(Real.log a.scale)^sep
    let t : E2GridIndex := .inl (0:Fin 4)
    let lo := actualSquareE3CellLo a k i
    let F : ℕ := ⌊2*a.U/(actualSquareE3CellQScale a i*(d:ℝ))⌋₊
    (∑ x ∈ RectangularAbel.rectangle lo y,
      E3Finite.bareCoefficient a.alphaCarrier d a.residue (-(⌊H⌋₊:ℤ)) H T
        (actualSquareE3BoxCoefficient a d) x) =
      ∑ v ∈ RectangularAbel.rectangle lo (Function.update y t (lo t)),
        let r := v (.inl 1)
        let s := v (.inl 2)
        let n₁ := v (.inl 3)
        let h : ℤ := -(⌊H⌋₊:ℤ) + (v (.inr ()):ℤ)
        ∑ n₂ ∈ a.alphaCarrier, ∑ f ∈ (Icc (-(F:ℤ)) (F:ℤ)).erase 0,
          let qf := ((n₁:ℤ)-n₂).natAbs/(d*f.natAbs)
          if qf ∈ Icc (lo t) (y t) ∧ ((qf*d:ℕ):ℤ)*f = (n₁:ℤ)-n₂ ∧
              E3Finite.cleanGate d a.residue H T qf r s n₁ n₂ h then
            (actualSquareE3BoxCoefficient a d (Function.update v t qf) n₂ /
              ((qf*r*s:ℕ):ℂ)) * reciprocalAt (n₁*s) (n₂*r) (a.residue*h*f)
          else 0 := by
  dsimp only
  rw [actualE3_sum_rectangle_q]
  apply sum_congr rfl
  intro v hv
  have hy' := RectangularAbel.mem_rectangle.mp hy
  have hv' := RectangularAbel.mem_rectangle.mp hv
  have hvFull : v ∈ RectangularAbel.rectangle (actualSquareE3CellLo a k i) y := by
    apply RectangularAbel.mem_rectangle.mpr
    refine ⟨hv'.1,?_⟩
    intro z
    by_cases hz : z = Sum.inl (0:Fin 4)
    · subst z
      exact (show v (.inl 0) ≤ actualSquareE3CellLo a k i (.inl 0) by
        simpa using hv'.2 (.inl 0)).trans (hy'.1 (.inl 0))
    · simpa [Function.update,hz] using hv'.2 z
  have hx : 1 < a.scale :=
    (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans hAdm.2.2.2.2.2.1
  have hT : 0 < a.U/(Real.log a.scale)^sep :=
    div_pos (zero_lt_one.trans_le hAdm.1) (pow_pos (Real.log_pos hx) sep)
  exact actualSquareE3_prefix_q_reindex_signedSpacing hAdm hd hT i y v hy hvFull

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

import ImbalancedChen.FirstExitFrontierTupleReindex
import ImbalancedChen.FinitePrimeGeometryCore
import ImbalancedChen.AffinePrimeGates
import ImbalancedChen.LogPrimeBoxMesh
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! Actual V4 rank-four parent frontier on one common half-open fifth cell.
The front is the literal control and physical-cap projection of X37a/X37c,
including both upper actions and the small branches. The statement does
not assume any carrier equality. No packed archive is evaluated in Lean. -/
namespace ImbalancedChen.F027V4ActualFifthCarrier

noncomputable section
open Set
open scoped Classical BigOperators

abbrev Point5 := Fin 5 → ℝ
abbrev Key5 := Fin 5 → ℤ

def rho : ℝ := 19 / 96
def mu : ℝ := 25 / 128
def firstCut (h : ℝ) : ℝ := rho - 256 * h
def tentA (x : ℝ) : ℝ := (1 + x) / 2
def tentC (x : ℝ) : ℝ := 57 / 64 - 3 * x / 2
def tent (x : ℝ) : ℝ := min (tentA x) (tentC x)
def lowW (x : ℝ) : ℝ := 153 / 256 - 3 * x / 8
def infTent (l u : ℝ) : ℝ := min (tentA l) (tentC u)

def floorKey (D : ℕ) (x : ℝ) : ℤ := ⌊x * (D : ℝ)⌋
def gridLo (D : ℕ) (j : ℤ) : ℝ := (j : ℝ) / (D : ℝ)
def gridHi (D : ℕ) (j : ℤ) : ℝ := ((j + 1 : ℤ) : ℝ) / (D : ℝ)

def firstKey (D : ℕ) (x : ℝ) : ℤ :=
  if x = mu then floorKey D x - 1 else floorKey D x

def originalCell (D : ℕ) (j : Key5) : Set Point5 :=
  logPrimeBox (fun i => gridLo D (j i)) (fun i => gridHi D (j i))

/-- Match the actual rational grid to the half-open mesh names in the
generic analytic theorem. The integer offset is set by D * a. -/
theorem originalCell_eq_logPrimeMeshCell (D m : ℕ) (a : ℝ) (offset : ℤ)
    (J : Fin 5 → Fin (m + 1)) (hD : 0 < D)
    (hwidth : (rho - a) * (D : ℝ) = (m : ℝ) + 1)
    (hoffset : (offset : ℝ) = a * (D : ℝ)) :
    originalCell D (fun i => offset + (J i).val) = logPrimeMeshCell a rho m J := by
  have hD' : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hstep : logPrimeMeshStep a rho m = 1 / (D : ℝ) := by
    unfold logPrimeMeshStep
    apply (div_eq_iff hm).mpr
    calc
      rho - a = ((m : ℝ) + 1) / (D : ℝ) :=
        ((div_eq_iff hD'.ne').mpr hwidth.symm).symm
      _ = (1 / (D : ℝ)) * ((m : ℝ) + 1) := by ring
  unfold originalCell logPrimeMeshCell
  have hlo : (fun i => gridLo D (offset + (J i).val)) = logPrimeMeshLo a rho m J := by
    funext i
    simp only [gridLo, logPrimeMeshLo, logPrimeMeshPoint, hstep, Int.cast_add, Int.cast_natCast]
    rw [hoffset]
    field_simp [hD'.ne'] <;> ring
  have hhi : (fun i => gridHi D (offset + (J i).val)) = logPrimeMeshHi a rho m J := by
    funext i
    simp only [gridHi, logPrimeMeshHi, logPrimeMeshPoint, hstep, Int.cast_add, Int.cast_one,
      Int.cast_natCast, Nat.cast_add, Nat.cast_one]
    rw [hoffset]
    field_simp [hD'.ne'] <;> ring
  rw [hlo, hhi]

theorem floorKey_of_halfOpen {D : ℕ} (hD : 0 < D)
    (j : ℤ) (x : ℝ) (hx : gridLo D j ≤ x ∧ x < gridHi D j) :
    floorKey D x = j := by
  have hD' : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  unfold floorKey
  apply Int.floor_eq_iff.mpr
  refine ⟨(div_le_iff₀ hD').mp hx.1, ?_⟩
  have hu := (lt_div_iff₀ hD').mp hx.2
  simpa only [Int.cast_add, Int.cast_one] using hu

theorem floorKey_on_cell {D : ℕ} (hD : 0 < D) (j : Key5)
    {t : Point5} (ht : t ∈ originalCell D j) (i : Fin 5) :
    floorKey D (t i) = j i :=
  floorKey_of_halfOpen hD (j i) (t i) (mem_logPrimeBox.mp ht i)

def compactGamma (X Y Z : ℝ) : ℝ :=
  max (tentA X) (max (tent (X + Y)) (max (tent (X + Z))
    (max (tent (Y + Z)) (max (tent (X + Y + Z)) (lowW Z)))))

/-- Physical cap at rank 3. License/tag tie breaking has no effect on this value. -/
def actualThirdCap (h e : ℝ) (D : ℕ) (x y z : ℝ) : ℝ :=
  let xl := gridLo D (firstKey D x)
  let X := gridHi D (firstKey D x)
  let yl := gridLo D (floorKey D y)
  let Y := gridHi D (floorKey D y)
  let zl := gridLo D (floorKey D z)
  let Z := gridHi D (floorKey D z)
  let Lx := infTent xl X - 2 * e
  if mu < x then
    let c5 := infTent yl Y - 2 * e
    if mu < xl ∧ 25 / 32 - 3 * xl < yl ∧ Y < xl ∧ Lx < c5 then c5
    else
      let lb := yl + zl
      let ub := Y + Z
      let c6 := infTent lb ub - 2 * e
      if mu < xl ∧ 25 / 32 - 3 * xl < lb ∧ ub < xl ∧
        5 * Y ≤ 13 * zl ∧ Z < yl ∧ Lx < c6 then c6
      else Lx
  else if x < h then lowW h - 2 * e
  else if z < h then Lx
  else compactGamma X Y Z - 2 * e

def cellThirdCap (e : ℝ) (D : ℕ) (j : Key5) : ℝ :=
  compactGamma (gridHi D (j 0)) (gridHi D (j 1)) (gridHi D (j 2)) - 2 * e

theorem actualThirdCap_on_fifth_cell {D : ℕ} (hD : 0 < D)
    (h e : ℝ) (j : Key5) {t : Point5} (ht : t ∈ originalCell D j)
    (hx : h ≤ t 0) (hz : h ≤ t 2) (hmu : t 0 < mu) :
    actualThirdCap h e D (t 0) (t 1) (t 2) = cellThirdCap e D j := by
  simp only [actualThirdCap, cellThirdCap, firstKey, ne_of_lt hmu, if_false,
    not_lt_of_ge hmu.le, not_lt_of_ge hx, not_lt_of_ge hz, floorKey_on_cell hD j ht]

def logCoord (N p : ℕ) : ℝ := Real.log (p : ℝ) / Real.log (N : ℝ)
def thirdCube (t : Point5) : ℝ := t 0 + t 1 + 3 * t 2

/-- The exact policy up to rank four. Longer histories are deliberately out
of scope: rank-4 splice never queries this parent at longer histories. -/
def v4Parent (h e : ℝ) (D N : ℕ) (positive : Bool) (pre : List ℕ) : Bool :=
  if positive then true else
    match pre with
    | [p1] => decide (logCoord N p1 < firstCut h)
    | [p3, p2, p1] =>
        let x := logCoord N p1
        let y := logCoord N p2
        let z := logCoord N p3
        decide (x + y + 3 * z < actualThirdCap h e D x y z)
    | _ => false

theorem v4Parent_even (h e : ℝ) (D N : ℕ) (pre : List ℕ) :
    v4Parent h e D N true pre = true := by
  simp [v4Parent]

theorem v4Parent_first_four_iff (h e : ℝ) (D N : ℕ) (p : Fin 5 → ℕ) :
    FirstExitValidSelection (v4Parent h e D N) [] true (List.ofFn p).dropLast ↔
      actualPrimeTupleLog N p 0 < firstCut h ∧
      thirdCube (actualPrimeTupleLog N p) < actualThirdCap h e D
        (actualPrimeTupleLog N p 0) (actualPrimeTupleLog N p 1)
        (actualPrimeTupleLog N p 2) := by
  have hp : (List.ofFn p).dropLast = [p 0, p 1, p 2, p 3] := by
    simp [List.ofFn_succ]
  rw [hp]
  simp [FirstExitValidSelection, v4Parent, thirdCube, actualPrimeTupleLog, logCoord]

private theorem logTuple_strictAnti_iff {N : ℕ} (hN : 1 < N)
    (p : Fin 5 → ℕ) (hp : ∀ i, Nat.Prime (p i)) :
    StrictAnti (actualPrimeTupleLog N p) ↔ StrictAnti p := by
  have hN' : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN'
  have hp' (i : Fin 5) : (0 : ℝ) < (p i : ℝ) := by exact_mod_cast (hp i).pos
  constructor
  · intro ht i j hij
    have hlt := ht hij
    change Real.log (p j : ℝ) / Real.log (N : ℝ) <
      Real.log (p i : ℝ) / Real.log (N : ℝ) at hlt
    have hval := (Real.log_lt_log_iff (hp' j) (hp' i)).mp
      ((div_lt_div_iff_of_pos_right hlogN).mp hlt)
    exact_mod_cast hval
  · intro ht i j hij
    change Real.log (p j : ℝ) / Real.log (N : ℝ) <
      Real.log (p i : ℝ) / Real.log (N : ℝ)
    apply (div_lt_div_iff_of_pos_right hlogN).mpr
    apply (Real.log_lt_log_iff (hp' j) (hp' i)).mpr
    exact_mod_cast (ht hij)

def trueCarrierRegion (h e : ℝ) (D : ℕ) (j : Key5) : Set Point5 :=
  {t | t ∈ originalCell D j ∧ StrictAnti t ∧ t 0 < firstCut h ∧
    thirdCube t < cellThirdCap e D j}

/-- Actual fifth candidates on a compact source cell. The endpoint facts
come from common-grid containment in the exact archived row, not from
any proposed carrier equivalence, old cap, or desired density limit. -/
theorem frontier_iff_prime_box_in_true_cell (N cap D : ℕ) (h e a : ℝ) (j : Key5)
    (hN : 1 < N) (hD : 0 < D) (ha : h ≤ a)
    (hcap : (N : ℝ) ^ rho ≤ (cap : ℝ))
    (hlo : ∀ i, a ≤ gridLo D (j i))
    (hhi : ∀ i, gridHi D (j i) ≤ rho)
    (hX : gridHi D (j 0) ≤ mu)
    (p : Fin 5 → ℕ) :
    (p ∈ firstExitFrontierTuples 4 (v4Parent h e D N)
      (roughPrimeUniverse N cap 0 ((N : ℝ) ^ rho)) ∧
        actualPrimeTupleLog N p ∈ originalCell D j) ↔
      (p ∈ actualPrimeBoxTuples N (fun _ : Fin 5 => a) (fun _ => rho) ∧
        actualPrimeTupleLog N p ∈ trueCarrierRegion h e D j) := by
  let t := actualPrimeTupleLog N p
  have hb (ht : t ∈ originalCell D j) :
      t ∈ logPrimeBox (fun _ : Fin 5 => a) (fun _ => rho) := by
    refine mem_logPrimeBox.mpr ?_
    intro i
    exact ⟨(hlo i).trans (mem_logPrimeBox.mp ht i).1,
      (mem_logPrimeBox.mp ht i).2.trans_le (hhi i)⟩
  have hcell (ht : t ∈ originalCell D j) :
      actualThirdCap h e D (t 0) (t 1) (t 2) = cellThirdCap e D j := by
    apply actualThirdCap_on_fifth_cell hD h e j ht
    · exact ha.trans (mem_logPrimeBox.mp (hb ht) 0).1
    · exact ha.trans (mem_logPrimeBox.mp (hb ht) 2).1
    · exact (mem_logPrimeBox.mp ht 0).2.trans_le hX
  have hFront := mem_actualPrimeFrontierTuples_iff_of_cutoff_le_cap 4
    (v4Parent h e D N) N cap 0 ((N : ℝ) ^ rho) hcap p
  have hBox := mem_actualPrimeBoxTuples_log_iff hN
    (fun _ : Fin 5 => a) (fun _ => rho) p
  constructor
  · rintro ⟨hF, ht⟩
    obtain ⟨hpord, hprime, hvalid⟩ := hFront.mp hF
    obtain ⟨hfirst, hthird⟩ := (v4Parent_first_four_iff h e D N p).mp hvalid
    refine ⟨hBox.mpr ⟨fun i => ⟨(hprime i).1, (hprime i).2.1⟩, hb ht⟩,
      ht, (logTuple_strictAnti_iff hN p (fun i => (hprime i).1)).mpr hpord, hfirst, ?_⟩
    exact (hcell ht) ▸ hthird
  · rintro ⟨hB, ht, htord, hfirst, hthird⟩
    obtain ⟨hprime, _⟩ := hBox.mp hB
    refine ⟨hFront.mpr ⟨(logTuple_strictAnti_iff hN p (fun i => (hprime i).1)).mp htord,
      ?_, (v4Parent_first_four_iff h e D N p).mpr ⟨hfirst, ?_⟩⟩, ht⟩
    · intro i
      have hx := mem_actualPrimeBoxTuples_iff.mp hB i
      exact ⟨hx.1, hx.2.1, by positivity, hx.2.2.2⟩
    · exact (hcell ht).symm ▸ hthird

/-- Six true pre-fifth affine tests; the last coordinate has no own-cube
restriction here. It enters only the two separate residual profiles. -/
def carrierForms : Fin 6 → Point5 →L[ℝ] ℝ :=
  ![ContinuousLinearMap.proj 1 - ContinuousLinearMap.proj 0,
    ContinuousLinearMap.proj 2 - ContinuousLinearMap.proj 1,
    ContinuousLinearMap.proj 3 - ContinuousLinearMap.proj 2,
    ContinuousLinearMap.proj 4 - ContinuousLinearMap.proj 3,
    ContinuousLinearMap.proj 0,
    ContinuousLinearMap.proj 0 + ContinuousLinearMap.proj 1 +
      (3 : ℝ) • ContinuousLinearMap.proj 2]

def carrierBounds (h e : ℝ) (D : ℕ) (j : Key5) : Fin 6 → ℝ :=
  ![0, 0, 0, 0, firstCut h, cellThirdCap e D j]

theorem carrierForms_ne_zero (i : Fin 6) : carrierForms i ≠ 0 := by
  intro h
  fin_cases i
  · have a := DFunLike.congr_fun h (fun j : Fin 5 => if j = 1 then (1 : ℝ) else 0)
    norm_num [carrierForms] at a
  · have a := DFunLike.congr_fun h (fun j : Fin 5 => if j = 2 then (1 : ℝ) else 0)
    norm_num [carrierForms] at a
  · have a := DFunLike.congr_fun h (fun j : Fin 5 => if j = 3 then (1 : ℝ) else 0)
    norm_num [carrierForms] at a
  · have a := DFunLike.congr_fun h (fun j : Fin 5 => if j = 4 then (1 : ℝ) else 0)
    norm_num [carrierForms] at a
  · have a := DFunLike.congr_fun h (fun _ : Fin 5 => (1 : ℝ))
    norm_num [carrierForms] at a
  · have a := DFunLike.congr_fun h (fun _ : Fin 5 => (1 : ℝ))
    norm_num [carrierForms] at a

theorem trueCarrierRegion_eq_affine (h e : ℝ) (D : ℕ) (j : Key5) :
    trueCarrierRegion h e D j =
      originalCell D j ∩ primeAffineGateRegion carrierForms (carrierBounds h e D j) := by
  ext t
  change (t ∈ originalCell D j ∧ StrictAnti t ∧ t 0 < firstCut h ∧
    thirdCube t < cellThirdCap e D j) ↔
      (t ∈ originalCell D j ∧ ∀ i : Fin 6, carrierForms i t < carrierBounds h e D j i)
  constructor
  · rintro ⟨hbox, hord, hf, h3⟩
    refine ⟨hbox, ?_⟩
    intro i
    fin_cases i
    · simpa [carrierForms, carrierBounds, sub_neg] using hord (by decide : (0 : Fin 5) < 1)
    · simpa [carrierForms, carrierBounds, sub_neg] using hord (by decide : (1 : Fin 5) < 2)
    · simpa [carrierForms, carrierBounds, sub_neg] using hord (by decide : (2 : Fin 5) < 3)
    · simpa [carrierForms, carrierBounds, sub_neg] using hord (by decide : (3 : Fin 5) < 4)
    · simpa [carrierForms, carrierBounds] using hf
    · simpa [carrierForms, carrierBounds, thirdCube] using h3
  · rintro ⟨hbox, hgate⟩
    refine ⟨hbox, ?_, ?_, ?_⟩
    · apply Fin.strictAnti_iff_succ_lt.mpr
      intro i
      fin_cases i
      · simpa [carrierForms, carrierBounds, sub_neg] using hgate 0
      · simpa [carrierForms, carrierBounds, sub_neg] using hgate 1
      · simpa [carrierForms, carrierBounds, sub_neg] using hgate 2
      · simpa [carrierForms, carrierBounds, sub_neg] using hgate 3
    · simpa [carrierForms, carrierBounds] using hgate 4
    · simpa [carrierForms, carrierBounds, thirdCube] using hgate 5

/-- Positional archive ownership on the same integer grid, without reading
prices and without collapsing duplicate raw source positions. -/
structure AlignedRow (k : ℕ) where
  lower : Fin k → ℤ
  upper : Fin k → ℤ
  mask : ℕ

def alignedOwnerIds {ι : Type*} {k : ℕ} (ids : Finset ι)
    (row : ι → AlignedRow k) (j : Fin k → ℤ) : Finset ι :=
  ids.filter (fun i => ∀ d, (row i).lower d ≤ j d ∧ j d < (row i).upper d)

theorem aligned_mem_owner_iff_on_cell {ι : Type*} {k D : ℕ} (hD : 0 < D)
    (ids : Finset ι) (row : ι → AlignedRow k) (j : Fin k → ℤ) (i : ι)
    {t : Fin k → ℝ}
    (ht : t ∈ logPrimeBox (fun d => gridLo D (j d)) (fun d => gridHi D (j d))) :
    i ∈ alignedOwnerIds ids row j ↔
      i ∈ ids ∧ t ∈ logPrimeBox (fun d => gridLo D ((row i).lower d))
        (fun d => gridLo D ((row i).upper d)) := by
  have hD' : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hk (d : Fin k) : floorKey D (t d) = j d :=
    floorKey_of_halfOpen hD (j d) (mem_logPrimeBox.mp ht d)
  rw [alignedOwnerIds, Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro ha
    refine mem_logPrimeBox.mpr ?_
    intro d
    have h := ha d
    rw [← hk d] at h
    change (row i).lower d ≤ ⌊t d * (D : ℝ)⌋ ∧
      ⌊t d * (D : ℝ)⌋ < (row i).upper d at h
    exact ⟨(div_le_iff₀ hD').mpr (Int.le_floor.mp h.1),
      (lt_div_iff₀ hD').mpr (Int.floor_lt.mp h.2)⟩
  · intro hrow d
    have he := mem_logPrimeBox.mp hrow d
    rw [← hk d]
    change (row i).lower d ≤ ⌊t d * (D : ℝ)⌋ ∧
      ⌊t d * (D : ℝ)⌋ < (row i).upper d
    exact ⟨Int.le_floor.mpr ((div_le_iff₀ hD').mp he.1),
      Int.floor_lt.mpr ((lt_div_iff₀ hD').mp he.2)⟩

def rowSlots {k : ℕ} (r : AlignedRow k) : Finset (Fin k) :=
  Finset.univ.filter (fun i => r.mask.testBit i.val = true)

def selectedConstant {k : ℕ} (D : ℕ) (e : ℝ) (j : Fin k → ℤ)
    (r : AlignedRow k) : ℝ :=
  min (tentA (∑ i ∈ rowSlots r, gridLo D (j i)))
      (tentC (∑ i ∈ rowSlots r, gridHi D (j i))) - 2 * e

def strictFullAndComplement {k : ℕ} (D : ℕ) (j : Fin k → ℤ)
    (r : AlignedRow k) (c : ℝ) : Prop :=
  let u := fun i => gridHi D (j i)
  let I := rowSlots r
  (1 / 2 : ℝ) < c ∧
  (∀ i, (∑ k' ∈ Finset.univ.filter (fun k' : Fin k => k' < i), u k') + 2 * u i < c) ∧
  (∀ i ∉ I, (∑ k' ∈ I, u k') +
     (∑ k' ∈ Finset.univ.filter (fun k' : Fin k => k' < i ∧ k' ∉ I), u k') + 2 * u i < c)

/-- Branch input is one previously matched row token. An unlicensed strict
increase fails rather than being silently reinterpreted as inheritance.
The fourth or fifth stage uses only this frozen prefix's own coordinates. -/
def actualConstantStep {k : ℕ} (D : ℕ) (e : ℝ) (j : Fin k → ℤ)
    (parent : ℝ) (owner : Option (AlignedRow k)) : Option ℝ :=
  match owner with
  | none => some parent
  | some r =>
      let proposed := selectedConstant D e j r
      if parent < proposed then
        if strictFullAndComplement D j r proposed then some proposed else none
      else some parent

theorem actualConstantStep_inherits {k : ℕ} (D : ℕ) (e : ℝ) (j : Fin k → ℤ)
    (parent : ℝ) : actualConstantStep D e j parent none = some parent := rfl

theorem actualConstantStep_mono {k : ℕ} (D : ℕ) (e : ℝ) (j : Fin k → ℤ)
    (parent current : ℝ) (owner : Option (AlignedRow k))
    (hs : actualConstantStep D e j parent owner = some current) : parent ≤ current := by
  cases owner with
  | none =>
      simp only [actualConstantStep, Option.some.injEq] at hs
      exact hs ▸ le_rfl
  | some r =>
      simp only [actualConstantStep] at hs
      split_ifs at hs with hwin hguard
      · exact (show parent < current from (Option.some.inj hs) ▸ hwin).le
      · simp at hs
      · exact (Option.some.inj hs) ▸ le_rfl

/-- Search the immutable source positions. More than one hit is a malformed
bank, not an opportunity to take an arbitrary row or silently deduplicate. -/
def lookupThenStep {ι : Type*} {k : ℕ} (ids : Finset ι) (row : ι → AlignedRow k)
    (D : ℕ) (e : ℝ) (j : Fin k → ℤ) (parent : ℝ) : Option ℝ :=
  let owners := alignedOwnerIds ids row j
  if owners = ∅ then some parent
  else if h : ∃ i, owners = {i} then
    actualConstantStep D e j parent (some (row (Classical.choose h)))
  else none

theorem lookupThenStep_of_empty {ι : Type*} {k : ℕ}
    (ids : Finset ι) (row : ι → AlignedRow k) (D : ℕ) (e : ℝ)
    (j : Fin k → ℤ) (parent : ℝ) (h : alignedOwnerIds ids row j = ∅) :
    lookupThenStep ids row D e j parent = some parent := by
  simp [lookupThenStep, h]

theorem lookupThenStep_of_singleton {ι : Type*} {k : ℕ}
    (ids : Finset ι) (row : ι → AlignedRow k) (D : ℕ) (e : ℝ)
    (j : Fin k → ℤ) (parent : ℝ) (i : ι) (h : alignedOwnerIds ids row j = {i}) :
    lookupThenStep ids row D e j parent =
      actualConstantStep D e j parent (some (row i)) := by
  have hx : ∃ r : ι, ({i} : Finset ι) = {r} := ⟨i, rfl⟩
  have hi : Classical.choose hx = i := (Finset.singleton_inj.mp (Classical.choose_spec hx)).symm
  simp only [lookupThenStep, h, Finset.singleton_ne_empty, if_false, dif_pos hx, hi]

/-- One read of the actual fourth cap; old and merged readouts consume the
same value, not a reconstructed historical fourth exponent. Positions
in idsOld/idsAdded are the tagged original old/coarse/fine positions. -/
def actualBothFifthCaps {ι₄ ι₅ : Type*}
    (ids4 : Finset ι₄) (row4 : ι₄ → AlignedRow 4)
    (idsOld idsAdded : Finset ι₅) (row5 : ι₅ → AlignedRow 5)
    (D : ℕ) (e : ℝ) (j : Key5) : Option (ℝ × ℝ × ℝ) := do
  let c4 ← lookupThenStep ids4 row4 D e (fun i => j i.castSucc) (cellThirdCap e D j)
  let cOld ← lookupThenStep idsOld row5 D e j c4
  let cUnion ← lookupThenStep (idsOld ∪ idsAdded) row5 D e j c4
  pure (c4, cOld, cUnion)

end
end ImbalancedChen.F027V4ActualFifthCarrier

#print axioms ImbalancedChen.F027V4ActualFifthCarrier.frontier_iff_prime_box_in_true_cell
#print axioms ImbalancedChen.F027V4ActualFifthCarrier.carrierForms_ne_zero
#print axioms ImbalancedChen.F027V4ActualFifthCarrier.trueCarrierRegion_eq_affine
#print axioms ImbalancedChen.F027V4ActualFifthCarrier.aligned_mem_owner_iff_on_cell
#print axioms ImbalancedChen.F027V4ActualFifthCarrier.actualConstantStep_mono
#print axioms ImbalancedChen.F027V4ActualFifthCarrier.originalCell_eq_logPrimeMeshCell
#print axioms ImbalancedChen.F027V4ActualFifthCarrier.lookupThenStep_of_singleton

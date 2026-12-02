import ImbalancedChen.P2OriginalCompactQ80Arithmetic

/-!
F031 candidate: exact upper projection of the original Q80 leaf interpreter.

The node reader and two logarithmic widths are shared by the caller. The six
WithReader operations below are the existing WithTable operation trees with
the array lookup replaced by a total reader. Rational interval constructors
and four-corner products use the already proved integer source identities.
This file does not certify any finite batch or assert the compact endpoint.

The finite checker accepts only the original enclose upper <= supplied upper.
No lower endpoint, historical priority queue, serial, or new analytic estimate
is involved. All original early returns, Jensen choices, and rounding remain.
-/
namespace ImbalancedChen.P2OriginalCompactQ80LeafUpperCertificate

open Certificates.P2HistoricQ80DefectLookup
open Certificates.P2HistoricI80DivisionSoundness
open P2OriginalCompactQ80EncloserSourceOnly

abbrev Width := ℤ → ℤ → I80
abbrev Reader := ℕ → Node

/-- The original rational constructor, with its floor and ceiling expressed
as integer divisions. This is not a new rounding convention. -/
def pointI (q : ℚ) : I80 :=
  ⟨q.num * scale / (q.den : ℤ), up (q.num * scale) (q.den : ℤ)⟩

theorem pointI_eq (q : ℚ) : pointI q = I80.point q :=
  (P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source q).symm

/-- The same four signed corner products and one original round. -/
def mulI (x y : I80) : I80 :=
  ⟨min (min (x.lo*y.lo) (x.lo*y.hi)) (min (x.hi*y.lo) (x.hi*y.hi)) / scale,
    up (max (max (x.lo*y.lo) (x.lo*y.hi)) (max (x.hi*y.lo) (x.hi*y.hi))) scale⟩

theorem mulI_eq (x y : I80) : mulI x y = x.mul y :=
  (P2OriginalCompactQ80ArithmeticSourceOnly.mul_source x y).symm

/- Only the node reader changes; all original integer operations remain. -/
namespace WithReader

def sourceNumerator (reader : Reader) (a b : ℤ) : I80 :=
  let q := ((a*(16384 : ℤ))/b).toNat
  let r := (a*(16384 : ℤ)) % b
  if r = 0 then ⟨(reader q).ll,(reader q).lh⟩ else
    ⟨((reader q).ll*(b-r)+(reader (q+1)).ll*r)/b,
      up ((reader q).lh*(b-r)+(reader (q+1)).lh*r) b+
        up scale (8*(16384 : ℤ)^2)⟩

def point (reader : Reader) (a b : ℤ) : I80 :=
  if a ≤ 2*b then ⟨0,0⟩ else
  if a > 12*b then
    ⟨(reader (12*16384)).ll/12,up (reader (12*16384)).hh 12⟩ else
  let p := sourceNumerator reader a b
  ⟨p.lo*b/a,up (p.hi*b) a⟩

def dInteger (reader : Reader) (s : ℕ) : ℤ :=
  up ((reader (s * 16384)).hh - (reader (s * 16384)).ll) (s : ℤ)

def decayTerm (reader : Reader) (a b : ℤ) (s : ℕ) : ℤ :=
  up (dInteger reader s * (s : ℤ) * (s : ℤ) * b * b) (a * a)

def dUpper (reader : Reader) (a b : ℤ) : ℤ :=
  minimum ((decayIndices a b).map (decayTerm reader a b))

def upperBeforeJensen (reader : Reader) (box : RawBox) : ℤ :=
  let cap := phiRange box
  let nhi := thetaInteger-box.1 0-box.1 1-box.1 2
  let olo := cap.lo-box.2 0-box.2 1-box.2 2
  let dh := max 0 ((point reader nhi (box.1 2)).hi-(point reader olo (box.2 2)).lo)
  let sa := max (2*box.2 2) olo
  let paired := max 0 ((point reader (sa*box.1 2+(thetaInteger-cap.lo)*box.2 2)
    (box.2 2*box.1 2)).hi-(point reader sa (box.2 2)).lo)
  let dh := min dh paired
  let dh := if 3*box.2 2 ≤ olo then min dh (dUpper reader olo (box.2 2)) else dh
  if 4*box.2 2 ≤ olo then min dh
    (up (dUpper reader (olo-box.2 2) (box.2 2)*(thetaInteger-cap.lo)*box.2 2)
      (box.1 2*olo))
  else dh

theorem sourceNumerator_eq (reader : Reader) (h : reader = sourceTable) :
    sourceNumerator reader = P2OriginalCompactQ80EncloserSourceOnly.sourceNumerator := by
  funext a b
  simp only [sourceNumerator, P2OriginalCompactQ80EncloserSourceOnly.sourceNumerator, h]

theorem point_eq (reader : Reader) (h : reader = sourceTable) :
    point reader = P2OriginalCompactQ80EncloserSourceOnly.point := by
  subst reader
  rfl

theorem dInteger_eq (reader : Reader) (h : reader = sourceTable) :
    dInteger reader = P2OriginalCompactQ80EncloserSourceOnly.dInteger := by
  funext s
  simp only [dInteger, P2OriginalCompactQ80EncloserSourceOnly.dInteger, h]

theorem decayTerm_eq (reader : Reader) (h : reader = sourceTable) :
    decayTerm reader = P2OriginalCompactQ80EncloserSourceOnly.decayTerm := by
  funext a b s
  simp only [decayTerm, P2OriginalCompactQ80EncloserSourceOnly.decayTerm, dInteger_eq reader h]

theorem dUpper_eq (reader : Reader) (h : reader = sourceTable) :
    dUpper reader = P2OriginalCompactQ80EncloserSourceOnly.dUpper := by
  funext a b
  simp only [dUpper, P2OriginalCompactQ80EncloserSourceOnly.dUpper, decayTerm_eq reader h]

theorem upperBeforeJensen_eq (reader : Reader) (h : reader = sourceTable) :
    upperBeforeJensen reader = P2OriginalCompactQ80EncloserSourceOnly.upperBeforeJensen := by
  funext box
  simp only [upperBeforeJensen, P2OriginalCompactQ80EncloserSourceOnly.upperBeforeJensen,
    point_eq reader h, dUpper_eq reader h]

end WithReader

namespace WithWidth

def xMean (width : Width) (box : RawBox) : I80 := historicalDiv
  (pointI ((box.2 0-box.1 0 : ℤ) : ℚ)) (width (box.1 0) (box.2 0))

def yMean (width : Width) (box : RawBox) : I80 := historicalDiv
  (pointI ((box.2 1-box.1 1 : ℤ) : ℚ)) (width (box.1 1) (box.2 1))

def invZMean (box : RawBox) : I80 := pointI
  (((box.1 2+box.2 2 : ℤ) : ℚ) / ((2*box.1 2*box.2 2 : ℤ) : ℚ))

def newMean (width : Width) (box : RawBox) : I80 :=
  let base := ((pointI (thetaInteger : ℚ)).sub (xMean width box)).sub (yMean width box)
  (mulI base (invZMean box)).sub (pointI 1)

def maxMean (width : Width) (box : RawBox) : I80 :=
  let lx := width (box.1 0) (box.2 0)
  let numerator := ((mulI (pointI (box.2 0 : ℚ)) lx).sub
    (pointI (box.2 0 : ℚ))).add (pointI (box.1 0 : ℚ))
  historicalDiv (mulI (pointI 2) numerator) (mulI lx lx)

def oldMean (width : Width) (box : RawBox)
    (p : P2OriginalCompactQ80EncloserSourceOnly.Plane) : I80 :=
  if aboveSymmetric box then
    let base := (((pointI (((57*denominator : ℤ) : ℚ)/64)).sub
      (xMean width box)).sub (yMean width box)).sub
        (mulI (pointI (3/2)) (maxMean width box))
    (mulI base (invZMean box)).sub (pointI 1)
  else
    let base := ((pointI (((p.a*denominator : ℤ) : ℚ)/(p.e : ℚ))).add
      (mulI (pointI (((p.b-p.e : ℤ) : ℚ)/(p.e : ℚ))) (xMean width box))).add
      (mulI (pointI (((p.c-p.e : ℤ) : ℚ)/(p.e : ℚ))) (yMean width box))
    (mulI base (invZMean box)).add (pointI (((p.d-p.e : ℤ) : ℚ)/(p.e : ℚ)))

def chordWeight (width : Width) (box : RawBox)
    (p : P2OriginalCompactQ80EncloserSourceOnly.Plane) : I80 :=
  let w := historicalDiv ((oldMean width box p).sub (pointI (oldLow box p)))
    (pointI (oldHigh box p - oldLow box p))
  ⟨max 0 w.lo, min scale w.hi⟩

def chordLower (reader : Reader) (width : Width) (box : RawBox)
    (p : P2OriginalCompactQ80EncloserSourceOnly.Plane) : ℤ :=
  let lo := oldLow box p
  let hi := oldHigh box p
  let fl := (WithReader.point
    reader lo.num (lo.den : ℤ)).lo
  let fh := (WithReader.point
    reader hi.num (hi.den : ℤ)).lo
  if lo = hi then fl else
    ((I80.raw fl).add (mulI (chordWeight width box p) (I80.raw (fh-fl)))).lo

def jensenDifferenceUpper (reader : Reader) (width : Width) (box : RawBox) : Option ℤ := do
  let p ← affineCapLower box
  if jensenEligible box p then
    let nh := (WithReader.point
      reader (newMean width box).hi scale).hi
    if oldHigh box p ≤ 2 then some nh
    else some (max 0 (nh - chordLower reader width box p))
  else none

def upperDifference (reader : Reader) (width : Width) (box : RawBox) : ℤ :=
  let dh := WithReader.upperBeforeJensen reader box
  if inside box then
    match jensenDifferenceUpper reader width box with
    | none => dh
    | some j => min dh j
  else dh

/-- Only the upper projection of densityMass is needed. Both products and
both ceilings retain the source operand order. -/
def densityMassHi (width : Width) (box : RawBox) : ℤ :=
  let a := width (box.1 0) (box.2 0)
  let b := width (box.1 1) (box.2 1)
  let hi := up (a.hi*b.hi) scale
  let n := 4*denominator*(box.2 2-box.1 2)
  let d := box.1 2*box.2 2
  up (hi*n) d

def chargedMassHi (width : Width) (box : RawBox) : ℤ :=
  let m := densityMassHi width box
  if symmetricHalf box then up m 2 else m

/-- Original upper projection, including all three early zero returns. -/
def upper (reader : Reader) (width : Width) (box : RawBox) : ℤ :=
  if outside box then 0 else
  if thetaInteger ≤ (phiRange box).lo then 0 else
  if WithReader.upperBeforeJensen reader box = 0 then 0 else
    up (upperDifference reader width box * chargedMassHi width box) scale

theorem xMean_eq (width : Width) (hwidth : width = logarithmicWidth) :
    xMean width = P2OriginalCompactQ80EncloserSourceOnly.xMean := by
  funext box
  simp only [xMean, P2OriginalCompactQ80EncloserSourceOnly.xMean, hwidth, pointI_eq]

theorem yMean_eq (width : Width) (hwidth : width = logarithmicWidth) :
    yMean width = P2OriginalCompactQ80EncloserSourceOnly.yMean := by
  funext box
  simp only [yMean, P2OriginalCompactQ80EncloserSourceOnly.yMean, hwidth, pointI_eq]

theorem invZMean_eq : invZMean = P2OriginalCompactQ80EncloserSourceOnly.invZMean := by
  funext box
  exact pointI_eq _

theorem newMean_eq (width : Width) (hwidth : width = logarithmicWidth) :
    newMean width = P2OriginalCompactQ80EncloserSourceOnly.newMean := by
  funext box
  simp only [newMean, P2OriginalCompactQ80EncloserSourceOnly.newMean,
    xMean_eq width hwidth, yMean_eq width hwidth, invZMean_eq, pointI_eq, mulI_eq]

theorem maxMean_eq (width : Width) (hwidth : width = logarithmicWidth) :
    maxMean width = P2OriginalCompactQ80EncloserSourceOnly.maxMean := by
  funext box
  simp only [maxMean, P2OriginalCompactQ80EncloserSourceOnly.maxMean,
    hwidth, pointI_eq, mulI_eq]

theorem oldMean_eq (width : Width) (hwidth : width = logarithmicWidth) :
    oldMean width = P2OriginalCompactQ80EncloserSourceOnly.oldMean := by
  funext box p
  simp only [oldMean, P2OriginalCompactQ80EncloserSourceOnly.oldMean,
    xMean_eq width hwidth, yMean_eq width hwidth, invZMean_eq,
    maxMean_eq width hwidth, pointI_eq, mulI_eq]

theorem chordWeight_eq (width : Width) (hwidth : width = logarithmicWidth) :
    chordWeight width = P2OriginalCompactQ80EncloserSourceOnly.chordWeight := by
  funext box p
  simp only [chordWeight, P2OriginalCompactQ80EncloserSourceOnly.chordWeight,
    oldMean_eq width hwidth, pointI_eq]

theorem chordLower_eq (reader : Reader) (width : Width)
    (hreader : reader = sourceTable)
    (hwidth : width = logarithmicWidth) :
    chordLower reader width = P2OriginalCompactQ80EncloserSourceOnly.chordLower := by
  funext box p
  simp only [chordLower, P2OriginalCompactQ80EncloserSourceOnly.chordLower,
    WithReader.point_eq reader hreader,
    chordWeight_eq width hwidth, mulI_eq]

theorem jensenDifferenceUpper_eq (reader : Reader) (width : Width)
    (hreader : reader = sourceTable)
    (hwidth : width = logarithmicWidth) :
    jensenDifferenceUpper reader width =
      P2OriginalCompactQ80EncloserSourceOnly.jensenDifferenceUpper := by
  funext box
  simp only [jensenDifferenceUpper,
    P2OriginalCompactQ80EncloserSourceOnly.jensenDifferenceUpper,
    WithReader.point_eq reader hreader,
    newMean_eq width hwidth, chordLower_eq reader width hreader hwidth]

theorem upperDifference_eq (reader : Reader) (width : Width)
    (hreader : reader = sourceTable)
    (hwidth : width = logarithmicWidth) :
    upperDifference reader width = P2OriginalCompactQ80EncloserSourceOnly.upperDifference := by
  funext box
  simp only [upperDifference, P2OriginalCompactQ80EncloserSourceOnly.upperDifference,
    WithReader.upperBeforeJensen_eq reader hreader,
    jensenDifferenceUpper_eq reader width hreader hwidth]
  rfl

theorem densityMassHi_eq (width : Width) (hwidth : width = logarithmicWidth) (box : RawBox) :
    densityMassHi width box = (densityMass box).hi := by
  simp only [densityMassHi, densityMass, hwidth]

theorem chargedMassHi_eq (width : Width) (hwidth : width = logarithmicWidth) (box : RawBox) :
    chargedMassHi width box = (chargedMass box).hi := by
  by_cases hs : symmetricHalf box <;>
    simp only [chargedMassHi, chargedMass, densityMassHi_eq width hwidth, hs,
      if_true, if_false]

/-- Exact global refinement. The hypotheses only bind two computational
readers to their original functions; neither assumes any leaf bound. -/
theorem upper_eq (reader : Reader) (width : Width)
    (hreader : reader = sourceTable)
    (hwidth : width = logarithmicWidth) (box : RawBox) :
    upper reader width box = (enclose box).upper := by
  by_cases ho : outside box
  · simp only [upper, enclose, enclosureResult, ho, if_true]
  · by_cases hc : thetaInteger ≤ (phiRange box).lo
    · simp only [upper, enclose, enclosureResult, ho, hc, if_true, if_false]
    · by_cases hz : P2OriginalCompactQ80EncloserSourceOnly.upperBeforeJensen box = 0
      · simp only [upper, enclose, enclosureResult,
          WithReader.upperBeforeJensen_eq reader hreader,
          ho, hc, hz, if_true, if_false]
      · simp only [upper, enclose, enclosureResult,
          WithReader.upperBeforeJensen_eq reader hreader,
          upperDifference_eq reader width hreader hwidth,
          chargedMassHi_eq width hwidth, ho, hc, hz, if_false]

end WithWidth

/-- The candidate integer is checked as an upper payment, not accepted as
the exact value of the source interpreter. -/
def upperBatchCheck (runUpper : RawBox → ℤ) (rows : List (RawBox × ℤ)) : Bool :=
  rows.all (fun row => decide (runUpper row.1 ≤ row.2))

theorem upperBatchCheck_sound
    (runUpper : RawBox → ℤ) (rows : List (RawBox × ℤ))
    (hrefine : ∀ box, runUpper box = (enclose box).upper)
    (hcheck : upperBatchCheck runUpper rows = true) :
    ∀ row ∈ rows, (enclose row.1).upper ≤ row.2 := by
  intro row hrow
  have hall : rows.all
      (fun row : RawBox × ℤ => decide (runUpper row.1 ≤ row.2)) = true := hcheck
  have hupper : runUpper row.1 ≤ row.2 :=
    of_decide_eq_true (List.all_eq_true.mp hall row hrow)
  simpa only [hrefine row.1] using hupper

/-- Compose once with the two concrete, separately accepted caches. -/
theorem checked_batch (reader : Reader) (width : Width)
    (hreader : reader = sourceTable)
    (hwidth : width = logarithmicWidth)
    (rows : List (RawBox × ℤ))
    (hcheck : upperBatchCheck (WithWidth.upper reader width) rows = true) :
    ∀ row ∈ rows, (enclose row.1).upper ≤ row.2 :=
  upperBatchCheck_sound (WithWidth.upper reader width) rows
    (WithWidth.upper_eq reader width hreader hwidth) hcheck

end ImbalancedChen.P2OriginalCompactQ80LeafUpperCertificate

#print axioms ImbalancedChen.P2OriginalCompactQ80LeafUpperCertificate.WithWidth.upper_eq
#print axioms ImbalancedChen.P2OriginalCompactQ80LeafUpperCertificate.checked_batch

import ImbalancedChen.P2OriginalCompactQ80NodeBlocks0000To0003
import ImbalancedChen.P2OriginalCompactQ80Arithmetic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-!
Finite F031 arithmetic candidate for one actual terminal leaf in the immutable
full-2000000 export. All indices in the following data locators are zero-based:
terminal record 148088; root 12; preorder leaf 1932451; preorder bit 3864901.
Root-to-leaf path: RRLLRLLRRLLRRLRRLLLLRRR.

The stored source enclosure is (0, 11795059250834190), of kind boundary.
The locators describe the Python candidate data. The declarations below target
only exact source Q80 arithmetic for this displayed box; they assert neither
checked full-forest coverage nor the compact integral endpoint. Every source
node is supplied by an already certified recurrence block.
-/
namespace ImbalancedChen.P2OriginalCompactQ80FinalLeaf1932451

open P2OriginalCompactQ80EncloserSourceOnly
open P2OriginalCompactQ80NodeBlockCertificate
open P2OriginalCompactQ80CertifiedNodes
open Certificates.P2HistoricQ80DefectLookup

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def box : RawBox :=
  (![155109949440, 122825932800, 67696066560],
   ![155835432960, 123188674560, 67947724800])

theorem sourceTable_32900_probe : sourceTable 32900 =
    ⟨9700854982468897554464, 9700854988516211507408,
      1208925819614629174706176, 1208925819614629174706176⟩ :=
  rows_sourceTable_at 32769 b0000 b0000_sound 131 _ (by decide) (by rfl)

theorem sourceTable_32901_probe : sourceTable 32901 =
    ⟨9774050018945503785411, 9774050025038630722847,
      1208925819614629174706176, 1208925819614629174706176⟩ :=
  rows_sourceTable_at 32769 b0000 b0000_sound 132 _ (by decide) (by rfl)

theorem sourceTable_33098_probe : sourceTable 33098 =
    ⟨24107724986725120370340, 24107725001843405252700,
      1208925819614629174706176, 1208925819614629174706176⟩ :=
  rows_sourceTable_at 33025 b0001 b0001_sound 73 _ (by decide) (by rfl)

theorem sourceTable_33099_probe : sourceTable 33099 =
    ⟨24180052954653009493964, 24180052969817107360816,
      1208925819614629174706176, 1208925819614629174706176⟩ :=
  rows_sourceTable_at 33025 b0001 b0001_sound 74 _ (by decide) (by rfl)

private theorem interpolatedPoint
    (a b : ℤ) (q : ℕ) (r : ℤ) (left right : Node)
    (h2 : 2*b < a) (h12 : a ≤ 12*b)
    (hq : ((a*16384)/b).toNat = q)
    (hr : (a*16384)%b = r) (hr0 : r ≠ 0)
    (hl : sourceTable q = left) (hu : sourceTable (q+1) = right) :
    point a b =
      ⟨((left.ll*(b-r)+right.ll*r)/b)*b/a,
        up ((up (left.lh*(b-r)+right.lh*r) b +
          up scale (8*(16384 : ℤ)^2))*b) a⟩ := by
  simp only [point, if_neg (not_le.mpr h2),
    if_neg (not_lt.mpr h12), sourceNumerator, hq, hr,
    if_neg hr0, hl, hu]

theorem newPoint_exact : point 135941259264 67696066560 =
    ⟨4863679861854091971949, 4863680145224069379202⟩ := by
  exact (interpolatedPoint 135941259264 67696066560 32900 61001957376 _ _
    (by decide) (by decide) (by decide) (by decide) (by decide)
    sourceTable_32900_probe sourceTable_32901_probe).trans (by rfl)

theorem pairedPoint_exact :
    point 9292339398487257907200 4599793700661362688000 =
      ⟨11946909109687186623265, 11946909395844759955253⟩ := by
  exact (interpolatedPoint 9292339398487257907200 4599793700661362688000
    33098 1716800325451304140800 _ _
    (by decide) (by decide) (by decide) (by decide) (by decide)
    sourceTable_33098_probe sourceTable_33099_probe).trans (by rfl)

theorem oldPoint_exact : point 133236326400 67947724800 = ⟨0,0⟩ := by rfl
theorem pairedOldPoint_exact : point 135895449600 67947724800 = ⟨0,0⟩ := by rfl

theorem phiRange_exact : phiRange box = ⟨480208158720,480570900480⟩ := by rfl

attribute [local irreducible] sourceTable point

theorem upperBeforeJensen_exact :
    upperBeforeJensen box = 4863680145224069379202 := by
  have hx0 : box.1 0 = 155109949440 := rfl
  have hy0 : box.1 1 = 122825932800 := rfl
  have hz0 : box.1 2 = 67696066560 := rfl
  have hx1 : box.2 0 = 155835432960 := rfl
  have hy1 : box.2 1 = 123188674560 := rfl
  have hz1 : box.2 2 = 67947724800 := rfl
  norm_num only [upperBeforeJensen, phiRange_exact, hx0, hy0, hz0,
    hx1, hy1, hz1, thetaInteger, newPoint_exact, pairedPoint_exact,
    oldPoint_exact, pairedOldPoint_exact, min_def, max_def, ite_true, ite_false]

private theorem rationalPoint (a b : ℤ) (hb : 0 < b)
    (hc : Nat.Coprime a.natAbs b.natAbs) :
    I80.point ((a : ℚ)/b) = ⟨a*scale/b,up (a*scale) b⟩ := by
  rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,
    Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc]

theorem logX_exact : logarithmicWidth 155109949440 155835432960 =
    ⟨5641230905041950429094,5641230905041950429161⟩ := by
  change logI (155835432960 / 155109949440 : ℚ) = _
  have hp := rationalPoint 79262 78893 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (155835432960 / 155109949440 : ℚ) = 79262/78893 by norm_num,
    logI, hp]
  rfl

theorem logY_exact : logarithmicWidth 122825932800 123188674560 =
    ⟨3565058205440454762132,3565058205440454762197⟩ := by
  change logI (123188674560 / 122825932800 : ℚ) = _
  have hp := rationalPoint 125314 124945 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (123188674560 / 122825932800 : ℚ) = 125314/124945 by norm_num,
    logI, hp]
  rfl

theorem densityMass_exact : densityMass box =
    ⟨2931802924215714233,2931802924215714235⟩ := by
  unfold densityMass
  change
    (⟨(logarithmicWidth 155109949440 155835432960).lo *
        (logarithmicWidth 122825932800 123188674560).lo / scale *
        (4*denominator*(67947724800-67696066560)) /
        (67696066560*67947724800),
      up ((up ((logarithmicWidth 155109949440 155835432960).hi *
        (logarithmicWidth 122825932800 123188674560).hi) scale) *
        (4*denominator*(67947724800-67696066560)))
        (67696066560*67947724800)⟩ : I80) = _
  rw [logX_exact, logY_exact]
  rfl

theorem enclose_exact : enclose box = ⟨0,11795059250834190⟩ := by
  have hOut : ¬ outside box := by decide
  have hCap : ¬ thetaInteger ≤ (phiRange box).lo := by
    rw [phiRange_exact]
    decide
  have hInside : ¬ inside box := by decide
  have hSymmetric : ¬ symmetricHalf box := by decide
  have hl : lowerDifference box = 0 := by
    simp only [lowerDifference, hInside, ite_false, false_and]
  have hu : upperDifference box = 4863680145224069379202 := by
    simpa only [upperDifference, if_neg hInside] using upperBeforeJensen_exact
  have hm : chargedMass box =
      ⟨2931802924215714233,2931802924215714235⟩ := by
    simpa only [chargedMass, if_neg hSymmetric] using densityMass_exact
  rw [enclose, enclosureResult, if_neg hOut, if_neg hCap,
    upperBeforeJensen_exact, if_neg (by decide : (4863680145224069379202 : ℤ) ≠ 0)]
  rw [hl, hu, hm]
  rfl

theorem upper_exact : (enclose box).upper = 11795059250834190 := by
  rw [enclose_exact]

#print axioms sourceTable_32900_probe
#print axioms newPoint_exact
#print axioms densityMass_exact
#print axioms enclose_exact

end ImbalancedChen.P2OriginalCompactQ80FinalLeaf1932451

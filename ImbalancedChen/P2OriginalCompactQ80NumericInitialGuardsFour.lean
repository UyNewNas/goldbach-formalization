import ImbalancedChen.P2OriginalCompactQ80NumericInitialGuards
import ImbalancedChen.P2OriginalCompactQ80NodeBlocks0124To0127

/-! Remaining two original mesh-knot point guards and dInteger 4. -/
namespace ImbalancedChen.P2OriginalCompactQ80NumericInitialGuards

open P2OriginalCompactQ80EncloserSourceOnly
open P2OriginalCompactQ80CertifiedNodes
open Certificates.P2HistoricQ80DefectLookup
open Certificates.P2HistoricI80DivisionSoundness

private theorem exact_grid_point (a b : ℤ) (v : Node)
    (h2 : 2*b<a) (h12 : a≤12*b) (hr : (a*16384)%b=0)
    (ht : sourceTable ((a*16384/b).toNat)=v) :
    P2OriginalCompactQ80EncloserSourceOnly.point a b =
      ⟨v.ll*b/a,up (v.lh*b) a⟩ := by
  simp only [P2OriginalCompactQ80EncloserSourceOnly.point,if_neg (not_le.mpr h2),
    if_neg (not_lt.mpr h12),sourceNumerator,if_pos hr,ht]

theorem point_seven_halves_exact :
    P2OriginalCompactQ80EncloserSourceOnly.point 7 2 = ⟨316493578064458114385522,316493578386143802064207⟩ := by
  have hv : sourceTable ((7*16384/(2 : ℤ)).toNat) = ⟨1107727523225603400349330,1107727524351503307224724,1265274207010961207236688,1265274207238928089114555⟩ := by
    rw [show ((7*16384/(2 : ℤ)).toNat) = 57344 by decide]
    exact sourceTable_57344
  exact (exact_grid_point 7 2 _ (by decide) (by decide) (by decide) hv).trans (by rfl)

set_option maxRecDepth 12000 in
theorem point_seven_halves_guard :
    (let s : ℚ := 7/2
     let p := P2OriginalCompactQ80EncloserSourceOnly.point s.num (s.den : ℤ)
     let q := historicalDiv (logI (s-1)) (I80.point s)
     decide (p.lo≤q.lo ∧ q.lo≤q.hi ∧ q.hi≤p.hi)) = true := by
  have hn : (7/2 : ℚ).num = 7 :=
    Rat.num_div_eq_of_coprime (a := 7) (b := 2) (by decide) (by decide)
  have hd : ((7/2 : ℚ).den : ℤ) = 2 :=
    Rat.den_div_eq_of_coprime (a := 7) (b := 2) (by decide) (by decide)
  simp only [hn,hd,point_seven_halves_exact]
  have hp : I80.point (7/2 : ℚ) = ⟨(7 : ℤ)*scale/2, up (7*scale) 2⟩ := by
    rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,hn,hd]
  have hl : I80.point (5/2 : ℚ) = ⟨(5 : ℤ)*scale/2, up (5*scale) 2⟩ := by
    rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source]
    have hnum : (5/2 : ℚ).num = 5 :=
      Rat.num_div_eq_of_coprime (a := 5) (b := 2) (by decide) (by decide)
    have hden : ((5/2 : ℚ).den : ℤ) = 2 :=
      Rat.den_div_eq_of_coprime (a := 5) (b := 2) (by decide) (by decide)
    rw [hnum,hden]
  rw [show (7/2 : ℚ)-1 = 5/2 by norm_num, logI,hl,hp]
  rfl

theorem point_four_exact :
    P2OriginalCompactQ80EncloserSourceOnly.point 4 1 = ⟨332035190087299547150075,332035190462599516108540⟩ := by
  have hv : sourceTable ((4*16384/(1 : ℤ)).toNat) = ⟨1328140760349198188600301,1328140761850398064434159,1386904696948368603862623,1386904697465584340742596⟩ := by
    rw [show ((4*16384/(1 : ℤ)).toNat) = 65536 by decide]
    exact sourceTable_65536
  exact (exact_grid_point 4 1 _ (by decide) (by decide) (by decide) hv).trans (by rfl)

set_option maxRecDepth 12000 in
theorem point_four_guard :
    (let s : ℚ := 4/1
     let p := P2OriginalCompactQ80EncloserSourceOnly.point s.num (s.den : ℤ)
     let q := historicalDiv (logI (s-1)) (I80.point s)
     decide (p.lo≤q.lo ∧ q.lo≤q.hi ∧ q.hi≤p.hi)) = true := by
  have hn : (4/1 : ℚ).num = 4 :=
    Rat.num_div_eq_of_coprime (a := 4) (b := 1) (by decide) (by decide)
  have hd : ((4/1 : ℚ).den : ℤ) = 1 :=
    Rat.den_div_eq_of_coprime (a := 4) (b := 1) (by decide) (by decide)
  simp only [hn,hd,point_four_exact]
  have hp : I80.point (4/1 : ℚ) = ⟨(4 : ℤ)*scale/1, up (4*scale) 1⟩ := by
    rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,hn,hd]
  have hl : I80.point (3/1 : ℚ) = ⟨(3 : ℤ)*scale/1, up (3*scale) 1⟩ := by
    rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source]
    have hnum : (3/1 : ℚ).num = 3 :=
      Rat.num_div_eq_of_coprime (a := 3) (b := 1) (by decide) (by decide)
    have hden : ((3/1 : ℚ).den : ℤ) = 1 :=
      Rat.den_div_eq_of_coprime (a := 3) (b := 1) (by decide) (by decide)
    rw [hnum,hden]
  rw [show (4/1 : ℚ)-1 = 3/1 by norm_num, logI,hl,hp]
  rfl

theorem dInteger_four_exact :
    dInteger 4 = 14690984279096538035574 := by
  rw [dInteger,show (4*16384 : ℕ)=65536 by decide,sourceTable_65536]
  rfl

theorem dInteger_four_positive : 0 < dInteger 4 := by
  rw [dInteger_four_exact]
  decide

end ImbalancedChen.P2OriginalCompactQ80NumericInitialGuards

import ImbalancedChen.P2OriginalCompactQ80NodeBlocks0060To0063
import ImbalancedChen.P2OriginalCompactQ80Arithmetic

/-! Actual initial source-table guards needed by F031. The two point
queries are at exact mesh knots, and dInteger 3 uses the original
certified node. These facts are part of, not the whole of, tableAssertions. -/
namespace ImbalancedChen.P2OriginalCompactQ80NumericInitialGuards

open P2OriginalCompactQ80EncloserSourceOnly
open P2OriginalCompactQ80CertifiedNodes
open Certificates.P2HistoricQ80DefectLookup
open Certificates.P2HistoricI80DivisionSoundness

private theorem rationalPoint (a b : ℤ) (hb : 0 < b)
    (hc : Nat.Coprime a.natAbs b.natAbs) :
    I80.point ((a : ℚ)/b) = ⟨a*scale/b,up (a*scale) b⟩ := by
  rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,
    Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc]

private theorem exact_grid_point (a b : ℤ) (v : Node)
    (h2 : 2*b<a) (h12 : a≤12*b) (hr : (a*16384)%b=0)
    (ht : sourceTable ((a*16384/b).toNat)=v) :
    P2OriginalCompactQ80EncloserSourceOnly.point a b =
      ⟨v.ll*b/a,up (v.lh*b) a⟩ := by
  simp only [P2OriginalCompactQ80EncloserSourceOnly.point,if_neg (not_le.mpr h2),
    if_neg (not_lt.mpr h12),sourceNumerator,if_pos hr,ht]

theorem point_five_halves_exact :
    P2OriginalCompactQ80EncloserSourceOnly.point 5 2 = ⟨196070895191198745808039,196070895341318733391426⟩ := by
  have hv : sourceTable ((5*16384/(2 : ℤ)).toNat) = ⟨490177237977996864520099,490177238353296833478563,1208925819614629174706176,1208925819614629174706176⟩ := by
    rw [show ((5*16384/(2 : ℤ)).toNat) = 40960 by decide]
    exact sourceTable_40960
  exact (exact_grid_point 5 2 _ (by decide) (by decide) (by decide) hv).trans (by rfl)

set_option maxRecDepth 12000 in
theorem point_five_halves_guard :
    (let s : ℚ := 5/2
     let p := P2OriginalCompactQ80EncloserSourceOnly.point s.num (s.den : ℤ)
     let q := historicalDiv (logI (s-1)) (I80.point s)
     decide (p.lo≤q.lo ∧ q.lo≤q.hi ∧ q.hi≤p.hi)) = true := by
  have hn : (5/2 : ℚ).num = 5 :=
    Rat.num_div_eq_of_coprime (a := 5) (b := 2) (by decide) (by decide)
  have hd : ((5/2 : ℚ).den : ℤ) = 2 :=
    Rat.den_div_eq_of_coprime (a := 5) (b := 2) (by decide) (by decide)
  simp only [hn,hd,point_five_halves_exact]
  have hp : I80.point (5/2 : ℚ) = ⟨(5 : ℤ)*scale/2, up (5*scale) 2⟩ := by
    rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,hn,hd]
  have hl : I80.point (3/2 : ℚ) = ⟨(3 : ℤ)*scale/2, up (3*scale) 2⟩ := by
    rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source]
    have hnum : (3/2 : ℚ).num = 3 :=
      Rat.num_div_eq_of_coprime (a := 3) (b := 2) (by decide) (by decide)
    have hden : ((3/2 : ℚ).den : ℤ) = 2 :=
      Rat.den_div_eq_of_coprime (a := 3) (b := 2) (by decide) (by decide)
    rw [hnum,hden]
  rw [show (5/2 : ℚ)-1 = 3/2 by norm_num, logI,hl,hp]
  rfl

theorem point_three_exact :
    P2OriginalCompactQ80EncloserSourceOnly.point 3 1 = ⟨279321174300958759996916,279321174551158739302559⟩ := by
  have hv : sourceTable ((3*16384/(1 : ℤ)).toNat) = ⟨837963522902876279990748,837963523653476217907676,1208925819614629174706176,1208925819614629174706176⟩ := by
    rw [show ((3*16384/(1 : ℤ)).toNat) = 49152 by decide]
    exact sourceTable_49152
  exact (exact_grid_point 3 1 _ (by decide) (by decide) (by decide) hv).trans (by rfl)

set_option maxRecDepth 12000 in
theorem point_three_guard :
    (let s : ℚ := 3/1
     let p := P2OriginalCompactQ80EncloserSourceOnly.point s.num (s.den : ℤ)
     let q := historicalDiv (logI (s-1)) (I80.point s)
     decide (p.lo≤q.lo ∧ q.lo≤q.hi ∧ q.hi≤p.hi)) = true := by
  have hn : (3/1 : ℚ).num = 3 :=
    Rat.num_div_eq_of_coprime (a := 3) (b := 1) (by decide) (by decide)
  have hd : ((3/1 : ℚ).den : ℤ) = 1 :=
    Rat.den_div_eq_of_coprime (a := 3) (b := 1) (by decide) (by decide)
  simp only [hn,hd,point_three_exact]
  have hp : I80.point (3/1 : ℚ) = ⟨(3 : ℤ)*scale/1, up (3*scale) 1⟩ := by
    rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,hn,hd]
  have hl : I80.point (2/1 : ℚ) = ⟨(2 : ℤ)*scale/1, up (2*scale) 1⟩ := by
    rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source]
    have hnum : (2/1 : ℚ).num = 2 :=
      Rat.num_div_eq_of_coprime (a := 2) (b := 1) (by decide) (by decide)
    have hden : ((2/1 : ℚ).den : ℤ) = 1 :=
      Rat.den_div_eq_of_coprime (a := 2) (b := 1) (by decide) (by decide)
    rw [hnum,hden]
  rw [show (3/1 : ℚ)-1 = 2/1 by norm_num, logI,hl,hp]
  rfl

theorem dInteger_three_exact :
    dInteger 3 = 123654098903917631571810 := by
  rw [dInteger,show (3*16384 : ℕ)=49152 by decide,sourceTable_49152]
  rfl

theorem dInteger_three_positive : 0 < dInteger 3 := by
  rw [dInteger_three_exact]
  decide

end ImbalancedChen.P2OriginalCompactQ80NumericInitialGuards

import ImbalancedChen.P2OriginalCompactQ80Arithmetic
import Mathlib.Tactic.NormNum

/-!
Exact source log32 certificate for immutable F031 width IDs 2336 through 2365.
Input-map SHA256: 4e91b1970e40f689f2ec3a84f2d6165c79bd0c3b5924354fd566f7745cba634e.
All inputs occur among the positive terminal leaves of the original 2M forest.
This is finite input arithmetic, not complete forest or compact endpoint closure.
-/
namespace ImbalancedChen.P2OriginalCompactQ80LogWidths2336To2365

open P2OriginalCompactQ80EncloserSourceOnly
open Certificates.P2HistoricQ80DefectLookup

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem rationalPoint (a b : ℤ) (hb : 0 < b)
    (hc : Nat.Coprime a.natAbs b.natAbs) :
    I80.point ((a : ℚ)/b) = ⟨a*scale/b,up (a*scale) b⟩ := by
  rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,
    Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc]

theorem w2336_exact : logarithmicWidth 155576401920 155820687360 =
    ⟨1896761700865988380020,1896761700865988380087⟩ := by
  change logI (155820687360 / 155576401920 : ℚ) = _
  have hp := rationalPoint 317018 316521 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (155820687360 / 155576401920 : ℚ) = 317018/316521 by norm_num,
    logI, hp]
  rfl

theorem w2337_exact : logarithmicWidth 155820687360 156309258240 =
    ⟨3784618824638810673228,3784618824638810673295⟩ := by
  change logI (156309258240 / 155820687360 : ℚ) = _
  have hp := rationalPoint 159006 158509 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (156309258240 / 155820687360 : ℚ) = 159006/158509 by norm_num,
    logI, hp]
  rfl

theorem w2338_exact : logarithmicWidth 155835432960 156198174720 =
    ⟨2810774649071609095592,2810774649071609095657⟩ := by
  change logI (156198174720 / 155835432960 : ℚ) = _
  have hp := rationalPoint 158893 158524 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (156198174720 / 155835432960 : ℚ) = 158893/158524 by norm_num,
    logI, hp]
  rfl

theorem w2339_exact : logarithmicWidth 155835432960 156560916480 =
    ⟨5615029351722736583266,5615029351722736583333⟩ := by
  change logI (156560916480 / 155835432960 : ℚ) = _
  have hp := rationalPoint 79631 79262 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (156560916480 / 155835432960 : ℚ) = 79631/79262 by norm_num,
    logI, hp]
  rfl

theorem w2340_exact : logarithmicWidth 155835432960 157286400000 =
    ⟨11204099419486917847646,11204099419486917847713⟩ := by
  change logI (157286400000 / 155835432960 : ℚ) = _
  have hp := rationalPoint 40000 39631 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (157286400000 / 155835432960 : ℚ) = 40000/39631 by norm_num,
    logI, hp]
  rfl

theorem w2341_exact : logarithmicWidth 156183429120 157286400000 =
    ⟨8507456565372608661898,8507456565372608661965⟩ := by
  change logI (157286400000 / 156183429120 : ℚ) = _
  have hp := rationalPoint 80000 79439 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (157286400000 / 156183429120 : ℚ) = 80000/79439 by norm_num,
    logI, hp]
  rfl

theorem w2342_exact : logarithmicWidth 156198174720 156560916480 =
    ⟨2804254702651127487672,2804254702651127487737⟩ := by
  change logI (156560916480 / 156198174720 : ℚ) = _
  have hp := rationalPoint 159262 158893 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (156560916480 / 156198174720 : ℚ) = 159262/158893 by norm_num,
    logI, hp]
  rfl

theorem w2343_exact : logarithmicWidth 156309258240 156797829120 =
    ⟨3772807801315508687244,3772807801315508687311⟩ := by
  change logI (156797829120 / 156309258240 : ℚ) = _
  have hp := rationalPoint 159503 159006 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (156797829120 / 156309258240 : ℚ) = 159503/159006 by norm_num,
    logI, hp]
  rfl

theorem w2344_exact : logarithmicWidth 156309258240 157286400000 =
    ⟨7533878069607837885706,7533878069607837885771⟩ := by
  change logI (157286400000 / 156309258240 : ℚ) = _
  have hp := rationalPoint 80000 79503 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (157286400000 / 156309258240 : ℚ) = 80000/79503 by norm_num,
    logI, hp]
  rfl

theorem w2345_exact : logarithmicWidth 156560916480 156923658240 =
    ⟨2797764933919813852164,2797764933919813852231⟩ := by
  change logI (156923658240 / 156560916480 : ℚ) = _
  have hp := rationalPoint 159631 159262 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (156923658240 / 156560916480 : ℚ) = 159631/159262 by norm_num,
    logI, hp]
  rfl

theorem w2346_exact : logarithmicWidth 156560916480 157286400000 =
    ⟨5589070067764181264374,5589070067764181264439⟩ := by
  change logI (157286400000 / 156560916480 : ℚ) = _
  have hp := rationalPoint 80000 79631 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (157286400000 / 156560916480 : ℚ) = 80000/79631 by norm_num,
    logI, hp]
  rfl

theorem w2347_exact : logarithmicWidth 156797829120 157042114560 =
    ⟨1881997759440123237552,1881997759440123237619⟩ := by
  change logI (157042114560 / 156797829120 : ℚ) = _
  have hp := rationalPoint 319503 319006 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (157042114560 / 156797829120 : ℚ) = 319503/319006 by norm_num,
    logI, hp]
  rfl

theorem w2348_exact : logarithmicWidth 156797829120 157286400000 =
    ⟨3761070268292329198458,3761070268292329198523⟩ := by
  change logI (157286400000 / 156797829120 : ℚ) = _
  have hp := rationalPoint 160000 159503 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (157286400000 / 156797829120 : ℚ) = 160000/159503 by norm_num,
    logI, hp]
  rfl

theorem w2349_exact : logarithmicWidth 156923658240 157286400000 =
    ⟨2791305133844367412206,2791305133844367412273⟩ := by
  change logI (157286400000 / 156923658240 : ℚ) = _
  have hp := rationalPoint 160000 159631 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (157286400000 / 156923658240 : ℚ) = 160000/159631 by norm_num,
    logI, hp]
  rfl

theorem w2350_exact : logarithmicWidth 157042114560 157286400000 =
    ⟨1879072508852205960900,1879072508852205960965⟩ := by
  change logI (157286400000 / 157042114560 : ℚ) = _
  have hp := rationalPoint 320000 319503 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (157286400000 / 157042114560 : ℚ) = 320000/319503 by norm_num,
    logI, hp]
  rfl

theorem w2351_exact : logarithmicWidth 157286400000 157548544000 =
    ⟨2013199165683365377240,2013199165683365377307⟩ := by
  change logI (157548544000 / 157286400000 : ℚ) = _
  have hp := rationalPoint 601 600 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (157548544000 / 157286400000 : ℚ) = 601/600 by norm_num,
    logI, hp]
  rfl

theorem w2352_exact : logarithmicWidth 157286400000 157810688000 =
    ⟨4023051365292167177302,4023051365292167177369⟩ := by
  change logI (157810688000 / 157286400000 : ℚ) = _
  have hp := rationalPoint 301 300 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (157810688000 / 157286400000 : ℚ) = 301/300 by norm_num,
    logI, hp]
  rfl

theorem w2353_exact : logarithmicWidth 157286400000 158334976000 =
    ⟨8032759252130828001356,8032759252130828001421⟩ := by
  change logI (158334976000 / 157286400000 : ℚ) = _
  have hp := rationalPoint 151 150 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (158334976000 / 157286400000 : ℚ) = 151/150 by norm_num,
    logI, hp]
  rfl

theorem w2354_exact : logarithmicWidth 157286400000 159383552000 =
    ⟨16012496604750311145484,16012496604750311145549⟩ := by
  change logI (159383552000 / 157286400000 : ℚ) = _
  have hp := rationalPoint 76 75 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (159383552000 / 157286400000 : ℚ) = 76/75 by norm_num,
    logI, hp]
  rfl

theorem w2355_exact : logarithmicWidth 157548544000 157810688000 =
    ⟨2009852199608801800058,2009852199608801800125⟩ := by
  change logI (157810688000 / 157548544000 : ℚ) = _
  have hp := rationalPoint 602 601 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (157810688000 / 157548544000 : ℚ) = 602/601 by norm_num,
    logI, hp]
  rfl

theorem w2356_exact : logarithmicWidth 157810688000 158072832000 =
    ⟨2006516343802730952940,2006516343802730953007⟩ := by
  change logI (158072832000 / 157810688000 : ℚ) = _
  have hp := rationalPoint 603 602 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (158072832000 / 157810688000 : ℚ) = 603/602 by norm_num,
    logI, hp]
  rfl

theorem w2357_exact : logarithmicWidth 157810688000 158334976000 =
    ⟨4009707886838660824048,4009707886838660824115⟩ := by
  change logI (158334976000 / 157810688000 : ℚ) = _
  have hp := rationalPoint 302 301 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (158334976000 / 157810688000 : ℚ) = 302/301 by norm_num,
    logI, hp]
  rfl

theorem w2358_exact : logarithmicWidth 158072832000 158334976000 =
    ⟨2003191543035929871102,2003191543035929871169⟩ := by
  change logI (158334976000 / 158072832000 : ℚ) = _
  have hp := rationalPoint 604 603 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (158334976000 / 158072832000 : ℚ) = 604/603 by norm_num,
    logI, hp]
  rfl

theorem w2359_exact : logarithmicWidth 158334976000 158597120000 =
    ⟨1999877742444629923230,1999877742444629923295⟩ := by
  change logI (158597120000 / 158334976000 : ℚ) = _
  have hp := rationalPoint 605 604 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (158597120000 / 158334976000 : ℚ) = 605/604 by norm_num,
    logI, hp]
  rfl

theorem w2360_exact : logarithmicWidth 158334976000 158859264000 =
    ⟨3996452629972128940908,3996452629972128940975⟩ := by
  change logI (158859264000 / 158334976000 : ℚ) = _
  have hp := rationalPoint 303 302 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (158859264000 / 158334976000 : ℚ) = 303/302 by norm_num,
    logI, hp]
  rfl

theorem w2361_exact : logarithmicWidth 158334976000 159383552000 =
    ⟨7979737352619483144122,7979737352619483144189⟩ := by
  change logI (159383552000 / 158334976000 : ℚ) = _
  have hp := rationalPoint 152 151 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (159383552000 / 158334976000 : ℚ) = 152/151 by norm_num,
    logI, hp]
  rfl

theorem w2362_exact : logarithmicWidth 158597120000 158859264000 =
    ⟨1996574887527499017674,1996574887527499017741⟩ := by
  change logI (158859264000 / 158597120000 : ℚ) = _
  have hp := rationalPoint 606 605 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (158859264000 / 158597120000 : ℚ) = 606/605 by norm_num,
    logI, hp]
  rfl

theorem w2363_exact : logarithmicWidth 158859264000 159121408000 =
    ⟨1993282924142653663156,1993282924142653663223⟩ := by
  change logI (159121408000 / 158859264000 : ℚ) = _
  have hp := rationalPoint 607 606 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (159121408000 / 158859264000 : ℚ) = 607/606 by norm_num,
    logI, hp]
  rfl

theorem w2364_exact : logarithmicWidth 158859264000 159383552000 =
    ⟨3983284722647354203210,3983284722647354203277⟩ := by
  change logI (159383552000 / 158859264000 : ℚ) = _
  have hp := rationalPoint 304 303 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (159383552000 / 158859264000 : ℚ) = 304/303 by norm_num,
    logI, hp]
  rfl

theorem w2365_exact : logarithmicWidth 159121408000 159383552000 =
    ⟨1990001798504700540052,1990001798504700540117⟩ := by
  change logI (159383552000 / 159121408000 : ℚ) = _
  have hp := rationalPoint 608 607 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (159383552000 / 159121408000 : ℚ) = 608/607 by norm_num,
    logI, hp]
  rfl

#print axioms w2336_exact
#print axioms w2337_exact
#print axioms w2338_exact
#print axioms w2339_exact
#print axioms w2340_exact
#print axioms w2341_exact
#print axioms w2342_exact
#print axioms w2343_exact
#print axioms w2344_exact
#print axioms w2345_exact
#print axioms w2346_exact
#print axioms w2347_exact
#print axioms w2348_exact
#print axioms w2349_exact
#print axioms w2350_exact
#print axioms w2351_exact
#print axioms w2352_exact
#print axioms w2353_exact
#print axioms w2354_exact
#print axioms w2355_exact
#print axioms w2356_exact
#print axioms w2357_exact
#print axioms w2358_exact
#print axioms w2359_exact
#print axioms w2360_exact
#print axioms w2361_exact
#print axioms w2362_exact
#print axioms w2363_exact
#print axioms w2364_exact
#print axioms w2365_exact

end ImbalancedChen.P2OriginalCompactQ80LogWidths2336To2365

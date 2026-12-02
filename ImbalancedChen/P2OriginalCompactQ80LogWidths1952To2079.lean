import ImbalancedChen.P2OriginalCompactQ80Arithmetic
import Mathlib.Tactic.NormNum

/-!
Exact source log32 certificate for immutable F031 width IDs 1952 through 2079.
Input-map SHA256: 4e91b1970e40f689f2ec3a84f2d6165c79bd0c3b5924354fd566f7745cba634e.
All inputs occur among the positive terminal leaves of the original 2M forest.
This is finite input arithmetic, not complete forest or compact endpoint closure.
-/
namespace ImbalancedChen.P2OriginalCompactQ80LogWidths1952To2079

open P2OriginalCompactQ80EncloserSourceOnly
open Certificates.P2HistoricQ80DefectLookup

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem rationalPoint (a b : ℤ) (hb : 0 < b)
    (hc : Nat.Coprime a.natAbs b.natAbs) :
    I80.point ((a : ℚ)/b) = ⟨a*scale/b,up (a*scale) b⟩ := by
  rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,
    Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc]

theorem w1952_exact : logarithmicWidth 134812139520 135789281280 =
    ⟨8730900481236011062092,8730900481236011062159⟩ := by
  change logI (135789281280 / 134812139520 : ℚ) = _
  have hp := rationalPoint 69066 68569 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (135789281280 / 134812139520 : ℚ) = 69066/68569 by norm_num,
    logI, hp]
  rfl

theorem w1953_exact : logarithmicWidth 134977781760 135159152640 =
    ⟨1623354268027321467330,1623354268027321467397⟩ := by
  change logI (135159152640 / 134977781760 : ℚ) = _
  have hp := rationalPoint 274982 274613 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (135159152640 / 134977781760 : ℚ) = 274982/274613 by norm_num,
    logI, hp]
  rfl

theorem w1954_exact : logarithmicWidth 135056424960 135300710400 =
    ⟨2184688454765541748028,2184688454765541748095⟩ := by
  change logI (135300710400 / 135056424960 : ℚ) = _
  have hp := rationalPoint 275270 274773 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (135300710400 / 135056424960 : ℚ) = 275270/274773 by norm_num,
    logI, hp]
  rfl

theorem w1955_exact : logarithmicWidth 135159152640 135340523520 =
    ⟨1621177339133149871702,1621177339133149871769⟩ := by
  change logI (135340523520 / 135159152640 : ℚ) = _
  have hp := rationalPoint 275351 274982 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (135340523520 / 135159152640 : ℚ) = 275351/274982 by norm_num,
    logI, hp]
  rfl

theorem w1956_exact : logarithmicWidth 135159152640 135521894400 =
    ⟨3240183580106262975986,3240183580106262976051⟩ := by
  change logI (135521894400 / 135159152640 : ℚ) = _
  have hp := rationalPoint 137860 137491 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (135521894400 / 135159152640 : ℚ) = 137860/137491 by norm_num,
    logI, hp]
  rfl

theorem w1957_exact : logarithmicWidth 135178567680 135300710400 =
    ⟨1091850724915798296062,1091850724915798296127⟩ := by
  change logI (135300710400 / 135178567680 : ℚ) = _
  have hp := rationalPoint 550540 550043 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (135300710400 / 135178567680 : ℚ) = 550540/550043 by norm_num,
    logI, hp]
  rfl

theorem w1958_exact : logarithmicWidth 135226982400 136329953280 =
    ⟨9820535824595363268702,9820535824595363268767⟩ := by
  change logI (136329953280 / 135226982400 : ℚ) = _
  have hp := rationalPoint 69341 68780 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (136329953280 / 135226982400 : ℚ) = 69341/68780 by norm_num,
    logI, hp]
  rfl

theorem w1959_exact : logarithmicWidth 135226982400 137432924160 =
    ⟨19561938328883854512876,19561938328883854512941⟩ := by
  change logI (137432924160 / 135226982400 : ℚ) = _
  have hp := rationalPoint 34951 34390 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (137432924160 / 135226982400 : ℚ) = 34951/34390 by norm_num,
    logI, hp]
  rfl

theorem w1960_exact : logarithmicWidth 135226982400 139638865920 =
    ⟨38812373743226664553174,38812373743226664553241⟩ := by
  change logI (139638865920 / 135226982400 : ℚ) = _
  have hp := rationalPoint 17756 17195 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (139638865920 / 135226982400 : ℚ) = 17756/17195 by norm_num,
    logI, hp]
  rfl

theorem w1961_exact : logarithmicWidth 135300710400 135544995840 =
    ⟨2180747555147539292100,2180747555147539292165⟩ := by
  change logI (135544995840 / 135300710400 : ℚ) = _
  have hp := rationalPoint 275767 275270 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (135544995840 / 135300710400 : ℚ) = 275767/275270 by norm_num,
    logI, hp]
  rfl

theorem w1962_exact : logarithmicWidth 135300710400 135789281280 =
    ⟨4357568402841650965752,4357568402841650965817⟩ := by
  change logI (135789281280 / 135300710400 : ℚ) = _
  have hp := rationalPoint 138132 137635 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (135789281280 / 135300710400 : ℚ) = 138132/137635 by norm_num,
    logI, hp]
  rfl

theorem w1963_exact : logarithmicWidth 135340523520 135521894400 =
    ⟨1619006240973113104280,1619006240973113104345⟩ := by
  change logI (135521894400 / 135340523520 : ℚ) = _
  have hp := rationalPoint 275720 275351 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (135521894400 / 135340523520 : ℚ) = 275720/275351 by norm_num,
    logI, hp]
  rfl

theorem w1964_exact : logarithmicWidth 135521894400 135703265280 =
    ⟨1616840950152788299752,1616840950152788299817⟩ := by
  change logI (135703265280 / 135521894400 : ℚ) = _
  have hp := rationalPoint 276089 275720 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (135703265280 / 135521894400 : ℚ) = 276089/275720 by norm_num,
    logI, hp]
  rfl

theorem w1965_exact : logarithmicWidth 135521894400 135884636160 =
    ⟨3231522393555526437264,3231522393555526437331⟩ := by
  change logI (135884636160 / 135521894400 : ℚ) = _
  have hp := rationalPoint 138229 137860 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (135884636160 / 135521894400 : ℚ) = 138229/137860 by norm_num,
    logI, hp]
  rfl

theorem w1966_exact : logarithmicWidth 135521894400 136247377920 =
    ⟨6454429780788849191648,6454429780788849191713⟩ := by
  change logI (136247377920 / 135521894400 : ℚ) = _
  have hp := rationalPoint 69299 68930 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (136247377920 / 135521894400 : ℚ) = 69299/68930 by norm_num,
    logI, hp]
  rfl

theorem w1967_exact : logarithmicWidth 135521894400 136972861440 =
    ⟨12874582419320619608324,12874582419320619608389⟩ := by
  change logI (136972861440 / 135521894400 : ℚ) = _
  have hp := rationalPoint 34834 34465 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (136972861440 / 135521894400 : ℚ) = 34834/34465 by norm_num,
    logI, hp]
  rfl

theorem w1968_exact : logarithmicWidth 135544995840 135789281280 =
    ⟨2176820847694111673646,2176820847694111673713⟩ := by
  change logI (135789281280 / 135544995840 : ℚ) = _
  have hp := rationalPoint 276264 275767 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (135789281280 / 135544995840 : ℚ) = 276264/275767 by norm_num,
    logI, hp]
  rfl

theorem w1969_exact : logarithmicWidth 135667138560 135789281280 =
    ⟨1087920469429885865180,1087920469429885865247⟩ := by
  change logI (135789281280 / 135667138560 : ℚ) = _
  have hp := rationalPoint 552528 552031 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (135789281280 / 135667138560 : ℚ) = 552528/552031 by norm_num,
    logI, hp]
  rfl

theorem w1970_exact : logarithmicWidth 135703265280 135884636160 =
    ⟨1614681443402738137512,1614681443402738137577⟩ := by
  change logI (135884636160 / 135703265280 : ℚ) = _
  have hp := rationalPoint 276458 276089 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (135884636160 / 135703265280 : ℚ) = 276458/276089 by norm_num,
    logI, hp]
  rfl

theorem w1971_exact : logarithmicWidth 135778467840 136329953280 =
    ⟨4900295975109206228232,4900295975109206228297⟩ := by
  change logI (136329953280 / 135778467840 : ℚ) = _
  have hp := rationalPoint 138682 138121 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (136329953280 / 135778467840 : ℚ) = 138682/138121 by norm_num,
    logI, hp]
  rfl

theorem w1972_exact : logarithmicWidth 135789281280 136033566720 =
    ⟨2172908255878735752294,2172908255878735752359⟩ := by
  change logI (136033566720 / 135789281280 : ℚ) = _
  have hp := rationalPoint 276761 276264 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (136033566720 / 135789281280 : ℚ) = 276761/276264 by norm_num,
    logI, hp]
  rfl

theorem w1973_exact : logarithmicWidth 135789281280 136277852160 =
    ⟨4341917959602828888496,4341917959602828888561⟩ := by
  change logI (136277852160 / 135789281280 : ℚ) = _
  have hp := rationalPoint 138629 138132 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (136277852160 / 135789281280 : ℚ) = 138629/138132 by norm_num,
    logI, hp]
  rfl

theorem w1974_exact : logarithmicWidth 135789281280 136766423040 =
    ⟨8668297492604283843040,8668297492604283843105⟩ := by
  change logI (136766423040 / 135789281280 : ℚ) = _
  have hp := rationalPoint 69563 69066 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (136766423040 / 135789281280 : ℚ) = 69563/69066 by norm_num,
    logI, hp]
  rfl

theorem w1975_exact : logarithmicWidth 135789281280 137743564800 =
    ⟨17274883370703622977132,17274883370703622977197⟩ := by
  change logI (137743564800 / 135789281280 : ℚ) = _
  have hp := rationalPoint 35030 34533 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (137743564800 / 135789281280 : ℚ) = 35030/34533 by norm_num,
    logI, hp]
  rfl

theorem w1976_exact : logarithmicWidth 135884636160 136066007040 =
    ⟨1612527697577677280160,1612527697577677280227⟩ := by
  change logI (136066007040 / 135884636160 : ℚ) = _
  have hp := rationalPoint 276827 276458 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (136066007040 / 135884636160 : ℚ) = 276827/276458 by norm_num,
    logI, hp]
  rfl

theorem w1977_exact : logarithmicWidth 135884636160 136247377920 =
    ⟨3222907387233322754380,3222907387233322754445⟩ := by
  change logI (136247377920 / 135884636160 : ℚ) = _
  have hp := rationalPoint 138598 138229 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (136247377920 / 135884636160 : ℚ) = 138598/138229 by norm_num,
    logI, hp]
  rfl

theorem w1978_exact : logarithmicWidth 136033566720 136277852160 =
    ⟨2169009703724093136196,2169009703724093136261⟩ := by
  change logI (136277852160 / 136033566720 : ℚ) = _
  have hp := rationalPoint 277258 276761 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (136277852160 / 136033566720 : ℚ) = 277258/276761 by norm_num,
    logI, hp]
  rfl

theorem w1979_exact : logarithmicWidth 136066007040 136247377920 =
    ⟨1610379689655645474216,1610379689655645474283⟩ := by
  change logI (136247377920 / 136066007040 : ℚ) = _
  have hp := rationalPoint 277196 276827 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (136247377920 / 136066007040 : ℚ) = 277196/276827 by norm_num,
    logI, hp]
  rfl

theorem w1980_exact : logarithmicWidth 136155709440 136277852160 =
    ⟨1084018407368564300240,1084018407368564300305⟩ := by
  change logI (136277852160 / 136155709440 : ℚ) = _
  have hp := rationalPoint 554516 554019 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (136277852160 / 136155709440 : ℚ) = 554516/554019 by norm_num,
    logI, hp]
  rfl

theorem w1981_exact : logarithmicWidth 136247377920 136428748800 =
    ⟨1608237396737187250980,1608237396737187251047⟩ := by
  change logI (136428748800 / 136247377920 : ℚ) = _
  have hp := rationalPoint 277565 277196 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (136428748800 / 136247377920 : ℚ) = 277565/277196 by norm_num,
    logI, hp]
  rfl

theorem w1982_exact : logarithmicWidth 136247377920 136610119680 =
    ⟨3214338192781725417206,3214338192781725417271⟩ := by
  change logI (136610119680 / 136247377920 : ℚ) = _
  have hp := rationalPoint 138967 138598 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (136610119680 / 136247377920 : ℚ) = 138967/138598 by norm_num,
    logI, hp]
  rfl

theorem w1983_exact : logarithmicWidth 136247377920 136972861440 =
    ⟨6420152638531770416670,6420152638531770416735⟩ := by
  change logI (136972861440 / 136247377920 : ℚ) = _
  have hp := rationalPoint 69668 69299 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (136972861440 / 136247377920 : ℚ) = 69668/69299 by norm_num,
    logI, hp]
  rfl

theorem w1984_exact : logarithmicWidth 136277852160 136522137600 =
    ⟨2165125115797152185552,2165125115797152185619⟩ := by
  change logI (136522137600 / 136277852160 : ℚ) = _
  have hp := rationalPoint 277755 277258 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (136522137600 / 136277852160 : ℚ) = 277755/277258 by norm_num,
    logI, hp]
  rfl

theorem w1985_exact : logarithmicWidth 136277852160 136766423040 =
    ⟨4326379533001454954538,4326379533001454954605⟩ := by
  change logI (136766423040 / 136277852160 : ℚ) = _
  have hp := rationalPoint 139126 138629 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (136766423040 / 136277852160 : ℚ) = 139126/138629 by norm_num,
    logI, hp]
  rfl

theorem w1986_exact : logarithmicWidth 136329953280 137432924160 =
    ⟨9741402504288491244168,9741402504288491244233⟩ := by
  change logI (137432924160 / 136329953280 : ℚ) = _
  have hp := rationalPoint 69902 69341 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (137432924160 / 136329953280 : ℚ) = 69902/69341 by norm_num,
    logI, hp]
  rfl

theorem w1987_exact : logarithmicWidth 136428748800 136610119680 =
    ⟨1606100796044538166216,1606100796044538166283⟩ := by
  change logI (136610119680 / 136428748800 : ℚ) = _
  have hp := rationalPoint 277934 277565 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (136610119680 / 136428748800 : ℚ) = 277934/277565 by norm_num,
    logI, hp]
  rfl

theorem w1988_exact : logarithmicWidth 136522137600 136766423040 =
    ⟨2161254417204302768984,2161254417204302769049⟩ := by
  change logI (136766423040 / 136522137600 : ℚ) = _
  have hp := rationalPoint 278252 277755 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (136766423040 / 136522137600 : ℚ) = 278252/277755 by norm_num,
    logI, hp]
  rfl

theorem w1989_exact : logarithmicWidth 136610119680 136791490560 =
    ⟨1603969864920817517840,1603969864920817517907⟩ := by
  change logI (136791490560 / 136610119680 : ℚ) = _
  have hp := rationalPoint 278303 277934 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (136791490560 / 136610119680 : ℚ) = 278303/277934 by norm_num,
    logI, hp]
  rfl

theorem w1990_exact : logarithmicWidth 136610119680 136972861440 =
    ⟨3205814445750044999462,3205814445750044999527⟩ := by
  change logI (136972861440 / 136610119680 : ℚ) = _
  have hp := rationalPoint 139336 138967 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (136972861440 / 136610119680 : ℚ) = 139336/138967 by norm_num,
    logI, hp]
  rfl

theorem w1991_exact : logarithmicWidth 136766423040 137010708480 =
    ⟨2157397533586543113858,2157397533586543113925⟩ := by
  change logI (137010708480 / 136766423040 : ℚ) = _
  have hp := rationalPoint 278749 278252 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (137010708480 / 136766423040 : ℚ) = 278749/278252 by norm_num,
    logI, hp]
  rfl

theorem w1992_exact : logarithmicWidth 136766423040 137254993920 =
    ⟨4310951924701261214802,4310951924701261214869⟩ := by
  change logI (137254993920 / 136766423040 : ℚ) = _
  have hp := rationalPoint 139623 139126 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (137254993920 / 136766423040 : ℚ) = 139623/139126 by norm_num,
    logI, hp]
  rfl

theorem w1993_exact : logarithmicWidth 136766423040 137743564800 =
    ⟨8606585878099339134086,8606585878099339134151⟩ := by
  change logI (137743564800 / 136766423040 : ℚ) = _
  have hp := rationalPoint 70060 69563 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (137743564800 / 136766423040 : ℚ) = 70060/69563 by norm_num,
    logI, hp]
  rfl

theorem w1994_exact : logarithmicWidth 136791490560 136972861440 =
    ⟨1601844580829227481614,1601844580829227481681⟩ := by
  change logI (136972861440 / 136791490560 : ℚ) = _
  have hp := rationalPoint 278672 278303 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (136972861440 / 136791490560 : ℚ) = 278672/278303 by norm_num,
    logI, hp]
  rfl

theorem w1995_exact : logarithmicWidth 136881438720 137432924160 =
    ⟨4860889373648193891774,4860889373648193891839⟩ := by
  change logI (137432924160 / 136881438720 : ℚ) = _
  have hp := rationalPoint 139804 139243 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (137432924160 / 136881438720 : ℚ) = 139804/139243 by norm_num,
    logI, hp]
  rfl

theorem w1996_exact : logarithmicWidth 136972861440 137154232320 =
    ⟨1599724921352258605364,1599724921352258605429⟩ := by
  change logI (137154232320 / 136972861440 : ℚ) = _
  have hp := rationalPoint 279041 278672 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (137154232320 / 136972861440 : ℚ) = 279041/278672 by norm_num,
    logI, hp]
  rfl

theorem w1997_exact : logarithmicWidth 136972861440 137335603200 =
    ⟨3197335785543160208248,3197335785543160208313⟩ := by
  change logI (137335603200 / 136972861440 : ℚ) = _
  have hp := rationalPoint 139705 139336 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (137335603200 / 136972861440 : ℚ) = 139705/139336 by norm_num,
    logI, hp]
  rfl

theorem w1998_exact : logarithmicWidth 136972861440 137698344960 =
    ⟨6386237640913826898196,6386237640913826898261⟩ := by
  change logI (137698344960 / 136972861440 : ℚ) = _
  have hp := rationalPoint 70037 69668 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (137698344960 / 136972861440 : ℚ) = 70037/69668 by norm_num,
    logI, hp]
  rfl

theorem w1999_exact : logarithmicWidth 136972861440 138423828480 =
    ⟨12738916719801973151604,12738916719801973151671⟩ := by
  change logI (138423828480 / 136972861440 : ℚ) = _
  have hp := rationalPoint 35203 34834 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (138423828480 / 136972861440 : ℚ) = 35203/34834 by norm_num,
    logI, hp]
  rfl

theorem w2000_exact : logarithmicWidth 137010708480 137254993920 =
    ⟨2153554391114718100942,2153554391114718101009⟩ := by
  change logI (137254993920 / 137010708480 : ℚ) = _
  have hp := rationalPoint 279246 278749 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (137254993920 / 137010708480 : ℚ) = 279246/278749 by norm_num,
    logI, hp]
  rfl

theorem w2001_exact : logarithmicWidth 137154232320 137335603200 =
    ⟨1597610864190901602878,1597610864190901602943⟩ := by
  change logI (137335603200 / 137154232320 : ℚ) = _
  have hp := rationalPoint 279410 279041 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (137335603200 / 137154232320 : ℚ) = 279410/279041 by norm_num,
    logI, hp]
  rfl

theorem w2002_exact : logarithmicWidth 137254993920 137499279360 =
    ⟨2149724916484808363024,2149724916484808363089⟩ := by
  change logI (137499279360 / 137254993920 : ℚ) = _
  have hp := rationalPoint 279743 279246 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (137499279360 / 137254993920 : ℚ) = 279743/279246 by norm_num,
    logI, hp]
  rfl

theorem w2003_exact : logarithmicWidth 137254993920 137743564800 =
    ⟨4295633953398077919278,4295633953398077919345⟩ := by
  change logI (137743564800 / 137254993920 : ℚ) = _
  have hp := rationalPoint 140120 139623 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (137743564800 / 137254993920 : ℚ) = 140120/139623 by norm_num,
    logI, hp]
  rfl

theorem w2004_exact : logarithmicWidth 137335603200 137516974080 =
    ⟨1595502387163865389332,1595502387163865389397⟩ := by
  change logI (137516974080 / 137335603200 : ℚ) = _
  have hp := rationalPoint 279779 279410 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (137516974080 / 137335603200 : ℚ) = 279779/279410 by norm_num,
    logI, hp]
  rfl

theorem w2005_exact : logarithmicWidth 137335603200 137698344960 =
    ⟨3188901855370666689944,3188901855370666690011⟩ := by
  change logI (137698344960 / 137335603200 : ℚ) = _
  have hp := rationalPoint 140074 139705 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (137698344960 / 137335603200 : ℚ) = 140074/139705 by norm_num,
    logI, hp]
  rfl

theorem w2006_exact : logarithmicWidth 137432924160 138535895040 =
    ⟨9663534300145506525018,9663534300145506525083⟩ := by
  change logI (138535895040 / 137432924160 : ℚ) = _
  have hp := rationalPoint 70463 69902 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (138535895040 / 137432924160 : ℚ) = 70463/69902 by norm_num,
    logI, hp]
  rfl

theorem w2007_exact : logarithmicWidth 137432924160 139638865920 =
    ⟨19250435414342810040294,19250435414342810040359⟩ := by
  change logI (139638865920 / 137432924160 : ℚ) = _
  have hp := rationalPoint 35512 34951 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (139638865920 / 137432924160 : ℚ) = 35512/34951 by norm_num,
    logI, hp]
  rfl

theorem w2008_exact : logarithmicWidth 137499279360 137743564800 =
    ⟨2145909036913269556252,2145909036913269556319⟩ := by
  change logI (137743564800 / 137499279360 : ℚ) = _
  have hp := rationalPoint 280240 279743 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (137743564800 / 137499279360 : ℚ) = 280240/279743 by norm_num,
    logI, hp]
  rfl

theorem w2009_exact : logarithmicWidth 137516974080 137698344960 =
    ⟨1593399468206801300610,1593399468206801300677⟩ := by
  change logI (137698344960 / 137516974080 : ℚ) = _
  have hp := rationalPoint 280148 279779 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (137698344960 / 137516974080 : ℚ) = 280148/279779 by norm_num,
    logI, hp]
  rfl

theorem w2010_exact : logarithmicWidth 137698344960 137879715840 =
    ⟨1591302085371533439594,1591302085371533439661⟩ := by
  change logI (137879715840 / 137698344960 : ℚ) = _
  have hp := rationalPoint 280517 280148 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (137879715840 / 137698344960 : ℚ) = 280517/280148 by norm_num,
    logI, hp]
  rfl

theorem w2011_exact : logarithmicWidth 137698344960 138061086720 =
    ⟨3180512302196828532566,3180512302196828532633⟩ := by
  change logI (138061086720 / 137698344960 : ℚ) = _
  have hp := rationalPoint 140443 140074 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (138061086720 / 137698344960 : ℚ) = 140443/140074 by norm_num,
    logI, hp]
  rfl

theorem w2012_exact : logarithmicWidth 137698344960 138423828480 =
    ⟨6352679078888146253404,6352679078888146253469⟩ := by
  change logI (138423828480 / 137698344960 : ℚ) = _
  have hp := rationalPoint 70406 70037 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (138423828480 / 137698344960 : ℚ) = 70406/70037 by norm_num,
    logI, hp]
  rfl

theorem w2013_exact : logarithmicWidth 137743564800 137987850240 =
    ⟨2142106680132421181874,2142106680132421181941⟩ := by
  change logI (137987850240 / 137743564800 : ℚ) = _
  have hp := rationalPoint 280737 280240 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (137987850240 / 137743564800 : ℚ) = 280737/280240 by norm_num,
    logI, hp]
  rfl

theorem w2014_exact : logarithmicWidth 137743564800 138232135680 =
    ⟨4280424454518305526770,4280424454518305526837⟩ := by
  change logI (138232135680 / 137743564800 : ℚ) = _
  have hp := rationalPoint 140617 140120 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (138232135680 / 137743564800 : ℚ) = 140617/140120 by norm_num,
    logI, hp]
  rfl

theorem w2015_exact : logarithmicWidth 137743564800 138720706560 =
    ⟨8545746734442075373238,8545746734442075373303⟩ := by
  change logI (138720706560 / 137743564800 : ℚ) = _
  have hp := rationalPoint 70557 70060 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (138720706560 / 137743564800 : ℚ) = 70557/70060 by norm_num,
    logI, hp]
  rfl

theorem w2016_exact : logarithmicWidth 137743564800 139697848320 =
    ⟨17031508423552277632310,17031508423552277632377⟩ := by
  change logI (139697848320 / 137743564800 : ℚ) = _
  have hp := rationalPoint 35527 35030 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (139697848320 / 137743564800 : ℚ) = 35527/35030 by norm_num,
    logI, hp]
  rfl

theorem w2017_exact : logarithmicWidth 137743564800 141652131840 =
    ⟨33826404252289387080942,33826404252289387081007⟩ := by
  change logI (141652131840 / 137743564800 : ℚ) = _
  have hp := rationalPoint 18012 17515 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (141652131840 / 137743564800 : ℚ) = 18012/17515 by norm_num,
    logI, hp]
  rfl

theorem w2018_exact : logarithmicWidth 137879715840 138061086720 =
    ⟨1589210216825295092970,1589210216825295093037⟩ := by
  change logI (138061086720 / 137879715840 : ℚ) = _
  have hp := rationalPoint 280886 280517 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (138061086720 / 137879715840 : ℚ) = 280886/280517 by norm_num,
    logI, hp]
  rfl

theorem w2019_exact : logarithmicWidth 137984409600 138535895040 =
    ⟨4822111507328020263468,4822111507328020263535⟩ := by
  change logI (138535895040 / 137984409600 : ℚ) = _
  have hp := rationalPoint 140926 140365 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (138535895040 / 137984409600 : ℚ) = 140926/140365 by norm_num,
    logI, hp]
  rfl

theorem w2020_exact : logarithmicWidth 137987850240 138232135680 =
    ⟨2138317774385884344890,2138317774385884344955⟩ := by
  change logI (138232135680 / 137987850240 : ℚ) = _
  have hp := rationalPoint 281234 280737 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (138232135680 / 137987850240 : ℚ) = 281234/280737 by norm_num,
    logI, hp]
  rfl

theorem w2021_exact : logarithmicWidth 138061086720 138242457600 =
    ⟨1587123840849971162860,1587123840849971162927⟩ := by
  change logI (138242457600 / 138061086720 : ℚ) = _
  have hp := rationalPoint 281255 280886 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (138242457600 / 138061086720 : ℚ) = 281255/280886 by norm_num,
    logI, hp]
  rfl

theorem w2022_exact : logarithmicWidth 138061086720 138423828480 =
    ⟨3172166776691317720834,3172166776691317720901⟩ := by
  change logI (138423828480 / 138061086720 : ℚ) = _
  have hp := rationalPoint 140812 140443 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (138423828480 / 138061086720 : ℚ) = 140812/140443 by norm_num,
    logI, hp]
  rfl

theorem w2023_exact : logarithmicWidth 138232135680 138476421120 =
    ⟨2134542248424067844732,2134542248424067844797⟩ := by
  change logI (138476421120 / 138232135680 : ℚ) = _
  have hp := rationalPoint 281731 281234 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (138476421120 / 138232135680 : ℚ) = 281731/281234 by norm_num,
    logI, hp]
  rfl

theorem w2024_exact : logarithmicWidth 138232135680 138720706560 =
    ⟨4265322279923769846468,4265322279923769846533⟩ := by
  change logI (138720706560 / 138232135680 : ℚ) = _
  have hp := rationalPoint 141114 140617 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (138720706560 / 138232135680 : ℚ) = 141114/140617 by norm_num,
    logI, hp]
  rfl

theorem w2025_exact : logarithmicWidth 138242457600 138423828480 =
    ⟨1585042935841346557966,1585042935841346558031⟩ := by
  change logI (138423828480 / 138242457600 : ℚ) = _
  have hp := rationalPoint 281624 281255 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (138423828480 / 138242457600 : ℚ) = 281624/281255 by norm_num,
    logI, hp]
  rfl

theorem w2026_exact : logarithmicWidth 138423828480 138605199360 =
    ⟨1582967480308360489708,1582967480308360489775⟩ := by
  change logI (138605199360 / 138423828480 : ℚ) = _
  have hp := rationalPoint 281993 281624 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (138605199360 / 138423828480 : ℚ) = 281993/281624 by norm_num,
    logI, hp]
  rfl

theorem w2027_exact : logarithmicWidth 138423828480 138786570240 =
    ⟨3163864933180727108930,3163864933180727108997⟩ := by
  change logI (138786570240 / 138423828480 : ℚ) = _
  have hp := rationalPoint 141181 140812 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (138786570240 / 138423828480 : ℚ) = 141181/140812 by norm_num,
    logI, hp]
  rfl

theorem w2028_exact : logarithmicWidth 138423828480 139149312000 =
    ⟨6319471362781569886288,6319471362781569886353⟩ := by
  change logI (139149312000 / 138423828480 : ℚ) = _
  have hp := rationalPoint 70775 70406 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (139149312000 / 138423828480 : ℚ) = 70775/70406 by norm_num,
    logI, hp]
  rfl

theorem w2029_exact : logarithmicWidth 138423828480 139874795520 =
    ⟨12606080381972374632438,12606080381972374632503⟩ := by
  change logI (139874795520 / 138423828480 : ℚ) = _
  have hp := rationalPoint 35572 35203 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (139874795520 / 138423828480 : ℚ) = 35572/35203 by norm_num,
    logI, hp]
  rfl

theorem w2030_exact : logarithmicWidth 138476421120 138720706560 =
    ⟨2130780031499702001730,2130780031499702001795⟩ := by
  change logI (138720706560 / 138476421120 : ℚ) = _
  have hp := rationalPoint 282228 281731 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (138720706560 / 138476421120 : ℚ) = 282228/281731 by norm_num,
    logI, hp]
  rfl

theorem w2031_exact : logarithmicWidth 138535895040 139638865920 =
    ⟨9586901114197303515270,9586901114197303515335⟩ := by
  change logI (139638865920 / 138535895040 : ℚ) = _
  have hp := rationalPoint 71024 70463 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (139638865920 / 138535895040 : ℚ) = 71024/70463 by norm_num,
    logI, hp]
  rfl

theorem w2032_exact : logarithmicWidth 138605199360 138786570240 =
    ⟨1580897452872366619216,1580897452872366619283⟩ := by
  change logI (138786570240 / 138605199360 : ℚ) = _
  have hp := rationalPoint 282362 281993 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (138786570240 / 138605199360 : ℚ) = 282362/281993 by norm_num,
    logI, hp]
  rfl

theorem w2033_exact : logarithmicWidth 138720706560 138964992000 =
    ⟨2127031053363419631384,2127031053363419631449⟩ := by
  change logI (138964992000 / 138720706560 : ℚ) = _
  have hp := rationalPoint 282725 282228 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (138964992000 / 138720706560 : ℚ) = 282725/282228 by norm_num,
    logI, hp]
  rfl

theorem w2034_exact : logarithmicWidth 138720706560 139209277440 =
    ⟨4250326297622803218186,4250326297622803218253⟩ := by
  change logI (139209277440 / 138720706560 : ℚ) = _
  have hp := rationalPoint 141611 141114 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (139209277440 / 138720706560 : ℚ) = 141611/141114 by norm_num,
    logI, hp]
  rfl

theorem w2035_exact : logarithmicWidth 138720706560 139697848320 =
    ⟨8485761689110202259066,8485761689110202259133⟩ := by
  change logI (139697848320 / 138720706560 : ℚ) = _
  have hp := rationalPoint 71054 70557 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (139697848320 / 138720706560 : ℚ) = 71054/70557 by norm_num,
    logI, hp]
  rfl

theorem w2036_exact : logarithmicWidth 138786570240 138967941120 =
    ⟨1578832832266399001752,1578832832266399001819⟩ := by
  change logI (138967941120 / 138786570240 : ℚ) = _
  have hp := rationalPoint 282731 282362 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (138967941120 / 138786570240 : ℚ) = 282731/282362 by norm_num,
    logI, hp]
  rfl

theorem w2037_exact : logarithmicWidth 138786570240 139149312000 =
    ⟨3155606429600842777352,3155606429600842777419⟩ := by
  change logI (139149312000 / 138786570240 : ℚ) = _
  have hp := rationalPoint 141550 141181 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (139149312000 / 138786570240 : ℚ) = 141550/141181 by norm_num,
    logI, hp]
  rfl

theorem w2038_exact : logarithmicWidth 138964992000 139209277440 =
    ⟨2123295244259383586798,2123295244259383586865⟩ := by
  change logI (139209277440 / 138964992000 : ℚ) = _
  have hp := rationalPoint 283222 282725 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (139209277440 / 138964992000 : ℚ) = 283222/282725 by norm_num,
    logI, hp]
  rfl

theorem w2039_exact : logarithmicWidth 138967941120 139149312000 =
    ⟨1576773597334443775594,1576773597334443775659⟩ := by
  change logI (139149312000 / 138967941120 : ℚ) = _
  have hp := rationalPoint 283100 282731 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (139149312000 / 138967941120 : ℚ) = 283100/282731 by norm_num,
    logI, hp]
  rfl

theorem w2040_exact : logarithmicWidth 139087380480 139638865920 =
    ⟨4783947447948185010672,4783947447948185010739⟩ := by
  change logI (139638865920 / 139087380480 : ℚ) = _
  have hp := rationalPoint 142048 141487 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (139638865920 / 139087380480 : ℚ) = 142048/141487 by norm_num,
    logI, hp]
  rfl

theorem w2041_exact : logarithmicWidth 139149312000 139330682880 =
    ⟨1574719727030716543012,1574719727030716543079⟩ := by
  change logI (139330682880 / 139149312000 : ℚ) = _
  have hp := rationalPoint 283469 283100 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (139330682880 / 139149312000 : ℚ) = 283469/283100 by norm_num,
    logI, hp]
  rfl

theorem w2042_exact : logarithmicWidth 139149312000 139512053760 =
    ⟨3147390927449661934534,3147390927449661934601⟩ := by
  change logI (139512053760 / 139149312000 : ℚ) = _
  have hp := rationalPoint 141919 141550 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (139512053760 / 139149312000 : ℚ) = 141919/141550 by norm_num,
    logI, hp]
  rfl

theorem w2043_exact : logarithmicWidth 139149312000 139874795520 =
    ⟨6286609019190804746144,6286609019190804746211⟩ := by
  change logI (139874795520 / 139149312000 : ℚ) = _
  have hp := rationalPoint 71144 70775 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (139874795520 / 139149312000 : ℚ) = 71144/70775 by norm_num,
    logI, hp]
  rfl

theorem w2044_exact : logarithmicWidth 139209277440 139453562880 =
    ⟨2119572534920960297786,2119572534920960297851⟩ := by
  change logI (139453562880 / 139209277440 : ℚ) = _
  have hp := rationalPoint 283719 283222 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (139453562880 / 139209277440 : ℚ) = 283719/283222 by norm_num,
    logI, hp]
  rfl

theorem w2045_exact : logarithmicWidth 139209277440 139697848320 =
    ⟨4235435391487399040878,4235435391487399040943⟩ := by
  change logI (139697848320 / 139209277440 : ℚ) = _
  have hp := rationalPoint 142108 141611 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (139697848320 / 139209277440 : ℚ) = 142108/141611 by norm_num,
    logI, hp]
  rfl

theorem w2046_exact : logarithmicWidth 139330682880 139512053760 =
    ⟨1572671200418945391520,1572671200418945391587⟩ := by
  change logI (139512053760 / 139330682880 : ℚ) = _
  have hp := rationalPoint 283838 283469 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (139512053760 / 139330682880 : ℚ) = 283838/283469 by norm_num,
    logI, hp]
  rfl

theorem w2047_exact : logarithmicWidth 139453562880 139697848320 =
    ⟨2115862856566438743086,2115862856566438743151⟩ := by
  change logI (139697848320 / 139453562880 : ℚ) = _
  have hp := rationalPoint 284216 283719 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (139697848320 / 139453562880 : ℚ) = 284216/283719 by norm_num,
    logI, hp]
  rfl

theorem w2048_exact : logarithmicWidth 139512053760 139693424640 =
    ⟨1570627996671659504080,1570627996671659504145⟩ := by
  change logI (139693424640 / 139512053760 : ℚ) = _
  have hp := rationalPoint 284207 283838 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (139693424640 / 139512053760 : ℚ) = 284207/283838 by norm_num,
    logI, hp]
  rfl

theorem w2049_exact : logarithmicWidth 139512053760 139874795520 =
    ⟨3139218091741142811606,3139218091741142811673⟩ := by
  change logI (139874795520 / 139512053760 : ℚ) = _
  have hp := rationalPoint 142288 141919 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (139874795520 / 139512053760 : ℚ) = 142288/141919 by norm_num,
    logI, hp]
  rfl

theorem w2050_exact : logarithmicWidth 139638865920 140741836800 =
    ⟨9511473795702689885690,9511473795702689885755⟩ := by
  change logI (140741836800 / 139638865920 : ℚ) = _
  have hp := rationalPoint 71585 71024 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (140741836800 / 139638865920 : ℚ) = 71585/71024 by norm_num,
    logI, hp]
  rfl

theorem w2051_exact : logarithmicWidth 139638865920 141844807680 =
    ⟨18948697899878441763206,18948697899878441763271⟩ := by
  change logI (141844807680 / 139638865920 : ℚ) = _
  have hp := rationalPoint 36073 35512 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (141844807680 / 139638865920 : ℚ) = 36073/35512 by norm_num,
    logI, hp]
  rfl

theorem w2052_exact : logarithmicWidth 139638865920 144050749440 =
    ⟨37604971555467866232228,37604971555467866232293⟩ := by
  change logI (144050749440 / 139638865920 : ℚ) = _
  have hp := rationalPoint 18317 17756 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (144050749440 / 139638865920 : ℚ) = 18317/17756 by norm_num,
    logI, hp]
  rfl

theorem w2053_exact : logarithmicWidth 139638865920 148462632960 =
    ⟨74075401431190833620568,74075401431190833620633⟩ := by
  change logI (148462632960 / 139638865920 : ℚ) = _
  have hp := rationalPoint 9439 8878 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (148462632960 / 139638865920 : ℚ) = 9439/8878 by norm_num,
    logI, hp]
  rfl

theorem w2054_exact : logarithmicWidth 139638865920 157286400000 =
    ⟨143872794860231258387180,143872794860231258387245⟩ := by
  change logI (157286400000 / 139638865920 : ℚ) = _
  have hp := rationalPoint 5000 4439 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (157286400000 / 139638865920 : ℚ) = 5000/4439 by norm_num,
    logI, hp]
  rfl

theorem w2055_exact : logarithmicWidth 139693424640 139874795520 =
    ⟨1568590095069483307524,1568590095069483307589⟩ := by
  change logI (139874795520 / 139693424640 : ℚ) = _
  have hp := rationalPoint 284576 284207 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (139874795520 / 139693424640 : ℚ) = 284576/284207 by norm_num,
    logI, hp]
  rfl

theorem w2056_exact : logarithmicWidth 139697848320 139942133760 =
    ⟨2112166140894794300026,2112166140894794300093⟩ := by
  change logI (139942133760 / 139697848320 : ℚ) = _
  have hp := rationalPoint 284713 284216 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (139942133760 / 139697848320 : ℚ) = 284713/284216 by norm_num,
    logI, hp]
  rfl

theorem w2057_exact : logarithmicWidth 139697848320 140186419200 =
    ⟨4220648460976291223838,4220648460976291223905⟩ := by
  change logI (140186419200 / 139697848320 : ℚ) = _
  have hp := rationalPoint 142605 142108 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (140186419200 / 139697848320 : ℚ) = 142605/142108 by norm_num,
    logI, hp]
  rfl

theorem w2058_exact : logarithmicWidth 139697848320 140674990080 =
    ⟨8426612881840105489968,8426612881840105490033⟩ := by
  change logI (140674990080 / 139697848320 : ℚ) = _
  have hp := rationalPoint 71551 71054 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (140674990080 / 139697848320 : ℚ) = 71551/71054 by norm_num,
    logI, hp]
  rfl

theorem w2059_exact : logarithmicWidth 139697848320 141652131840 =
    ⟨16794895828737109448626,16794895828737109448693⟩ := by
  change logI (141652131840 / 139697848320 : ℚ) = _
  have hp := rationalPoint 36024 35527 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (141652131840 / 139697848320 : ℚ) = 36024/35527 by norm_num,
    logI, hp]
  rfl

theorem w2060_exact : logarithmicWidth 139874795520 140056166400 =
    ⟨1566557475000436108932,1566557475000436108997⟩ := by
  change logI (140056166400 / 139874795520 : ℚ) = _
  have hp := rationalPoint 284945 284576 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (140056166400 / 139874795520 : ℚ) = 284945/284576 by norm_num,
    logI, hp]
  rfl

theorem w2061_exact : logarithmicWidth 139874795520 140237537280 =
    ⟨3131087590959673279212,3131087590959673279279⟩ := by
  change logI (140237537280 / 139874795520 : ℚ) = _
  have hp := rationalPoint 142657 142288 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (140237537280 / 139874795520 : ℚ) = 142657/142288 by norm_num,
    logI, hp]
  rfl

theorem w2062_exact : logarithmicWidth 139874795520 140600279040 =
    ⟨6254086687974918469022,6254086687974918469089⟩ := by
  change logI (140600279040 / 139874795520 : ℚ) = _
  have hp := rationalPoint 71513 71144 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (140600279040 / 139874795520 : ℚ) = 71513/71144 by norm_num,
    logI, hp]
  rfl

theorem w2063_exact : logarithmicWidth 139874795520 141325762560 =
    ⟨12475985807315625407250,12475985807315625407315⟩ := by
  change logI (141325762560 / 139874795520 : ℚ) = _
  have hp := rationalPoint 35941 35572 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (141325762560 / 139874795520 : ℚ) = 35941/35572 by norm_num,
    logI, hp]
  rfl

theorem w2064_exact : logarithmicWidth 139942133760 140186419200 =
    ⟨2108482320081496923810,2108482320081496923877⟩ := by
  change logI (140186419200 / 139942133760 : ℚ) = _
  have hp := rationalPoint 285210 284713 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (140186419200 / 139942133760 : ℚ) = 285210/284713 by norm_num,
    logI, hp]
  rfl

theorem w2065_exact : logarithmicWidth 140056166400 140237537280 =
    ⟨1564530115959237170278,1564530115959237170343⟩ := by
  change logI (140237537280 / 140056166400 : ℚ) = _
  have hp := rationalPoint 285314 284945 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (140237537280 / 140056166400 : ℚ) = 285314/284945 by norm_num,
    logI, hp]
  rfl

theorem w2066_exact : logarithmicWidth 140186419200 140430704640 =
    ⟨2104811326774363116076,2104811326774363116143⟩ := by
  change logI (140430704640 / 140186419200 : ℚ) = _
  have hp := rationalPoint 285707 285210 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (140430704640 / 140186419200 : ℚ) = 285707/285210 by norm_num,
    logI, hp]
  rfl

theorem w2067_exact : logarithmicWidth 140186419200 140674990080 =
    ⟨4205964420863814266124,4205964420863814266189⟩ := by
  change logI (140674990080 / 140186419200 : ℚ) = _
  have hp := rationalPoint 143102 142605 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (140674990080 / 140186419200 : ℚ) = 143102/142605 by norm_num,
    logI, hp]
  rfl

theorem w2068_exact : logarithmicWidth 140237537280 140418908160 =
    ⟨1562507997546616172130,1562507997546616172197⟩ := by
  change logI (140418908160 / 140237537280 : ℚ) = _
  have hp := rationalPoint 285683 285314 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (140418908160 / 140237537280 : ℚ) = 285683/285314 by norm_num,
    logI, hp]
  rfl

theorem w2069_exact : logarithmicWidth 140237537280 140600279040 =
    ⟨3122999097015245189806,3122999097015245189873⟩ := by
  change logI (140600279040 / 140237537280 : ℚ) = _
  have hp := rationalPoint 143026 142657 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (140600279040 / 140237537280 : ℚ) = 143026/142657 by norm_num,
    logI, hp]
  rfl

theorem w2070_exact : logarithmicWidth 140418908160 140600279040 =
    ⟨1560491099468629017674,1560491099468629017739⟩ := by
  change logI (140600279040 / 140418908160 : ℚ) = _
  have hp := rationalPoint 286052 285683 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (140600279040 / 140418908160 : ℚ) = 286052/285683 by norm_num,
    logI, hp]
  rfl

theorem w2071_exact : logarithmicWidth 140430704640 140674990080 =
    ⟨2101153094089451150042,2101153094089451150109⟩ := by
  change logI (140674990080 / 140430704640 : ℚ) = _
  have hp := rationalPoint 286204 285707 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (140674990080 / 140430704640 : ℚ) = 286204/285707 by norm_num,
    logI, hp]
  rfl

theorem w2072_exact : logarithmicWidth 140600279040 140781649920 =
    ⟨1558479401535978928958,1558479401535978929025⟩ := by
  change logI (140781649920 / 140600279040 : ℚ) = _
  have hp := rationalPoint 286421 286052 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (140781649920 / 140600279040 : ℚ) = 286421/286052 by norm_num,
    logI, hp]
  rfl

theorem w2073_exact : logarithmicWidth 140600279040 140963020800 =
    ⟨3114952285199321716538,3114952285199321716605⟩ := by
  change logI (140963020800 / 140600279040 : ℚ) = _
  have hp := rationalPoint 143395 143026 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (140963020800 / 140600279040 : ℚ) = 143395/143026 by norm_num,
    logI, hp]
  rfl

theorem w2074_exact : logarithmicWidth 140600279040 141325762560 =
    ⟨6221899119340706938222,6221899119340706938289⟩ := by
  change logI (141325762560 / 140600279040 : ℚ) = _
  have hp := rationalPoint 71882 71513 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (141325762560 / 140600279040 : ℚ) = 71882/71513 by norm_num,
    logI, hp]
  rfl

theorem w2075_exact : logarithmicWidth 140674990080 140919275520 =
    ⟨2097507555606999026838,2097507555606999026905⟩ := by
  change logI (140919275520 / 140674990080 : ℚ) = _
  have hp := rationalPoint 286701 286204 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (140919275520 / 140674990080 : ℚ) = 286701/286204 by norm_num,
    logI, hp]
  rfl

theorem w2076_exact : logarithmicWidth 140674990080 141163560960 =
    ⟨4191382200974403671830,4191382200974403671895⟩ := by
  change logI (141163560960 / 140674990080 : ℚ) = _
  have hp := rationalPoint 143599 143102 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (141163560960 / 140674990080 : ℚ) = 143599/143102 by norm_num,
    logI, hp]
  rfl

theorem w2077_exact : logarithmicWidth 140674990080 141652131840 =
    ⟨8368282946897003958654,8368282946897003958719⟩ := by
  change logI (141652131840 / 140674990080 : ℚ) = _
  have hp := rationalPoint 72048 71551 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (141652131840 / 140674990080 : ℚ) = 72048/71551 by norm_num,
    logI, hp]
  rfl

theorem w2078_exact : logarithmicWidth 140741836800 141844807680 =
    ⟨9437224104175751877514,9437224104175751877579⟩ := by
  change logI (141844807680 / 140741836800 : ℚ) = _
  have hp := rationalPoint 72146 71585 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (141844807680 / 140741836800 : ℚ) = 72146/71585 by norm_num,
    logI, hp]
  rfl

theorem w2079_exact : logarithmicWidth 140781649920 140963020800 =
    ⟨1556472883663342787570,1556472883663342787635⟩ := by
  change logI (140963020800 / 140781649920 : ℚ) = _
  have hp := rationalPoint 286790 286421 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (140963020800 / 140781649920 : ℚ) = 286790/286421 by norm_num,
    logI, hp]
  rfl

#print axioms w1952_exact
#print axioms w1953_exact
#print axioms w1954_exact
#print axioms w1955_exact
#print axioms w1956_exact
#print axioms w1957_exact
#print axioms w1958_exact
#print axioms w1959_exact
#print axioms w1960_exact
#print axioms w1961_exact
#print axioms w1962_exact
#print axioms w1963_exact
#print axioms w1964_exact
#print axioms w1965_exact
#print axioms w1966_exact
#print axioms w1967_exact
#print axioms w1968_exact
#print axioms w1969_exact
#print axioms w1970_exact
#print axioms w1971_exact
#print axioms w1972_exact
#print axioms w1973_exact
#print axioms w1974_exact
#print axioms w1975_exact
#print axioms w1976_exact
#print axioms w1977_exact
#print axioms w1978_exact
#print axioms w1979_exact
#print axioms w1980_exact
#print axioms w1981_exact
#print axioms w1982_exact
#print axioms w1983_exact
#print axioms w1984_exact
#print axioms w1985_exact
#print axioms w1986_exact
#print axioms w1987_exact
#print axioms w1988_exact
#print axioms w1989_exact
#print axioms w1990_exact
#print axioms w1991_exact
#print axioms w1992_exact
#print axioms w1993_exact
#print axioms w1994_exact
#print axioms w1995_exact
#print axioms w1996_exact
#print axioms w1997_exact
#print axioms w1998_exact
#print axioms w1999_exact
#print axioms w2000_exact
#print axioms w2001_exact
#print axioms w2002_exact
#print axioms w2003_exact
#print axioms w2004_exact
#print axioms w2005_exact
#print axioms w2006_exact
#print axioms w2007_exact
#print axioms w2008_exact
#print axioms w2009_exact
#print axioms w2010_exact
#print axioms w2011_exact
#print axioms w2012_exact
#print axioms w2013_exact
#print axioms w2014_exact
#print axioms w2015_exact
#print axioms w2016_exact
#print axioms w2017_exact
#print axioms w2018_exact
#print axioms w2019_exact
#print axioms w2020_exact
#print axioms w2021_exact
#print axioms w2022_exact
#print axioms w2023_exact
#print axioms w2024_exact
#print axioms w2025_exact
#print axioms w2026_exact
#print axioms w2027_exact
#print axioms w2028_exact
#print axioms w2029_exact
#print axioms w2030_exact
#print axioms w2031_exact
#print axioms w2032_exact
#print axioms w2033_exact
#print axioms w2034_exact
#print axioms w2035_exact
#print axioms w2036_exact
#print axioms w2037_exact
#print axioms w2038_exact
#print axioms w2039_exact
#print axioms w2040_exact
#print axioms w2041_exact
#print axioms w2042_exact
#print axioms w2043_exact
#print axioms w2044_exact
#print axioms w2045_exact
#print axioms w2046_exact
#print axioms w2047_exact
#print axioms w2048_exact
#print axioms w2049_exact
#print axioms w2050_exact
#print axioms w2051_exact
#print axioms w2052_exact
#print axioms w2053_exact
#print axioms w2054_exact
#print axioms w2055_exact
#print axioms w2056_exact
#print axioms w2057_exact
#print axioms w2058_exact
#print axioms w2059_exact
#print axioms w2060_exact
#print axioms w2061_exact
#print axioms w2062_exact
#print axioms w2063_exact
#print axioms w2064_exact
#print axioms w2065_exact
#print axioms w2066_exact
#print axioms w2067_exact
#print axioms w2068_exact
#print axioms w2069_exact
#print axioms w2070_exact
#print axioms w2071_exact
#print axioms w2072_exact
#print axioms w2073_exact
#print axioms w2074_exact
#print axioms w2075_exact
#print axioms w2076_exact
#print axioms w2077_exact
#print axioms w2078_exact
#print axioms w2079_exact

end ImbalancedChen.P2OriginalCompactQ80LogWidths1952To2079

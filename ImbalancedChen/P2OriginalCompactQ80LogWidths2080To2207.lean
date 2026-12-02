import ImbalancedChen.P2OriginalCompactQ80Arithmetic
import Mathlib.Tactic.NormNum

/-!
Exact source log32 certificate for immutable F031 width IDs 2080 through 2207.
Input-map SHA256: 4e91b1970e40f689f2ec3a84f2d6165c79bd0c3b5924354fd566f7745cba634e.
All inputs occur among the positive terminal leaves of the original 2M forest.
This is finite input arithmetic, not complete forest or compact endpoint closure.
-/
namespace ImbalancedChen.P2OriginalCompactQ80LogWidths2080To2207

open P2OriginalCompactQ80EncloserSourceOnly
open Certificates.P2HistoricQ80DefectLookup

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem rationalPoint (a b : ℤ) (hb : 0 < b)
    (hc : Nat.Coprime a.natAbs b.natAbs) :
    I80.point ((a : ℚ)/b) = ⟨a*scale/b,up (a*scale) b⟩ := by
  rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,
    Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc]

theorem w2080_exact : logarithmicWidth 140919275520 141163560960 =
    ⟨2093874645367404644986,2093874645367404645053⟩ := by
  change logI (141163560960 / 140919275520 : ℚ) = _
  have hp := rationalPoint 287198 286701 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (141163560960 / 140919275520 : ℚ) = 287198/286701 by norm_num,
    logI, hp]
  rfl

theorem w2081_exact : logarithmicWidth 140963020800 141144391680 =
    ⟨1554471525868702672588,1554471525868702672655⟩ := by
  change logI (141144391680 / 140963020800 : ℚ) = _
  have hp := rationalPoint 287159 286790 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (141144391680 / 140963020800 : ℚ) = 287159/286790 by norm_num,
    logI, hp]
  rfl

theorem w2082_exact : logarithmicWidth 140963020800 141325762560 =
    ⟨3106946834141385221680,3106946834141385221747⟩ := by
  change logI (141325762560 / 140963020800 : ℚ) = _
  have hp := rationalPoint 143764 143395 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (141325762560 / 140963020800 : ℚ) = 143764/143395 by norm_num,
    logI, hp]
  rfl

theorem w2083_exact : logarithmicWidth 141144391680 141325762560 =
    ⟨1552475308272682549086,1552475308272682549151⟩ := by
  change logI (141325762560 / 141144391680 : ℚ) = _
  have hp := rationalPoint 287528 287159 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (141325762560 / 141144391680 : ℚ) = 287528/287159 by norm_num,
    logI, hp]
  rfl

theorem w2084_exact : logarithmicWidth 141163560960 141407846400 =
    ⟨2090254297867247672064,2090254297867247672129⟩ := by
  change logI (141407846400 / 141163560960 : ℚ) = _
  have hp := rationalPoint 287695 287198 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (141407846400 / 141163560960 : ℚ) = 287695/287198 by norm_num,
    logI, hp]
  rfl

theorem w2085_exact : logarithmicWidth 141163560960 141652131840 =
    ⟨4176900745922600286818,4176900745922600286885⟩ := by
  change logI (141652131840 / 141163560960 : ℚ) = _
  have hp := rationalPoint 144096 143599 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (141652131840 / 141163560960 : ℚ) = 144096/143599 by norm_num,
    logI, hp]
  rfl

theorem w2086_exact : logarithmicWidth 141325762560 141507133440 =
    ⟨1550484211097890060954,1550484211097890061021⟩ := by
  change logI (141507133440 / 141325762560 : ℚ) = _
  have hp := rationalPoint 287897 287528 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (141507133440 / 141325762560 : ℚ) = 287897/287528 by norm_num,
    logI, hp]
  rfl

theorem w2087_exact : logarithmicWidth 141325762560 141688504320 =
    ⟨3098982425766153443198,3098982425766153443265⟩ := by
  change logI (141688504320 / 141325762560 : ℚ) = _
  have hp := rationalPoint 144133 143764 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (141688504320 / 141325762560 : ℚ) = 144133/143764 by norm_num,
    logI, hp]
  rfl

theorem w2088_exact : logarithmicWidth 141325762560 142051246080 =
    ⟨6190041171017605480996,6190041171017605481061⟩ := by
  change logI (142051246080 / 141325762560 : ℚ) = _
  have hp := rationalPoint 72251 71882 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (142051246080 / 141325762560 : ℚ) = 72251/71882 by norm_num,
    logI, hp]
  rfl

theorem w2089_exact : logarithmicWidth 141325762560 142776729600 =
    ⟨12348548976536556061916,12348548976536556061981⟩ := by
  change logI (142776729600 / 141325762560 : ℚ) = _
  have hp := rationalPoint 36310 35941 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (142776729600 / 141325762560 : ℚ) = 36310/35941 by norm_num,
    logI, hp]
  rfl

theorem w2090_exact : logarithmicWidth 141407846400 141652131840 =
    ⟨2086646448055352614754,2086646448055352614821⟩ := by
  change logI (141652131840 / 141407846400 : ℚ) = _
  have hp := rationalPoint 288192 287695 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (141652131840 / 141407846400 : ℚ) = 288192/287695 by norm_num,
    logI, hp]
  rfl

theorem w2091_exact : logarithmicWidth 141507133440 141688504320 =
    ⟨1548498214668263382242,1548498214668263382307⟩ := by
  change logI (141688504320 / 141507133440 : ℚ) = _
  have hp := rationalPoint 288266 287897 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (141688504320 / 141507133440 : ℚ) = 288266/287897 by norm_num,
    logI, hp]
  rfl

theorem w2092_exact : logarithmicWidth 141652131840 141896417280 =
    ⟨2083051031328892590342,2083051031328892590407⟩ := by
  change logI (141896417280 / 141652131840 : ℚ) = _
  have hp := rationalPoint 288689 288192 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (141896417280 / 141652131840 : ℚ) = 288689/288192 by norm_num,
    logI, hp]
  rfl

theorem w2093_exact : logarithmicWidth 141652131840 142140702720 =
    ⟨4162519014858425899898,4162519014858425899963⟩ := by
  change logI (142140702720 / 141652131840 : ℚ) = _
  have hp := rationalPoint 144593 144096 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (142140702720 / 141652131840 : ℚ) = 144593/144096 by norm_num,
    logI, hp]
  rfl

theorem w2094_exact : logarithmicWidth 141652131840 142629273600 =
    ⟨8310754996076426993006,8310754996076426993073⟩ := by
  change logI (142629273600 / 141652131840 : ℚ) = _
  have hp := rationalPoint 72545 72048 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (142629273600 / 141652131840 : ℚ) = 72545/72048 by norm_num,
    logI, hp]
  rfl

theorem w2095_exact : logarithmicWidth 141652131840 143606415360 =
    ⟨16564767598478485742598,16564767598478485742663⟩ := by
  change logI (143606415360 / 141652131840 : ℚ) = _
  have hp := rationalPoint 36521 36024 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (143606415360 / 141652131840 : ℚ) = 36521/36024 by norm_num,
    logI, hp]
  rfl

theorem w2096_exact : logarithmicWidth 141652131840 145560698880 =
    ⟨32905628374491802704100,32905628374491802704167⟩ := by
  change logI (145560698880 / 141652131840 : ℚ) = _
  have hp := rationalPoint 18509 18012 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (145560698880 / 141652131840 : ℚ) = 18509/18012 by norm_num,
    logI, hp]
  rfl

theorem w2097_exact : logarithmicWidth 141652131840 149469265920 =
    ⟨64939283555022520026326,64939283555022520026391⟩ := by
  change logI (149469265920 / 141652131840 : ℚ) = _
  have hp := rationalPoint 9503 9006 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (149469265920 / 141652131840 : ℚ) = 9503/9006 by norm_num,
    logI, hp]
  rfl

theorem w2098_exact : logarithmicWidth 141688504320 141869875200 =
    ⟨1546517299408423081748,1546517299408423081813⟩ := by
  change logI (141869875200 / 141688504320 : ℚ) = _
  have hp := rationalPoint 288635 288266 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (141869875200 / 141688504320 : ℚ) = 288635/288266 by norm_num,
    logI, hp]
  rfl

theorem w2099_exact : logarithmicWidth 141688504320 142051246080 =
    ⟨3091058745251452037792,3091058745251452037857⟩ := by
  change logI (142051246080 / 141688504320 : ℚ) = _
  have hp := rationalPoint 144502 144133 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (142051246080 / 141688504320 : ℚ) = 144502/144133 by norm_num,
    logI, hp]
  rfl

theorem w2100_exact : logarithmicWidth 141844807680 142947778560 =
    ⟨9364124674131573367282,9364124674131573367349⟩ := by
  change logI (142947778560 / 141844807680 : ℚ) = _
  have hp := rationalPoint 72707 72146 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (142947778560 / 141844807680 : ℚ) = 72707/72146 by norm_num,
    logI, hp]
  rfl

theorem w2101_exact : logarithmicWidth 141844807680 144050749440 =
    ⟨18656273655589424469012,18656273655589424469077⟩ := by
  change logI (144050749440 / 141844807680 : ℚ) = _
  have hp := rationalPoint 36634 36073 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (144050749440 / 141844807680 : ℚ) = 36634/36073 by norm_num,
    logI, hp]
  rfl

theorem w2102_exact : logarithmicWidth 141869875200 142051246080 =
    ⟨1544541445843028956040,1544541445843028956107⟩ := by
  change logI (142051246080 / 141869875200 : ℚ) = _
  have hp := rationalPoint 289004 288635 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (142051246080 / 141869875200 : ℚ) = 289004/288635 by norm_num,
    logI, hp]
  rfl

theorem w2103_exact : logarithmicWidth 141896417280 142140702720 =
    ⟨2079467983529533309552,2079467983529533309617⟩ := by
  change logI (142140702720 / 141896417280 : ℚ) = _
  have hp := rationalPoint 289186 288689 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (142140702720 / 141896417280 : ℚ) = 289186/288689 by norm_num,
    logI, hp]
  rfl

theorem w2104_exact : logarithmicWidth 142051246080 142232616960 =
    ⟨1542570634596141786478,1542570634596141786545⟩ := by
  change logI (142232616960 / 142051246080 : ℚ) = _
  have hp := rationalPoint 289373 289004 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (142232616960 / 142051246080 : ℚ) = 289373/289004 by norm_num,
    logI, hp]
  rfl

theorem w2105_exact : logarithmicWidth 142051246080 142413987840 =
    ⟨3083175480986731762830,3083175480986731762897⟩ := by
  change logI (142413987840 / 142051246080 : ℚ) = _
  have hp := rationalPoint 144871 144502 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (142413987840 / 142051246080 : ℚ) = 144871/144502 by norm_num,
    logI, hp]
  rfl

theorem w2106_exact : logarithmicWidth 142051246080 142776729600 =
    ⟨6158507805518950580916,6158507805518950580981⟩ := by
  change logI (142776729600 / 142051246080 : ℚ) = _
  have hp := rationalPoint 72620 72251 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (142776729600 / 142051246080 : ℚ) = 72620/72251 by norm_num,
    logI, hp]
  rfl

theorem w2107_exact : logarithmicWidth 142140702720 142384988160 =
    ⟨2075897240939616787450,2075897240939616787515⟩ := by
  change logI (142384988160 / 142140702720 : ℚ) = _
  have hp := rationalPoint 289683 289186 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (142384988160 / 142140702720 : ℚ) = 289683/289186 by norm_num,
    logI, hp]
  rfl

theorem w2108_exact : logarithmicWidth 142140702720 142629273600 =
    ⟨4148235981218001093104,4148235981218001093171⟩ := by
  change logI (142629273600 / 142140702720 : ℚ) = _
  have hp := rationalPoint 145090 144593 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (142629273600 / 142140702720 : ℚ) = 145090/144593 by norm_num,
    logI, hp]
  rfl

theorem w2109_exact : logarithmicWidth 142232616960 142413987840 =
    ⟨1540604846390589976350,1540604846390589976415⟩ := by
  change logI (142413987840 / 142232616960 : ℚ) = _
  have hp := rationalPoint 289742 289373 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (142413987840 / 142232616960 : ℚ) = 289742/289373 by norm_num,
    logI, hp]
  rfl

theorem w2110_exact : logarithmicWidth 142384988160 142629273600 =
    ⟨2072338740278384305650,2072338740278384305717⟩ := by
  change logI (142629273600 / 142384988160 : ℚ) = _
  have hp := rationalPoint 290180 289683 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (142629273600 / 142384988160 : ℚ) = 290180/289683 by norm_num,
    logI, hp]
  rfl

theorem w2111_exact : logarithmicWidth 142413987840 142595358720 =
    ⟨1538644062047341024648,1538644062047341024713⟩ := by
  change logI (142595358720 / 142413987840 : ℚ) = _
  have hp := rationalPoint 290111 289742 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (142595358720 / 142413987840 : ℚ) = 290111/289742 by norm_num,
    logI, hp]
  rfl

theorem w2112_exact : logarithmicWidth 142413987840 142776729600 =
    ⟨3075332324532218818080,3075332324532218818147⟩ := by
  change logI (142776729600 / 142413987840 : ℚ) = _
  have hp := rationalPoint 145240 144871 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (142776729600 / 142413987840 : ℚ) = 145240/144871 by norm_num,
    logI, hp]
  rfl

theorem w2113_exact : logarithmicWidth 142595358720 142776729600 =
    ⟨1536688262484877793428,1536688262484877793495⟩ := by
  change logI (142776729600 / 142595358720 : ℚ) = _
  have hp := rationalPoint 290480 290111 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (142776729600 / 142595358720 : ℚ) = 290480/290111 by norm_num,
    logI, hp]
  rfl

theorem w2114_exact : logarithmicWidth 142629273600 142873559040 =
    ⟨2068792418698238155670,2068792418698238155737⟩ := by
  change logI (142873559040 / 142629273600 : ℚ) = _
  have hp := rationalPoint 290677 290180 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (142873559040 / 142629273600 : ℚ) = 290677/290180 by norm_num,
    logI, hp]
  rfl

theorem w2115_exact : logarithmicWidth 142629273600 143117844480 =
    ⟨4134050632479279855294,4134050632479279855361⟩ := by
  change logI (143117844480 / 142629273600 : ℚ) = _
  have hp := rationalPoint 145587 145090 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (143117844480 / 142629273600 : ℚ) = 145587/145090 by norm_num,
    logI, hp]
  rfl

theorem w2116_exact : logarithmicWidth 142629273600 143606415360 =
    ⟨8254012602402058749586,8254012602402058749651⟩ := by
  change logI (143606415360 / 142629273600 : ℚ) = _
  have hp := rationalPoint 73042 72545 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (143606415360 / 142629273600 : ℚ) = 73042/72545 by norm_num,
    logI, hp]
  rfl

theorem w2117_exact : logarithmicWidth 142776729600 142958100480 =
    ⟨1534737428718579526166,1534737428718579526231⟩ := by
  change logI (142958100480 / 142776729600 : ℚ) = _
  have hp := rationalPoint 290849 290480 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (142958100480 / 142776729600 : ℚ) = 290849/290480 by norm_num,
    logI, hp]
  rfl

theorem w2118_exact : logarithmicWidth 142776729600 143139471360 =
    ⟨3067528970578687101100,3067528970578687101167⟩ := by
  change logI (143139471360 / 142776729600 : ℚ) = _
  have hp := rationalPoint 145609 145240 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (143139471360 / 142776729600 : ℚ) = 145609/145240 by norm_num,
    logI, hp]
  rfl

theorem w2119_exact : logarithmicWidth 142776729600 143502213120 =
    ⟨6127294087486528459042,6127294087486528459107⟩ := by
  change logI (143502213120 / 142776729600 : ℚ) = _
  have hp := rationalPoint 72989 72620 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (143502213120 / 142776729600 : ℚ) = 72989/72620 by norm_num,
    logI, hp]
  rfl

theorem w2120_exact : logarithmicWidth 142776729600 144227696640 =
    ⟨12223689268601998933748,12223689268601998933815⟩ := by
  change logI (144227696640 / 142776729600 : ℚ) = _
  have hp := rationalPoint 36679 36310 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (144227696640 / 142776729600 : ℚ) = 36679/36310 by norm_num,
    logI, hp]
  rfl

theorem w2121_exact : logarithmicWidth 142873559040 143117844480 =
    ⟨2065258213781041699618,2065258213781041699683⟩ := by
  change logI (143117844480 / 142873559040 : ℚ) = _
  have hp := rationalPoint 291174 290677 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (143117844480 / 142873559040 : ℚ) = 291174/290677 by norm_num,
    logI, hp]
  rfl

theorem w2122_exact : logarithmicWidth 142947778560 144050749440 =
    ⟨9292148981457851101726,9292148981457851101791⟩ := by
  change logI (144050749440 / 142947778560 : ℚ) = _
  have hp := rationalPoint 73268 72707 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (144050749440 / 142947778560 : ℚ) = 73268/72707 by norm_num,
    logI, hp]
  rfl

theorem w2123_exact : logarithmicWidth 142958100480 143139471360 =
    ⟨1532791541860107574930,1532791541860107574997⟩ := by
  change logI (143139471360 / 142958100480 : ℚ) = _
  have hp := rationalPoint 291218 290849 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (143139471360 / 142958100480 : ℚ) = 291218/290849 by norm_num,
    logI, hp]
  rfl

theorem w2124_exact : logarithmicWidth 143117844480 143362129920 =
    ⟨2061736063534457290866,2061736063534457290931⟩ := by
  change logI (143362129920 / 143117844480 : ℚ) = _
  have hp := rationalPoint 291671 291174 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (143362129920 / 143117844480 : ℚ) = 291671/291174 by norm_num,
    logI, hp]
  rfl

theorem w2125_exact : logarithmicWidth 143117844480 143606415360 =
    ⟨4119961969922778894286,4119961969922778894353⟩ := by
  change logI (143606415360 / 143117844480 : ℚ) = _
  have hp := rationalPoint 146084 145587 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (143606415360 / 143117844480 : ℚ) = 146084/145587 by norm_num,
    logI, hp]
  rfl

theorem w2126_exact : logarithmicWidth 143139471360 143320842240 =
    ⟨1530850583116795794674,1530850583116795794741⟩ := by
  change logI (143320842240 / 143139471360 : ℚ) = _
  have hp := rationalPoint 291587 291218 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (143320842240 / 143139471360 : ℚ) = 291587/291218 by norm_num,
    logI, hp]
  rfl

theorem w2127_exact : logarithmicWidth 143139471360 143502213120 =
    ⟨3059765116907841357938,3059765116907841358005⟩ := by
  change logI (143502213120 / 143139471360 : ℚ) = _
  have hp := rationalPoint 145978 145609 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (143502213120 / 143139471360 : ℚ) = 145978/145609 by norm_num,
    logI, hp]
  rfl

theorem w2128_exact : logarithmicWidth 143320842240 143502213120 =
    ⟨1528914533791045563258,1528914533791045563323⟩ := by
  change logI (143502213120 / 143320842240 : ℚ) = _
  have hp := rationalPoint 291956 291587 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (143502213120 / 143320842240 : ℚ) = 291956/291587 by norm_num,
    logI, hp]
  rfl

theorem w2129_exact : logarithmicWidth 143362129920 143606415360 =
    ⟨2058225906388321603418,2058225906388321603485⟩ := by
  change logI (143606415360 / 143362129920 : ℚ) = _
  have hp := rationalPoint 292168 291671 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (143606415360 / 143362129920 : ℚ) = 292168/291671 by norm_num,
    logI, hp]
  rfl

theorem w2130_exact : logarithmicWidth 143502213120 143683584000 =
    ⟨1526983375279725386378,1526983375279725386445⟩ := by
  change logI (143683584000 / 143502213120 : ℚ) = _
  have hp := rationalPoint 292325 291956 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (143683584000 / 143502213120 : ℚ) = 292325/291956 by norm_num,
    logI, hp]
  rfl

theorem w2131_exact : logarithmicWidth 143502213120 143864954880 =
    ⟨3052040464353300433244,3052040464353300433311⟩ := by
  change logI (143864954880 / 143502213120 : ℚ) = _
  have hp := rationalPoint 146347 145978 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (143864954880 / 143502213120 : ℚ) = 146347/145978 by norm_num,
    logI, hp]
  rfl

theorem w2132_exact : logarithmicWidth 143502213120 144227696640 =
    ⟨6096395181115470474702,6096395181115470474767⟩ := by
  change logI (144227696640 / 143502213120 : ℚ) = _
  have hp := rationalPoint 73358 72989 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (144227696640 / 143502213120 : ℚ) = 73358/72989 by norm_num,
    logI, hp]
  rfl

theorem w2133_exact : logarithmicWidth 143606415360 143850700800 =
    ⟨2054727681191057924986,2054727681191057925051⟩ := by
  change logI (143850700800 / 143606415360 : ℚ) = _
  have hp := rationalPoint 292665 292168 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (143850700800 / 143606415360 : ℚ) = 292665/292168 by norm_num,
    logI, hp]
  rfl

theorem w2134_exact : logarithmicWidth 143606415360 144094986240 =
    ⟨4105969008397182899644,4105969008397182899711⟩ := by
  change logI (144094986240 / 143606415360 : ℚ) = _
  have hp := rationalPoint 146581 146084 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (144094986240 / 143606415360 : ℚ) = 146581/146084 by norm_num,
    logI, hp]
  rfl

theorem w2135_exact : logarithmicWidth 143606415360 144583557120 =
    ⟨8198039784486893123300,8198039784486893123367⟩ := by
  change logI (144583557120 / 143606415360 : ℚ) = _
  have hp := rationalPoint 73539 73042 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (144583557120 / 143606415360 : ℚ) = 73539/73042 by norm_num,
    logI, hp]
  rfl

theorem w2136_exact : logarithmicWidth 143606415360 145560698880 =
    ⟨16340860776013316961498,16340860776013316961565⟩ := by
  change logI (145560698880 / 143606415360 : ℚ) = _
  have hp := rationalPoint 37018 36521 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (145560698880 / 143606415360 : ℚ) = 37018/36521 by norm_num,
    logI, hp]
  rfl

theorem w2137_exact : logarithmicWidth 143683584000 143864954880 =
    ⟨1525057089073575046860,1525057089073575046927⟩ := by
  change logI (143864954880 / 143683584000 : ℚ) = _
  have hp := rationalPoint 292694 292325 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (143864954880 / 143683584000 : ℚ) = 292694/292325 by norm_num,
    logI, hp]
  rfl

theorem w2138_exact : logarithmicWidth 143850700800 144094986240 =
    ⟨2051241327206124974654,2051241327206124974721⟩ := by
  change logI (144094986240 / 143850700800 : ℚ) = _
  have hp := rationalPoint 293162 292665 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (144094986240 / 143850700800 : ℚ) = 293162/292665 by norm_num,
    logI, hp]
  rfl

theorem w2139_exact : logarithmicWidth 143864954880 144046325760 =
    ⟨1523135656756614258276,1523135656756614258341⟩ := by
  change logI (144046325760 / 143864954880 : ℚ) = _
  have hp := rationalPoint 293063 292694 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (144046325760 / 143864954880 : ℚ) = 293063/292694 by norm_num,
    logI, hp]
  rfl

theorem w2140_exact : logarithmicWidth 143864954880 144227696640 =
    ⟨3044354716762170041452,3044354716762170041519⟩ := by
  change logI (144227696640 / 143864954880 : ℚ) = _
  have hp := rationalPoint 146716 146347 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (144227696640 / 143864954880 : ℚ) = 146716/146347 by norm_num,
    logI, hp]
  rfl

theorem w2141_exact : logarithmicWidth 144046325760 144227696640 =
    ⟨1521219060005555783174,1521219060005555783239⟩ := by
  change logI (144227696640 / 144046325760 : ℚ) = _
  have hp := rationalPoint 293432 293063 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (144227696640 / 144046325760 : ℚ) = 293432/293063 by norm_num,
    logI, hp]
  rfl

theorem w2142_exact : logarithmicWidth 144050749440 145153720320 =
    ⟨9221271311325590616508,9221271311325590616573⟩ := by
  change logI (145153720320 / 144050749440 : ℚ) = _
  have hp := rationalPoint 73829 73268 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (145153720320 / 144050749440 : ℚ) = 73829/73268 by norm_num,
    logI, hp]
  rfl

theorem w2143_exact : logarithmicWidth 144050749440 146256691200 =
    ⟨18372738038882915664630,18372738038882915664697⟩ := by
  change logI (146256691200 / 144050749440 : ℚ) = _
  have hp := rationalPoint 37195 36634 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (146256691200 / 144050749440 : ℚ) = 37195/36634 by norm_num,
    logI, hp]
  rfl

theorem w2144_exact : logarithmicWidth 144050749440 148462632960 =
    ⟨36470429875722967388332,36470429875722967388397⟩ := by
  change logI (148462632960 / 144050749440 : ℚ) = _
  have hp := rationalPoint 18878 18317 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (148462632960 / 144050749440 : ℚ) = 18878/18317 by norm_num,
    logI, hp]
  rfl

theorem w2145_exact : logarithmicWidth 144094986240 144339271680 =
    ⟨2047766784108501812162,2047766784108501812229⟩ := by
  change logI (144339271680 / 144094986240 : ℚ) = _
  have hp := rationalPoint 293659 293162 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (144339271680 / 144094986240 : ℚ) = 293659/293162 by norm_num,
    logI, hp]
  rfl

theorem w2146_exact : logarithmicWidth 144094986240 144583557120 =
    ⟨4092070776089710223654,4092070776089710223719⟩ := by
  change logI (144583557120 / 144094986240 : ℚ) = _
  have hp := rationalPoint 147078 146581 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (144583557120 / 144094986240 : ℚ) = 147078/146581 by norm_num,
    logI, hp]
  rfl

theorem w2147_exact : logarithmicWidth 144227696640 144409067520 =
    ⟨1519307280589222976680,1519307280589222976747⟩ := by
  change logI (144409067520 / 144227696640 : ℚ) = _
  have hp := rationalPoint 293801 293432 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (144409067520 / 144227696640 : ℚ) = 293801/293432 by norm_num,
    logI, hp]
  rfl

theorem w2148_exact : logarithmicWidth 144227696640 144590438400 =
    ⟨3036707580957194693258,3036707580957194693325⟩ := by
  change logI (144590438400 / 144227696640 : ℚ) = _
  have hp := rationalPoint 147085 146716 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (144590438400 / 144227696640 : ℚ) = 147085/146716 by norm_num,
    logI, hp]
  rfl

theorem w2149_exact : logarithmicWidth 144227696640 144953180160 =
    ⟨6065806347656673312590,6065806347656673312655⟩ := by
  change logI (144953180160 / 144227696640 : ℚ) = _
  have hp := rationalPoint 73727 73358 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (144953180160 / 144227696640 : ℚ) = 73727/73358 by norm_num,
    logI, hp]
  rfl

theorem w2150_exact : logarithmicWidth 144227696640 145678663680 =
    ⟨12101329290650707948708,12101329290650707948775⟩ := by
  change logI (145678663680 / 144227696640 : ℚ) = _
  have hp := rationalPoint 37048 36679 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (145678663680 / 144227696640 : ℚ) = 37048/36679 by norm_num,
    logI, hp]
  rfl

theorem w2151_exact : logarithmicWidth 144339271680 144583557120 =
    ⟨2044303991981208411484,2044303991981208411551⟩ := by
  change logI (144583557120 / 144339271680 : ℚ) = _
  have hp := rationalPoint 294156 293659 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (144583557120 / 144339271680 : ℚ) = 294156/293659 by norm_num,
    logI, hp]
  rfl

theorem w2152_exact : logarithmicWidth 144409067520 144590438400 =
    ⟨1517400300367971716572,1517400300367971716639⟩ := by
  change logI (144590438400 / 144409067520 : ℚ) = _
  have hp := rationalPoint 294170 293801 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (144590438400 / 144409067520 : ℚ) = 294170/293801 by norm_num,
    logI, hp]
  rfl

theorem w2153_exact : logarithmicWidth 144583557120 144827842560 =
    ⟨2040852891311861477330,2040852891311861477395⟩ := by
  change logI (144827842560 / 144583557120 : ℚ) = _
  have hp := rationalPoint 294653 294156 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (144827842560 / 144583557120 : ℚ) = 294653/294156 by norm_num,
    logI, hp]
  rfl

theorem w2154_exact : logarithmicWidth 144583557120 145072128000 =
    ⟨4078266314301126566100,4078266314301126566167⟩ := by
  change logI (145072128000 / 144583557120 : ℚ) = _
  have hp := rationalPoint 147575 147078 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (145072128000 / 144583557120 : ℚ) = 147575/147078 by norm_num,
    logI, hp]
  rfl

theorem w2155_exact : logarithmicWidth 144583557120 145560698880 =
    ⟨8142820991526423838194,8142820991526423838259⟩ := by
  change logI (145560698880 / 144583557120 : ℚ) = _
  have hp := rationalPoint 74036 73539 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (145560698880 / 144583557120 : ℚ) = 74036/73539 by norm_num,
    logI, hp]
  rfl

theorem w2156_exact : logarithmicWidth 144590438400 144771809280 =
    ⟨1515498101293116681316,1515498101293116681381⟩ := by
  change logI (144771809280 / 144590438400 : ℚ) = _
  have hp := rationalPoint 294539 294170 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (144771809280 / 144590438400 : ℚ) = 294539/294170 by norm_num,
    logI, hp]
  rfl

theorem w2157_exact : logarithmicWidth 144590438400 144953180160 =
    ⟨3029098766699478619330,3029098766699478619395⟩ := by
  change logI (144953180160 / 144590438400 : ℚ) = _
  have hp := rationalPoint 147454 147085 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (144953180160 / 144590438400 : ℚ) = 147454/147085 by norm_num,
    logI, hp]
  rfl

theorem w2158_exact : logarithmicWidth 144771809280 144953180160 =
    ⟨1513600665406361938010,1513600665406361938075⟩ := by
  change logI (144953180160 / 144771809280 : ℚ) = _
  have hp := rationalPoint 294908 294539 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (144953180160 / 144771809280 : ℚ) = 294908/294539 by norm_num,
    logI, hp]
  rfl

theorem w2159_exact : logarithmicWidth 144827842560 145072128000 =
    ⟨2037413422989265088768,2037413422989265088833⟩ := by
  change logI (145072128000 / 144827842560 : ℚ) = _
  have hp := rationalPoint 295150 294653 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (145072128000 / 144827842560 : ℚ) = 295150/294653 by norm_num,
    logI, hp]
  rfl

theorem w2160_exact : logarithmicWidth 144953180160 145134551040 =
    ⟨1511707974839235802446,1511707974839235802511⟩ := by
  change logI (145134551040 / 144953180160 : ℚ) = _
  have hp := rationalPoint 295277 294908 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (145134551040 / 144953180160 : ℚ) = 295277/294908 by norm_num,
    logI, hp]
  rfl

theorem w2161_exact : logarithmicWidth 144953180160 145315921920 =
    ⟨3021527986651765736456,3021527986651765736521⟩ := by
  change logI (145315921920 / 144953180160 : ℚ) = _
  have hp := rationalPoint 147823 147454 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (145315921920 / 144953180160 : ℚ) = 147823/147454 by norm_num,
    logI, hp]
  rfl

theorem w2162_exact : logarithmicWidth 144953180160 145678663680 =
    ⟨6035522942994034636112,6035522942994034636179⟩ := by
  change logI (145678663680 / 144953180160 : ℚ) = _
  have hp := rationalPoint 74096 73727 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (145678663680 / 144953180160 : ℚ) = 74096/73727 by norm_num,
    logI, hp]
  rfl

theorem w2163_exact : logarithmicWidth 145072128000 145316413440 =
    ⟨2033985528300035759808,2033985528300035759873⟩ := by
  change logI (145316413440 / 145072128000 : ℚ) = _
  have hp := rationalPoint 295647 295150 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (145316413440 / 145072128000 : ℚ) = 295647/295150 by norm_num,
    logI, hp]
  rfl

theorem w2164_exact : logarithmicWidth 145072128000 145560698880 =
    ⟨4064554677225297272088,4064554677225297272155⟩ := by
  change logI (145560698880 / 145072128000 : ℚ) = _
  have hp := rationalPoint 148072 147575 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (145560698880 / 145072128000 : ℚ) = 148072/147575 by norm_num,
    logI, hp]
  rfl

theorem w2165_exact : logarithmicWidth 145134551040 145315921920 =
    ⟨1509820011812529934004,1509820011812529934069⟩ := by
  change logI (145315921920 / 145134551040 : ℚ) = _
  have hp := rationalPoint 295646 295277 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (145315921920 / 145134551040 : ℚ) = 295646/295277 by norm_num,
    logI, hp]
  rfl

theorem w2166_exact : logarithmicWidth 145153720320 146256691200 =
    ⟨9151466727557325048114,9151466727557325048179⟩ := by
  change logI (146256691200 / 145153720320 : ℚ) = _
  have hp := rationalPoint 74390 73829 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (146256691200 / 145153720320 : ℚ) = 74390/73829 by norm_num,
    logI, hp]
  rfl

theorem w2167_exact : logarithmicWidth 145315921920 145497292800 =
    ⟨1507936758635742628338,1507936758635742628403⟩ := by
  change logI (145497292800 / 145315921920 : ℚ) = _
  have hp := rationalPoint 296015 295646 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (145497292800 / 145315921920 : ℚ) = 296015/295646 by norm_num,
    logI, hp]
  rfl

theorem w2168_exact : logarithmicWidth 145315921920 145678663680 =
    ⟨3013994956342268899658,3013994956342268899723⟩ := by
  change logI (145678663680 / 145315921920 : ℚ) = _
  have hp := rationalPoint 148192 147823 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (145678663680 / 145315921920 : ℚ) = 148192/147823 by norm_num,
    logI, hp]
  rfl

theorem w2169_exact : logarithmicWidth 145316413440 145560698880 =
    ⟨2030569148925261512274,2030569148925261512341⟩ := by
  change logI (145560698880 / 145316413440 : ℚ) = _
  have hp := rationalPoint 296144 295647 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (145560698880 / 145316413440 : ℚ) = 296144/295647 by norm_num,
    logI, hp]
  rfl

theorem w2170_exact : logarithmicWidth 145497292800 145678663680 =
    ⟨1506058197706526271318,1506058197706526271383⟩ := by
  change logI (145678663680 / 145497292800 : ℚ) = _
  have hp := rationalPoint 296384 296015 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (145678663680 / 145497292800 : ℚ) = 296384/296015 by norm_num,
    logI, hp]
  rfl

theorem w2171_exact : logarithmicWidth 145560698880 145804984320 =
    ⟨2027164226937194561758,2027164226937194561825⟩ := by
  change logI (145804984320 / 145560698880 : ℚ) = _
  have hp := rationalPoint 296641 296144 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (145804984320 / 145560698880 : ℚ) = 296641/296144 by norm_num,
    logI, hp]
  rfl

theorem w2172_exact : logarithmicWidth 145560698880 146049269760 =
    ⟨4050934931733171784490,4050934931733171784557⟩ := by
  change logI (146049269760 / 145560698880 : ℚ) = _
  have hp := rationalPoint 148569 148072 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (146049269760 / 145560698880 : ℚ) = 148569/148072 by norm_num,
    logI, hp]
  rfl

theorem w2173_exact : logarithmicWidth 145560698880 146537840640 =
    ⟨8088341088894268421578,8088341088894268421643⟩ := by
  change logI (146537840640 / 145560698880 : ℚ) = _
  have hp := rationalPoint 74533 74036 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (146537840640 / 145560698880 : ℚ) = 74533/74036 by norm_num,
    logI, hp]
  rfl

theorem w2174_exact : logarithmicWidth 145560698880 147514982400 =
    ⟨16122926433206467087582,16122926433206467087647⟩ := by
  change logI (147514982400 / 145560698880 : ℚ) = _
  have hp := rationalPoint 37515 37018 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (147514982400 / 145560698880 : ℚ) = 37515/37018 by norm_num,
    logI, hp]
  rfl

theorem w2175_exact : logarithmicWidth 145560698880 149469265920 =
    ⟨32033655180530717322220,32033655180530717322285⟩ := by
  change logI (149469265920 / 145560698880 : ℚ) = _
  have hp := rationalPoint 19006 18509 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (149469265920 / 145560698880 : ℚ) = 19006/18509 by norm_num,
    logI, hp]
  rfl

theorem w2176_exact : logarithmicWidth 145678663680 145860034560 =
    ⟨1504184311510138917918,1504184311510138917985⟩ := by
  change logI (145860034560 / 145678663680 : ℚ) = _
  have hp := rationalPoint 296753 296384 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (145860034560 / 145678663680 : ℚ) = 296753/296384 by norm_num,
    logI, hp]
  rfl

theorem w2177_exact : logarithmicWidth 145678663680 146041405440 =
    ⟨3006499394129038878150,3006499394129038878217⟩ := by
  change logI (146041405440 / 145678663680 : ℚ) = _
  have hp := rationalPoint 148561 148192 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (146041405440 / 145678663680 : ℚ) = 148561/148192 by norm_num,
    logI, hp]
  rfl

theorem w2178_exact : logarithmicWidth 145678663680 146404147200 =
    ⟨6005540415293902560736,6005540415293902560801⟩ := by
  change logI (146404147200 / 145678663680 : ℚ) = _
  have hp := rationalPoint 74465 74096 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (146404147200 / 145678663680 : ℚ) = 74465/74096 by norm_num,
    logI, hp]
  rfl

theorem w2179_exact : logarithmicWidth 145678663680 147129630720 =
    ⟨11981394718018142745312,11981394718018142745377⟩ := by
  change logI (147129630720 / 145678663680 : ℚ) = _
  have hp := rationalPoint 37417 37048 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (147129630720 / 145678663680 : ℚ) = 37417/37048 by norm_num,
    logI, hp]
  rfl

theorem w2180_exact : logarithmicWidth 145705205760 146256691200 =
    ⟨4567073905321480342534,4567073905321480342601⟩ := by
  change logI (146256691200 / 145705205760 : ℚ) = _
  have hp := rationalPoint 148780 148219 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (146256691200 / 145705205760 : ℚ) = 148780/148219 by norm_num,
    logI, hp]
  rfl

theorem w2181_exact : logarithmicWidth 145804984320 146049269760 =
    ⟨2023770704795977222730,2023770704795977222797⟩ := by
  change logI (146049269760 / 145804984320 : ℚ) = _
  have hp := rationalPoint 297138 296641 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (146049269760 / 145804984320 : ℚ) = 297138/296641 by norm_num,
    logI, hp]
  rfl

theorem w2182_exact : logarithmicWidth 145860034560 146041405440 =
    ⟨1502315082618899960228,1502315082618899960295⟩ := by
  change logI (146041405440 / 145860034560 : ℚ) = _
  have hp := rationalPoint 297122 296753 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (146041405440 / 145860034560 : ℚ) = 297122/296753 by norm_num,
    logI, hp]
  rfl

theorem w2183_exact : logarithmicWidth 146041405440 146222776320 =
    ⟨1500450493691649848992,1500450493691649849059⟩ := by
  change logI (146222776320 / 146041405440 : ℚ) = _
  have hp := rationalPoint 297491 297122 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (146222776320 / 146041405440 : ℚ) = 297491/297122 by norm_num,
    logI, hp]
  rfl

theorem w2184_exact : logarithmicWidth 146041405440 146404147200 =
    ⟨2999041021164863682584,2999041021164863682649⟩ := by
  change logI (146404147200 / 146041405440 : ℚ) = _
  have hp := rationalPoint 148930 148561 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (146404147200 / 146041405440 : ℚ) = 148930/148561 by norm_num,
    logI, hp]
  rfl

theorem w2185_exact : logarithmicWidth 146049269760 146293555200 =
    ⟨2020388525346400644258,2020388525346400644325⟩ := by
  change logI (146293555200 / 146049269760 : ℚ) = _
  have hp := rationalPoint 297635 297138 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (146293555200 / 146049269760 : ℚ) = 297635/297138 by norm_num,
    logI, hp]
  rfl

theorem w2186_exact : logarithmicWidth 146049269760 146537840640 =
    ⟨4037406157161096637082,4037406157161096637147⟩ := by
  change logI (146537840640 / 146049269760 : ℚ) = _
  have hp := rationalPoint 149066 148569 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (146537840640 / 146049269760 : ℚ) = 149066/148569 by norm_num,
    logI, hp]
  rfl

theorem w2187_exact : logarithmicWidth 146222776320 146404147200 =
    ⟨1498590527473213833588,1498590527473213833653⟩ := by
  change logI (146404147200 / 146222776320 : ℚ) = _
  have hp := rationalPoint 297860 297491 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (146404147200 / 146222776320 : ℚ) = 297860/297491 by norm_num,
    logI, hp]
  rfl

theorem w2188_exact : logarithmicWidth 146256691200 147359662080 =
    ⟨9082711043376201216164,9082711043376201216231⟩ := by
  change logI (147359662080 / 146256691200 : ℚ) = _
  have hp := rationalPoint 74951 74390 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (147359662080 / 146256691200 : ℚ) = 74951/74390 by norm_num,
    logI, hp]
  rfl

theorem w2189_exact : logarithmicWidth 146256691200 148462632960 =
    ⟨18097691836840051723696,18097691836840051723763⟩ := by
  change logI (148462632960 / 146256691200 : ℚ) = _
  have hp := rationalPoint 37756 37195 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (148462632960 / 146256691200 : ℚ) = 37756/37195 by norm_num,
    logI, hp]
  rfl

theorem w2190_exact : logarithmicWidth 146293555200 146537840640 =
    ⟨2017017631814695992818,2017017631814695992883⟩ := by
  change logI (146537840640 / 146293555200 : ℚ) = _
  have hp := rationalPoint 298132 297635 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (146537840640 / 146293555200 : ℚ) = 298132/297635 by norm_num,
    logI, hp]
  rfl

theorem w2191_exact : logarithmicWidth 146404147200 146585518080 =
    ⟨1496735166793869685542,1496735166793869685607⟩ := by
  change logI (146585518080 / 146404147200 : ℚ) = _
  have hp := rationalPoint 298229 297860 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (146585518080 / 146404147200 : ℚ) = 298229/297860 by norm_num,
    logI, hp]
  rfl

theorem w2192_exact : logarithmicWidth 146404147200 146766888960 =
    ⟨2991619561362689056690,2991619561362689056757⟩ := by
  change logI (146766888960 / 146404147200 : ℚ) = _
  have hp := rationalPoint 149299 148930 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (146766888960 / 146404147200 : ℚ) = 149299/148930 by norm_num,
    logI, hp]
  rfl

theorem w2193_exact : logarithmicWidth 146404147200 147129630720 =
    ⟨5975854302724240184572,5975854302724240184637⟩ := by
  change logI (147129630720 / 146404147200 : ℚ) = _
  have hp := rationalPoint 74834 74465 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (147129630720 / 146404147200 : ℚ) = 74834/74465 by norm_num,
    logI, hp]
  rfl

theorem w2194_exact : logarithmicWidth 146537840640 146782126080 =
    ⟨2013657967805357703940,2013657967805357704007⟩ := by
  change logI (146782126080 / 146537840640 : ℚ) = _
  have hp := rationalPoint 298629 298132 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (146782126080 / 146537840640 : ℚ) = 298629/298132 by norm_num,
    logI, hp]
  rfl

theorem w2195_exact : logarithmicWidth 146537840640 147026411520 =
    ⟨4023967445103356133326,4023967445103356133391⟩ := by
  change logI (147026411520 / 146537840640 : ℚ) = _
  have hp := rationalPoint 149563 149066 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (147026411520 / 146537840640 : ℚ) = 149563/149066 by norm_num,
    logI, hp]
  rfl

theorem w2196_exact : logarithmicWidth 146537840640 147514982400 =
    ⟨8034585344312198665998,8034585344312198666063⟩ := by
  change logI (147514982400 / 146537840640 : ℚ) = _
  have hp := rationalPoint 75030 74533 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (147514982400 / 146537840640 : ℚ) = 75030/74533 by norm_num,
    logI, hp]
  rfl

theorem w2197_exact : logarithmicWidth 146585518080 146766888960 =
    ⟨1494884394568819371146,1494884394568819371211⟩ := by
  change logI (146766888960 / 146585518080 : ℚ) = _
  have hp := rationalPoint 298598 298229 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (146766888960 / 146585518080 : ℚ) = 298598/298229 by norm_num,
    logI, hp]
  rfl

theorem w2198_exact : logarithmicWidth 146766888960 146948259840 =
    ⟨1493038193797664639028,1493038193797664639093⟩ := by
  change logI (146948259840 / 146766888960 : ℚ) = _
  have hp := rationalPoint 298967 298598 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (146948259840 / 146766888960 : ℚ) = 298967/298598 by norm_num,
    logI, hp]
  rfl

theorem w2199_exact : logarithmicWidth 146766888960 147129630720 =
    ⟨2984234741361551127878,2984234741361551127943⟩ := by
  change logI (147129630720 / 146766888960 : ℚ) = _
  have hp := rationalPoint 149668 149299 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (147129630720 / 146766888960 : ℚ) = 149668/149299 by norm_num,
    logI, hp]
  rfl

theorem w2200_exact : logarithmicWidth 146782126080 147026411520 =
    ⟨2010309477297998429380,2010309477297998429447⟩ := by
  change logI (147026411520 / 146782126080 : ℚ) = _
  have hp := rationalPoint 299126 298629 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (147026411520 / 146782126080 : ℚ) = 299126/298629 by norm_num,
    logI, hp]
  rfl

theorem w2201_exact : logarithmicWidth 146808176640 147359662080 =
    ⟨4532825692506533557088,4532825692506533557155⟩ := by
  change logI (147359662080 / 146808176640 : ℚ) = _
  have hp := rationalPoint 149902 149341 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (147359662080 / 146808176640 : ℚ) = 149902/149341 by norm_num,
    logI, hp]
  rfl

theorem w2202_exact : logarithmicWidth 146948259840 147129630720 =
    ⟨1491196547563886488844,1491196547563886488911⟩ := by
  change logI (147129630720 / 146948259840 : ℚ) = _
  have hp := rationalPoint 299336 298967 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (147129630720 / 146948259840 : ℚ) = 299336/298967 by norm_num,
    logI, hp]
  rfl

theorem w2203_exact : logarithmicWidth 147026411520 147270696960 =
    ⟨2006972104644235311464,2006972104644235311529⟩ := by
  change logI (147270696960 / 147026411520 : ℚ) = _
  have hp := rationalPoint 299623 299126 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (147270696960 / 147026411520 : ℚ) = 299623/299126 by norm_num,
    logI, hp]
  rfl

theorem w2204_exact : logarithmicWidth 147026411520 147514982400 =
    ⟨4010617899208842532672,4010617899208842532737⟩ := by
  change logI (147514982400 / 147026411520 : ℚ) = _
  have hp := rationalPoint 150060 149563 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (147514982400 / 147026411520 : ℚ) = 150060/149563 by norm_num,
    logI, hp]
  rfl

theorem w2205_exact : logarithmicWidth 147129630720 147311001600 =
    ⟨1489359439034328487666,1489359439034328487731⟩ := by
  change logI (147311001600 / 147129630720 : ℚ) = _
  have hp := rationalPoint 299705 299336 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (147311001600 / 147129630720 : ℚ) = 299705/299336 by norm_num,
    logI, hp]
  rfl

theorem w2206_exact : logarithmicWidth 147129630720 147492372480 =
    ⟨2976886290493012388562,2976886290493012388629⟩ := by
  change logI (147492372480 / 147129630720 : ℚ) = _
  have hp := rationalPoint 150037 149668 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (147492372480 / 147129630720 : ℚ) = 150037/149668 by norm_num,
    logI, hp]
  rfl

theorem w2207_exact : logarithmicWidth 147129630720 147855114240 =
    ⟨5946460231241104742354,5946460231241104742419⟩ := by
  change logI (147855114240 / 147129630720 : ℚ) = _
  have hp := rationalPoint 75203 74834 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (147855114240 / 147129630720 : ℚ) = 75203/74834 by norm_num,
    logI, hp]
  rfl

#print axioms w2080_exact
#print axioms w2081_exact
#print axioms w2082_exact
#print axioms w2083_exact
#print axioms w2084_exact
#print axioms w2085_exact
#print axioms w2086_exact
#print axioms w2087_exact
#print axioms w2088_exact
#print axioms w2089_exact
#print axioms w2090_exact
#print axioms w2091_exact
#print axioms w2092_exact
#print axioms w2093_exact
#print axioms w2094_exact
#print axioms w2095_exact
#print axioms w2096_exact
#print axioms w2097_exact
#print axioms w2098_exact
#print axioms w2099_exact
#print axioms w2100_exact
#print axioms w2101_exact
#print axioms w2102_exact
#print axioms w2103_exact
#print axioms w2104_exact
#print axioms w2105_exact
#print axioms w2106_exact
#print axioms w2107_exact
#print axioms w2108_exact
#print axioms w2109_exact
#print axioms w2110_exact
#print axioms w2111_exact
#print axioms w2112_exact
#print axioms w2113_exact
#print axioms w2114_exact
#print axioms w2115_exact
#print axioms w2116_exact
#print axioms w2117_exact
#print axioms w2118_exact
#print axioms w2119_exact
#print axioms w2120_exact
#print axioms w2121_exact
#print axioms w2122_exact
#print axioms w2123_exact
#print axioms w2124_exact
#print axioms w2125_exact
#print axioms w2126_exact
#print axioms w2127_exact
#print axioms w2128_exact
#print axioms w2129_exact
#print axioms w2130_exact
#print axioms w2131_exact
#print axioms w2132_exact
#print axioms w2133_exact
#print axioms w2134_exact
#print axioms w2135_exact
#print axioms w2136_exact
#print axioms w2137_exact
#print axioms w2138_exact
#print axioms w2139_exact
#print axioms w2140_exact
#print axioms w2141_exact
#print axioms w2142_exact
#print axioms w2143_exact
#print axioms w2144_exact
#print axioms w2145_exact
#print axioms w2146_exact
#print axioms w2147_exact
#print axioms w2148_exact
#print axioms w2149_exact
#print axioms w2150_exact
#print axioms w2151_exact
#print axioms w2152_exact
#print axioms w2153_exact
#print axioms w2154_exact
#print axioms w2155_exact
#print axioms w2156_exact
#print axioms w2157_exact
#print axioms w2158_exact
#print axioms w2159_exact
#print axioms w2160_exact
#print axioms w2161_exact
#print axioms w2162_exact
#print axioms w2163_exact
#print axioms w2164_exact
#print axioms w2165_exact
#print axioms w2166_exact
#print axioms w2167_exact
#print axioms w2168_exact
#print axioms w2169_exact
#print axioms w2170_exact
#print axioms w2171_exact
#print axioms w2172_exact
#print axioms w2173_exact
#print axioms w2174_exact
#print axioms w2175_exact
#print axioms w2176_exact
#print axioms w2177_exact
#print axioms w2178_exact
#print axioms w2179_exact
#print axioms w2180_exact
#print axioms w2181_exact
#print axioms w2182_exact
#print axioms w2183_exact
#print axioms w2184_exact
#print axioms w2185_exact
#print axioms w2186_exact
#print axioms w2187_exact
#print axioms w2188_exact
#print axioms w2189_exact
#print axioms w2190_exact
#print axioms w2191_exact
#print axioms w2192_exact
#print axioms w2193_exact
#print axioms w2194_exact
#print axioms w2195_exact
#print axioms w2196_exact
#print axioms w2197_exact
#print axioms w2198_exact
#print axioms w2199_exact
#print axioms w2200_exact
#print axioms w2201_exact
#print axioms w2202_exact
#print axioms w2203_exact
#print axioms w2204_exact
#print axioms w2205_exact
#print axioms w2206_exact
#print axioms w2207_exact

end ImbalancedChen.P2OriginalCompactQ80LogWidths2080To2207

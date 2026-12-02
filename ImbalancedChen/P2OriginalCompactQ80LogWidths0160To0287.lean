import ImbalancedChen.P2OriginalCompactQ80Arithmetic
import Mathlib.Tactic.NormNum

/-!
Exact source log32 certificate for immutable F031 width IDs 160 through 287.
Input-map SHA256: 4e91b1970e40f689f2ec3a84f2d6165c79bd0c3b5924354fd566f7745cba634e.
All inputs occur among the positive terminal leaves of the original 2M forest.
This is finite input arithmetic, not complete forest or compact endpoint closure.
-/
namespace ImbalancedChen.P2OriginalCompactQ80LogWidths0160To0287

open P2OriginalCompactQ80EncloserSourceOnly
open Certificates.P2HistoricQ80DefectLookup

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem rationalPoint (a b : ℤ) (hb : 0 < b)
    (hc : Nat.Coprime a.natAbs b.natAbs) :
    I80.point ((a : ℚ)/b) = ⟨a*scale/b,up (a*scale) b⟩ := by
  rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,
    Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc]

theorem w0160_exact : logarithmicWidth 59450081280 59572224000 =
    ⟨2481241467702700327244,2481241467702700327311⟩ := by
  change logI (59572224000 / 59450081280 : ℚ) = _
  have hp := rationalPoint 242400 241903 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (59572224000 / 59450081280 : ℚ) = 242400/241903 by norm_num,
    logI, hp]
  rfl

theorem w0161_exact : logarithmicWidth 59572224000 59694366720 =
    ⟨2476159310291544086832,2476159310291544086899⟩ := by
  change logI (59694366720 / 59572224000 : ℚ) = _
  have hp := rationalPoint 242897 242400 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (59694366720 / 59572224000 : ℚ) = 242897/242400 by norm_num,
    logI, hp]
  rfl

theorem w0162_exact : logarithmicWidth 59572224000 59816509440 =
    ⟨4947257239496207418824,4947257239496207418889⟩ := by
  change logI (59816509440 / 59572224000 : ℚ) = _
  have hp := rationalPoint 121697 121200 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (59816509440 / 59572224000 : ℚ) = 121697/121200 by norm_num,
    logI, hp]
  rfl

theorem w0163_exact : logarithmicWidth 59572224000 60060794880 =
    ⟨9874351425260171223798,9874351425260171223865⟩ := by
  change logI (60060794880 / 59572224000 : ℚ) = _
  have hp := rationalPoint 61097 60600 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (60060794880 / 59572224000 : ℚ) = 61097/60600 by norm_num,
    logI, hp]
  rfl

theorem w0164_exact : logarithmicWidth 59572224000 60549365760 =
    ⟨19668703395558248416528,19668703395558248416593⟩ := by
  change logI (60549365760 / 59572224000 : ℚ) = _
  have hp := rationalPoint 30797 30300 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (60549365760 / 59572224000 : ℚ) = 30797/30300 by norm_num,
    logI, hp]
  rfl

theorem w0165_exact : logarithmicWidth 59572224000 61526507520 =
    ⟨39022521653301896033028,39022521653301896033093⟩ := by
  change logI (61526507520 / 59572224000 : ℚ) = _
  have hp := rationalPoint 15647 15150 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (61526507520 / 59572224000 : ℚ) = 15647/15150 by norm_num,
    logI, hp]
  rfl

theorem w0166_exact : logarithmicWidth 59572224000 63480791040 =
    ⟨76824735361893115185888,76824735361893115185955⟩ := by
  change logI (63480791040 / 59572224000 : ℚ) = _
  have hp := rationalPoint 8072 7575 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (63480791040 / 59572224000 : ℚ) = 8072/7575 by norm_num,
    logI, hp]
  rfl

theorem w0167_exact : logarithmicWidth 59694366720 59816509440 =
    ⟨2471097929204663331990,2471097929204663332055⟩ := by
  change logI (59816509440 / 59694366720 : ℚ) = _
  have hp := rationalPoint 243394 242897 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (59816509440 / 59694366720 : ℚ) = 243394/242897 by norm_num,
    logI, hp]
  rfl

theorem w0168_exact : logarithmicWidth 59816509440 59938652160 =
    ⟨2466057197298630320948,2466057197298630321013⟩ := by
  change logI (59938652160 / 59816509440 : ℚ) = _
  have hp := rationalPoint 243891 243394 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (59938652160 / 59816509440 : ℚ) = 243891/243394 by norm_num,
    logI, hp]
  rfl

theorem w0169_exact : logarithmicWidth 59816509440 60060794880 =
    ⟨4927094185763963804972,4927094185763963805039⟩ := by
  change logI (60060794880 / 59816509440 : ℚ) = _
  have hp := rationalPoint 122194 121697 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (60060794880 / 59816509440 : ℚ) = 122194/121697 by norm_num,
    logI, hp]
  rfl

theorem w0170_exact : logarithmicWidth 59938652160 60060794880 =
    ⟨2461036988465333484020,2461036988465333484085⟩ := by
  change logI (60060794880 / 59938652160 : ℚ) = _
  have hp := rationalPoint 244388 243891 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (60060794880 / 59938652160 : ℚ) = 244388/243891 by norm_num,
    logI, hp]
  rfl

theorem w0171_exact : logarithmicWidth 60060794880 60182937600 =
    ⟨2456037177621460734426,2456037177621460734493⟩ := by
  change logI (60182937600 / 60060794880 : ℚ) = _
  have hp := rationalPoint 244885 244388 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (60182937600 / 60060794880 : ℚ) = 244885/244388 by norm_num,
    logI, hp]
  rfl

theorem w0172_exact : logarithmicWidth 60060794880 60305080320 =
    ⟨4907094818319571447336,4907094818319571447403⟩ := by
  change logI (60305080320 / 60060794880 : ℚ) = _
  have hp := rationalPoint 122691 122194 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (60305080320 / 60060794880 : ℚ) = 122691/122194 by norm_num,
    logI, hp]
  rfl

theorem w0173_exact : logarithmicWidth 60060794880 60549365760 =
    ⟨9794351970298077192722,9794351970298077192787⟩ := by
  change logI (60549365760 / 60060794880 : ℚ) = _
  have hp := rationalPoint 61594 61097 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (60549365760 / 60060794880 : ℚ) = 61594/61097 by norm_num,
    logI, hp]
  rfl

theorem w0174_exact : logarithmicWidth 60182937600 60305080320 =
    ⟨2451057640698110712906,2451057640698110712973⟩ := by
  change logI (60305080320 / 60182937600 : ℚ) = _
  have hp := rationalPoint 245382 244885 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (60305080320 / 60182937600 : ℚ) = 245382/244885 by norm_num,
    logI, hp]
  rfl

theorem w0175_exact : logarithmicWidth 60224962560 62430904320 =
    ⟨43489277836550168102996,43489277836550168103061⟩ := by
  change logI (62430904320 / 60224962560 : ℚ) = _
  have hp := rationalPoint 15877 15316 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (62430904320 / 60224962560 : ℚ) = 15877/15316 by norm_num,
    logI, hp]
  rfl

theorem w0176_exact : logarithmicWidth 60224962560 64636846080 =
    ⟨85468267798319570458122,85468267798319570458187⟩ := by
  change logI (64636846080 / 60224962560 : ℚ) = _
  have hp := rationalPoint 8219 7658 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (64636846080 / 60224962560 : ℚ) = 8219/7658 by norm_num,
    logI, hp]
  rfl

theorem w0177_exact : logarithmicWidth 60224962560 69048729600 =
    ⟨165291053147304662012570,165291053147304662012635⟩ := by
  change logI (69048729600 / 60224962560 : ℚ) = _
  have hp := rationalPoint 4390 3829 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (69048729600 / 60224962560 : ℚ) = 4390/3829 by norm_num,
    logI, hp]
  rfl

theorem w0178_exact : logarithmicWidth 60305080320 60427223040 =
    ⟨2446098254630530154000,2446098254630530154065⟩ := by
  change logI (60427223040 / 60305080320 : ℚ) = _
  have hp := rationalPoint 245879 245382 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (60427223040 / 60305080320 : ℚ) = 245879/245382 by norm_num,
    logI, hp]
  rfl

theorem w0179_exact : logarithmicWidth 60305080320 60549365760 =
    ⟨4887257151978505745382,4887257151978505745449⟩ := by
  change logI (60549365760 / 60305080320 : ℚ) = _
  have hp := rationalPoint 123188 122691 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (60549365760 / 60305080320 : ℚ) = 123188/122691 by norm_num,
    logI, hp]
  rfl

theorem w0180_exact : logarithmicWidth 60427223040 60549365760 =
    ⟨2441158897347975591378,2441158897347975591445⟩ := by
  change logI (60549365760 / 60427223040 : ℚ) = _
  have hp := rationalPoint 246376 245879 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (60549365760 / 60427223040 : ℚ) = 246376/245879 by norm_num,
    logI, hp]
  rfl

theorem w0181_exact : logarithmicWidth 60549365760 60671508480 =
    ⟨2436239447763697648168,2436239447763697648235⟩ := by
  change logI (60671508480 / 60549365760 : ℚ) = _
  have hp := rationalPoint 246873 246376 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (60671508480 / 60549365760 : ℚ) = 246873/246376 by norm_num,
    logI, hp]
  rfl

theorem w0182_exact : logarithmicWidth 60549365760 60793651200 =
    ⟨4867579233528743834666,4867579233528743834731⟩ := by
  change logI (60793651200 / 60549365760 : ℚ) = _
  have hp := rationalPoint 123685 123188 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (60793651200 / 60549365760 : ℚ) = 123685/123188 by norm_num,
    logI, hp]
  rfl

theorem w0183_exact : logarithmicWidth 60549365760 61037936640 =
    ⟨9715638374618420159016,9715638374618420159083⟩ := by
  change logI (61037936640 / 60549365760 : ℚ) = _
  have hp := rationalPoint 62091 61594 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (61037936640 / 60549365760 : ℚ) = 62091/61594 by norm_num,
    logI, hp]
  rfl

theorem w0184_exact : logarithmicWidth 60549365760 61526507520 =
    ⟨19353818257743647616496,19353818257743647616563⟩ := by
  change logI (61526507520 / 60549365760 : ℚ) = _
  have hp := rationalPoint 31294 30797 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (61526507520 / 60549365760 : ℚ) = 31294/30797 by norm_num,
    logI, hp]
  rfl

theorem w0185_exact : logarithmicWidth 60671508480 60793651200 =
    ⟨2431339785765046186492,2431339785765046186559⟩ := by
  change logI (60793651200 / 60671508480 : ℚ) = _
  have hp := rationalPoint 247370 246873 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (60793651200 / 60671508480 : ℚ) = 247370/246873 by norm_num,
    logI, hp]
  rfl

theorem w0186_exact : logarithmicWidth 60793651200 60915793920 =
    ⟨2426459792203694618234,2426459792203694618299⟩ := by
  change logI (60915793920 / 60793651200 : ℚ) = _
  have hp := rationalPoint 247867 247370 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (60915793920 / 60793651200 : ℚ) = 247867/247370 by norm_num,
    logI, hp]
  rfl

theorem w0187_exact : logarithmicWidth 60793651200 61037936640 =
    ⟨4848059141089676324348,4848059141089676324413⟩ := by
  change logI (61037936640 / 60793651200 : ℚ) = _
  have hp := rationalPoint 124182 123685 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (61037936640 / 60793651200 : ℚ) = 124182/123685 by norm_num,
    logI, hp]
  rfl

theorem w0188_exact : logarithmicWidth 60915793920 61037936640 =
    ⟨2421599348885981706112,2421599348885981706177⟩ := by
  change logI (61037936640 / 60915793920 : ℚ) = _
  have hp := rationalPoint 248364 247867 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (61037936640 / 60915793920 : ℚ) = 248364/247867 by norm_num,
    logI, hp]
  rfl

theorem w0189_exact : logarithmicWidth 61037936640 61160079360 =
    ⟨2416758338563369210986,2416758338563369211053⟩ := by
  change logI (61160079360 / 61037936640 : ℚ) = _
  have hp := rationalPoint 248861 248364 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (61160079360 / 61037936640 : ℚ) = 248861/248364 by norm_num,
    logI, hp]
  rfl

theorem w0190_exact : logarithmicWidth 61037936640 61282222080 =
    ⟨4828694983486382978470,4828694983486382978535⟩ := by
  change logI (61282222080 / 61037936640 : ℚ) = _
  have hp := rationalPoint 124679 124182 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (61282222080 / 61037936640 : ℚ) = 124679/124182 by norm_num,
    logI, hp]
  rfl

theorem w0191_exact : logarithmicWidth 61037936640 61526507520 =
    ⟨9638179883125227457476,9638179883125227457543⟩ := by
  change logI (61526507520 / 61037936640 : ℚ) = _
  have hp := rationalPoint 62588 62091 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (61526507520 / 61037936640 : ℚ) = 62588/62091 by norm_num,
    logI, hp]
  rfl

theorem w0192_exact : logarithmicWidth 61160079360 61282222080 =
    ⟨2411936644923013767480,2411936644923013767545⟩ := by
  change logI (61282222080 / 61160079360 : ℚ) = _
  have hp := rationalPoint 249358 248861 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (61282222080 / 61160079360 : ℚ) = 249358/248861 by norm_num,
    logI, hp]
  rfl

theorem w0193_exact : logarithmicWidth 61282222080 61404364800 =
    ⟨2407134152578451395836,2407134152578451395903⟩ := by
  change logI (61404364800 / 61282222080 : ℚ) = _
  have hp := rationalPoint 249855 249358 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (61404364800 / 61282222080 : ℚ) = 249855/249358 by norm_num,
    logI, hp]
  rfl

theorem w0194_exact : logarithmicWidth 61282222080 61526507520 =
    ⟨4809484899638844479004,4809484899638844479071⟩ := by
  change logI (61526507520 / 61282222080 : ℚ) = _
  have hp := rationalPoint 125176 124679 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (61526507520 / 61282222080 : ℚ) = 125176/124679 by norm_num,
    logI, hp]
  rfl

theorem w0195_exact : logarithmicWidth 61404364800 61526507520 =
    ⟨2402350747060393083164,2402350747060393083231⟩ := by
  change logI (61526507520 / 61404364800 : ℚ) = _
  have hp := rationalPoint 250352 249855 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (61526507520 / 61404364800 : ℚ) = 250352/249855 by norm_num,
    logI, hp]
  rfl

theorem w0196_exact : logarithmicWidth 61526507520 61648650240 =
    ⟨2397586314807629892198,2397586314807629892263⟩ := by
  change logI (61648650240 / 61526507520 : ℚ) = _
  have hp := rationalPoint 250849 250352 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (61648650240 / 61526507520 : ℚ) = 250849/250352 by norm_num,
    logI, hp]
  rfl

theorem w0197_exact : logarithmicWidth 61526507520 61770792960 =
    ⟨4790427057965675972176,4790427057965675972241⟩ := by
  change logI (61770792960 / 61526507520 : ℚ) = _
  have hp := rationalPoint 125673 125176 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (61770792960 / 61526507520 : ℚ) = 125673/125176 by norm_num,
    logI, hp]
  rfl

theorem w0198_exact : logarithmicWidth 61526507520 62015078400 =
    ⟨9561946713767657153486,9561946713767657153553⟩ := by
  change logI (62015078400 / 61526507520 : ℚ) = _
  have hp := rationalPoint 63085 62588 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (62015078400 / 61526507520 : ℚ) = 63085/62588 by norm_num,
    logI, hp]
  rfl

theorem w0199_exact : logarithmicWidth 61526507520 62503649280 =
    ⟨19048856733127338201692,19048856733127338201759⟩ := by
  change logI (62503649280 / 61526507520 : ℚ) = _
  have hp := rationalPoint 31791 31294 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (62503649280 / 61526507520 : ℚ) = 31791/31294 by norm_num,
    logI, hp]
  rfl

theorem w0200_exact : logarithmicWidth 61526507520 63480791040 =
    ⟨37802213708591219152852,37802213708591219152917⟩ := by
  change logI (63480791040 / 61526507520 : ℚ) = _
  have hp := rationalPoint 16144 15647 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (63480791040 / 61526507520 : ℚ) = 16144/15647 by norm_num,
    logI, hp]
  rfl

theorem w0201_exact : logarithmicWidth 61648650240 61770792960 =
    ⟨2392840743158046079972,2392840743158046080039⟩ := by
  change logI (61770792960 / 61648650240 : ℚ) = _
  have hp := rationalPoint 251346 250849 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (61770792960 / 61648650240 : ℚ) = 251346/250849 by norm_num,
    logI, hp]
  rfl

theorem w0202_exact : logarithmicWidth 61770792960 61892935680 =
    ⟨2388113920339738732922,2388113920339738732989⟩ := by
  change logI (61892935680 / 61770792960 : ℚ) = _
  have hp := rationalPoint 251843 251346 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (61892935680 / 61770792960 : ℚ) = 251843/251346 by norm_num,
    logI, hp]
  rfl

theorem w0203_exact : logarithmicWidth 61770792960 62015078400 =
    ⟨4771519655801981181310,4771519655801981181377⟩ := by
  change logI (62015078400 / 61770792960 : ℚ) = _
  have hp := rationalPoint 126170 125673 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (62015078400 / 61770792960 : ℚ) = 126170/125673 by norm_num,
    logI, hp]
  rfl

theorem w0204_exact : logarithmicWidth 61892935680 62015078400 =
    ⟨2383405735462242448384,2383405735462242448451⟩ := by
  change logI (62015078400 / 61892935680 : ℚ) = _
  have hp := rationalPoint 252340 251843 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (62015078400 / 61892935680 : ℚ) = 252340/251843 by norm_num,
    logI, hp]
  rfl

theorem w0205_exact : logarithmicWidth 62015078400 62137221120 =
    ⟨2378716078507857615678,2378716078507857615745⟩ := by
  change logI (62137221120 / 62015078400 : ℚ) = _
  have hp := rationalPoint 252837 252340 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (62137221120 / 62015078400 : ℚ) = 252837/252340 by norm_num,
    logI, hp]
  rfl

theorem w0206_exact : logarithmicWidth 62015078400 62259363840 =
    ⟨4752760918830938488302,4752760918830938488369⟩ := by
  change logI (62259363840 / 62015078400 : ℚ) = _
  have hp := rationalPoint 126667 126170 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (62259363840 / 62015078400 : ℚ) = 126667/126170 by norm_num,
    logI, hp]
  rfl

theorem w0207_exact : logarithmicWidth 62015078400 62503649280 =
    ⟨9486910019359681048204,9486910019359681048271⟩ := by
  change logI (62503649280 / 62015078400 : ℚ) = _
  have hp := rationalPoint 63582 63085 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (62503649280 / 62015078400 : ℚ) = 63582/63085 by norm_num,
    logI, hp]
  rfl

theorem w0208_exact : logarithmicWidth 62137221120 62259363840 =
    ⟨2374044840323080872622,2374044840323080872689⟩ := by
  change logI (62259363840 / 62137221120 : ℚ) = _
  have hp := rationalPoint 253334 252837 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (62259363840 / 62137221120 : ℚ) = 253334/252837 by norm_num,
    logI, hp]
  rfl

theorem w0209_exact : logarithmicWidth 62259363840 62381506560 =
    ⟨2369391912610136335724,2369391912610136335789⟩ := by
  change logI (62381506560 / 62259363840 : ℚ) = _
  have hp := rationalPoint 253831 253334 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (62381506560 / 62259363840 : ℚ) = 253831/253334 by norm_num,
    logI, hp]
  rfl

theorem w0210_exact : logarithmicWidth 62259363840 62503649280 =
    ⟨4734149100528742559896,4734149100528742559963⟩ := by
  change logI (62503649280 / 62259363840 : ℚ) = _
  have hp := rationalPoint 127164 126667 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (62503649280 / 62259363840 : ℚ) = 127164/126667 by norm_num,
    logI, hp]
  rfl

theorem w0211_exact : logarithmicWidth 62381506560 62503649280 =
    ⟨2364757187918606224164,2364757187918606224229⟩ := by
  change logI (62503649280 / 62381506560 : ℚ) = _
  have hp := rationalPoint 254328 253831 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (62503649280 / 62381506560 : ℚ) = 254328/253831 by norm_num,
    logI, hp]
  rfl

theorem w0212_exact : logarithmicWidth 62430904320 64636846080 =
    ⟨41978989961769402355120,41978989961769402355185⟩ := by
  change logI (64636846080 / 62430904320 : ℚ) = _
  have hp := rationalPoint 16438 15877 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (64636846080 / 62430904320 : ℚ) = 16438/15877 by norm_num,
    logI, hp]
  rfl

theorem w0213_exact : logarithmicWidth 62503649280 62625792000 =
    ⟨2360140559637159519280,2360140559637159519345⟩ := by
  change logI (62625792000 / 62503649280 : ℚ) = _
  have hp := rationalPoint 254825 254328 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (62625792000 / 62503649280 : ℚ) = 254825/254328 by norm_num,
    logI, hp]
  rfl

theorem w0214_exact : logarithmicWidth 62503649280 62747934720 =
    ⟨4715682481622536841712,4715682481622536841777⟩ := by
  change logI (62747934720 / 62503649280 : ℚ) = _
  have hp := rationalPoint 127661 127164 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (62747934720 / 62503649280 : ℚ) = 127661/127164 by norm_num,
    logI, hp]
  rfl

theorem w0215_exact : logarithmicWidth 62503649280 62992220160 =
    ⟨9413041851183520420586,9413041851183520420651⟩ := by
  change logI (62992220160 / 62503649280 : ℚ) = _
  have hp := rationalPoint 64079 63582 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (62992220160 / 62503649280 : ℚ) = 64079/63582 by norm_num,
    logI, hp]
  rfl

theorem w0216_exact : logarithmicWidth 62503649280 63480791040 =
    ⟨18753356975463880951150,18753356975463880951217⟩ := by
  change logI (63480791040 / 62503649280 : ℚ) = _
  have hp := rationalPoint 32288 31791 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (63480791040 / 62503649280 : ℚ) = 32288/31791 by norm_num,
    logI, hp]
  rfl

theorem w0217_exact : logarithmicWidth 62625792000 62747934720 =
    ⟨2355541921985377322428,2355541921985377322493⟩ := by
  change logI (62747934720 / 62625792000 : ℚ) = _
  have hp := rationalPoint 255322 254825 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (62747934720 / 62625792000 : ℚ) = 255322/254825 by norm_num,
    logI, hp]
  rfl

theorem w0218_exact : logarithmicWidth 62747934720 62870077440 =
    ⟨2350961170005673594896,2350961170005673594963⟩ := by
  change logI (62870077440 / 62747934720 : ℚ) = _
  have hp := rationalPoint 255819 255322 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (62870077440 / 62747934720 : ℚ) = 255819/255322 by norm_num,
    logI, hp]
  rfl

theorem w0219_exact : logarithmicWidth 62747934720 62992220160 =
    ⟨4697359369560983578868,4697359369560983578935⟩ := by
  change logI (62992220160 / 62747934720 : ℚ) = _
  have hp := rationalPoint 128158 127661 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (62992220160 / 62747934720 : ℚ) = 128158/127661 by norm_num,
    logI, hp]
  rfl

theorem w0220_exact : logarithmicWidth 62870077440 62992220160 =
    ⟨2346398199555309983966,2346398199555309984031⟩ := by
  change logI (62992220160 / 62870077440 : ℚ) = _
  have hp := rationalPoint 256316 255819 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (62992220160 / 62870077440 : ℚ) = 256316/255819 by norm_num,
    logI, hp]
  rfl

theorem w0221_exact : logarithmicWidth 62992220160 63114362880 =
    ⟨2341852907298503459326,2341852907298503459393⟩ := by
  change logI (63114362880 / 62992220160 : ℚ) = _
  have hp := rationalPoint 256813 256316 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (63114362880 / 62992220160 : ℚ) = 256813/256316 by norm_num,
    logI, hp]
  rfl

theorem w0222_exact : logarithmicWidth 62992220160 63236505600 =
    ⟨4679178097997128963078,4679178097997128963145⟩ := by
  change logI (63236505600 / 62992220160 : ℚ) = _
  have hp := rationalPoint 128655 128158 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (63236505600 / 62992220160 : ℚ) = 128655/128158 by norm_num,
    logI, hp]
  rfl

theorem w0223_exact : logarithmicWidth 62992220160 63480791040 =
    ⟨9340315124280360530564,9340315124280360530631⟩ := by
  change logI (63480791040 / 62992220160 : ℚ) = _
  have hp := rationalPoint 64576 64079 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (63480791040 / 62992220160 : ℚ) = 64576/64079 by norm_num,
    logI, hp]
  rfl

theorem w0224_exact : logarithmicWidth 63114362880 63236505600 =
    ⟨2337325190698625503748,2337325190698625503815⟩ := by
  change logI (63236505600 / 63114362880 : ℚ) = _
  have hp := rationalPoint 257310 256813 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (63236505600 / 63114362880 : ℚ) = 257310/256813 by norm_num,
    logI, hp]
  rfl

theorem w0225_exact : logarithmicWidth 63236505600 63358648320 =
    ⟨2332814948010491621402,2332814948010491621469⟩ := by
  change logI (63358648320 / 63236505600 : ℚ) = _
  have hp := rationalPoint 257807 257310 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (63358648320 / 63236505600 : ℚ) = 257807/257310 by norm_num,
    logI, hp]
  rfl

theorem w0226_exact : logarithmicWidth 63236505600 63480791040 =
    ⟨4661137026283231567482,4661137026283231567549⟩ := by
  change logI (63480791040 / 63236505600 : ℚ) = _
  have hp := rationalPoint 129152 128655 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (63480791040 / 63236505600 : ℚ) = 129152/128655 by norm_num,
    logI, hp]
  rfl

theorem w0227_exact : logarithmicWidth 63358648320 63480791040 =
    ⟨2328322078272739946076,2328322078272739946143⟩ := by
  change logI (63480791040 / 63358648320 : ℚ) = _
  have hp := rationalPoint 258304 257807 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (63480791040 / 63358648320 : ℚ) = 258304/257807 by norm_num,
    logI, hp]
  rfl

theorem w0228_exact : logarithmicWidth 63480791040 63602933760 =
    ⟨2323846481300297750516,2323846481300297750581⟩ := by
  change logI (63602933760 / 63480791040 : ℚ) = _
  have hp := rationalPoint 258801 258304 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (63602933760 / 63480791040 : ℚ) = 258801/258304 by norm_num,
    logI, hp]
  rfl

theorem w0229_exact : logarithmicWidth 63480791040 63725076480 =
    ⟨4643234538977232426792,4643234538977232426859⟩ := by
  change logI (63725076480 / 63480791040 : ℚ) = _
  have hp := rationalPoint 129649 129152 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (63725076480 / 63480791040 : ℚ) = 129649/129152 by norm_num,
    logI, hp]
  rfl

theorem w0230_exact : logarithmicWidth 63480791040 63969361920 =
    ⟨9268703584337787392250,9268703584337787392315⟩ := by
  change logI (63969361920 / 63480791040 : ℚ) = _
  have hp := rationalPoint 65073 64576 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (63969361920 / 63480791040 : ℚ) = 65073/64576 by norm_num,
    logI, hp]
  rfl

theorem w0231_exact : logarithmicWidth 63480791040 64457932800 =
    ⟨18466885360426689972874,18466885360426689972941⟩ := by
  change logI (64457932800 / 63480791040 : ℚ) = _
  have hp := rationalPoint 32785 32288 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (64457932800 / 63480791040 : ℚ) = 32785/32288 by norm_num,
    logI, hp]
  rfl

theorem w0232_exact : logarithmicWidth 63480791040 65435074560 =
    ⟨36655919722744054735628,36655919722744054735693⟩ := by
  change logI (65435074560 / 63480791040 : ℚ) = _
  have hp := rationalPoint 16641 16144 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (65435074560 / 63480791040 : ℚ) = 16641/16144 by norm_num,
    logI, hp]
  rfl

theorem w0233_exact : logarithmicWidth 63480791040 67389358080 =
    ⟨72233023512556725817976,72233023512556725818043⟩ := by
  change logI (67389358080 / 63480791040 : ℚ) = _
  have hp := rationalPoint 8569 8072 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (67389358080 / 63480791040 : ℚ) = 8569/8072 by norm_num,
    logI, hp]
  rfl

theorem w0234_exact : logarithmicWidth 63480791040 71297925120 =
    ⟨140392397627555617901876,140392397627555617901943⟩ := by
  change logI (71297925120 / 63480791040 : ℚ) = _
  have hp := rationalPoint 4533 4036 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (71297925120 / 63480791040 : ℚ) = 4533/4036 by norm_num,
    logI, hp]
  rfl

theorem w0235_exact : logarithmicWidth 63480791040 79115059200 =
    ⟨266164218888980845695906,266164218888980845695973⟩ := by
  change logI (79115059200 / 63480791040 : ℚ) = _
  have hp := rationalPoint 2515 2018 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (79115059200 / 63480791040 : ℚ) = 2515/2018 by norm_num,
    logI, hp]
  rfl

theorem w0236_exact : logarithmicWidth 63602933760 63725076480 =
    ⟨2319388057676934676276,2319388057676934676341⟩ := by
  change logI (63725076480 / 63602933760 : ℚ) = _
  have hp := rationalPoint 259298 258801 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (63725076480 / 63602933760 : ℚ) = 259298/258801 by norm_num,
    logI, hp]
  rfl

theorem w0237_exact : logarithmicWidth 63725076480 63847219200 =
    ⟨2314946708747901521754,2314946708747901521821⟩ := by
  change logI (63847219200 / 63725076480 : ℚ) = _
  have hp := rationalPoint 259795 259298 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (63847219200 / 63725076480 : ℚ) = 259795/259298 by norm_num,
    logI, hp]
  rfl

theorem w0238_exact : logarithmicWidth 63725076480 63969361920 =
    ⟨4625469045360554965452,4625469045360554965517⟩ := by
  change logI (63969361920 / 63725076480 : ℚ) = _
  have hp := rationalPoint 130146 129649 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (63969361920 / 63725076480 : ℚ) = 130146/129649 by norm_num,
    logI, hp]
  rfl

theorem w0239_exact : logarithmicWidth 63847219200 63969361920 =
    ⟨2310522336612653443694,2310522336612653443761⟩ := by
  change logI (63969361920 / 63847219200 : ℚ) = _
  have hp := rationalPoint 260292 259795 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (63969361920 / 63847219200 : ℚ) = 260292/259795 by norm_num,
    logI, hp]
  rfl

theorem w0240_exact : logarithmicWidth 63969361920 64091504640 =
    ⟨2306114844117656445026,2306114844117656445091⟩ := by
  change logI (64091504640 / 63969361920 : ℚ) = _
  have hp := rationalPoint 260789 260292 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (64091504640 / 63969361920 : ℚ) = 260789/260292 by norm_num,
    logI, hp]
  rfl

theorem w0241_exact : logarithmicWidth 63969361920 64213647360 =
    ⟨4607838978966932484026,4607838978966932484093⟩ := by
  change logI (64213647360 / 63969361920 : ℚ) = _
  have hp := rationalPoint 130643 130146 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (64213647360 / 63969361920 : ℚ) = 130643/130146 by norm_num,
    logI, hp]
  rfl

theorem w0242_exact : logarithmicWidth 63969361920 64457932800 =
    ⟨9198181776088902580622,9198181776088902580687⟩ := by
  change logI (64457932800 / 63969361920 : ℚ) = _
  have hp := rationalPoint 65570 65073 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (64457932800 / 63969361920 : ℚ) = 65570/65073 by norm_num,
    logI, hp]
  rfl

theorem w0243_exact : logarithmicWidth 64091504640 64213647360 =
    ⟨2301724134849276038998,2301724134849276039065⟩ := by
  change logI (64213647360 / 64091504640 : ℚ) = _
  have hp := rationalPoint 261286 260789 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (64213647360 / 64091504640 : ℚ) = 261286/260789 by norm_num,
    logI, hp]
  rfl

theorem w0244_exact : logarithmicWidth 64213647360 64335790080 =
    ⟨2297350113126746996514,2297350113126746996579⟩ := by
  change logI (64335790080 / 64213647360 : ℚ) = _
  have hp := rationalPoint 261783 261286 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (64335790080 / 64213647360 : ℚ) = 261783/261286 by norm_num,
    logI, hp]
  rfl

theorem w0245_exact : logarithmicWidth 64213647360 64457932800 =
    ⟨4590342797121970096592,4590342797121970096657⟩ := by
  change logI (64457932800 / 64213647360 : ℚ) = _
  have hp := rationalPoint 131140 130643 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (64457932800 / 64213647360 : ℚ) = 131140/130643 by norm_num,
    logI, hp]
  rfl

theorem w0246_exact : logarithmicWidth 64335790080 64457932800 =
    ⟨2292992683995223100072,2292992683995223100139⟩ := by
  change logI (64457932800 / 64335790080 : ℚ) = _
  have hp := rationalPoint 262280 261783 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (64457932800 / 64335790080 : ℚ) = 262280/261783 by norm_num,
    logI, hp]
  rfl

theorem w0247_exact : logarithmicWidth 64424509440 64605880320 =
    ⟨3398642514777579260320,3398642514777579260385⟩ := by
  change logI (64605880320 / 64424509440 : ℚ) = _
  have hp := rationalPoint 131441 131072 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (64605880320 / 64424509440 : ℚ) = 131441/131072 by norm_num,
    logI, hp]
  rfl

theorem w0248_exact : logarithmicWidth 64424509440 64787251200 =
    ⟨6787757234918512275866,6787757234918512275931⟩ := by
  change logI (64787251200 / 64424509440 : ℚ) = _
  have hp := rationalPoint 65905 65536 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (64787251200 / 64424509440 : ℚ) = 65905/65536 by norm_num,
    logI, hp]
  rfl

theorem w0249_exact : logarithmicWidth 64424509440 65149992960 =
    ⟨13537615931193828297982,13537615931193828298047⟩ := by
  change logI (65149992960 / 64424509440 : ℚ) = _
  have hp := rationalPoint 33137 32768 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (65149992960 / 64424509440 : ℚ) = 33137/32768 by norm_num,
    logI, hp]
  rfl

theorem w0250_exact : logarithmicWidth 64457932800 64702218240 =
    ⟨4572978980493156881720,4572978980493156881785⟩ := by
  change logI (64702218240 / 64457932800 : ℚ) = _
  have hp := rationalPoint 131637 131140 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (64702218240 / 64457932800 : ℚ) = 131637/131140 by norm_num,
    logI, hp]
  rfl

theorem w0251_exact : logarithmicWidth 64457932800 64946503680 =
    ⟨9128725013143209460654,9128725013143209460719⟩ := by
  change logI (64946503680 / 64457932800 : ℚ) = _
  have hp := rationalPoint 66067 65570 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (64946503680 / 64457932800 : ℚ) = 66067/65570 by norm_num,
    logI, hp]
  rfl

theorem w0252_exact : logarithmicWidth 64457932800 65435074560 =
    ⟨18189034362317364762748,18189034362317364762815⟩ := by
  change logI (65435074560 / 64457932800 : ℚ) = _
  have hp := rationalPoint 33282 32785 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (65435074560 / 64457932800 : ℚ) = 33282/32785 by norm_num,
    logI, hp]
  rfl

theorem w0253_exact : logarithmicWidth 64605880320 64787251200 =
    ⟨3389114720140933015544,3389114720140933015609⟩ := by
  change logI (64787251200 / 64605880320 : ℚ) = _
  have hp := rationalPoint 131810 131441 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (64787251200 / 64605880320 : ℚ) = 131810/131441 by norm_num,
    logI, hp]
  rfl

theorem w0254_exact : logarithmicWidth 64636846080 66842787840 =
    ⟨40570088999968011009552,40570088999968011009617⟩ := by
  change logI (66842787840 / 64636846080 : ℚ) = _
  have hp := rationalPoint 16999 16438 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (66842787840 / 64636846080 : ℚ) = 16999/16438 by norm_num,
    logI, hp]
  rfl

theorem w0255_exact : logarithmicWidth 64636846080 69048729600 =
    ⟨79822785348985091554438,79822785348985091554505⟩ := by
  change logI (69048729600 / 64636846080 : ℚ) = _
  have hp := rationalPoint 8780 8219 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (69048729600 / 64636846080 : ℚ) = 8780/8219 by norm_num,
    logI, hp]
  rfl

theorem w0256_exact : logarithmicWidth 64702218240 64946503680 =
    ⟨4555746032650052578930,4555746032650052578995⟩ := by
  change logI (64946503680 / 64702218240 : ℚ) = _
  have hp := rationalPoint 132134 131637 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (64946503680 / 64702218240 : ℚ) = 132134/131637 by norm_num,
    logI, hp]
  rfl

theorem w0257_exact : logarithmicWidth 64787251200 64968622080 =
    ⟨3379640196861946805300,3379640196861946805365⟩ := by
  change logI (64968622080 / 64787251200 : ℚ) = _
  have hp := rationalPoint 132179 131810 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (64968622080 / 64787251200 : ℚ) = 132179/131810 by norm_num,
    logI, hp]
  rfl

theorem w0258_exact : logarithmicWidth 64787251200 65149992960 =
    ⟨6749858696275316022110,6749858696275316022175⟩ := by
  change logI (65149992960 / 64787251200 : ℚ) = _
  have hp := rationalPoint 66274 65905 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (65149992960 / 64787251200 : ℚ) = 66274/65905 by norm_num,
    logI, hp]
  rfl

theorem w0259_exact : logarithmicWidth 64946503680 65190789120 =
    ⟨4538642479634381441834,4538642479634381441901⟩ := by
  change logI (65190789120 / 64946503680 : ℚ) = _
  have hp := rationalPoint 132631 132134 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (65190789120 / 64946503680 : ℚ) = 132631/132134 by norm_num,
    logI, hp]
  rfl

theorem w0260_exact : logarithmicWidth 64946503680 65435074560 =
    ⟨9060309349174155302088,9060309349174155302153⟩ := by
  change logI (65435074560 / 64946503680 : ℚ) = _
  have hp := rationalPoint 66564 66067 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (65435074560 / 64946503680 : ℚ) = 66564/66067 by norm_num,
    logI, hp]
  rfl

theorem w0261_exact : logarithmicWidth 64968622080 65149992960 =
    ⟨3370218499413369216808,3370218499413369216873⟩ := by
  change logI (65149992960 / 64968622080 : ℚ) = _
  have hp := rationalPoint 132548 132179 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (65149992960 / 64968622080 : ℚ) = 132548/132179 by norm_num,
    logI, hp]
  rfl

theorem w0262_exact : logarithmicWidth 65149992960 65331363840 =
    ⟨3360849187222276922572,3360849187222276922639⟩ := by
  change logI (65331363840 / 65149992960 : ℚ) = _
  have hp := rationalPoint 132917 132548 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (65331363840 / 65149992960 : ℚ) = 132917/132548 by norm_num,
    logI, hp]
  rfl

theorem w0263_exact : logarithmicWidth 65149992960 65512734720 =
    ⟨6712381011823676413800,6712381011823676413865⟩ := by
  change logI (65512734720 / 65149992960 : ℚ) = _
  have hp := rationalPoint 66643 66274 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (65512734720 / 65149992960 : ℚ) = 66643/66274 by norm_num,
    logI, hp]
  rfl

theorem w0264_exact : logarithmicWidth 65149992960 65875476480 =
    ⟨13387698221850632941608,13387698221850632941673⟩ := by
  change logI (65875476480 / 65149992960 : ℚ) = _
  have hp := rationalPoint 33506 33137 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (65875476480 / 65149992960 : ℚ) = 33506/33137 by norm_num,
    logI, hp]
  rfl

theorem w0265_exact : logarithmicWidth 65190789120 65435074560 =
    ⟨4521666869539773860250,4521666869539773860315⟩ := by
  change logI (65435074560 / 65190789120 : ℚ) = _
  have hp := rationalPoint 133128 132631 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (65435074560 / 65190789120 : ℚ) = 133128/132631 by norm_num,
    logI, hp]
  rfl

theorem w0266_exact : logarithmicWidth 65331363840 65512734720 =
    ⟨3351531824601399491222,3351531824601399491289⟩ := by
  change logI (65512734720 / 65331363840 : ℚ) = _
  have hp := rationalPoint 133286 132917 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (65512734720 / 65331363840 : ℚ) = 133286/132917 by norm_num,
    logI, hp]
  rfl

theorem w0267_exact : logarithmicWidth 65435074560 65679360000 =
    ⟨4504817772100904095910,4504817772100904095975⟩ := by
  change logI (65679360000 / 65435074560 : ℚ) = _
  have hp := rationalPoint 133625 133128 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (65679360000 / 65435074560 : ℚ) = 133625/133128 by norm_num,
    logI, hp]
  rfl

theorem w0268_exact : logarithmicWidth 65435074560 65923645440 =
    ⟨8992911550392684046588,8992911550392684046655⟩ := by
  change logI (65923645440 / 65435074560 : ℚ) = _
  have hp := rationalPoint 67061 66564 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (65923645440 / 65435074560 : ℚ) = 67061/66564 by norm_num,
    logI, hp]
  rfl

theorem w0269_exact : logarithmicWidth 65435074560 66412216320 =
    ⟨17919420619633011759700,17919420619633011759765⟩ := by
  change logI (66412216320 / 65435074560 : ℚ) = _
  have hp := rationalPoint 33779 33282 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (66412216320 / 65435074560 : ℚ) = 33779/33282 by norm_num,
    logI, hp]
  rfl

theorem w0270_exact : logarithmicWidth 65435074560 67389358080 =
    ⟨35577103789812671082340,35577103789812671082405⟩ := by
  change logI (67389358080 / 65435074560 : ℚ) = _
  have hp := rationalPoint 17138 16641 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (67389358080 / 65435074560 : ℚ) = 17138/16641 by norm_num,
    logI, hp]
  rfl

theorem w0271_exact : logarithmicWidth 65512734720 65694105600 =
    ⟨3342265980681583383046,3342265980681583383113⟩ := by
  change logI (65694105600 / 65512734720 : ℚ) = _
  have hp := rationalPoint 133655 133286 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (65694105600 / 65512734720 : ℚ) = 133655/133286 by norm_num,
    logI, hp]
  rfl

theorem w0272_exact : logarithmicWidth 65512734720 65875476480 =
    ⟨6675317210026956527800,6675317210026956527867⟩ := by
  change logI (65875476480 / 65512734720 : ℚ) = _
  have hp := rationalPoint 67012 66643 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (65875476480 / 65512734720 : ℚ) = 67012/66643 by norm_num,
    logI, hp]
  rfl

theorem w0273_exact : logarithmicWidth 65679360000 65923645440 =
    ⟨4488093778291779950674,4488093778291779950741⟩ := by
  change logI (65923645440 / 65679360000 : ℚ) = _
  have hp := rationalPoint 134122 133625 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (65923645440 / 65679360000 : ℚ) = 134122/133625 by norm_num,
    logI, hp]
  rfl

theorem w0274_exact : logarithmicWidth 65694105600 65875476480 =
    ⟨3333051229345373144752,3333051229345373144817⟩ := by
  change logI (65875476480 / 65694105600 : ℚ) = _
  have hp := rationalPoint 134024 133655 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (65875476480 / 65694105600 : ℚ) = 134024/133655 by norm_num,
    logI, hp]
  rfl

theorem w0275_exact : logarithmicWidth 65875476480 66056847360 =
    ⟨3323887149161688301490,3323887149161688301557⟩ := by
  change logI (66056847360 / 65875476480 : ℚ) = _
  have hp := rationalPoint 134393 134024 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (66056847360 / 65875476480 : ℚ) = 134393/134024 by norm_num,
    logI, hp]
  rfl

theorem w0276_exact : logarithmicWidth 65875476480 66238218240 =
    ⟨6638660472483263217398,6638660472483263217465⟩ := by
  change logI (66238218240 / 65875476480 : ℚ) = _
  have hp := rationalPoint 67381 67012 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (66238218240 / 65875476480 : ℚ) = 67381/67012 by norm_num,
    logI, hp]
  rfl

theorem w0277_exact : logarithmicWidth 65875476480 66600960000 =
    ⟨13241064602227021827550,13241064602227021827617⟩ := by
  change logI (66600960000 / 65875476480 : ℚ) = _
  have hp := rationalPoint 33875 33506 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (66600960000 / 65875476480 : ℚ) = 33875/33506 by norm_num,
    logI, hp]
  rfl

theorem w0278_exact : logarithmicWidth 65923645440 66167930880 =
    ⟨4471493499932947411438,4471493499932947411505⟩ := by
  change logI (66167930880 / 65923645440 : ℚ) = _
  have hp := rationalPoint 134619 134122 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (66167930880 / 65923645440 : ℚ) = 134619/134122 by norm_num,
    logI, hp]
  rfl

theorem w0279_exact : logarithmicWidth 65923645440 66412216320 =
    ⟨8926509069240327713106,8926509069240327713171⟩ := by
  change logI (66412216320 / 65923645440 : ℚ) = _
  have hp := rationalPoint 67558 67061 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (66412216320 / 65923645440 : ℚ) = 67558/67061 by norm_num,
    logI, hp]
  rfl

theorem w0280_exact : logarithmicWidth 66056847360 66238218240 =
    ⟨3314773323321574915902,3314773323321574915969⟩ := by
  change logI (66238218240 / 66056847360 : ℚ) = _
  have hp := rationalPoint 134762 134393 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (66238218240 / 66056847360 : ℚ) = 134762/134393 by norm_num,
    logI, hp]
  rfl

theorem w0281_exact : logarithmicWidth 66167930880 66412216320 =
    ⟨4455015569307380301662,4455015569307380301727⟩ := by
  change logI (66412216320 / 66167930880 : ℚ) = _
  have hp := rationalPoint 135116 134619 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (66412216320 / 66167930880 : ℚ) = 135116/134619 by norm_num,
    logI, hp]
  rfl

theorem w0282_exact : logarithmicWidth 66238218240 66419589120 =
    ⟨3305709339575011243968,3305709339575011244033⟩ := by
  change logI (66419589120 / 66238218240 : ℚ) = _
  have hp := rationalPoint 135131 134762 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (66419589120 / 66238218240 : ℚ) = 135131/134762 by norm_num,
    logI, hp]
  rfl

theorem w0283_exact : logarithmicWidth 66238218240 66600960000 =
    ⟨6602404129743758610144,6602404129743758610211⟩ := by
  change logI (66600960000 / 66238218240 : ℚ) = _
  have hp := rationalPoint 67750 67381 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (66600960000 / 66238218240 : ℚ) = 67750/67381 by norm_num,
    logI, hp]
  rfl

theorem w0284_exact : logarithmicWidth 66412216320 66656501760 =
    ⟨4438658638784831724366,4438658638784831724433⟩ := by
  change logI (66656501760 / 66412216320 : ℚ) = _
  have hp := rationalPoint 135613 135116 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (66656501760 / 66412216320 : ℚ) = 135613/135116 by norm_num,
    logI, hp]
  rfl

theorem w0285_exact : logarithmicWidth 66412216320 66900787200 =
    ⟨8861080019239262338182,8861080019239262338247⟩ := by
  change logI (66900787200 / 66412216320 : ℚ) = _
  have hp := rationalPoint 68055 67558 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (66900787200 / 66412216320 : ℚ) = 68055/67558 by norm_num,
    logI, hp]
  rfl

theorem w0286_exact : logarithmicWidth 66412216320 67389358080 =
    ⟨17657683170179659322636,17657683170179659322703⟩ := by
  change logI (67389358080 / 66412216320 : ℚ) = _
  have hp := rationalPoint 34276 33779 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (67389358080 / 66412216320 : ℚ) = 34276/33779 by norm_num,
    logI, hp]
  rfl

theorem w0287_exact : logarithmicWidth 66419589120 66600960000 =
    ⟨3296694790168747366176,3296694790168747366243⟩ := by
  change logI (66600960000 / 66419589120 : ℚ) = _
  have hp := rationalPoint 135500 135131 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (66600960000 / 66419589120 : ℚ) = 135500/135131 by norm_num,
    logI, hp]
  rfl

#print axioms w0160_exact
#print axioms w0161_exact
#print axioms w0162_exact
#print axioms w0163_exact
#print axioms w0164_exact
#print axioms w0165_exact
#print axioms w0166_exact
#print axioms w0167_exact
#print axioms w0168_exact
#print axioms w0169_exact
#print axioms w0170_exact
#print axioms w0171_exact
#print axioms w0172_exact
#print axioms w0173_exact
#print axioms w0174_exact
#print axioms w0175_exact
#print axioms w0176_exact
#print axioms w0177_exact
#print axioms w0178_exact
#print axioms w0179_exact
#print axioms w0180_exact
#print axioms w0181_exact
#print axioms w0182_exact
#print axioms w0183_exact
#print axioms w0184_exact
#print axioms w0185_exact
#print axioms w0186_exact
#print axioms w0187_exact
#print axioms w0188_exact
#print axioms w0189_exact
#print axioms w0190_exact
#print axioms w0191_exact
#print axioms w0192_exact
#print axioms w0193_exact
#print axioms w0194_exact
#print axioms w0195_exact
#print axioms w0196_exact
#print axioms w0197_exact
#print axioms w0198_exact
#print axioms w0199_exact
#print axioms w0200_exact
#print axioms w0201_exact
#print axioms w0202_exact
#print axioms w0203_exact
#print axioms w0204_exact
#print axioms w0205_exact
#print axioms w0206_exact
#print axioms w0207_exact
#print axioms w0208_exact
#print axioms w0209_exact
#print axioms w0210_exact
#print axioms w0211_exact
#print axioms w0212_exact
#print axioms w0213_exact
#print axioms w0214_exact
#print axioms w0215_exact
#print axioms w0216_exact
#print axioms w0217_exact
#print axioms w0218_exact
#print axioms w0219_exact
#print axioms w0220_exact
#print axioms w0221_exact
#print axioms w0222_exact
#print axioms w0223_exact
#print axioms w0224_exact
#print axioms w0225_exact
#print axioms w0226_exact
#print axioms w0227_exact
#print axioms w0228_exact
#print axioms w0229_exact
#print axioms w0230_exact
#print axioms w0231_exact
#print axioms w0232_exact
#print axioms w0233_exact
#print axioms w0234_exact
#print axioms w0235_exact
#print axioms w0236_exact
#print axioms w0237_exact
#print axioms w0238_exact
#print axioms w0239_exact
#print axioms w0240_exact
#print axioms w0241_exact
#print axioms w0242_exact
#print axioms w0243_exact
#print axioms w0244_exact
#print axioms w0245_exact
#print axioms w0246_exact
#print axioms w0247_exact
#print axioms w0248_exact
#print axioms w0249_exact
#print axioms w0250_exact
#print axioms w0251_exact
#print axioms w0252_exact
#print axioms w0253_exact
#print axioms w0254_exact
#print axioms w0255_exact
#print axioms w0256_exact
#print axioms w0257_exact
#print axioms w0258_exact
#print axioms w0259_exact
#print axioms w0260_exact
#print axioms w0261_exact
#print axioms w0262_exact
#print axioms w0263_exact
#print axioms w0264_exact
#print axioms w0265_exact
#print axioms w0266_exact
#print axioms w0267_exact
#print axioms w0268_exact
#print axioms w0269_exact
#print axioms w0270_exact
#print axioms w0271_exact
#print axioms w0272_exact
#print axioms w0273_exact
#print axioms w0274_exact
#print axioms w0275_exact
#print axioms w0276_exact
#print axioms w0277_exact
#print axioms w0278_exact
#print axioms w0279_exact
#print axioms w0280_exact
#print axioms w0281_exact
#print axioms w0282_exact
#print axioms w0283_exact
#print axioms w0284_exact
#print axioms w0285_exact
#print axioms w0286_exact
#print axioms w0287_exact

end ImbalancedChen.P2OriginalCompactQ80LogWidths0160To0287

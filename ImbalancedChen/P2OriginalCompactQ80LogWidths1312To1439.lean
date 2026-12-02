import ImbalancedChen.P2OriginalCompactQ80Arithmetic
import Mathlib.Tactic.NormNum

/-!
Exact source log32 certificate for immutable F031 width IDs 1312 through 1439.
Input-map SHA256: 4e91b1970e40f689f2ec3a84f2d6165c79bd0c3b5924354fd566f7745cba634e.
All inputs occur among the positive terminal leaves of the original 2M forest.
This is finite input arithmetic, not complete forest or compact endpoint closure.
-/
namespace ImbalancedChen.P2OriginalCompactQ80LogWidths1312To1439

open P2OriginalCompactQ80EncloserSourceOnly
open Certificates.P2HistoricQ80DefectLookup

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem rationalPoint (a b : ℤ) (hb : 0 < b)
    (hc : Nat.Coprime a.natAbs b.natAbs) :
    I80.point ((a : ℚ)/b) = ⟨a*scale/b,up (a*scale) b⟩ := by
  rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,
    Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc]

theorem w1312_exact : logarithmicWidth 109223116800 109313802240 =
    ⟨1003326821421982365808,1003326821421982365875⟩ := by
  change logI (109313802240 / 109223116800 : ℚ) = _
  have hp := rationalPoint 444799 444430 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109313802240 / 109223116800 : ℚ) = 444799/444430 by norm_num,
    logI, hp]
  rfl

theorem w1313_exact : logarithmicWidth 109223116800 109404487680 =
    ⟨2005821639770697417514,2005821639770697417581⟩ := by
  change logI (109404487680 / 109223116800 : ℚ) = _
  have hp := rationalPoint 222584 222215 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109404487680 / 109223116800 : ℚ) = 222584/222215 by norm_num,
    logI, hp]
  rfl

theorem w1314_exact : logarithmicWidth 109284311040 109406453760 =
    ⟨1350413707455454168358,1350413707455454168423⟩ := by
  change logI (109406453760 / 109284311040 : ℚ) = _
  have hp := rationalPoint 445176 444679 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109406453760 / 109284311040 : ℚ) = 445176/444679 by norm_num,
    logI, hp]
  rfl

theorem w1315_exact : logarithmicWidth 109313802240 109404487680 =
    ⟨1002494818348715051702,1002494818348715051767⟩ := by
  change logI (109404487680 / 109313802240 : ℚ) = _
  have hp := rationalPoint 445168 444799 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109404487680 / 109313802240 : ℚ) = 445168/444799 by norm_num,
    logI, hp]
  rfl

theorem w1316_exact : logarithmicWidth 109404487680 109495173120 =
    ⟨1001664193999881844696,1001664193999881844763⟩ := by
  change logI (109495173120 / 109404487680 : ℚ) = _
  have hp := rationalPoint 445537 445168 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109495173120 / 109404487680 : ℚ) = 445537/445168 by norm_num,
    logI, hp]
  rfl

theorem w1317_exact : logarithmicWidth 109404487680 109585858560 =
    ⟨2002499138951144986740,2002499138951144986807⟩ := by
  change logI (109585858560 / 109404487680 : ℚ) = _
  have hp := rationalPoint 222953 222584 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109585858560 / 109404487680 : ℚ) = 222953/222584 by norm_num,
    logI, hp]
  rfl

theorem w1318_exact : logarithmicWidth 109404487680 109767229440 =
    ⟨4001686765855507595176,4001686765855507595243⟩ := by
  change logI (109767229440 / 109404487680 : ℚ) = _
  have hp := rationalPoint 111661 111292 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109767229440 / 109404487680 : ℚ) = 111661/111292 by norm_num,
    logI, hp]
  rfl

theorem w1319_exact : logarithmicWidth 109404487680 110129971200 =
    ⟨7990171166843397257758,7990171166843397257823⟩ := by
  change logI (110129971200 / 109404487680 : ℚ) = _
  have hp := rationalPoint 56015 55646 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110129971200 / 109404487680 : ℚ) = 56015/55646 by norm_num,
    logI, hp]
  rfl

theorem w1320_exact : logarithmicWidth 109404487680 110855454720 =
    ⟨15927879332853843501900,15927879332853843501965⟩ := by
  change logI (110855454720 / 109404487680 : ℚ) = _
  have hp := rationalPoint 28192 27823 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110855454720 / 109404487680 : ℚ) = 28192/27823 by norm_num,
    logI, hp]
  rfl

theorem w1321_exact : logarithmicWidth 109406453760 109528596480 =
    ⟨1348906929646989574736,1348906929646989574801⟩ := by
  change logI (109528596480 / 109406453760 : ℚ) = _
  have hp := rationalPoint 445673 445176 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109528596480 / 109406453760 : ℚ) = 445673/445176 by norm_num,
    logI, hp]
  rfl

theorem w1322_exact : logarithmicWidth 109406453760 109650739200 =
    ⟨2696310440232754283778,2696310440232754283843⟩ := by
  change logI (109650739200 / 109406453760 : ℚ) = _
  have hp := rationalPoint 223085 222588 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109650739200 / 109406453760 : ℚ) = 223085/222588 by norm_num,
    logI, hp]
  rfl

theorem w1323_exact : logarithmicWidth 109406453760 109895024640 =
    ⟨5386620583169787929900,5386620583169787929967⟩ := by
  change logI (109895024640 / 109406453760 : ℚ) = _
  have hp := rationalPoint 111791 111294 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109895024640 / 109406453760 : ℚ) = 111791/111294 by norm_num,
    logI, hp]
  rfl

theorem w1324_exact : logarithmicWidth 109406453760 110383595520 =
    ⟨10749346386111333954142,10749346386111333954209⟩ := by
  change logI (110383595520 / 109406453760 : ℚ) = _
  have hp := rationalPoint 56144 55647 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110383595520 / 109406453760 : ℚ) = 56144/55647 by norm_num,
    logI, hp]
  rfl

theorem w1325_exact : logarithmicWidth 109495173120 109585858560 =
    ⟨1000834944951263142038,1000834944951263142105⟩ := by
  change logI (109585858560 / 109495173120 : ℚ) = _
  have hp := rationalPoint 445906 445537 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109585858560 / 109495173120 : ℚ) = 445906/445537 by norm_num,
    logI, hp]
  rfl

theorem w1326_exact : logarithmicWidth 109585858560 109676544000 =
    ⟨1000007067789969215902,1000007067789969215969⟩ := by
  change logI (109676544000 / 109585858560 : ℚ) = _
  have hp := rationalPoint 446275 445906 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109676544000 / 109585858560 : ℚ) = 446275/445906 by norm_num,
    logI, hp]
  rfl

theorem w1327_exact : logarithmicWidth 109585858560 109767229440 =
    ⟨1999187626904362608434,1999187626904362608501⟩ := by
  change logI (109767229440 / 109585858560 : ℚ) = _
  have hp := rationalPoint 223322 222953 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109767229440 / 109585858560 : ℚ) = 223322/222953 by norm_num,
    logI, hp]
  rfl

theorem w1328_exact : logarithmicWidth 109650739200 109895024640 =
    ⟨2690310142937033646118,2690310142937033646185⟩ := by
  change logI (109895024640 / 109650739200 : ℚ) = _
  have hp := rationalPoint 223582 223085 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109895024640 / 109650739200 : ℚ) = 223582/223085 by norm_num,
    logI, hp]
  rfl

theorem w1329_exact : logarithmicWidth 109676544000 109767229440 =
    ⟨999180559114393392526,999180559114393392593⟩ := by
  change logI (109767229440 / 109676544000 : ℚ) = _
  have hp := rationalPoint 446644 446275 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109767229440 / 109676544000 : ℚ) = 446644/446275 by norm_num,
    logI, hp]
  rfl

theorem w1330_exact : logarithmicWidth 109767229440 109857914880 =
    ⟨998355415534165463330,998355415534165463397⟩ := by
  change logI (109857914880 / 109767229440 : ℚ) = _
  have hp := rationalPoint 447013 446644 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109857914880 / 109767229440 : ℚ) = 447013/446644 by norm_num,
    logI, hp]
  rfl

theorem w1331_exact : logarithmicWidth 109767229440 109948600320 =
    ⟨1995887049204270790002,1995887049204270790067⟩ := by
  change logI (109948600320 / 109767229440 : ℚ) = _
  have hp := rationalPoint 223691 223322 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109948600320 / 109767229440 : ℚ) = 223691/223322 by norm_num,
    logI, hp]
  rfl

theorem w1332_exact : logarithmicWidth 109767229440 110129971200 =
    ⟨3988484400987889662576,3988484400987889662641⟩ := by
  change logI (110129971200 / 109767229440 : ℚ) = _
  have hp := rationalPoint 112030 111661 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110129971200 / 109767229440 : ℚ) = 112030/111661 by norm_num,
    logI, hp]
  rfl

theorem w1333_exact : logarithmicWidth 109772881920 109895024640 =
    ⟨1344406703883190174974,1344406703883190175039⟩ := by
  change logI (109895024640 / 109772881920 : ℚ) = _
  have hp := rationalPoint 447164 446667 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109895024640 / 109772881920 : ℚ) = 447164/446667 by norm_num,
    logI, hp]
  rfl

theorem w1334_exact : logarithmicWidth 109857914880 109948600320 =
    ⟨997531633670105326666,997531633670105326731⟩ := by
  change logI (109948600320 / 109857914880 : ℚ) = _
  have hp := rationalPoint 447382 447013 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109948600320 / 109857914880 : ℚ) = 447382/447013 by norm_num,
    logI, hp]
  rfl

theorem w1335_exact : logarithmicWidth 109895024640 110017167360 =
    ⟨1342913293955392393480,1342913293955392393545⟩ := by
  change logI (110017167360 / 109895024640 : ℚ) = _
  have hp := rationalPoint 447661 447164 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110017167360 / 109895024640 : ℚ) = 447661/447164 by norm_num,
    logI, hp]
  rfl

theorem w1336_exact : logarithmicWidth 109895024640 110139310080 =
    ⟨2684336492156778042342,2684336492156778042409⟩ := by
  change logI (110139310080 / 109895024640 : ℚ) = _
  have hp := rationalPoint 224079 223582 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110139310080 / 109895024640 : ℚ) = 224079/223582 by norm_num,
    logI, hp]
  rfl

theorem w1337_exact : logarithmicWidth 109895024640 110383595520 =
    ⟨5362725802941546024236,5362725802941546024301⟩ := by
  change logI (110383595520 / 109895024640 : ℚ) = _
  have hp := rationalPoint 112288 111791 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110383595520 / 109895024640 : ℚ) = 112288/111791 by norm_num,
    logI, hp]
  rfl

theorem w1338_exact : logarithmicWidth 109948600320 110039285760 =
    ⟨996709210154176858928,996709210154176858995⟩ := by
  change logI (110039285760 / 109948600320 : ℚ) = _
  have hp := rationalPoint 447751 447382 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110039285760 / 109948600320 : ℚ) = 447751/447382 by norm_num,
    logI, hp]
  rfl

theorem w1339_exact : logarithmicWidth 109948600320 110129971200 =
    ⟨1992597351783618872572,1992597351783618872637⟩ := by
  change logI (110129971200 / 109948600320 : ℚ) = _
  have hp := rationalPoint 224060 223691 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110129971200 / 109948600320 : ℚ) = 224060/223691 by norm_num,
    logI, hp]
  rfl

theorem w1340_exact : logarithmicWidth 110039285760 110129971200 =
    ⟨995888141629442013638,995888141629442013703⟩ := by
  change logI (110129971200 / 110039285760 : ℚ) = _
  have hp := rationalPoint 448120 447751 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110129971200 / 110039285760 : ℚ) = 448120/447751 by norm_num,
    logI, hp]
  rfl

theorem w1341_exact : logarithmicWidth 110129971200 110220656640 =
    ⟨995068424750015147210,995068424750015147277⟩ := by
  change logI (110220656640 / 110129971200 : ℚ) = _
  have hp := rationalPoint 448489 448120 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110220656640 / 110129971200 : ℚ) = 448489/448120 by norm_num,
    logI, hp]
  rfl

theorem w1342_exact : logarithmicWidth 110129971200 110311342080 =
    ⟨1989318480931032717352,1989318480931032717417⟩ := by
  change logI (110311342080 / 110129971200 : ℚ) = _
  have hp := rationalPoint 224429 224060 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110311342080 / 110129971200 : ℚ) = 224429/224060 by norm_num,
    logI, hp]
  rfl

theorem w1343_exact : logarithmicWidth 110129971200 110492712960 =
    ⟨3975368864219124210144,3975368864219124210211⟩ := by
  change logI (110492712960 / 110129971200 : ℚ) = _
  have hp := rationalPoint 112399 112030 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110492712960 / 110129971200 : ℚ) = 112399/112030 by norm_num,
    logI, hp]
  rfl

theorem w1344_exact : logarithmicWidth 110129971200 110855454720 =
    ⟨7937708166010446244134,7937708166010446244201⟩ := by
  change logI (110855454720 / 110129971200 : ℚ) = _
  have hp := rationalPoint 56384 56015 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110855454720 / 110129971200 : ℚ) = 56384/56015 by norm_num,
    logI, hp]
  rfl

theorem w1345_exact : logarithmicWidth 110139310080 110383595520 =
    ⟨2678389310784767981890,2678389310784767981957⟩ := by
  change logI (110383595520 / 110139310080 : ℚ) = _
  have hp := rationalPoint 224576 224079 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110383595520 / 110139310080 : ℚ) = 224576/224079 by norm_num,
    logI, hp]
  rfl

theorem w1346_exact : logarithmicWidth 110220656640 110311342080 =
    ⟨994250056181017570138,994250056181017570205⟩ := by
  change logI (110311342080 / 110220656640 : ℚ) = _
  have hp := rationalPoint 448858 448489 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110311342080 / 110220656640 : ℚ) = 448858/448489 by norm_num,
    logI, hp]
  rfl

theorem w1347_exact : logarithmicWidth 110261452800 110383595520 =
    ⟨1338452905183588048284,1338452905183588048351⟩ := by
  change logI (110383595520 / 110261452800 : ℚ) = _
  have hp := rationalPoint 449152 448655 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110383595520 / 110261452800 : ℚ) = 449152/448655 by norm_num,
    logI, hp]
  rfl

theorem w1348_exact : logarithmicWidth 110311342080 110402027520 =
    ⟨993433032598532322210,993433032598532322277⟩ := by
  change logI (110402027520 / 110311342080 : ℚ) = _
  have hp := rationalPoint 449227 448858 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110402027520 / 110311342080 : ℚ) = 449227/448858 by norm_num,
    logI, hp]
  rfl

theorem w1349_exact : logarithmicWidth 110311342080 110492712960 =
    ⟨1986050383288091492788,1986050383288091492855⟩ := by
  change logI (110492712960 / 110311342080 : ℚ) = _
  have hp := rationalPoint 224798 224429 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110492712960 / 110311342080 : ℚ) = 224798/224429 by norm_num,
    logI, hp]
  rfl

theorem w1350_exact : logarithmicWidth 110383595520 110505738240 =
    ⟨1336972686025955741892,1336972686025955741957⟩ := by
  change logI (110505738240 / 110383595520 : ℚ) = _
  have hp := rationalPoint 449649 449152 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110505738240 / 110383595520 : ℚ) = 449649/449152 by norm_num,
    logI, hp]
  rfl

theorem w1351_exact : logarithmicWidth 110383595520 110627880960 =
    ⟨2672468423279849382804,2672468423279849382869⟩ := by
  change logI (110627880960 / 110383595520 : ℚ) = _
  have hp := rationalPoint 225073 224576 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110627880960 / 110383595520 : ℚ) = 225073/224576 by norm_num,
    logI, hp]
  rfl

theorem w1352_exact : logarithmicWidth 110383595520 110872166400 =
    ⟨5339042078929511269106,5339042078929511269173⟩ := by
  change logI (110872166400 / 110383595520 : ℚ) = _
  have hp := rationalPoint 112785 112288 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110872166400 / 110383595520 : ℚ) = 112785/112288 by norm_num,
    logI, hp]
  rfl

theorem w1353_exact : logarithmicWidth 110383595520 111360737280 =
    ⟨10654608706049076830876,10654608706049076830941⟩ := by
  change logI (111360737280 / 110383595520 : ℚ) = _
  have hp := rationalPoint 56641 56144 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (111360737280 / 110383595520 : ℚ) = 56641/56144 by norm_num,
    logI, hp]
  rfl

theorem w1354_exact : logarithmicWidth 110383595520 112337879040 =
    ⟨21216135065036497269624,21216135065036497269691⟩ := by
  change logI (112337879040 / 110383595520 : ℚ) = _
  have hp := rationalPoint 28569 28072 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (112337879040 / 110383595520 : ℚ) = 28569/28072 by norm_num,
    logI, hp]
  rfl

theorem w1355_exact : logarithmicWidth 110383595520 114292162560 =
    ⟨42066348503585179885974,42066348503585179886041⟩ := by
  change logI (114292162560 / 110383595520 : ℚ) = _
  have hp := rationalPoint 14533 14036 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (114292162560 / 110383595520 : ℚ) = 14533/14036 by norm_num,
    logI, hp]
  rfl

theorem w1356_exact : logarithmicWidth 110383595520 118200729600 =
    ⟨82718024341422890186294,82718024341422890186361⟩ := by
  change logI (118200729600 / 110383595520 : ℚ) = _
  have hp := rationalPoint 7515 7018 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (118200729600 / 110383595520 : ℚ) = 7515/7018 by norm_num,
    logI, hp]
  rfl

theorem w1357_exact : logarithmicWidth 110402027520 110492712960 =
    ⟨992617350689559170574,992617350689559170639⟩ := by
  change logI (110492712960 / 110402027520 : ℚ) = _
  have hp := rationalPoint 449596 449227 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110492712960 / 110402027520 : ℚ) = 449596/449227 by norm_num,
    logI, hp]
  rfl

theorem w1358_exact : logarithmicWidth 110492712960 110583398400 =
    ⟨991803007151969829282,991803007151969829347⟩ := by
  change logI (110583398400 / 110492712960 : ℚ) = _
  have hp := rationalPoint 449965 449596 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110583398400 / 110492712960 : ℚ) = 449965/449596 by norm_num,
    logI, hp]
  rfl

theorem w1359_exact : logarithmicWidth 110492712960 110674083840 =
    ⟨1982793005846433228394,1982793005846433228461⟩ := by
  change logI (110674083840 / 110492712960 : ℚ) = _
  have hp := rationalPoint 225167 224798 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110674083840 / 110492712960 : ℚ) = 225167/224798 by norm_num,
    logI, hp]
  rfl

theorem w1360_exact : logarithmicWidth 110492712960 110855454720 =
    ⟨3962339301791322033988,3962339301791322034053⟩ := by
  change logI (110855454720 / 110492712960 : ℚ) = _
  have hp := rationalPoint 112768 112399 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110855454720 / 110492712960 : ℚ) = 112768/112399 by norm_num,
    logI, hp]
  rfl

theorem w1361_exact : logarithmicWidth 110583398400 110674083840 =
    ⟨990989998694463399110,990989998694463399175⟩ := by
  change logI (110674083840 / 110583398400 : ℚ) = _
  have hp := rationalPoint 450334 449965 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110674083840 / 110583398400 : ℚ) = 450334/449965 by norm_num,
    logI, hp]
  rfl

theorem w1362_exact : logarithmicWidth 110627880960 110872166400 =
    ⟨2666573655649661886302,2666573655649661886367⟩ := by
  change logI (110872166400 / 110627880960 : ℚ) = _
  have hp := rationalPoint 225570 225073 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110872166400 / 110627880960 : ℚ) = 225570/225073 by norm_num,
    logI, hp]
  rfl

theorem w1363_exact : logarithmicWidth 110674083840 110764769280 =
    ⟨990178322036522026330,990178322036522026397⟩ := by
  change logI (110764769280 / 110674083840 : ℚ) = _
  have hp := rationalPoint 450703 450334 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110764769280 / 110674083840 : ℚ) = 450703/450334 by norm_num,
    logI, hp]
  rfl

theorem w1364_exact : logarithmicWidth 110674083840 110855454720 =
    ⟨1979546295944888805588,1979546295944888805653⟩ := by
  change logI (110855454720 / 110674083840 : ℚ) = _
  have hp := rationalPoint 225536 225167 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110855454720 / 110674083840 : ℚ) = 225536/225167 by norm_num,
    logI, hp]
  rfl

theorem w1365_exact : logarithmicWidth 110750023680 110872166400 =
    ⟨1332551607608650933104,1332551607608650933169⟩ := by
  change logI (110872166400 / 110750023680 : ℚ) = _
  have hp := rationalPoint 451140 450643 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110872166400 / 110750023680 : ℚ) = 451140/450643 by norm_num,
    logI, hp]
  rfl

theorem w1366_exact : logarithmicWidth 110764769280 110855454720 =
    ⟨989367973908366779254,989367973908366779319⟩ := by
  change logI (110855454720 / 110764769280 : ℚ) = _
  have hp := rationalPoint 451072 450703 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110855454720 / 110764769280 : ℚ) = 451072/450703 by norm_num,
    logI, hp]
  rfl

theorem w1367_exact : logarithmicWidth 110855454720 110946140160 =
    ⟨988558951050913741216,988558951050913741283⟩ := by
  change logI (110946140160 / 110855454720 : ℚ) = _
  have hp := rationalPoint 451441 451072 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110946140160 / 110855454720 : ℚ) = 451441/451072 by norm_num,
    logI, hp]
  rfl

theorem w1368_exact : logarithmicWidth 110855454720 111036825600 =
    ⟨1976310201266644060050,1976310201266644060117⟩ := by
  change logI (111036825600 / 110855454720 : ℚ) = _
  have hp := rationalPoint 225905 225536 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (111036825600 / 110855454720 : ℚ) = 225905/225536 by norm_num,
    logI, hp]
  rfl

theorem w1369_exact : logarithmicWidth 110855454720 111218196480 =
    ⟨3949394871103073734558,3949394871103073734625⟩ := by
  change logI (111218196480 / 110855454720 : ℚ) = _
  have hp := rationalPoint 113137 112768 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (111218196480 / 110855454720 : ℚ) = 113137/112768 by norm_num,
    logI, hp]
  rfl

theorem w1370_exact : logarithmicWidth 110855454720 111580938240 =
    ⟨7885929611630882586418,7885929611630882586483⟩ := by
  change logI (111580938240 / 110855454720 : ℚ) = _
  have hp := rationalPoint 56753 56384 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (111580938240 / 110855454720 : ℚ) = 56753/56384 by norm_num,
    logI, hp]
  rfl

theorem w1371_exact : logarithmicWidth 110855454720 112306421760 =
    ⟨15720751807885552743090,15720751807885552743157⟩ := by
  change logI (112306421760 / 110855454720 : ℚ) = _
  have hp := rationalPoint 28561 28192 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (112306421760 / 110855454720 : ℚ) = 28561/28192 by norm_num,
    logI, hp]
  rfl

theorem w1372_exact : logarithmicWidth 110872166400 110994309120 =
    ⟨1331084405225628094110,1331084405225628094177⟩ := by
  change logI (110994309120 / 110872166400 : ℚ) = _
  have hp := rationalPoint 451637 451140 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110994309120 / 110872166400 : ℚ) = 451637/451140 by norm_num,
    logI, hp]
  rfl

theorem w1373_exact : logarithmicWidth 110872166400 111116451840 =
    ⟨2660704835433595249778,2660704835433595249843⟩ := by
  change logI (111116451840 / 110872166400 : ℚ) = _
  have hp := rationalPoint 226067 225570 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (111116451840 / 110872166400 : ℚ) = 226067/225570 by norm_num,
    logI, hp]
  rfl

theorem w1374_exact : logarithmicWidth 110872166400 111360737280 =
    ⟨5315566627119565561762,5315566627119565561829⟩ := by
  change logI (111360737280 / 110872166400 : ℚ) = _
  have hp := rationalPoint 113282 112785 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (111360737280 / 110872166400 : ℚ) = 113282/112785 by norm_num,
    logI, hp]
  rfl

theorem w1375_exact : logarithmicWidth 110961623040 112064593920 =
    ⟨11957525569682971127682,11957525569682971127749⟩ := by
  change logI (112064593920 / 110961623040 : ℚ) = _
  have hp := rationalPoint 56999 56438 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (112064593920 / 110961623040 : ℚ) = 56999/56438 by norm_num,
    logI, hp]
  rfl

theorem w1376_exact : logarithmicWidth 110961623040 113167564800 =
    ⟨23797936296830514525806,23797936296830514525871⟩ := by
  change logI (113167564800 / 110961623040 : ℚ) = _
  have hp := rationalPoint 28780 28219 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113167564800 / 110961623040 : ℚ) = 28780/28219 by norm_num,
    logI, hp]
  rfl

theorem w1377_exact : logarithmicWidth 111036825600 111218196480 =
    ⟨1973084669836429674504,1973084669836429674569⟩ := by
  change logI (111218196480 / 111036825600 : ℚ) = _
  have hp := rationalPoint 226274 225905 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (111218196480 / 111036825600 : ℚ) = 226274/225905 by norm_num,
    logI, hp]
  rfl

theorem w1378_exact : logarithmicWidth 111116451840 111360737280 =
    ⟨2654861791685970311982,2654861791685970312047⟩ := by
  change logI (111360737280 / 111116451840 : ℚ) = _
  have hp := rationalPoint 226564 226067 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (111360737280 / 111116451840 : ℚ) = 226564/226067 by norm_num,
    logI, hp]
  rfl

theorem w1379_exact : logarithmicWidth 111127511040 111218196480 =
    ⟨986139801671437910242,986139801671437910309⟩ := by
  change logI (111218196480 / 111127511040 : ℚ) = _
  have hp := rationalPoint 452548 452179 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (111218196480 / 111127511040 : ℚ) = 452548/452179 by norm_num,
    logI, hp]
  rfl

theorem w1380_exact : logarithmicWidth 111218196480 111308881920 =
    ⟨985336047518330116778,985336047518330116843⟩ := by
  change logI (111308881920 / 111218196480 : ℚ) = _
  have hp := rationalPoint 452917 452548 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (111308881920 / 111218196480 : ℚ) = 452917/452548 by norm_num,
    logI, hp]
  rfl

theorem w1381_exact : logarithmicWidth 111218196480 111399567360 =
    ⟨1969869650017738544866,1969869650017738544931⟩ := by
  change logI (111399567360 / 111218196480 : ℚ) = _
  have hp := rationalPoint 226643 226274 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (111399567360 / 111218196480 : ℚ) = 226643/226274 by norm_num,
    logI, hp]
  rfl

theorem w1382_exact : logarithmicWidth 111218196480 111580938240 =
    ⟨3936534740527808851854,3936534740527808851921⟩ := by
  change logI (111580938240 / 111218196480 : ℚ) = _
  have hp := rationalPoint 113506 113137 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (111580938240 / 111218196480 : ℚ) = 113506/113137 by norm_num,
    logI, hp]
  rfl

theorem w1383_exact : logarithmicWidth 111238594560 111360737280 =
    ⟨1326702119767326601210,1326702119767326601275⟩ := by
  change logI (111360737280 / 111238594560 : ℚ) = _
  have hp := rationalPoint 453128 452631 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (111360737280 / 111238594560 : ℚ) = 453128/452631 by norm_num,
    logI, hp]
  rfl

theorem w1384_exact : logarithmicWidth 111360737280 111482880000 =
    ⟨1325247763210121987216,1325247763210121987281⟩ := by
  change logI (111482880000 / 111360737280 : ℚ) = _
  have hp := rationalPoint 453625 453128 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (111482880000 / 111360737280 : ℚ) = 453625/453128 by norm_num,
    logI, hp]
  rfl

theorem w1385_exact : logarithmicWidth 111360737280 111605022720 =
    ⟨2649044354959441085850,2649044354959441085915⟩ := by
  change logI (111605022720 / 111360737280 : ℚ) = _
  have hp := rationalPoint 227061 226564 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (111605022720 / 111360737280 : ℚ) = 227061/226564 by norm_num,
    logI, hp]
  rfl

theorem w1386_exact : logarithmicWidth 111360737280 111849308160 =
    ⟨5292296712248055680346,5292296712248055680413⟩ := by
  change logI (111849308160 / 111360737280 : ℚ) = _
  have hp := rationalPoint 113779 113282 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (111849308160 / 111360737280 : ℚ) = 113779/113282 by norm_num,
    logI, hp]
  rfl

theorem w1387_exact : logarithmicWidth 111360737280 112337879040 =
    ⟨10561526358987420438746,10561526358987420438811⟩ := by
  change logI (112337879040 / 111360737280 : ℚ) = _
  have hp := rationalPoint 57138 56641 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (112337879040 / 111360737280 : ℚ) = 57138/56641 by norm_num,
    logI, hp]
  rfl

theorem w1388_exact : logarithmicWidth 111399567360 111580938240 =
    ⟨1966665090510070306988,1966665090510070307053⟩ := by
  change logI (111580938240 / 111399567360 : ℚ) = _
  have hp := rationalPoint 227012 226643 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (111580938240 / 111399567360 : ℚ) = 227012/226643 by norm_num,
    logI, hp]
  rfl

theorem w1389_exact : logarithmicWidth 111490252800 111580938240 =
    ⟨982932627091221368178,982932627091221368245⟩ := by
  change logI (111580938240 / 111490252800 : ℚ) = _
  have hp := rationalPoint 454024 453655 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (111580938240 / 111490252800 : ℚ) = 454024/453655 by norm_num,
    logI, hp]
  rfl

theorem w1390_exact : logarithmicWidth 111580938240 111671623680 =
    ⟨982134090341446840986,982134090341446841053⟩ := by
  change logI (111671623680 / 111580938240 : ℚ) = _
  have hp := rationalPoint 454393 454024 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (111671623680 / 111580938240 : ℚ) = 454393/454024 by norm_num,
    logI, hp]
  rfl

theorem w1391_exact : logarithmicWidth 111580938240 111762309120 =
    ⟨1963470940346202715154,1963470940346202715219⟩ := by
  change logI (111762309120 / 111580938240 : ℚ) = _
  have hp := rationalPoint 227381 227012 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (111762309120 / 111580938240 : ℚ) = 227381/227012 by norm_num,
    logI, hp]
  rfl

theorem w1392_exact : logarithmicWidth 111580938240 111943680000 =
    ⟨3923758089235692282696,3923758089235692282763⟩ := by
  change logI (111943680000 / 111580938240 : ℚ) = _
  have hp := rationalPoint 113875 113506 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (111943680000 / 111580938240 : ℚ) = 113875/113506 by norm_num,
    logI, hp]
  rfl

theorem w1393_exact : logarithmicWidth 111580938240 112306421760 =
    ⟨7834822196254670156668,7834822196254670156733⟩ := by
  change logI (112306421760 / 111580938240 : ℚ) = _
  have hp := rationalPoint 57122 56753 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (112306421760 / 111580938240 : ℚ) = 57122/56753 by norm_num,
    logI, hp]
  rfl

theorem w1394_exact : logarithmicWidth 111605022720 111849308160 =
    ⟨2643252357288614594494,2643252357288614594559⟩ := by
  change logI (111849308160 / 111605022720 : ℚ) = _
  have hp := rationalPoint 227558 227061 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (111849308160 / 111605022720 : ℚ) = 227558/227061 by norm_num,
    logI, hp]
  rfl

theorem w1395_exact : logarithmicWidth 111727165440 111849308160 =
    ⟨1320903762355476939774,1320903762355476939839⟩ := by
  change logI (111849308160 / 111727165440 : ℚ) = _
  have hp := rationalPoint 455116 454619 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (111849308160 / 111727165440 : ℚ) = 455116/454619 by norm_num,
    logI, hp]
  rfl

theorem w1396_exact : logarithmicWidth 111762309120 111943680000 =
    ⟨1960287148889489567538,1960287148889489567603⟩ := by
  change logI (111943680000 / 111762309120 : ℚ) = _
  have hp := rationalPoint 227750 227381 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (111943680000 / 111762309120 : ℚ) = 227750/227381 by norm_num,
    logI, hp]
  rfl

theorem w1397_exact : logarithmicWidth 111849308160 111971450880 =
    ⟨1319462083655666522022,1319462083655666522089⟩ := by
  change logI (111971450880 / 111849308160 : ℚ) = _
  have hp := rationalPoint 455613 455116 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (111971450880 / 111849308160 : ℚ) = 455613/455116 by norm_num,
    logI, hp]
  rfl

theorem w1398_exact : logarithmicWidth 111849308160 112093593600 =
    ⟨2637485632173885125106,2637485632173885125173⟩ := by
  change logI (112093593600 / 111849308160 : ℚ) = _
  have hp := rationalPoint 228055 227558 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (112093593600 / 111849308160 : ℚ) = 228055/227558 by norm_num,
    logI, hp]
  rfl

theorem w1399_exact : logarithmicWidth 111849308160 112337879040 =
    ⟨5269229646739364758392,5269229646739364758459⟩ := by
  change logI (112337879040 / 111849308160 : ℚ) = _
  have hp := rationalPoint 114276 113779 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (112337879040 / 111849308160 : ℚ) = 114276/113779 by norm_num,
    logI, hp]
  rfl

theorem w1400_exact : logarithmicWidth 111852994560 111943680000 =
    ⟨979746245962842999696,979746245962842999761⟩ := by
  change logI (111943680000 / 111852994560 : ℚ) = _
  have hp := rationalPoint 455500 455131 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (111943680000 / 111852994560 : ℚ) = 455500/455131 by norm_num,
    logI, hp]
  rfl

theorem w1401_exact : logarithmicWidth 111943680000 112034365440 =
    ⟨978952875979253821454,978952875979253821521⟩ := by
  change logI (112034365440 / 111943680000 : ℚ) = _
  have hp := rationalPoint 455869 455500 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (112034365440 / 111943680000 : ℚ) = 455869/455500 by norm_num,
    logI, hp]
  rfl

theorem w1402_exact : logarithmicWidth 111943680000 112125050880 =
    ⟨1957113665831184877844,1957113665831184877909⟩ := by
  change logI (112125050880 / 111943680000 : ℚ) = _
  have hp := rationalPoint 228119 227750 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (112125050880 / 111943680000 : ℚ) = 228119/227750 by norm_num,
    logI, hp]
  rfl

theorem w1403_exact : logarithmicWidth 111943680000 112306421760 =
    ⟨3911064107018977873968,3911064107018977874033⟩ := by
  change logI (112306421760 / 111943680000 : ℚ) = _
  have hp := rationalPoint 114244 113875 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (112306421760 / 111943680000 : ℚ) = 114244/113875 by norm_num,
    logI, hp]
  rfl

theorem w1404_exact : logarithmicWidth 112064593920 113167564800 =
    ⟨11840410727147543398116,11840410727147543398183⟩ := by
  change logI (113167564800 / 112064593920 : ℚ) = _
  have hp := rationalPoint 57560 56999 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113167564800 / 112064593920 : ℚ) = 57560/56999 by norm_num,
    logI, hp]
  rfl

theorem w1405_exact : logarithmicWidth 112093593600 112337879040 =
    ⟨2631744014565479633282,2631744014565479633349⟩ := by
  change logI (112337879040 / 112093593600 : ℚ) = _
  have hp := rationalPoint 228552 228055 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (112337879040 / 112093593600 : ℚ) = 228552/228055 by norm_num,
    logI, hp]
  rfl

theorem w1406_exact : logarithmicWidth 112125050880 112306421760 =
    ⟨1953950441187792996116,1953950441187792996183⟩ := by
  change logI (112306421760 / 112125050880 : ℚ) = _
  have hp := rationalPoint 228488 228119 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (112306421760 / 112125050880 : ℚ) = 228488/228119 by norm_num,
    logI, hp]
  rfl

theorem w1407_exact : logarithmicWidth 112215736320 112306421760 =
    ⟨976580456720763899452,976580456720763899517⟩ := by
  change logI (112306421760 / 112215736320 : ℚ) = _
  have hp := rationalPoint 456976 456607 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (112306421760 / 112215736320 : ℚ) = 456976/456607 by norm_num,
    logI, hp]
  rfl

theorem w1408_exact : logarithmicWidth 112215736320 112337879040 =
    ⟨1315155867892897647554,1315155867892897647621⟩ := by
  change logI (112337879040 / 112215736320 : ℚ) = _
  have hp := rationalPoint 457104 456607 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (112337879040 / 112215736320 : ℚ) = 457104/456607 by norm_num,
    logI, hp]
  rfl

theorem w1409_exact : logarithmicWidth 112306421760 112487792640 =
    ⟨1950797425298444385656,1950797425298444385721⟩ := by
  change logI (112487792640 / 112306421760 : ℚ) = _
  have hp := rationalPoint 228857 228488 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (112487792640 / 112306421760 : ℚ) = 228857/228488 by norm_num,
    logI, hp]
  rfl

theorem w1410_exact : logarithmicWidth 112306421760 112669163520 =
    ⟨3898451994120741152320,3898451994120741152385⟩ := by
  change logI (112669163520 / 112306421760 : ℚ) = _
  have hp := rationalPoint 114613 114244 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (112669163520 / 112306421760 : ℚ) = 114613/114244 by norm_num,
    logI, hp]
  rfl

theorem w1411_exact : logarithmicWidth 112306421760 113031905280 =
    ⟨7784372955187656309838,7784372955187656309905⟩ := by
  change logI (113031905280 / 112306421760 : ℚ) = _
  have hp := rationalPoint 57491 57122 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113031905280 / 112306421760 : ℚ) = 57491/57122 by norm_num,
    logI, hp]
  rfl

theorem w1412_exact : logarithmicWidth 112306421760 113757388800 =
    ⟨15518942210714472626748,15518942210714472626815⟩ := by
  change logI (113757388800 / 112306421760 : ℚ) = _
  have hp := rationalPoint 28930 28561 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113757388800 / 112306421760 : ℚ) = 28930/28561 by norm_num,
    logI, hp]
  rfl

theorem w1413_exact : logarithmicWidth 112337879040 112460021760 =
    ⟨1313726701997755908324,1313726701997755908389⟩ := by
  change logI (112460021760 / 112337879040 : ℚ) = _
  have hp := rationalPoint 457601 457104 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (112460021760 / 112337879040 : ℚ) = 457601/457104 by norm_num,
    logI, hp]
  rfl

theorem w1414_exact : logarithmicWidth 112337879040 112582164480 =
    ⟨2626027340847711087208,2626027340847711087275⟩ := by
  change logI (112582164480 / 112337879040 : ℚ) = _
  have hp := rationalPoint 229049 228552 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (112582164480 / 112337879040 : ℚ) = 229049/228552 by norm_num,
    logI, hp]
  rfl

theorem w1415_exact : logarithmicWidth 112337879040 112826449920 =
    ⟨5246362789671147683888,5246362789671147683953⟩ := by
  change logI (112826449920 / 112337879040 : ℚ) = _
  have hp := rationalPoint 114773 114276 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (112826449920 / 112337879040 : ℚ) = 114773/114276 by norm_num,
    logI, hp]
  rfl

theorem w1416_exact : logarithmicWidth 112337879040 113315020800 =
    ⟨10470056335437541358792,10470056335437541358859⟩ := by
  change logI (113315020800 / 112337879040 : ℚ) = _
  have hp := rationalPoint 57635 57138 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113315020800 / 112337879040 : ℚ) = 57635/57138 by norm_num,
    logI, hp]
  rfl

theorem w1417_exact : logarithmicWidth 112337879040 114292162560 =
    ⟨20850213438548682616346,20850213438548682616411⟩ := by
  change logI (114292162560 / 112337879040 : ℚ) = _
  have hp := rationalPoint 29066 28569 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (114292162560 / 112337879040 : ℚ) = 29066/28569 by norm_num,
    logI, hp]
  rfl

theorem w1418_exact : logarithmicWidth 112487792640 112669163520 =
    ⟨1947654568822296766662,1947654568822296766727⟩ := by
  change logI (112669163520 / 112487792640 : ℚ) = _
  have hp := rationalPoint 229226 228857 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (112669163520 / 112487792640 : ℚ) = 229226/228857 by norm_num,
    logI, hp]
  rfl

theorem w1419_exact : logarithmicWidth 112578478080 112669163520 =
    ⟨973435060396276194808,973435060396276194875⟩ := by
  change logI (112669163520 / 112578478080 : ℚ) = _
  have hp := rationalPoint 458452 458083 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (112669163520 / 112578478080 : ℚ) = 458452/458083 by norm_num,
    logI, hp]
  rfl

theorem w1420_exact : logarithmicWidth 112582164480 112826449920 =
    ⟨2620335448823436596676,2620335448823436596743⟩ := by
  change logI (112826449920 / 112582164480 : ℚ) = _
  have hp := rationalPoint 229546 229049 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (112826449920 / 112582164480 : ℚ) = 229546/229049 by norm_num,
    logI, hp]
  rfl

theorem w1421_exact : logarithmicWidth 112669163520 112850534400 =
    ⟨1944521822735961341056,1944521822735961341121⟩ := by
  change logI (112850534400 / 112669163520 : ℚ) = _
  have hp := rationalPoint 229595 229226 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (112850534400 / 112669163520 : ℚ) = 229595/229226 by norm_num,
    logI, hp]
  rfl

theorem w1422_exact : logarithmicWidth 112669163520 113031905280 =
    ⟨3885920961066915157518,3885920961066915157585⟩ := by
  change logI (113031905280 / 112669163520 : ℚ) = _
  have hp := rationalPoint 114982 114613 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113031905280 / 112669163520 : ℚ) = 114982/114613 by norm_num,
    logI, hp]
  rfl

theorem w1423_exact : logarithmicWidth 112704307200 112826449920 =
    ⟨1309457780467174316986,1309457780467174317053⟩ := by
  change logI (112826449920 / 112704307200 : ℚ) = _
  have hp := rationalPoint 459092 458595 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (112826449920 / 112704307200 : ℚ) = 459092/458595 by norm_num,
    logI, hp]
  rfl

theorem w1424_exact : logarithmicWidth 112826449920 112948592640 =
    ⟨1308040965176682104912,1308040965176682104979⟩ := by
  change logI (112948592640 / 112826449920 : ℚ) = _
  have hp := rationalPoint 459589 459092 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (112948592640 / 112826449920 : ℚ) = 459589/459092 by norm_num,
    logI, hp]
  rfl

theorem w1425_exact : logarithmicWidth 112826449920 113070735360 =
    ⟨2614668177698717226618,2614668177698717226685⟩ := by
  change logI (113070735360 / 112826449920 : ℚ) = _
  have hp := rationalPoint 230043 229546 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113070735360 / 112826449920 : ℚ) = 230043/229546 by norm_num,
    logI, hp]
  rfl

theorem w1426_exact : logarithmicWidth 112826449920 113315020800 =
    ⟨5223693545766393674904,5223693545766393674969⟩ := by
  change logI (113315020800 / 112826449920 : ℚ) = _
  have hp := rationalPoint 115270 114773 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113315020800 / 112826449920 : ℚ) = 115270/114773 by norm_num,
    logI, hp]
  rfl

theorem w1427_exact : logarithmicWidth 112850534400 113031905280 =
    ⟨1941399138330953816458,1941399138330953816525⟩ := by
  change logI (113031905280 / 112850534400 : ℚ) = _
  have hp := rationalPoint 229964 229595 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113031905280 / 112850534400 : ℚ) = 229964/229595 by norm_num,
    logI, hp]
  rfl

theorem w1428_exact : logarithmicWidth 112941219840 113031905280 =
    ⟨970309860575817585896,970309860575817585961⟩ := by
  change logI (113031905280 / 112941219840 : ℚ) = _
  have hp := rationalPoint 459928 459559 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113031905280 / 112941219840 : ℚ) = 459928/459559 by norm_num,
    logI, hp]
  rfl

theorem w1429_exact : logarithmicWidth 113031905280 113213276160 =
    ⟨1938286467211169951060,1938286467211169951125⟩ := by
  change logI (113213276160 / 113031905280 : ℚ) = _
  have hp := rationalPoint 230333 229964 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113213276160 / 113031905280 : ℚ) = 230333/229964 by norm_num,
    logI, hp]
  rfl

theorem w1430_exact : logarithmicWidth 113031905280 113394647040 =
    ⟨3873470228501555295652,3873470228501555295719⟩ := by
  change logI (113394647040 / 113031905280 : ℚ) = _
  have hp := rationalPoint 115351 114982 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113394647040 / 113031905280 : ℚ) = 115351/114982 by norm_num,
    logI, hp]
  rfl

theorem w1431_exact : logarithmicWidth 113031905280 113757388800 =
    ⟨7734569255526816316904,7734569255526816316971⟩ := by
  change logI (113757388800 / 113031905280 : ℚ) = _
  have hp := rationalPoint 57860 57491 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113757388800 / 113031905280 : ℚ) = 57860/57491 by norm_num,
    logI, hp]
  rfl

theorem w1432_exact : logarithmicWidth 113070735360 113315020800 =
    ⟨2609025368067676448278,2609025368067676448345⟩ := by
  change logI (113315020800 / 113070735360 : ℚ) = _
  have hp := rationalPoint 230540 230043 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113315020800 / 113070735360 : ℚ) = 230540/230043 by norm_num,
    logI, hp]
  rfl

theorem w1433_exact : logarithmicWidth 113167564800 114270535680 =
    ⟨11725567752493735520112,11725567752493735520177⟩ := by
  change logI (114270535680 / 113167564800 : ℚ) = _
  have hp := rationalPoint 58121 57560 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (114270535680 / 113167564800 : ℚ) = 58121/57560 by norm_num,
    logI, hp]
  rfl

theorem w1434_exact : logarithmicWidth 113167564800 115373506560 =
    ⟨23338498926044440471464,23338498926044440471531⟩ := by
  change logI (115373506560 / 113167564800 : ℚ) = _
  have hp := rationalPoint 29341 28780 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (115373506560 / 113167564800 : ℚ) = 29341/28780 by norm_num,
    logI, hp]
  rfl

theorem w1435_exact : logarithmicWidth 113167564800 117579448320 =
    ⟨46234964591922889471336,46234964591922889471403⟩ := by
  change logI (117579448320 / 113167564800 : ℚ) = _
  have hp := rationalPoint 14951 14390 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (117579448320 / 113167564800 : ℚ) = 14951/14390 by norm_num,
    logI, hp]
  rfl

theorem w1436_exact : logarithmicWidth 113167564800 121991331840 =
    ⟨90766630529872445362996,90766630529872445363063⟩ := by
  change logI (121991331840 / 113167564800 : ℚ) = _
  have hp := rationalPoint 7756 7195 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121991331840 / 113167564800 : ℚ) = 7756/7195 by norm_num,
    logI, hp]
  rfl

theorem w1437_exact : logarithmicWidth 113192878080 113315020800 =
    ⟨1303808855484168459688,1303808855484168459755⟩ := by
  change logI (113315020800 / 113192878080 : ℚ) = _
  have hp := rationalPoint 461080 460583 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113315020800 / 113192878080 : ℚ) = 461080/460583 by norm_num,
    logI, hp]
  rfl

theorem w1438_exact : logarithmicWidth 113213276160 113394647040 =
    ⟨1935183761290385344590,1935183761290385344657⟩ := by
  change logI (113394647040 / 113213276160 : ℚ) = _
  have hp := rationalPoint 230702 230333 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113394647040 / 113213276160 : ℚ) = 230702/230333 by norm_num,
    logI, hp]
  rfl

theorem w1439_exact : logarithmicWidth 113303961600 113394647040 =
    ⟨967204663360086299756,967204663360086299821⟩ := by
  change logI (113394647040 / 113303961600 : ℚ) = _
  have hp := rationalPoint 461404 461035 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113394647040 / 113303961600 : ℚ) = 461404/461035 by norm_num,
    logI, hp]
  rfl

#print axioms w1312_exact
#print axioms w1313_exact
#print axioms w1314_exact
#print axioms w1315_exact
#print axioms w1316_exact
#print axioms w1317_exact
#print axioms w1318_exact
#print axioms w1319_exact
#print axioms w1320_exact
#print axioms w1321_exact
#print axioms w1322_exact
#print axioms w1323_exact
#print axioms w1324_exact
#print axioms w1325_exact
#print axioms w1326_exact
#print axioms w1327_exact
#print axioms w1328_exact
#print axioms w1329_exact
#print axioms w1330_exact
#print axioms w1331_exact
#print axioms w1332_exact
#print axioms w1333_exact
#print axioms w1334_exact
#print axioms w1335_exact
#print axioms w1336_exact
#print axioms w1337_exact
#print axioms w1338_exact
#print axioms w1339_exact
#print axioms w1340_exact
#print axioms w1341_exact
#print axioms w1342_exact
#print axioms w1343_exact
#print axioms w1344_exact
#print axioms w1345_exact
#print axioms w1346_exact
#print axioms w1347_exact
#print axioms w1348_exact
#print axioms w1349_exact
#print axioms w1350_exact
#print axioms w1351_exact
#print axioms w1352_exact
#print axioms w1353_exact
#print axioms w1354_exact
#print axioms w1355_exact
#print axioms w1356_exact
#print axioms w1357_exact
#print axioms w1358_exact
#print axioms w1359_exact
#print axioms w1360_exact
#print axioms w1361_exact
#print axioms w1362_exact
#print axioms w1363_exact
#print axioms w1364_exact
#print axioms w1365_exact
#print axioms w1366_exact
#print axioms w1367_exact
#print axioms w1368_exact
#print axioms w1369_exact
#print axioms w1370_exact
#print axioms w1371_exact
#print axioms w1372_exact
#print axioms w1373_exact
#print axioms w1374_exact
#print axioms w1375_exact
#print axioms w1376_exact
#print axioms w1377_exact
#print axioms w1378_exact
#print axioms w1379_exact
#print axioms w1380_exact
#print axioms w1381_exact
#print axioms w1382_exact
#print axioms w1383_exact
#print axioms w1384_exact
#print axioms w1385_exact
#print axioms w1386_exact
#print axioms w1387_exact
#print axioms w1388_exact
#print axioms w1389_exact
#print axioms w1390_exact
#print axioms w1391_exact
#print axioms w1392_exact
#print axioms w1393_exact
#print axioms w1394_exact
#print axioms w1395_exact
#print axioms w1396_exact
#print axioms w1397_exact
#print axioms w1398_exact
#print axioms w1399_exact
#print axioms w1400_exact
#print axioms w1401_exact
#print axioms w1402_exact
#print axioms w1403_exact
#print axioms w1404_exact
#print axioms w1405_exact
#print axioms w1406_exact
#print axioms w1407_exact
#print axioms w1408_exact
#print axioms w1409_exact
#print axioms w1410_exact
#print axioms w1411_exact
#print axioms w1412_exact
#print axioms w1413_exact
#print axioms w1414_exact
#print axioms w1415_exact
#print axioms w1416_exact
#print axioms w1417_exact
#print axioms w1418_exact
#print axioms w1419_exact
#print axioms w1420_exact
#print axioms w1421_exact
#print axioms w1422_exact
#print axioms w1423_exact
#print axioms w1424_exact
#print axioms w1425_exact
#print axioms w1426_exact
#print axioms w1427_exact
#print axioms w1428_exact
#print axioms w1429_exact
#print axioms w1430_exact
#print axioms w1431_exact
#print axioms w1432_exact
#print axioms w1433_exact
#print axioms w1434_exact
#print axioms w1435_exact
#print axioms w1436_exact
#print axioms w1437_exact
#print axioms w1438_exact
#print axioms w1439_exact

end ImbalancedChen.P2OriginalCompactQ80LogWidths1312To1439

import ImbalancedChen.P2OriginalCompactQ80Arithmetic
import Mathlib.Tactic.NormNum

/-!
Exact source log32 certificate for immutable F031 width IDs 32 through 159.
Input-map SHA256: 4e91b1970e40f689f2ec3a84f2d6165c79bd0c3b5924354fd566f7745cba634e.
All inputs occur among the positive terminal leaves of the original 2M forest.
This is finite input arithmetic, not complete forest or compact endpoint closure.
-/
namespace ImbalancedChen.P2OriginalCompactQ80LogWidths0032To0159

open P2OriginalCompactQ80EncloserSourceOnly
open Certificates.P2HistoricQ80DefectLookup

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem rationalPoint (a b : ℤ) (hb : 0 < b)
    (hc : Nat.Coprime a.natAbs b.natAbs) :
    I80.point ((a : ℚ)/b) = ⟨a*scale/b,up (a*scale) b⟩ := by
  rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,
    Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc]

theorem w0032_exact : logarithmicWidth 41983672320 43937955840 =
    ⟨55003411770455406499742,55003411770455406499807⟩ := by
  change logI (43937955840 / 41983672320 : ℚ) = _
  have hp := rationalPoint 11174 10677 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (43937955840 / 41983672320 : ℚ) = 11174/10677 by norm_num,
    logI, hp]
  rfl

theorem w0033_exact : logarithmicWidth 42472243200 42960814080 =
    ⟨13827256318316095099344,13827256318316095099411⟩ := by
  change logI (42960814080 / 42472243200 : ℚ) = _
  have hp := rationalPoint 43702 43205 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (42960814080 / 42472243200 : ℚ) = 43702/43205 by norm_num,
    logI, hp]
  rfl

theorem w0034_exact : logarithmicWidth 42577428480 46989312000 =
    ⟨119195137227837629843046,119195137227837629843111⟩ := by
  change logI (46989312000 / 42577428480 : ℚ) = _
  have hp := rationalPoint 5975 5414 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (46989312000 / 42577428480 : ℚ) = 5975/5414 by norm_num,
    logI, hp]
  rfl

theorem w0035_exact : logarithmicWidth 42577428480 51401195520 =
    ⟨227685663212420465106658,227685663212420465106725⟩ := by
  change logI (51401195520 / 42577428480 : ℚ) = _
  have hp := rationalPoint 3268 2707 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (51401195520 / 42577428480 : ℚ) = 3268/2707 by norm_num,
    logI, hp]
  rfl

theorem w0036_exact : logarithmicWidth 42960814080 43449384960 =
    ⟨13670891915309429569842,13670891915309429569907⟩ := by
  change logI (43449384960 / 42960814080 : ℚ) = _
  have hp := rationalPoint 44199 43702 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (43449384960 / 42960814080 : ℚ) = 44199/43702 by norm_num,
    logI, hp]
  rfl

theorem w0037_exact : logarithmicWidth 42960814080 43937955840 =
    ⟨27188916387629728932950,27188916387629728933015⟩ := by
  change logI (43937955840 / 42960814080 : ℚ) = _
  have hp := rationalPoint 22348 21851 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (43937955840 / 42960814080 : ℚ) = 22348/21851 by norm_num,
    logI, hp]
  rfl

theorem w0038_exact : logarithmicWidth 43449384960 43937955840 =
    ⟨13518024472320299363106,13518024472320299363173⟩ := by
  change logI (43937955840 / 43449384960 : ℚ) = _
  have hp := rationalPoint 44696 44199 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (43937955840 / 43449384960 : ℚ) = 44696/44199 by norm_num,
    logI, hp]
  rfl

theorem w0039_exact : logarithmicWidth 43937955840 44426526720 =
    ⟨13368537975519760125328,13368537975519760125393⟩ := by
  change logI (44426526720 / 43937955840 : ℚ) = _
  have hp := rationalPoint 45193 44696 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (44426526720 / 43937955840 : ℚ) = 45193/44696 by norm_num,
    logI, hp]
  rfl

theorem w0040_exact : logarithmicWidth 43937955840 44915097600 =
    ⟨26590859462294799999332,26590859462294799999397⟩ := by
  change logI (44915097600 / 43937955840 : ℚ) = _
  have hp := rationalPoint 22845 22348 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (44915097600 / 43937955840 : ℚ) = 22845/22348 by norm_num,
    logI, hp]
  rfl

theorem w0041_exact : logarithmicWidth 43937955840 45892239360 =
    ⟨52609406860910732503472,52609406860910732503539⟩ := by
  change logI (45892239360 / 43937955840 : ℚ) = _
  have hp := rationalPoint 11671 11174 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (45892239360 / 43937955840 : ℚ) = 11671/11174 by norm_num,
    logI, hp]
  rfl

theorem w0042_exact : logarithmicWidth 43937955840 47846522880 =
    ⟨103024542194007900107002,103024542194007900107067⟩ := by
  change logI (47846522880 / 43937955840 : ℚ) = _
  have hp := rationalPoint 6084 5587 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (47846522880 / 43937955840 : ℚ) = 6084/5587 by norm_num,
    logI, hp]
  rfl

theorem w0043_exact : logarithmicWidth 44426526720 44915097600 =
    ⟨13222321486775039874002,13222321486775039874067⟩ := by
  change logI (44915097600 / 44426526720 : ℚ) = _
  have hp := rationalPoint 45690 45193 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (44915097600 / 44426526720 : ℚ) = 45690/45193 by norm_num,
    logI, hp]
  rfl

theorem w0044_exact : logarithmicWidth 44915097600 45403668480 =
    ⟨13079268869068001591778,13079268869068001591845⟩ := by
  change logI (45403668480 / 44915097600 : ℚ) = _
  have hp := rationalPoint 46187 45690 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (45403668480 / 44915097600 : ℚ) = 46187/45690 by norm_num,
    logI, hp]
  rfl

theorem w0045_exact : logarithmicWidth 44915097600 45892239360 =
    ⟨26018547398615932504134,26018547398615932504199⟩ := by
  change logI (45892239360 / 44915097600 : ℚ) = _
  have hp := rationalPoint 23342 22845 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (45892239360 / 44915097600 : ℚ) = 23342/22845 by norm_num,
    logI, hp]
  rfl

theorem w0046_exact : logarithmicWidth 45361397760 82669731840 =
    ⟨725587680188926717416384,725587680188926717416451⟩ := by
  change logI (82669731840 / 45361397760 : ℚ) = _
  have hp := rationalPoint 1314 721 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (82669731840 / 45361397760 : ℚ) = 1314/721 by norm_num,
    logI, hp]
  rfl

theorem w0047_exact : logarithmicWidth 45403668480 45892239360 =
    ⟨12939278529547930912352,12939278529547930912417⟩ := by
  change logI (45892239360 / 45403668480 : ℚ) = _
  have hp := rationalPoint 46684 46187 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (45892239360 / 45403668480 : ℚ) = 46684/46187 by norm_num,
    logI, hp]
  rfl

theorem w0048_exact : logarithmicWidth 45892239360 46380810240 =
    ⟨12802253178911354740464,12802253178911354740531⟩ := by
  change logI (46380810240 / 45892239360 : ℚ) = _
  have hp := rationalPoint 47181 46684 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (46380810240 / 45892239360 : ℚ) = 47181/46684 by norm_num,
    logI, hp]
  rfl

theorem w0049_exact : logarithmicWidth 45892239360 46869381120 =
    ⟨25470352784822550872026,25470352784822550872093⟩ := by
  change logI (46869381120 / 45892239360 : ℚ) = _
  have hp := rationalPoint 23839 23342 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (46869381120 / 45892239360 : ℚ) = 23839/23342 by norm_num,
    logI, hp]
  rfl

theorem w0050_exact : logarithmicWidth 45892239360 47846522880 =
    ⟨50415135333097167603526,50415135333097167603591⟩ := by
  change logI (47846522880 / 45892239360 : ℚ) = _
  have hp := rationalPoint 12168 11671 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (47846522880 / 45892239360 : ℚ) = 12168/11671 by norm_num,
    logI, hp]
  rfl

theorem w0051_exact : logarithmicWidth 46380810240 46869381120 =
    ⟨12668099605911196131556,12668099605911196131623⟩ := by
  change logI (46869381120 / 46380810240 : ℚ) = _
  have hp := rationalPoint 47678 47181 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (46869381120 / 46380810240 : ℚ) = 47678/47181 by norm_num,
    logI, hp]
  rfl

theorem w0052_exact : logarithmicWidth 46869381120 47357952000 =
    ⟨12536728465896940312336,12536728465896940312401⟩ := by
  change logI (47357952000 / 46869381120 : ℚ) = _
  have hp := rationalPoint 48175 47678 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (47357952000 / 46869381120 : ℚ) = 48175/47678 by norm_num,
    logI, hp]
  rfl

theorem w0053_exact : logarithmicWidth 46869381120 47846522880 =
    ⟨24944782548274616731496,24944782548274616731561⟩ := by
  change logI (47846522880 / 46869381120 : ℚ) = _
  have hp := rationalPoint 24336 23839 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (47846522880 / 46869381120 : ℚ) = 24336/23839 by norm_num,
    logI, hp]
  rfl

theorem w0054_exact : logarithmicWidth 46989312000 51401195520 =
    ⟨108490525984582835263608,108490525984582835263673⟩ := by
  change logI (51401195520 / 46989312000 : ℚ) = _
  have hp := rationalPoint 6536 5975 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (51401195520 / 46989312000 : ℚ) = 6536/5975 by norm_num,
    logI, hp]
  rfl

theorem w0055_exact : logarithmicWidth 47357952000 47846522880 =
    ⟨12408054082377676419152,12408054082377676419219⟩ := by
  change logI (47846522880 / 47357952000 : ℚ) = _
  have hp := rationalPoint 48672 48175 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (47846522880 / 47357952000 : ℚ) = 48672/48175 by norm_num,
    logI, hp]
  rfl

theorem w0056_exact : logarithmicWidth 47846522880 48335093760 =
    ⟨12281994260681822072578,12281994260681822072645⟩ := by
  change logI (48335093760 / 47846522880 : ℚ) = _
  have hp := rationalPoint 49169 48672 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (48335093760 / 47846522880 : ℚ) = 49169/48672 by norm_num,
    logI, hp]
  rfl

theorem w0057_exact : logarithmicWidth 47846522880 48823664640 =
    ⟨24440464373543684877498,24440464373543684877565⟩ := by
  change logI (48823664640 / 47846522880 : ℚ) = _
  have hp := rationalPoint 24833 24336 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (48823664640 / 47846522880 : ℚ) = 24833/24336 by norm_num,
    logI, hp]
  rfl

theorem w0058_exact : logarithmicWidth 47846522880 49800806400 =
    ⟨48396599109218669666426,48396599109218669666491⟩ := by
  change logI (49800806400 / 47846522880 : ℚ) = _
  have hp := rationalPoint 12665 12168 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (49800806400 / 47846522880 : ℚ) = 12665/12168 by norm_num,
    logI, hp]
  rfl

theorem w0059_exact : logarithmicWidth 47846522880 51755089920 =
    ⟨94930096142578205638352,94930096142578205638417⟩ := by
  change logI (51755089920 / 47846522880 : ℚ) = _
  have hp := rationalPoint 6581 6084 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (51755089920 / 47846522880 : ℚ) = 6581/6084 by norm_num,
    logI, hp]
  rfl

theorem w0060_exact : logarithmicWidth 47846522880 55663656960 =
    ⟨182945544455110206232742,182945544455110206232807⟩ := by
  change logI (55663656960 / 47846522880 : ℚ) = _
  have hp := rationalPoint 3539 3042 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (55663656960 / 47846522880 : ℚ) = 3539/3042 by norm_num,
    logI, hp]
  rfl

theorem w0061_exact : logarithmicWidth 48335093760 48823664640 =
    ⟨12158470112861862804918,12158470112861862804983⟩ := by
  change logI (48823664640 / 48335093760 : ℚ) = _
  have hp := rationalPoint 49666 49169 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (48823664640 / 48335093760 : ℚ) = 49666/49169 by norm_num,
    logI, hp]
  rfl

theorem w0062_exact : logarithmicWidth 48823664640 49067950080 =
    ⟨6033685104627525040150,6033685104627525040217⟩ := by
  change logI (49067950080 / 48823664640 : ℚ) = _
  have hp := rationalPoint 99829 99332 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (49067950080 / 48823664640 : ℚ) = 99829/99332 by norm_num,
    logI, hp]
  rfl

theorem w0063_exact : logarithmicWidth 48823664640 49312235520 =
    ⟨12037405893060284260276,12037405893060284260341⟩ := by
  change logI (49312235520 / 48823664640 : ℚ) = _
  have hp := rationalPoint 50163 49666 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (49312235520 / 48823664640 : ℚ) = 50163/49666 by norm_num,
    logI, hp]
  rfl

theorem w0064_exact : logarithmicWidth 48823664640 49800806400 =
    ⟨23956134735674984788922,23956134735674984788989⟩ := by
  change logI (49800806400 / 48823664640 : ℚ) = _
  have hp := rationalPoint 25330 24833 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (49800806400 / 48823664640 : ℚ) = 25330/24833 by norm_num,
    logI, hp]
  rfl

theorem w0065_exact : logarithmicWidth 49067950080 49312235520 =
    ⟨6003720788432759220122,6003720788432759220189⟩ := by
  change logI (49312235520 / 49067950080 : ℚ) = _
  have hp := rationalPoint 100326 99829 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (49312235520 / 49067950080 : ℚ) = 100326/99829 by norm_num,
    logI, hp]
  rfl

theorem w0066_exact : logarithmicWidth 49312235520 49556520960 =
    ⟨5974052618010884741102,5974052618010884741167⟩ := by
  change logI (49556520960 / 49312235520 : ℚ) = _
  have hp := rationalPoint 100823 100326 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (49556520960 / 49312235520 : ℚ) = 100823/100326 by norm_num,
    logI, hp]
  rfl

theorem w0067_exact : logarithmicWidth 49312235520 49800806400 =
    ⟨11918728842614700528640,11918728842614700528705⟩ := by
  change logI (49800806400 / 49312235520 : ℚ) = _
  have hp := rationalPoint 50660 50163 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (49800806400 / 49312235520 : ℚ) = 50660/50163 by norm_num,
    logI, hp]
  rfl

theorem w0068_exact : logarithmicWidth 49556520960 49800806400 =
    ⟨5944676224603815787536,5944676224603815787601⟩ := by
  change logI (49800806400 / 49556520960 : ℚ) = _
  have hp := rationalPoint 101320 100823 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (49800806400 / 49556520960 : ℚ) = 101320/100823 by norm_num,
    logI, hp]
  rfl

theorem w0069_exact : logarithmicWidth 49800806400 50045091840 =
    ⟨5915587324964019358464,5915587324964019358529⟩ := by
  change logI (50045091840 / 49800806400 : ℚ) = _
  have hp := rationalPoint 101817 101320 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (50045091840 / 49800806400 : ℚ) = 101817/101320 by norm_num,
    logI, hp]
  rfl

theorem w0070_exact : logarithmicWidth 49800806400 50289377280 =
    ⟨11802369044236574764636,11802369044236574764701⟩ := by
  change logI (50289377280 / 49800806400 : ℚ) = _
  have hp := rationalPoint 51157 50660 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (50289377280 / 49800806400 : ℚ) = 51157/50660 by norm_num,
    logI, hp]
  rfl

theorem w0071_exact : logarithmicWidth 49800806400 50777948160 =
    ⟨23490628328885988431632,23490628328885988431697⟩ := by
  change logI (50777948160 / 49800806400 : ℚ) = _
  have hp := rationalPoint 25827 25330 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (50777948160 / 49800806400 : ℚ) = 25827/25330 by norm_num,
    logI, hp]
  rfl

theorem w0072_exact : logarithmicWidth 49800806400 51755089920 =
    ⟨46533497033359535971920,46533497033359535971985⟩ := by
  change logI (51755089920 / 49800806400 : ℚ) = _
  have hp := rationalPoint 13162 12665 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (51755089920 / 49800806400 : ℚ) = 13162/12665 by norm_num,
    logI, hp]
  rfl

theorem w0073_exact : logarithmicWidth 50045091840 50289377280 =
    ⟨5886781719272555406166,5886781719272555406233⟩ := by
  change logI (50289377280 / 50045091840 : ℚ) = _
  have hp := rationalPoint 102314 101817 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (50289377280 / 50045091840 : ℚ) = 102314/101817 by norm_num,
    logI, hp]
  rfl

theorem w0074_exact : logarithmicWidth 50289377280 50533662720 =
    ⟨5858255289117650704112,5858255289117650704177⟩ := by
  change logI (50533662720 / 50289377280 : ℚ) = _
  have hp := rationalPoint 102811 102314 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (50533662720 / 50289377280 : ℚ) = 102811/102314 by norm_num,
    logI, hp]
  rfl

theorem w0075_exact : logarithmicWidth 50289377280 50777948160 =
    ⟨11688259284649413666994,11688259284649413667059⟩ := by
  change logI (50777948160 / 50289377280 : ℚ) = _
  have hp := rationalPoint 51654 51157 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (50777948160 / 50289377280 : ℚ) = 51654/51157 by norm_num,
    logI, hp]
  rfl

theorem w0076_exact : logarithmicWidth 50533662720 50777948160 =
    ⟨5830003995531762962876,5830003995531762962941⟩ := by
  change logI (50777948160 / 50533662720 : ℚ) = _
  have hp := rationalPoint 103308 102811 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (50777948160 / 50533662720 : ℚ) = 103308/102811 by norm_num,
    logI, hp]
  rfl

theorem w0077_exact : logarithmicWidth 50777948160 51022233600 =
    ⟨5802023877085170172468,5802023877085170172533⟩ := by
  change logI (51022233600 / 50777948160 : ℚ) = _
  have hp := rationalPoint 103805 103308 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (51022233600 / 50777948160 : ℚ) = 103805/103308 by norm_num,
    logI, hp]
  rfl

theorem w0078_exact : logarithmicWidth 50777948160 51266519040 =
    ⟨11576334925119365409028,11576334925119365409095⟩ := by
  change logI (51266519040 / 50777948160 : ℚ) = _
  have hp := rationalPoint 52151 51654 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (51266519040 / 50777948160 : ℚ) = 52151/51654 by norm_num,
    logI, hp]
  rfl

theorem w0079_exact : logarithmicWidth 50777948160 51755089920 =
    ⟨23042868704473547540282,23042868704473547540349⟩ := by
  change logI (51755089920 / 50777948160 : ℚ) = _
  have hp := rationalPoint 26324 25827 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (51755089920 / 50777948160 : ℚ) = 26324/25827 by norm_num,
    logI, hp]
  rfl

theorem w0080_exact : logarithmicWidth 51022233600 51266519040 =
    ⟨5774311048034195236556,5774311048034195236623⟩ := by
  change logI (51266519040 / 51022233600 : ℚ) = _
  have hp := rationalPoint 104302 103805 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (51266519040 / 51022233600 : ℚ) = 104302/103805 by norm_num,
    logI, hp]
  rfl

theorem w0081_exact : logarithmicWidth 51266519040 51510804480 =
    ⟨5746861696522247838468,5746861696522247838533⟩ := by
  change logI (51510804480 / 51266519040 : ℚ) = _
  have hp := rationalPoint 104799 104302 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (51510804480 / 51266519040 : ℚ) = 104799/104302 by norm_num,
    logI, hp]
  rfl

theorem w0082_exact : logarithmicWidth 51266519040 51755089920 =
    ⟨11466533779354182131248,11466533779354182131315⟩ := by
  change logI (51755089920 / 51266519040 : ℚ) = _
  have hp := rationalPoint 52648 52151 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (51755089920 / 51266519040 : ℚ) = 52648/52151 by norm_num,
    logI, hp]
  rfl

theorem w0083_exact : logarithmicWidth 51401195520 55813079040 =
    ⟨99551175082533908564342,99551175082533908564409⟩ := by
  change logI (55813079040 / 51401195520 : ℚ) = _
  have hp := rationalPoint 7097 6536 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (55813079040 / 51401195520 : ℚ) = 7097/6536 by norm_num,
    logI, hp]
  rfl

theorem w0084_exact : logarithmicWidth 51401195520 60224962560 =
    ⟨191524671992049258027662,191524671992049258027729⟩ := by
  change logI (60224962560 / 51401195520 : ℚ) = _
  have hp := rationalPoint 3829 3268 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (60224962560 / 51401195520 : ℚ) = 3829/3268 by norm_num,
    logI, hp]
  rfl

theorem w0085_exact : logarithmicWidth 51401195520 69048729600 =
    ⟨356815725139353920040240,356815725139353920040307⟩ := by
  change logI (69048729600 / 51401195520 : ℚ) = _
  have hp := rationalPoint 2195 1634 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (69048729600 / 51401195520 : ℚ) = 2195/1634 by norm_num,
    logI, hp]
  rfl

theorem w0086_exact : logarithmicWidth 51401195520 86696263680 =
    ⟨631965194518010238384732,631965194518010238384797⟩ := by
  change logI (86696263680 / 51401195520 : ℚ) = _
  have hp := rationalPoint 1378 817 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86696263680 / 51401195520 : ℚ) = 1378/817 by norm_num,
    logI, hp]
  rfl

theorem w0087_exact : logarithmicWidth 51510804480 51755089920 =
    ⟨5719672082831934292780,5719672082831934292845⟩ := by
  change logI (51755089920 / 51510804480 : ℚ) = _
  have hp := rationalPoint 105296 104799 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (51755089920 / 51510804480 : ℚ) = 105296/104799 by norm_num,
    logI, hp]
  rfl

theorem w0088_exact : logarithmicWidth 51755089920 51999375360 =
    ⟨5692738537686552033876,5692738537686552033941⟩ := by
  change logI (51999375360 / 51755089920 : ℚ) = _
  have hp := rationalPoint 105793 105296 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (51999375360 / 51755089920 : ℚ) = 105793/105296 by norm_num,
    logI, hp]
  rfl

theorem w0089_exact : logarithmicWidth 51755089920 52243660800 =
    ⟨11358795998285900544424,11358795998285900544491⟩ := by
  change logI (52243660800 / 51755089920 : ℚ) = _
  have hp := rationalPoint 53145 52648 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (52243660800 / 51755089920 : ℚ) = 53145/52648 by norm_num,
    logI, hp]
  rfl

theorem w0090_exact : logarithmicWidth 51755089920 52732231680 =
    ⟨22611859959574586852328,22611859959574586852395⟩ := by
  change logI (52732231680 / 51755089920 : ℚ) = _
  have hp := rationalPoint 26821 26324 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (52732231680 / 51755089920 : ℚ) = 26821/26324 by norm_num,
    logI, hp]
  rfl

theorem w0091_exact : logarithmicWidth 51755089920 53709373440 =
    ⟨44808539301265659750230,44808539301265659750295⟩ := by
  change logI (53709373440 / 51755089920 : ℚ) = _
  have hp := rationalPoint 13659 13162 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (53709373440 / 51755089920 : ℚ) = 13659/13162 by norm_num,
    logI, hp]
  rfl

theorem w0092_exact : logarithmicWidth 51755089920 55663656960 =
    ⟨88015448312532000594382,88015448312532000594447⟩ := by
  change logI (55663656960 / 51755089920 : ℚ) = _
  have hp := rationalPoint 7078 6581 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (55663656960 / 51755089920 : ℚ) = 7078/6581 by norm_num,
    logI, hp]
  rfl

theorem w0093_exact : logarithmicWidth 51999375360 52243660800 =
    ⟨5666057460599348510544,5666057460599348510609⟩ := by
  change logI (52243660800 / 51999375360 : ℚ) = _
  have hp := rationalPoint 106290 105793 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (52243660800 / 51999375360 : ℚ) = 106290/105793 by norm_num,
    logI, hp]
  rfl

theorem w0094_exact : logarithmicWidth 52243660800 52487946240 =
    ⟨5639625318268984723618,5639625318268984723685⟩ := by
  change logI (52487946240 / 52243660800 : ℚ) = _
  have hp := rationalPoint 106787 106290 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (52487946240 / 52243660800 : ℚ) = 106787/106290 by norm_num,
    logI, hp]
  rfl

theorem w0095_exact : logarithmicWidth 52243660800 52732231680 =
    ⟨11253063961288686307898,11253063961288686307965⟩ := by
  change logI (52732231680 / 52243660800 : ℚ) = _
  have hp := rationalPoint 53642 53145 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (52732231680 / 52243660800 : ℚ) = 53642/53145 by norm_num,
    logI, hp]
  rfl

theorem w0096_exact : logarithmicWidth 52487946240 52732231680 =
    ⟨5613438643019701584276,5613438643019701584341⟩ := by
  change logI (52732231680 / 52487946240 : ℚ) = _
  have hp := rationalPoint 107284 106787 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (52732231680 / 52487946240 : ℚ) = 107284/106787 by norm_num,
    logI, hp]
  rfl

theorem w0097_exact : logarithmicWidth 52732231680 52976517120 =
    ⟨5587494031284742801298,5587494031284742801363⟩ := by
  change logI (52976517120 / 52732231680 : ℚ) = _
  have hp := rationalPoint 107781 107284 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (52976517120 / 52732231680 : ℚ) = 107781/107284 by norm_num,
    logI, hp]
  rfl

theorem w0098_exact : logarithmicWidth 52732231680 53220802560 =
    ⟨11149282173416384038182,11149282173416384038249⟩ := by
  change logI (53220802560 / 52732231680 : ℚ) = _
  have hp := rationalPoint 54139 53642 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (53220802560 / 52732231680 : ℚ) = 54139/53642 by norm_num,
    logI, hp]
  rfl

theorem w0099_exact : logarithmicWidth 52732231680 53709373440 =
    ⟨22196679341691072897900,22196679341691072897967⟩ := by
  change logI (53709373440 / 52732231680 : ℚ) = _
  have hp := rationalPoint 27318 26821 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (53709373440 / 52732231680 : ℚ) = 27318/26821 by norm_num,
    logI, hp]
  rfl

theorem w0100_exact : logarithmicWidth 52976517120 53220802560 =
    ⟨5561788142131641236880,5561788142131641236947⟩ := by
  change logI (53220802560 / 52976517120 : ℚ) = _
  have hp := rationalPoint 108278 107781 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (53220802560 / 52976517120 : ℚ) = 108278/107781 by norm_num,
    logI, hp]
  rfl

theorem w0101_exact : logarithmicWidth 53220802560 53465088000 =
    ⟨5536317695828026707774,5536317695828026707839⟩ := by
  change logI (53465088000 / 53220802560 : ℚ) = _
  have hp := rationalPoint 108775 108278 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (53465088000 / 53220802560 : ℚ) = 108775/108278 by norm_num,
    logI, hp]
  rfl

theorem w0102_exact : logarithmicWidth 53220802560 53709373440 =
    ⟨11047397168274688859714,11047397168274688859779⟩ := by
  change logI (53709373440 / 53220802560 : ℚ) = _
  have hp := rationalPoint 54636 54139 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (53709373440 / 53220802560 : ℚ) = 54636/54139 by norm_num,
    logI, hp]
  rfl

theorem w0103_exact : logarithmicWidth 53465088000 53709373440 =
    ⟨5511079472446662151936,5511079472446662152001⟩ := by
  change logI (53709373440 / 53465088000 : ℚ) = _
  have hp := rationalPoint 109272 108775 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (53709373440 / 53465088000 : ℚ) = 109272/108775 by norm_num,
    logI, hp]
  rfl

theorem w0104_exact : logarithmicWidth 53709373440 53953658880 =
    ⟨5486070310508462025116,5486070310508462025183⟩ := by
  change logI (53953658880 / 53709373440 : ℚ) = _
  have hp := rationalPoint 109769 109272 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (53953658880 / 53709373440 : ℚ) = 109769/109272 by norm_num,
    logI, hp]
  rfl

theorem w0105_exact : logarithmicWidth 53709373440 54197944320 =
    ⟨10947357416170753852666,10947357416170753852731⟩ := by
  change logI (54197944320 / 53709373440 : ℚ) = _
  have hp := rationalPoint 55133 54636 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (54197944320 / 53709373440 : ℚ) = 55133/54636 by norm_num,
    logI, hp]
  rfl

theorem w0106_exact : logarithmicWidth 53709373440 54686515200 =
    ⟨21796470653379446615830,21796470653379446615897⟩ := by
  change logI (54686515200 / 53709373440 : ℚ) = _
  have hp := rationalPoint 27815 27318 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (54686515200 / 53709373440 : ℚ) = 27815/27318 by norm_num,
    logI, hp]
  rfl

theorem w0107_exact : logarithmicWidth 53709373440 55663656960 =
    ⟨43206909011266340844146,43206909011266340844211⟩ := by
  change logI (55663656960 / 53709373440 : ℚ) = _
  have hp := rationalPoint 14156 13659 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (55663656960 / 53709373440 : ℚ) = 14156/13659 by norm_num,
    logI, hp]
  rfl

theorem w0108_exact : logarithmicWidth 53953658880 54197944320 =
    ⟨5461287105662291827544,5461287105662291827609⟩ := by
  change logI (54197944320 / 53953658880 : ℚ) = _
  have hp := rationalPoint 110266 109769 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (54197944320 / 53953658880 : ℚ) = 110266/109769 by norm_num,
    logI, hp]
  rfl

theorem w0109_exact : logarithmicWidth 54197944320 54442229760 =
    ⟨5436726809400390873650,5436726809400390873717⟩ := by
  change logI (54442229760 / 54197944320 : ℚ) = _
  have hp := rationalPoint 110763 110266 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (54442229760 / 54197944320 : ℚ) = 110763/110266 by norm_num,
    logI, hp]
  rfl

theorem w0110_exact : logarithmicWidth 54197944320 54686515200 =
    ⟨10849113237208692763166,10849113237208692763231⟩ := by
  change logI (54686515200 / 54197944320 : ℚ) = _
  have hp := rationalPoint 55630 55133 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (54686515200 / 54197944320 : ℚ) = 55630/55133 by norm_num,
    logI, hp]
  rfl

theorem w0111_exact : logarithmicWidth 54442229760 54686515200 =
    ⟨5412386427808301889508,5412386427808301889573⟩ := by
  change logI (54686515200 / 54442229760 : ℚ) = _
  have hp := rationalPoint 111260 110763 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (54686515200 / 54442229760 : ℚ) = 111260/110763 by norm_num,
    logI, hp]
  rfl

theorem w0112_exact : logarithmicWidth 54686515200 54930800640 =
    ⟨5388263020348230830600,5388263020348230830667⟩ := by
  change logI (54930800640 / 54686515200 : ℚ) = _
  have hp := rationalPoint 111757 111260 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (54930800640 / 54686515200 : ℚ) = 111757/111260 by norm_num,
    logI, hp]
  rfl

theorem w0113_exact : logarithmicWidth 54686515200 55175086080 =
    ⟨10752616719023029361510,10752616719023029361575⟩ := by
  change logI (55175086080 / 54686515200 : ℚ) = _
  have hp := rationalPoint 56127 55630 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (55175086080 / 54686515200 : ℚ) = 56127/55630 by norm_num,
    logI, hp]
  rfl

theorem w0114_exact : logarithmicWidth 54686515200 55663656960 =
    ⟨21410438357886894228306,21410438357886894228371⟩ := by
  change logI (55663656960 / 54686515200 : ℚ) = _
  have hp := rationalPoint 28312 27815 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (55663656960 / 54686515200 : ℚ) = 28312/27815 by norm_num,
    logI, hp]
  rfl

theorem w0115_exact : logarithmicWidth 54930800640 55175086080 =
    ⟨5364353698674798530904,5364353698674798530971⟩ := by
  change logI (55175086080 / 54930800640 : ℚ) = _
  have hp := rationalPoint 112254 111757 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (55175086080 / 54930800640 : ℚ) = 112254/111757 by norm_num,
    logI, hp]
  rfl

theorem w0116_exact : logarithmicWidth 55175086080 55419371520 =
    ⟨5340655625482182492864,5340655625482182492931⟩ := by
  change logI (55419371520 / 55175086080 : ℚ) = _
  have hp := rationalPoint 112751 112254 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (55419371520 / 55175086080 : ℚ) = 112751/112254 by norm_num,
    logI, hp]
  rfl

theorem w0117_exact : logarithmicWidth 55175086080 55663656960 =
    ⟨10657821638863864866796,10657821638863864866861⟩ := by
  change logI (55663656960 / 55175086080 : ℚ) = _
  have hp := rationalPoint 56624 56127 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (55663656960 / 55175086080 : ℚ) = 56624/56127 by norm_num,
    logI, hp]
  rfl

theorem w0118_exact : logarithmicWidth 55419371520 55663656960 =
    ⟨5317166013381682373926,5317166013381682373991⟩ := by
  change logI (55663656960 / 55419371520 : ℚ) = _
  have hp := rationalPoint 113248 112751 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (55663656960 / 55419371520 : ℚ) = 113248/112751 by norm_num,
    logI, hp]
  rfl

theorem w0119_exact : logarithmicWidth 55663656960 55907942400 =
    ⟨5293882123808776582132,5293882123808776582199⟩ := by
  change logI (55907942400 / 55663656960 : ℚ) = _
  have hp := rationalPoint 113745 113248 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (55907942400 / 55663656960 : ℚ) = 113745/113248 by norm_num,
    logI, hp]
  rfl

theorem w0120_exact : logarithmicWidth 55663656960 56152227840 =
    ⟨10564683389767546503800,10564683389767546503867⟩ := by
  change logI (56152227840 / 55663656960 : ℚ) = _
  have hp := rationalPoint 57121 56624 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (56152227840 / 55663656960 : ℚ) = 57121/56624 by norm_num,
    logI, hp]
  rfl

theorem w0121_exact : logarithmicWidth 55663656960 56640798720 =
    ⟨21037842300332618034316,21037842300332618034383⟩ := by
  change logI (56640798720 / 55663656960 : ℚ) = _
  have hp := rationalPoint 28809 28312 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (56640798720 / 55663656960 : ℚ) = 28809/28312 by norm_num,
    logI, hp]
  rfl

theorem w0122_exact : logarithmicWidth 55663656960 57617940480 =
    ⟨41715835271053361583948,41715835271053361584013⟩ := by
  change logI (57617940480 / 55663656960 : ℚ) = _
  have hp := rationalPoint 14653 14156 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (57617940480 / 55663656960 : ℚ) = 14653/14156 by norm_num,
    logI, hp]
  rfl

theorem w0123_exact : logarithmicWidth 55663656960 59572224000 =
    ⟨82040087064795424818522,82040087064795424818589⟩ := by
  change logI (59572224000 / 55663656960 : ℚ) = _
  have hp := rationalPoint 7575 7078 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (59572224000 / 55663656960 : ℚ) = 7575/7078 by norm_num,
    logI, hp]
  rfl

theorem w0124_exact : logarithmicWidth 55663656960 63480791040 =
    ⟨158864822426688540004414,158864822426688540004481⟩ := by
  change logI (63480791040 / 55663656960 : ℚ) = _
  have hp := rationalPoint 4036 3539 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (63480791040 / 55663656960 : ℚ) = 4036/3539 by norm_num,
    logI, hp]
  rfl

theorem w0125_exact : logarithmicWidth 55813079040 60224962560 =
    ⟨91973496909515349463320,91973496909515349463387⟩ := by
  change logI (60224962560 / 55813079040 : ℚ) = _
  have hp := rationalPoint 7658 7097 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (60224962560 / 55813079040 : ℚ) = 7658/7097 by norm_num,
    logI, hp]
  rfl

theorem w0126_exact : logarithmicWidth 55907942400 56152227840 =
    ⟨5270801265958769921666,5270801265958769921731⟩ := by
  change logI (56152227840 / 55907942400 : ℚ) = _
  have hp := rationalPoint 114242 113745 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (56152227840 / 55907942400 : ℚ) = 114242/113745 by norm_num,
    logI, hp]
  rfl

theorem w0127_exact : logarithmicWidth 56152227840 56396513280 =
    ⟨5247920795750163486744,5247920795750163486811⟩ := by
  change logI (56396513280 / 56152227840 : ℚ) = _
  have hp := rationalPoint 114739 114242 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (56396513280 / 56152227840 : ℚ) = 114739/114242 by norm_num,
    logI, hp]
  rfl

theorem w0128_exact : logarithmicWidth 56152227840 56640798720 =
    ⟨10473158910565071530512,10473158910565071530579⟩ := by
  change logI (56640798720 / 56152227840 : ℚ) = _
  have hp := rationalPoint 57618 57121 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (56640798720 / 56152227840 : ℚ) = 57618/57121 by norm_num,
    logI, hp]
  rfl

theorem w0129_exact : logarithmicWidth 56396513280 56640798720 =
    ⟨5225238114814908043764,5225238114814908043829⟩ := by
  change logI (56640798720 / 56396513280 : ℚ) = _
  have hp := rationalPoint 115236 114739 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (56640798720 / 56396513280 : ℚ) = 115236/114739 by norm_num,
    logI, hp]
  rfl

theorem w0130_exact : logarithmicWidth 56640798720 56885084160 =
    ⟨5202750669514731019660,5202750669514731019727⟩ := by
  change logI (56885084160 / 56640798720 : ℚ) = _
  have hp := rationalPoint 115733 115236 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (56885084160 / 56640798720 : ℚ) = 115733/115236 by norm_num,
    logI, hp]
  rfl

theorem w0131_exact : logarithmicWidth 56640798720 57129369600 =
    ⟨10383206619497485998232,10383206619497485998297⟩ := by
  change logI (57129369600 / 56640798720 : ℚ) = _
  have hp := rationalPoint 58115 57618 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (57129369600 / 56640798720 : ℚ) = 58115/57618 by norm_num,
    logI, hp]
  rfl

theorem w0132_exact : logarithmicWidth 56640798720 57617940480 =
    ⟨20677992970720743549622,20677992970720743549687⟩ := by
  change logI (57617940480 / 56640798720 : ℚ) = _
  have hp := rationalPoint 29306 28809 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (57617940480 / 56640798720 : ℚ) = 29306/28809 by norm_num,
    logI, hp]
  rfl

theorem w0133_exact : logarithmicWidth 56885084160 57129369600 =
    ⟨5180455949982754978568,5180455949982754978635⟩ := by
  change logI (57129369600 / 56885084160 : ℚ) = _
  have hp := rationalPoint 116230 115733 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (57129369600 / 56885084160 : ℚ) = 116230/115733 by norm_num,
    logI, hp]
  rfl

theorem w0134_exact : logarithmicWidth 57129369600 57373655040 =
    ⟨5158351489189652166952,5158351489189652167017⟩ := by
  change logI (57373655040 / 57129369600 : ℚ) = _
  have hp := rationalPoint 116727 116230 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (57373655040 / 57129369600 : ℚ) = 116727/116230 by norm_num,
    logI, hp]
  rfl

theorem w0135_exact : logarithmicWidth 57129369600 57617940480 =
    ⟨10294786351223257551386,10294786351223257551451⟩ := by
  change logI (57617940480 / 57129369600 : ℚ) = _
  have hp := rationalPoint 58612 58115 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (57617940480 / 57129369600 : ℚ) = 58612/58115 by norm_num,
    logI, hp]
  rfl

theorem w0136_exact : logarithmicWidth 57373655040 57617940480 =
    ⟨5136434862033605384430,5136434862033605384497⟩ := by
  change logI (57617940480 / 57373655040 : ℚ) = _
  have hp := rationalPoint 117224 116727 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (57617940480 / 57373655040 : ℚ) = 117224/116727 by norm_num,
    logI, hp]
  rfl

theorem w0137_exact : logarithmicWidth 57617940480 57862225920 =
    ⟨5114703684453370136902,5114703684453370136967⟩ := by
  change logI (57862225920 / 57617940480 : ℚ) = _
  have hp := rationalPoint 117721 117224 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (57862225920 / 57617940480 : ℚ) = 117721/117224 by norm_num,
    logI, hp]
  rfl

theorem w0138_exact : logarithmicWidth 57617940480 58106511360 =
    ⟨10207859297017126928300,10207859297017126928365⟩ := by
  change logI (58106511360 / 57617940480 : ℚ) = _
  have hp := rationalPoint 59109 58612 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (58106511360 / 57617940480 : ℚ) = 59109/58612 by norm_num,
    logI, hp]
  rfl

theorem w0139_exact : logarithmicWidth 57617940480 58595082240 =
    ⟨20330247244990500453910,20330247244990500453977⟩ := by
  change logI (58595082240 / 57617940480 : ℚ) = _
  have hp := rationalPoint 29803 29306 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (58595082240 / 57617940480 : ℚ) = 29803/29306 by norm_num,
    logI, hp]
  rfl

theorem w0140_exact : logarithmicWidth 57617940480 59572224000 =
    ⟨40324251793742063234568,40324251793742063234633⟩ := by
  change logI (59572224000 / 57617940480 : ℚ) = _
  have hp := rationalPoint 15150 14653 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (59572224000 / 57617940480 : ℚ) = 15150/14653 by norm_num,
    logI, hp]
  rfl

theorem w0141_exact : logarithmicWidth 57862225920 58106511360 =
    ⟨5093155612563756791394,5093155612563756791461⟩ := by
  change logI (58106511360 / 57862225920 : ℚ) = _
  have hp := rationalPoint 118218 117721 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (58106511360 / 57862225920 : ℚ) = 118218/117721 by norm_num,
    logI, hp]
  rfl

theorem w0142_exact : logarithmicWidth 58106511360 58350796800 =
    ⟨5071788341812874317734,5071788341812874317799⟩ := by
  change logI (58350796800 / 58106511360 : ℚ) = _
  have hp := rationalPoint 118715 118218 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (58350796800 / 58106511360 : ℚ) = 118715/118218 by norm_num,
    logI, hp]
  rfl

theorem w0143_exact : logarithmicWidth 58106511360 58595082240 =
    ⟨10122387947973373525608,10122387947973373525673⟩ := by
  change logI (58595082240 / 58106511360 : ℚ) = _
  have hp := rationalPoint 59606 59109 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (58595082240 / 58106511360 : ℚ) = 59606/59109 by norm_num,
    logI, hp]
  rfl

theorem w0144_exact : logarithmicWidth 58350796800 58595082240 =
    ⟨5050599606160499207872,5050599606160499207937⟩ := by
  change logI (58595082240 / 58350796800 : ℚ) = _
  have hp := rationalPoint 119212 118715 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (58595082240 / 58350796800 : ℚ) = 119212/118715 by norm_num,
    logI, hp]
  rfl

theorem w0145_exact : logarithmicWidth 58472939520 58595082240 =
    ⟨2522662282086699043750,2522662282086699043817⟩ := by
  change logI (58595082240 / 58472939520 : ℚ) = _
  have hp := rationalPoint 238424 237927 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (58595082240 / 58472939520 : ℚ) = 238424/237927 by norm_num,
    logI, hp]
  rfl

theorem w0146_exact : logarithmicWidth 58595082240 58717224960 =
    ⟨2517409209104955239754,2517409209104955239821⟩ := by
  change logI (58717224960 / 58595082240 : ℚ) = _
  have hp := rationalPoint 238921 238424 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (58717224960 / 58595082240 : ℚ) = 238921/238424 by norm_num,
    logI, hp]
  rfl

theorem w0147_exact : logarithmicWidth 58595082240 58839367680 =
    ⟨5029587177276954345672,5029587177276954345739⟩ := by
  change logI (58839367680 / 58595082240 : ℚ) = _
  have hp := rationalPoint 119709 119212 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (58839367680 / 58595082240 : ℚ) = 119709/119212 by norm_num,
    logI, hp]
  rfl

theorem w0148_exact : logarithmicWidth 58595082240 59083653120 =
    ⟨10038336041038857337594,10038336041038857337659⟩ := by
  change logI (59083653120 / 58595082240 : ℚ) = _
  have hp := rationalPoint 60103 59606 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (59083653120 / 58595082240 : ℚ) = 60103/59606 by norm_num,
    logI, hp]
  rfl

theorem w0149_exact : logarithmicWidth 58595082240 59572224000 =
    ⟨19994004548751562780654,19994004548751562780719⟩ := by
  change logI (59572224000 / 58595082240 : ℚ) = _
  have hp := rationalPoint 30300 29803 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (59572224000 / 58595082240 : ℚ) = 30300/29803 by norm_num,
    logI, hp]
  rfl

theorem w0150_exact : logarithmicWidth 58717224960 58839367680 =
    ⟨2512177968171999105912,2512177968171999105977⟩ := by
  change logI (58839367680 / 58717224960 : ℚ) = _
  have hp := rationalPoint 239418 238921 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (58839367680 / 58717224960 : ℚ) = 239418/238921 by norm_num,
    logI, hp]
  rfl

theorem w0151_exact : logarithmicWidth 58839367680 58961510400 =
    ⟨2506968423467298574660,2506968423467298574727⟩ := by
  change logI (58961510400 / 58839367680 : ℚ) = _
  have hp := rationalPoint 239915 239418 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (58961510400 / 58839367680 : ℚ) = 239915/239418 by norm_num,
    logI, hp]
  rfl

theorem w0152_exact : logarithmicWidth 58839367680 59083653120 =
    ⟨5008748863761902991918,5008748863761902991983⟩ := by
  change logI (59083653120 / 58839367680 : ℚ) = _
  have hp := rationalPoint 120206 119709 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (59083653120 / 58839367680 : ℚ) = 120206/119709 by norm_num,
    logI, hp]
  rfl

theorem w0153_exact : logarithmicWidth 58961510400 59083653120 =
    ⟨2501780440294604417252,2501780440294604417319⟩ := by
  change logI (59083653120 / 58961510400 : ℚ) = _
  have hp := rationalPoint 240412 239915 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (59083653120 / 58961510400 : ℚ) = 240412/239915 by norm_num,
    logI, hp]
  rfl

theorem w0154_exact : logarithmicWidth 59083653120 59205795840 =
    ⟨2496613885070341156090,2496613885070341156155⟩ := by
  change logI (59205795840 / 59083653120 : ℚ) = _
  have hp := rationalPoint 240909 240412 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (59205795840 / 59083653120 : ℚ) = 240909/240412 by norm_num,
    logI, hp]
  rfl

theorem w0155_exact : logarithmicWidth 59083653120 59327938560 =
    ⟨4988082510382482684076,4988082510382482684141⟩ := by
  change logI (59327938560 / 59083653120 : ℚ) = _
  have hp := rationalPoint 120703 120206 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (59327938560 / 59083653120 : ℚ) = 120703/120206 by norm_num,
    logI, hp]
  rfl

theorem w0156_exact : logarithmicWidth 59083653120 59572224000 =
    ⟨9955668507712705443056,9955668507712705443121⟩ := by
  change logI (59572224000 / 59083653120 : ℚ) = _
  have hp := rationalPoint 60600 60103 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (59572224000 / 59083653120 : ℚ) = 60600/60103 by norm_num,
    logI, hp]
  rfl

theorem w0157_exact : logarithmicWidth 59205795840 59327938560 =
    ⟨2491468625312141527984,2491468625312141528049⟩ := by
  change logI (59327938560 / 59205795840 : ℚ) = _
  have hp := rationalPoint 241406 240909 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (59327938560 / 59205795840 : ℚ) = 241406/240909 by norm_num,
    logI, hp]
  rfl

theorem w0158_exact : logarithmicWidth 59327938560 59450081280 =
    ⟨2486344529627522431732,2486344529627522431799⟩ := by
  change logI (59450081280 / 59327938560 : ℚ) = _
  have hp := rationalPoint 241903 241406 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (59450081280 / 59327938560 : ℚ) = 241903/241406 by norm_num,
    logI, hp]
  rfl

theorem w0159_exact : logarithmicWidth 59327938560 59572224000 =
    ⟨4967585997330222758978,4967585997330222759043⟩ := by
  change logI (59572224000 / 59327938560 : ℚ) = _
  have hp := rationalPoint 121200 120703 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (59572224000 / 59327938560 : ℚ) = 121200/120703 by norm_num,
    logI, hp]
  rfl

#print axioms w0032_exact
#print axioms w0033_exact
#print axioms w0034_exact
#print axioms w0035_exact
#print axioms w0036_exact
#print axioms w0037_exact
#print axioms w0038_exact
#print axioms w0039_exact
#print axioms w0040_exact
#print axioms w0041_exact
#print axioms w0042_exact
#print axioms w0043_exact
#print axioms w0044_exact
#print axioms w0045_exact
#print axioms w0046_exact
#print axioms w0047_exact
#print axioms w0048_exact
#print axioms w0049_exact
#print axioms w0050_exact
#print axioms w0051_exact
#print axioms w0052_exact
#print axioms w0053_exact
#print axioms w0054_exact
#print axioms w0055_exact
#print axioms w0056_exact
#print axioms w0057_exact
#print axioms w0058_exact
#print axioms w0059_exact
#print axioms w0060_exact
#print axioms w0061_exact
#print axioms w0062_exact
#print axioms w0063_exact
#print axioms w0064_exact
#print axioms w0065_exact
#print axioms w0066_exact
#print axioms w0067_exact
#print axioms w0068_exact
#print axioms w0069_exact
#print axioms w0070_exact
#print axioms w0071_exact
#print axioms w0072_exact
#print axioms w0073_exact
#print axioms w0074_exact
#print axioms w0075_exact
#print axioms w0076_exact
#print axioms w0077_exact
#print axioms w0078_exact
#print axioms w0079_exact
#print axioms w0080_exact
#print axioms w0081_exact
#print axioms w0082_exact
#print axioms w0083_exact
#print axioms w0084_exact
#print axioms w0085_exact
#print axioms w0086_exact
#print axioms w0087_exact
#print axioms w0088_exact
#print axioms w0089_exact
#print axioms w0090_exact
#print axioms w0091_exact
#print axioms w0092_exact
#print axioms w0093_exact
#print axioms w0094_exact
#print axioms w0095_exact
#print axioms w0096_exact
#print axioms w0097_exact
#print axioms w0098_exact
#print axioms w0099_exact
#print axioms w0100_exact
#print axioms w0101_exact
#print axioms w0102_exact
#print axioms w0103_exact
#print axioms w0104_exact
#print axioms w0105_exact
#print axioms w0106_exact
#print axioms w0107_exact
#print axioms w0108_exact
#print axioms w0109_exact
#print axioms w0110_exact
#print axioms w0111_exact
#print axioms w0112_exact
#print axioms w0113_exact
#print axioms w0114_exact
#print axioms w0115_exact
#print axioms w0116_exact
#print axioms w0117_exact
#print axioms w0118_exact
#print axioms w0119_exact
#print axioms w0120_exact
#print axioms w0121_exact
#print axioms w0122_exact
#print axioms w0123_exact
#print axioms w0124_exact
#print axioms w0125_exact
#print axioms w0126_exact
#print axioms w0127_exact
#print axioms w0128_exact
#print axioms w0129_exact
#print axioms w0130_exact
#print axioms w0131_exact
#print axioms w0132_exact
#print axioms w0133_exact
#print axioms w0134_exact
#print axioms w0135_exact
#print axioms w0136_exact
#print axioms w0137_exact
#print axioms w0138_exact
#print axioms w0139_exact
#print axioms w0140_exact
#print axioms w0141_exact
#print axioms w0142_exact
#print axioms w0143_exact
#print axioms w0144_exact
#print axioms w0145_exact
#print axioms w0146_exact
#print axioms w0147_exact
#print axioms w0148_exact
#print axioms w0149_exact
#print axioms w0150_exact
#print axioms w0151_exact
#print axioms w0152_exact
#print axioms w0153_exact
#print axioms w0154_exact
#print axioms w0155_exact
#print axioms w0156_exact
#print axioms w0157_exact
#print axioms w0158_exact
#print axioms w0159_exact

end ImbalancedChen.P2OriginalCompactQ80LogWidths0032To0159

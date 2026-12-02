import ImbalancedChen.P2OriginalCompactQ80Arithmetic
import Mathlib.Tactic.NormNum

/-!
Exact source log32 certificate for immutable F031 width IDs 928 through 1055.
Input-map SHA256: 4e91b1970e40f689f2ec3a84f2d6165c79bd0c3b5924354fd566f7745cba634e.
All inputs occur among the positive terminal leaves of the original 2M forest.
This is finite input arithmetic, not complete forest or compact endpoint closure.
-/
namespace ImbalancedChen.P2OriginalCompactQ80LogWidths0928To1055

open P2OriginalCompactQ80EncloserSourceOnly
open Certificates.P2HistoricQ80DefectLookup

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem rationalPoint (a b : ℤ) (hb : 0 < b)
    (hc : Nat.Coprime a.natAbs b.natAbs) :
    I80.point ((a : ℚ)/b) = ⟨a*scale/b,up (a*scale) b⟩ := by
  rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,
    Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc]

theorem w0928_exact : logarithmicWidth 96703610880 97192181760 =
    ⟨6092418959152362668006,6092418959152362668071⟩ := by
  change logI (97192181760 / 96703610880 : ℚ) = _
  have hp := rationalPoint 98869 98372 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97192181760 / 96703610880 : ℚ) = 98869/98372 by norm_num,
    logI, hp]
  rfl

theorem w0929_exact : logarithmicWidth 96703610880 97680752640 =
    ⟨12154288873553354902340,12154288873553354902407⟩ := by
  change logI (97680752640 / 96703610880 : ℚ) = _
  have hp := rationalPoint 49683 49186 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97680752640 / 96703610880 : ℚ) = 49683/49186 by norm_num,
    logI, hp]
  rfl

theorem w0930_exact : logarithmicWidth 96703610880 98657894400 =
    ⟨24187596366207558962598,24187596366207558962663⟩ := by
  change logI (98657894400 / 96703610880 : ℚ) = _
  have hp := rationalPoint 25090 24593 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98657894400 / 96703610880 : ℚ) = 25090/24593 by norm_num,
    logI, hp]
  rfl

theorem w0931_exact : logarithmicWidth 96708526080 96799211520 =
    ⟨1133101748433927671064,1133101748433927671131⟩ := by
  change logI (96799211520 / 96708526080 : ℚ) = _
  have hp := rationalPoint 393877 393508 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (96799211520 / 96708526080 : ℚ) = 393877/393508 by norm_num,
    logI, hp]
  rfl

theorem w0932_exact : logarithmicWidth 96708526080 96889896960 =
    ⟨2265142457902352138602,2265142457902352138667⟩ := by
  change logI (96889896960 / 96708526080 : ℚ) = _
  have hp := rationalPoint 197123 196754 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (96889896960 / 96708526080 : ℚ) = 197123/196754 by norm_num,
    logI, hp]
  rfl

theorem w0933_exact : logarithmicWidth 96708526080 97071267840 =
    ⟨4526048695414424028004,4526048695414424028071⟩ := by
  change logI (97071267840 / 96708526080 : ℚ) = _
  have hp := rationalPoint 98746 98377 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97071267840 / 96708526080 : ℚ) = 98746/98377 by norm_num,
    logI, hp]
  rfl

theorem w0934_exact : logarithmicWidth 96799211520 96889896960 =
    ⟨1132040709468424467528,1132040709468424467595⟩ := by
  change logI (96889896960 / 96799211520 : ℚ) = _
  have hp := rationalPoint 394246 393877 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (96889896960 / 96799211520 : ℚ) = 394246/393877 by norm_num,
    logI, hp]
  rfl

theorem w0935_exact : logarithmicWidth 96889896960 96980582400 =
    ⟨1130981655762499400880,1130981655762499400947⟩ := by
  change logI (96980582400 / 96889896960 : ℚ) = _
  have hp := rationalPoint 394615 394246 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (96980582400 / 96889896960 : ℚ) = 394615/394246 by norm_num,
    logI, hp]
  rfl

theorem w0936_exact : logarithmicWidth 96889896960 97071267840 =
    ⟨2260906237512071889400,2260906237512071889467⟩ := by
  change logI (97071267840 / 96889896960 : ℚ) = _
  have hp := rationalPoint 197492 197123 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97071267840 / 96889896960 : ℚ) = 197492/197123 by norm_num,
    logI, hp]
  rfl

theorem w0937_exact : logarithmicWidth 96947896320 97192181760 =
    ⟨3042371616978063409086,3042371616978063409153⟩ := by
  change logI (97192181760 / 96947896320 : ℚ) = _
  have hp := rationalPoint 197738 197241 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97192181760 / 96947896320 : ℚ) = 197738/197241 by norm_num,
    logI, hp]
  rfl

theorem w0938_exact : logarithmicWidth 96980582400 97071267840 =
    ⟨1129924581749572488514,1129924581749572488579⟩ := by
  change logI (97071267840 / 96980582400 : ℚ) = _
  have hp := rationalPoint 394984 394615 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97071267840 / 96980582400 : ℚ) = 394984/394615 by norm_num,
    logI, hp]
  rfl

theorem w0939_exact : logarithmicWidth 97071267840 97161953280 =
    ⟨1128869481883855574712,1128869481883855574779⟩ := by
  change logI (97161953280 / 97071267840 : ℚ) = _
  have hp := rationalPoint 395353 394984 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97161953280 / 97071267840 : ℚ) = 395353/394984 by norm_num,
    logI, hp]
  rfl

theorem w0940_exact : logarithmicWidth 97071267840 97252638720 =
    ⟨2256685832524110921050,2256685832524110921117⟩ := by
  change logI (97252638720 / 97071267840 : ℚ) = _
  have hp := rationalPoint 197861 197492 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97252638720 / 97071267840 : ℚ) = 197861/197492 by norm_num,
    logI, hp]
  rfl

theorem w0941_exact : logarithmicWidth 97071267840 97434009600 =
    ⟨4509166987060315604986,4509166987060315605051⟩ := by
  change logI (97434009600 / 97071267840 : ℚ) = _
  have hp := rationalPoint 99115 98746 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97434009600 / 97071267840 : ℚ) = 99115/98746 by norm_num,
    logI, hp]
  rfl

theorem w0942_exact : logarithmicWidth 97071267840 97796751360 =
    ⟨9001577732097536502880,9001577732097536502947⟩ := by
  change logI (97796751360 / 97071267840 : ℚ) = _
  have hp := rationalPoint 49742 49373 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97796751360 / 97071267840 : ℚ) = 49742/49373 by norm_num,
    logI, hp]
  rfl

theorem w0943_exact : logarithmicWidth 97161953280 97252638720 =
    ⟨1127816350640255346334,1127816350640255346399⟩ := by
  change logI (97252638720 / 97161953280 : ℚ) = _
  have hp := rationalPoint 395722 395353 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97252638720 / 97161953280 : ℚ) = 395722/395353 by norm_num,
    logI, hp]
  rfl

theorem w0944_exact : logarithmicWidth 97192181760 97436467200 =
    ⟨3034734428161302448048,3034734428161302448113⟩ := by
  change logI (97436467200 / 97192181760 : ℚ) = _
  have hp := rationalPoint 198235 197738 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97436467200 / 97192181760 : ℚ) = 198235/197738 by norm_num,
    logI, hp]
  rfl

theorem w0945_exact : logarithmicWidth 97192181760 97680752640 =
    ⟨6061869914400992234334,6061869914400992234399⟩ := by
  change logI (97680752640 / 97192181760 : ℚ) = _
  have hp := rationalPoint 99366 98869 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97680752640 / 97192181760 : ℚ) = 99366/98869 by norm_num,
    logI, hp]
  rfl

theorem w0946_exact : logarithmicWidth 97252638720 97343324160 =
    ⟨1126765182514276890822,1126765182514276890889⟩ := by
  change logI (97343324160 / 97252638720 : ℚ) = _
  have hp := rationalPoint 396091 395722 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97343324160 / 97252638720 : ℚ) = 396091/395722 by norm_num,
    logI, hp]
  rfl

theorem w0947_exact : logarithmicWidth 97252638720 97434009600 =
    ⟨2252481154536204683932,2252481154536204683997⟩ := by
  change logI (97434009600 / 97252638720 : ℚ) = _
  have hp := rationalPoint 198230 197861 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97434009600 / 97252638720 : ℚ) = 198230/197861 by norm_num,
    logI, hp]
  rfl

theorem w0948_exact : logarithmicWidth 97343324160 97434009600 =
    ⟨1125715972021927793100,1125715972021927793167⟩ := by
  change logI (97434009600 / 97343324160 : ℚ) = _
  have hp := rationalPoint 396460 396091 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97434009600 / 97343324160 : ℚ) = 396460/396091 by norm_num,
    logI, hp]
  rfl

theorem w0949_exact : logarithmicWidth 97434009600 97524695040 =
    ⟨1124668713699622767710,1124668713699622767775⟩ := by
  change logI (97524695040 / 97434009600 : ℚ) = _
  have hp := rationalPoint 396829 396460 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97524695040 / 97434009600 : ℚ) = 396829/396460 by norm_num,
    logI, hp]
  rfl

theorem w0950_exact : logarithmicWidth 97434009600 97615380480 =
    ⟨2248292115803711590538,2248292115803711590603⟩ := by
  change logI (97615380480 / 97434009600 : ℚ) = _
  have hp := rationalPoint 198599 198230 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97615380480 / 97434009600 : ℚ) = 198599/198230 by norm_num,
    logI, hp]
  rfl

theorem w0951_exact : logarithmicWidth 97434009600 97796751360 =
    ⟨4492410745037220897892,4492410745037220897959⟩ := by
  change logI (97796751360 / 97434009600 : ℚ) = _
  have hp := rationalPoint 99484 99115 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97796751360 / 97434009600 : ℚ) = 99484/99115 by norm_num,
    logI, hp]
  rfl

theorem w0952_exact : logarithmicWidth 97436467200 97680752640 =
    ⟨3027135486239689786282,3027135486239689786349⟩ := by
  change logI (97680752640 / 97436467200 : ℚ) = _
  have hp := rationalPoint 198732 198235 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97680752640 / 97436467200 : ℚ) = 198732/198235 by norm_num,
    logI, hp]
  rfl

theorem w0953_exact : logarithmicWidth 97524695040 97615380480 =
    ⟨1123623402104088822822,1123623402104088822889⟩ := by
  change logI (97615380480 / 97524695040 : ℚ) = _
  have hp := rationalPoint 397198 396829 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97615380480 / 97524695040 : ℚ) = 397198/396829 by norm_num,
    logI, hp]
  rfl

theorem w0954_exact : logarithmicWidth 97615380480 97706065920 =
    ⟨1122580031812270952644,1122580031812270952711⟩ := by
  change logI (97706065920 / 97615380480 : ℚ) = _
  have hp := rationalPoint 397567 397198 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97706065920 / 97615380480 : ℚ) = 397567/397198 by norm_num,
    logI, hp]
  rfl

theorem w0955_exact : logarithmicWidth 97615380480 97796751360 =
    ⟨2244118629233509307348,2244118629233509307415⟩ := by
  change logI (97796751360 / 97615380480 : ℚ) = _
  have hp := rationalPoint 198968 198599 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97796751360 / 97615380480 : ℚ) = 198968/198599 by norm_num,
    logI, hp]
  rfl

theorem w0956_exact : logarithmicWidth 97680752640 97925038080 =
    ⟨3019574504621123674192,3019574504621123674257⟩ := by
  change logI (97925038080 / 97680752640 : ℚ) = _
  have hp := rationalPoint 199229 198732 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97925038080 / 97680752640 : ℚ) = 199229/198732 by norm_num,
    logI, hp]
  rfl

theorem w0957_exact : logarithmicWidth 97680752640 98169323520 =
    ⟨6031625704190820741672,6031625704190820741739⟩ := by
  change logI (98169323520 / 97680752640 : ℚ) = _
  have hp := rationalPoint 99863 99366 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98169323520 / 97680752640 : ℚ) = 99863/99366 by norm_num,
    logI, hp]
  rfl

theorem w0958_exact : logarithmicWidth 97680752640 98657894400 =
    ⟨12033307492654204060250,12033307492654204060315⟩ := by
  change logI (98657894400 / 97680752640 : ℚ) = _
  have hp := rationalPoint 50180 49683 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98657894400 / 97680752640 : ℚ) = 50180/49683 by norm_num,
    logI, hp]
  rfl

theorem w0959_exact : logarithmicWidth 97706065920 97796751360 =
    ⟨1121538597421238354700,1121538597421238354767⟩ := by
  change logI (97796751360 / 97706065920 : ℚ) = _
  have hp := rationalPoint 397936 397567 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97796751360 / 97706065920 : ℚ) = 397936/397567 by norm_num,
    logI, hp]
  rfl

theorem w0960_exact : logarithmicWidth 97725972480 99931914240 =
    ⟨26985320184586519564986,26985320184586519565053⟩ := by
  change logI (99931914240 / 97725972480 : ℚ) = _
  have hp := rationalPoint 25414 24853 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99931914240 / 97725972480 : ℚ) = 25414/24853 by norm_num,
    logI, hp]
  rfl

theorem w0961_exact : logarithmicWidth 97796751360 97887436800 =
    ⟨1120499093548091168728,1120499093548091168793⟩ := by
  change logI (97887436800 / 97796751360 : ℚ) = _
  have hp := rationalPoint 398305 397936 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97887436800 / 97796751360 : ℚ) = 398305/397936 by norm_num,
    logI, hp]
  rfl

theorem w0962_exact : logarithmicWidth 97796751360 97978122240 =
    ⟨2239960608377958902414,2239960608377958902479⟩ := by
  change logI (97978122240 / 97796751360 : ℚ) = _
  have hp := rationalPoint 199337 198968 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97978122240 / 97796751360 : ℚ) = 199337/198968 by norm_num,
    logI, hp]
  rfl

theorem w0963_exact : logarithmicWidth 97796751360 98159493120 =
    ⟨4475778575806894872632,4475778575806894872697⟩ := by
  change logI (98159493120 / 97796751360 : ℚ) = _
  have hp := rationalPoint 99853 99484 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98159493120 / 97796751360 : ℚ) = 99853/99484 by norm_num,
    logI, hp]
  rfl

theorem w0964_exact : logarithmicWidth 97796751360 98522234880 =
    ⟨8935047682199018953884,8935047682199018953949⟩ := by
  change logI (98522234880 / 97796751360 : ℚ) = _
  have hp := rationalPoint 50111 49742 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98522234880 / 97796751360 : ℚ) = 50111/49742 by norm_num,
    logI, hp]
  rfl

theorem w0965_exact : logarithmicWidth 97887436800 97978122240 =
    ⟨1119461514829867733680,1119461514829867733745⟩ := by
  change logI (97978122240 / 97887436800 : ℚ) = _
  have hp := rationalPoint 398674 398305 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97978122240 / 97887436800 : ℚ) = 398674/398305 by norm_num,
    logI, hp]
  rfl

theorem w0966_exact : logarithmicWidth 97925038080 98169323520 =
    ⟨3012051199569697067478,3012051199569697067545⟩ := by
  change logI (98169323520 / 97925038080 : ℚ) = _
  have hp := rationalPoint 199726 199229 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98169323520 / 97925038080 : ℚ) = 199726/199229 by norm_num,
    logI, hp]
  rfl

theorem w0967_exact : logarithmicWidth 97978122240 98068807680 =
    ⟨1118425855923452359550,1118425855923452359615⟩ := by
  change logI (98068807680 / 97978122240 : ℚ) = _
  have hp := rationalPoint 399043 398674 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98068807680 / 97978122240 : ℚ) = 399043/398674 by norm_num,
    logI, hp]
  rfl

theorem w0968_exact : logarithmicWidth 97978122240 98159493120 =
    ⟨2235817967428935970216,2235817967428935970283⟩ := by
  change logI (98159493120 / 97978122240 : ℚ) = _
  have hp := rationalPoint 199706 199337 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98159493120 / 97978122240 : ℚ) = 199706/199337 by norm_num,
    logI, hp]
  rfl

theorem w0969_exact : logarithmicWidth 98068807680 98159493120 =
    ⟨1117392111505483610658,1117392111505483610725⟩ := by
  change logI (98159493120 / 98068807680 : ℚ) = _
  have hp := rationalPoint 399412 399043 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98159493120 / 98068807680 : ℚ) = 399412/399043 by norm_num,
    logI, hp]
  rfl

theorem w0970_exact : logarithmicWidth 98159493120 98250178560 =
    ⟨1116360276272263097122,1116360276272263097187⟩ := by
  change logI (98250178560 / 98159493120 : ℚ) = _
  have hp := rationalPoint 399781 399412 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98250178560 / 98159493120 : ℚ) = 399781/399412 by norm_num,
    logI, hp]
  rfl

theorem w0971_exact : logarithmicWidth 98159493120 98340864000 =
    ⟨2231690621211927868298,2231690621211927868363⟩ := by
  change logI (98340864000 / 98159493120 : ℚ) = _
  have hp := rationalPoint 200075 199706 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98340864000 / 98159493120 : ℚ) = 200075/199706 by norm_num,
    logI, hp]
  rfl

theorem w0972_exact : logarithmicWidth 98159493120 98522234880 =
    ⟨4459269106392124081246,4459269106392124081311⟩ := by
  change logI (98522234880 / 98159493120 : ℚ) = _
  have hp := rationalPoint 100222 99853 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98522234880 / 98159493120 : ℚ) = 100222/99853 by norm_num,
    logI, hp]
  rfl

theorem w0973_exact : logarithmicWidth 98169323520 98413608960 =
    ⟨3004565290170204772324,3004565290170204772389⟩ := by
  change logI (98413608960 / 98169323520 : ℚ) = _
  have hp := rationalPoint 200223 199726 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98413608960 / 98169323520 : ℚ) = 200223/199726 by norm_num,
    logI, hp]
  rfl

theorem w0974_exact : logarithmicWidth 98169323520 98657894400 =
    ⟨6001681788463383318572,6001681788463383318639⟩ := by
  change logI (98657894400 / 98169323520 : ℚ) = _
  have hp := rationalPoint 100360 99863 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98657894400 / 98169323520 : ℚ) = 100360/99863 by norm_num,
    logI, hp]
  rfl

theorem w0975_exact : logarithmicWidth 98250178560 98340864000 =
    ⟨1115330344939664771170,1115330344939664771237⟩ := by
  change logI (98340864000 / 98250178560 : ℚ) = _
  have hp := rationalPoint 400150 399781 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98340864000 / 98250178560 : ℚ) = 400150/399781 by norm_num,
    logI, hp]
  rfl

theorem w0976_exact : logarithmicWidth 98340864000 98431549440 =
    ⟨1114302312243044725138,1114302312243044725205⟩ := by
  change logI (98431549440 / 98340864000 : ℚ) = _
  have hp := rationalPoint 400519 400150 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98431549440 / 98340864000 : ℚ) = 400519/400150 by norm_num,
    logI, hp]
  rfl

theorem w0977_exact : logarithmicWidth 98340864000 98522234880 =
    ⟨2227578485180196212944,2227578485180196213011⟩ := by
  change logI (98522234880 / 98340864000 : ℚ) = _
  have hp := rationalPoint 200444 200075 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98522234880 / 98340864000 : ℚ) = 200444/200075 by norm_num,
    logI, hp]
  rfl

theorem w0978_exact : logarithmicWidth 98413608960 98657894400 =
    ⟨2997116498293178546246,2997116498293178546313⟩ := by
  change logI (98657894400 / 98413608960 : ℚ) = _
  have hp := rationalPoint 200720 200223 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98657894400 / 98413608960 : ℚ) = 200720/200223 by norm_num,
    logI, hp]
  rfl

theorem w0979_exact : logarithmicWidth 98431549440 98522234880 =
    ⟨1113276172937151487800,1113276172937151487867⟩ := by
  change logI (98522234880 / 98431549440 : ℚ) = _
  have hp := rationalPoint 400888 400519 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98522234880 / 98431549440 : ℚ) = 400888/400519 by norm_num,
    logI, hp]
  rfl

theorem w0980_exact : logarithmicWidth 98522234880 98612920320 =
    ⟨1112251921796036815924,1112251921796036815991⟩ := by
  change logI (98612920320 / 98522234880 : ℚ) = _
  have hp := rationalPoint 401257 400888 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98612920320 / 98522234880 : ℚ) = 401257/400888 by norm_num,
    logI, hp]
  rfl

theorem w0981_exact : logarithmicWidth 98522234880 98703605760 =
    ⟨2223481475409003793726,2223481475409003793791⟩ := by
  change logI (98703605760 / 98522234880 : ℚ) = _
  have hp := rationalPoint 200813 200444 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98703605760 / 98522234880 : ℚ) = 200813/200444 by norm_num,
    logI, hp]
  rfl

theorem w0982_exact : logarithmicWidth 98522234880 98884976640 =
    ⟨4442880983998908872794,4442880983998908872859⟩ := by
  change logI (98884976640 / 98522234880 : ℚ) = _
  have hp := rationalPoint 100591 100222 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98884976640 / 98522234880 : ℚ) = 100591/100222 by norm_num,
    logI, hp]
  rfl

theorem w0983_exact : logarithmicWidth 98522234880 99247718400 =
    ⟨8869493859645855058092,8869493859645855058159⟩ := by
  change logI (99247718400 / 98522234880 : ℚ) = _
  have hp := rationalPoint 50480 50111 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99247718400 / 98522234880 : ℚ) = 50480/50111 by norm_num,
    logI, hp]
  rfl

theorem w0984_exact : logarithmicWidth 98612920320 98703605760 =
    ⟨1111229553612966977796,1111229553612966977863⟩ := by
  change logI (98703605760 / 98612920320 : ℚ) = _
  have hp := rationalPoint 401626 401257 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98703605760 / 98612920320 : ℚ) = 401626/401257 by norm_num,
    logI, hp]
  rfl

theorem w0985_exact : logarithmicWidth 98657894400 98902179840 =
    ⟨2989704548560441015164,2989704548560441015229⟩ := by
  change logI (98902179840 / 98657894400 : ℚ) = _
  have hp := rationalPoint 201217 200720 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98902179840 / 98657894400 : ℚ) = 201217/200720 by norm_num,
    logI, hp]
  rfl

theorem w0986_exact : logarithmicWidth 98657894400 99146465280 =
    ⟨5972033716871610462508,5972033716871610462575⟩ := by
  change logI (99146465280 / 98657894400 : ℚ) = _
  have hp := rationalPoint 100857 100360 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99146465280 / 98657894400 : ℚ) = 100857/100360 by norm_num,
    logI, hp]
  rfl

theorem w0987_exact : logarithmicWidth 98657894400 99635036160 =
    ⟨11914710843446459103162,11914710843446459103227⟩ := by
  change logI (99635036160 / 98657894400 : ℚ) = _
  have hp := rationalPoint 50677 50180 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99635036160 / 98657894400 : ℚ) = 50677/50180 by norm_num,
    logI, hp]
  rfl

theorem w0988_exact : logarithmicWidth 98657894400 100612177920 =
    ⟨23713139946801812899070,23713139946801812899137⟩ := by
  change logI (100612177920 / 98657894400 : ℚ) = _
  have hp := rationalPoint 25587 25090 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100612177920 / 98657894400 : ℚ) = 25587/25090 by norm_num,
    logI, hp]
  rfl

theorem w0989_exact : logarithmicWidth 98657894400 102566461440 =
    ⟨46970079524360482628488,46970079524360482628555⟩ := by
  change logI (102566461440 / 98657894400 : ℚ) = _
  have hp := rationalPoint 13042 12545 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102566461440 / 98657894400 : ℚ) = 13042/12545 by norm_num,
    logI, hp]
  rfl

theorem w0990_exact : logarithmicWidth 98703605760 98794291200 =
    ⟨1110209063200334525598,1110209063200334525665⟩ := by
  change logI (98794291200 / 98703605760 : ℚ) = _
  have hp := rationalPoint 401995 401626 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98794291200 / 98703605760 : ℚ) = 401995/401626 by norm_num,
    logI, hp]
  rfl

theorem w0991_exact : logarithmicWidth 98703605760 98884976640 =
    ⟨2219399508589905079064,2219399508589905079131⟩ := by
  change logI (98884976640 / 98703605760 : ℚ) = _
  have hp := rationalPoint 201182 200813 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98884976640 / 98703605760 : ℚ) = 201182/200813 by norm_num,
    logI, hp]
  rfl

theorem w0992_exact : logarithmicWidth 98794291200 98884976640 =
    ⟨1109190445389570553462,1109190445389570553529⟩ := by
  change logI (98884976640 / 98794291200 : ℚ) = _
  have hp := rationalPoint 402364 401995 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98884976640 / 98794291200 : ℚ) = 402364/401995 by norm_num,
    logI, hp]
  rfl

theorem w0993_exact : logarithmicWidth 98884976640 98975662080 =
    ⟨1108173695031057438112,1108173695031057438177⟩ := by
  change logI (98975662080 / 98884976640 : ℚ) = _
  have hp := rationalPoint 402733 402364 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98975662080 / 98884976640 : ℚ) = 402733/402364 by norm_num,
    logI, hp]
  rfl

theorem w0994_exact : logarithmicWidth 98884976640 99066347520 =
    ⟨2215332502025099497110,2215332502025099497177⟩ := by
  change logI (99066347520 / 98884976640 : ℚ) = _
  have hp := rationalPoint 201551 201182 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99066347520 / 98884976640 : ℚ) = 201551/201182 by norm_num,
    logI, hp]
  rfl

theorem w0995_exact : logarithmicWidth 98884976640 99247718400 =
    ⟨4426612875646946185294,4426612875646946185361⟩ := by
  change logI (99247718400 / 98884976640 : ℚ) = _
  have hp := rationalPoint 100960 100591 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99247718400 / 98884976640 : ℚ) = 100960/100591 by norm_num,
    logI, hp]
  rfl

theorem w0996_exact : logarithmicWidth 98902179840 99146465280 =
    ⟨2982329168311169447346,2982329168311169447411⟩ := by
  change logI (99146465280 / 98902179840 : ℚ) = _
  have hp := rationalPoint 201714 201217 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99146465280 / 98902179840 : ℚ) = 201714/201217 by norm_num,
    logI, hp]
  rfl

theorem w0997_exact : logarithmicWidth 98975662080 99066347520 =
    ⟨1107158806994042058992,1107158806994042059059⟩ := by
  change logI (99066347520 / 98975662080 : ℚ) = _
  have hp := rationalPoint 403102 402733 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99066347520 / 98975662080 : ℚ) = 403102/402733 by norm_num,
    logI, hp]
  rfl

theorem w0998_exact : logarithmicWidth 99066347520 99157032960 =
    ⟨1106145776166549494800,1106145776166549494865⟩ := by
  change logI (99157032960 / 99066347520 : ℚ) = _
  have hp := rationalPoint 403471 403102 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99157032960 / 99066347520 : ℚ) = 403471/403102 by norm_num,
    logI, hp]
  rfl

theorem w0999_exact : logarithmicWidth 99066347520 99247718400 =
    ⟨2211280373621846688178,2211280373621846688245⟩ := by
  change logI (99247718400 / 99066347520 : ℚ) = _
  have hp := rationalPoint 201920 201551 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99247718400 / 99066347520 : ℚ) = 201920/201551 by norm_num,
    logI, hp]
  rfl

theorem w1000_exact : logarithmicWidth 99146465280 99390750720 =
    ⟨2974990087568460601574,2974990087568460601639⟩ := by
  change logI (99390750720 / 99146465280 : ℚ) = _
  have hp := rationalPoint 202211 201714 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99390750720 / 99146465280 : ℚ) = 202211/201714 by norm_num,
    logI, hp]
  rfl

theorem w1001_exact : logarithmicWidth 99146465280 99635036160 =
    ⟨5942677126574848640644,5942677126574848640709⟩ := by
  change logI (99635036160 / 99146465280 : ℚ) = _
  have hp := rationalPoint 101354 100857 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99635036160 / 99146465280 : ℚ) = 101354/100857 by norm_num,
    logI, hp]
  rfl

theorem w1002_exact : logarithmicWidth 99157032960 99247718400 =
    ⟨1105134597455297193374,1105134597455297193439⟩ := by
  change logI (99247718400 / 99157032960 : ℚ) = _
  have hp := rationalPoint 403840 403471 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99247718400 / 99157032960 : ℚ) = 403840/403471 by norm_num,
    logI, hp]
  rfl

theorem w1003_exact : logarithmicWidth 99247718400 99338403840 =
    ⟨1104125265785609611952,1104125265785609612017⟩ := by
  change logI (99338403840 / 99247718400 : ℚ) = _
  have hp := rationalPoint 404209 403840 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99338403840 / 99247718400 : ℚ) = 404209/403840 by norm_num,
    logI, hp]
  rfl

theorem w1004_exact : logarithmicWidth 99247718400 99429089280 =
    ⟨2207243041886942936680,2207243041886942936745⟩ := by
  change logI (99429089280 / 99247718400 : ℚ) = _
  have hp := rationalPoint 202289 201920 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99429089280 / 99247718400 : ℚ) = 202289/201920 by norm_num,
    logI, hp]
  rfl

theorem w1005_exact : logarithmicWidth 99247718400 99610460160 =
    ⟨4410463467808200938780,4410463467808200938845⟩ := by
  change logI (99610460160 / 99247718400 : ℚ) = _
  have hp := rationalPoint 101329 100960 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99610460160 / 99247718400 : ℚ) = 101329/100960 by norm_num,
    logI, hp]
  rfl

theorem w1006_exact : logarithmicWidth 99247718400 99973201920 =
    ⟨8804894933861561152940,8804894933861561153007⟩ := by
  change logI (99973201920 / 99247718400 : ℚ) = _
  have hp := rationalPoint 50849 50480 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99973201920 / 99247718400 : ℚ) = 50849/50480 by norm_num,
    logI, hp]
  rfl

theorem w1007_exact : logarithmicWidth 99338403840 99429089280 =
    ⟨1103117776101333324722,1103117776101333324789⟩ := by
  change logI (99429089280 / 99338403840 : ℚ) = _
  have hp := rationalPoint 404578 404209 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99429089280 / 99338403840 : ℚ) = 404578/404209 by norm_num,
    logI, hp]
  rfl

theorem w1008_exact : logarithmicWidth 99390750720 99635036160 =
    ⟨2967687039006388039066,2967687039006388039133⟩ := by
  change logI (99635036160 / 99390750720 : ℚ) = _
  have hp := rationalPoint 202708 202211 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99635036160 / 99390750720 : ℚ) = 202708/202211 by norm_num,
    logI, hp]
  rfl

theorem w1009_exact : logarithmicWidth 99429089280 99519774720 =
    ⟨1102112123364752594760,1102112123364752594827⟩ := by
  change logI (99519774720 / 99429089280 : ℚ) = _
  have hp := rationalPoint 404947 404578 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99519774720 / 99429089280 : ℚ) = 404947/404578 by norm_num,
    logI, hp]
  rfl

theorem w1010_exact : logarithmicWidth 99429089280 99610460160 =
    ⟨2203220425921258002098,2203220425921258002165⟩ := by
  change logI (99610460160 / 99429089280 : ℚ) = _
  have hp := rationalPoint 202658 202289 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99610460160 / 99429089280 : ℚ) = 202658/202289 by norm_num,
    logI, hp]
  rfl

theorem w1011_exact : logarithmicWidth 99519774720 99610460160 =
    ⟨1101108302556505407330,1101108302556505407397⟩ := by
  change logI (99610460160 / 99519774720 : ℚ) = _
  have hp := rationalPoint 405316 404947 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99610460160 / 99519774720 : ℚ) = 405316/404947 by norm_num,
    logI, hp]
  rfl

theorem w1012_exact : logarithmicWidth 99610460160 99701145600 =
    ⟨1100106308675499961658,1100106308675499961725⟩ := by
  change logI (99701145600 / 99610460160 : ℚ) = _
  have hp := rationalPoint 405685 405316 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99701145600 / 99610460160 : ℚ) = 405685/405316 by norm_num,
    logI, hp]
  rfl

theorem w1013_exact : logarithmicWidth 99610460160 99791831040 =
    ⟨2199212445414331579878,2199212445414331579945⟩ := by
  change logI (99791831040 / 99610460160 : ℚ) = _
  have hp := rationalPoint 203027 202658 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99791831040 / 99610460160 : ℚ) = 203027/202658 by norm_num,
    logI, hp]
  rfl

theorem w1014_exact : logarithmicWidth 99610460160 99973201920 =
    ⟨4394431466053360214154,4394431466053360214221⟩ := by
  change logI (99973201920 / 99610460160 : ℚ) = _
  have hp := rationalPoint 101698 101329 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99973201920 / 99610460160 : ℚ) = 101698/101329 by norm_num,
    logI, hp]
  rfl

theorem w1015_exact : logarithmicWidth 99635036160 99879321600 =
    ⟨2960419757917543457570,2960419757917543457637⟩ := by
  change logI (99879321600 / 99635036160 : ℚ) = _
  have hp := rationalPoint 203205 202708 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99879321600 / 99635036160 : ℚ) = 203205/202708 by norm_num,
    logI, hp]
  rfl

theorem w1016_exact : logarithmicWidth 99635036160 100123607040 =
    ⟨5913607740098597228482,5913607740098597228547⟩ := by
  change logI (100123607040 / 99635036160 : ℚ) = _
  have hp := rationalPoint 101851 101354 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100123607040 / 99635036160 : ℚ) = 101851/101354 by norm_num,
    logI, hp]
  rfl

theorem w1017_exact : logarithmicWidth 99635036160 100612177920 =
    ⟨11798429103355353795904,11798429103355353795969⟩ := by
  change logI (100612177920 / 99635036160 : ℚ) = _
  have hp := rationalPoint 51174 50677 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100612177920 / 99635036160 : ℚ) = 51174/50677 by norm_num,
    logI, hp]
  rfl

theorem w1018_exact : logarithmicWidth 99701145600 99791831040 =
    ⟨1099106136738831618218,1099106136738831618283⟩ := by
  change logI (99791831040 / 99701145600 : ℚ) = _
  have hp := rationalPoint 406054 405685 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99791831040 / 99701145600 : ℚ) = 406054/405685 by norm_num,
    logI, hp]
  rfl

theorem w1019_exact : logarithmicWidth 99791831040 99882516480 =
    ⟨1098107781781700298676,1098107781781700298743⟩ := by
  change logI (99882516480 / 99791831040 : ℚ) = _
  have hp := rationalPoint 406423 406054 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99882516480 / 99791831040 : ℚ) = 406423/406054 by norm_num,
    logI, hp]
  rfl

theorem w1020_exact : logarithmicWidth 99791831040 99973201920 =
    ⟨2195219020639028634270,2195219020639028634337⟩ := by
  change logI (99973201920 / 99791831040 : ℚ) = _
  have hp := rationalPoint 203396 203027 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99973201920 / 99791831040 : ℚ) = 203396/203027 by norm_num,
    logI, hp]
  rfl

theorem w1021_exact : logarithmicWidth 99879321600 100123607040 =
    ⟨2953187982181053770910,2953187982181053770975⟩ := by
  change logI (100123607040 / 99879321600 : ℚ) = _
  have hp := rationalPoint 203702 203205 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100123607040 / 99879321600 : ℚ) = 203702/203205 by norm_num,
    logI, hp]
  rfl

theorem w1022_exact : logarithmicWidth 99882516480 99973201920 =
    ⟨1097111238857328335588,1097111238857328335655⟩ := by
  change logI (99973201920 / 99882516480 : ℚ) = _
  have hp := rationalPoint 406792 406423 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99973201920 / 99882516480 : ℚ) = 406792/406423 by norm_num,
    logI, hp]
  rfl

theorem w1023_exact : logarithmicWidth 99931914240 102137856000 =
    ⟨26396089767576295846826,26396089767576295846891⟩ := by
  change logI (102137856000 / 99931914240 : ℚ) = _
  have hp := rationalPoint 25975 25414 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102137856000 / 99931914240 : ℚ) = 25975/25414 by norm_num,
    logI, hp]
  rfl

theorem w1024_exact : logarithmicWidth 99931914240 104343797760 =
    ⟨52228132171846732432846,52228132171846732432911⟩ := by
  change logI (104343797760 / 99931914240 : ℚ) = _
  have hp := rationalPoint 13268 12707 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104343797760 / 99931914240 : ℚ) = 13268/12707 by norm_num,
    logI, hp]
  rfl

theorem w1025_exact : logarithmicWidth 99973201920 100063887360 =
    ⟨1096116503036878769002,1096116503036878769069⟩ := by
  change logI (100063887360 / 99973201920 : ℚ) = _
  have hp := rationalPoint 407161 406792 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100063887360 / 99973201920 : ℚ) = 407161/406792 by norm_num,
    logI, hp]
  rfl

theorem w1026_exact : logarithmicWidth 99973201920 100154572800 =
    ⟨2191240072446252856140,2191240072446252856207⟩ := by
  change logI (100154572800 / 99973201920 : ℚ) = _
  have hp := rationalPoint 203765 203396 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100154572800 / 99973201920 : ℚ) = 203765/203396 by norm_num,
    logI, hp]
  rfl

theorem w1027_exact : logarithmicWidth 99973201920 100335943680 =
    ⟨4378515594705970365834,4378515594705970365899⟩ := by
  change logI (100335943680 / 99973201920 : ℚ) = _
  have hp := rationalPoint 102067 101698 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100335943680 / 99973201920 : ℚ) = 102067/101698 by norm_num,
    logI, hp]
  rfl

theorem w1028_exact : logarithmicWidth 99973201920 100698685440 =
    ⟨8741230191210033351848,8741230191210033351915⟩ := by
  change logI (100698685440 / 99973201920 : ℚ) = _
  have hp := rationalPoint 51218 50849 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100698685440 / 99973201920 : ℚ) = 51218/50849 by norm_num,
    logI, hp]
  rfl

theorem w1029_exact : logarithmicWidth 100063887360 100154572800 =
    ⟨1095123569409374087132,1095123569409374087199⟩ := by
  change logI (100154572800 / 100063887360 : ℚ) = _
  have hp := rationalPoint 407530 407161 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100154572800 / 100063887360 : ℚ) = 407530/407161 by norm_num,
    logI, hp]
  rfl

theorem w1030_exact : logarithmicWidth 100123607040 100367892480 =
    ⟨2945991452231065818704,2945991452231065818771⟩ := by
  change logI (100367892480 / 100123607040 : ℚ) = _
  have hp := rationalPoint 204199 203702 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100367892480 / 100123607040 : ℚ) = 204199/203702 by norm_num,
    logI, hp]
  rfl

theorem w1031_exact : logarithmicWidth 100123607040 100612177920 =
    ⟨5884821363256756567416,5884821363256756567483⟩ := by
  change logI (100612177920 / 100123607040 : ℚ) = _
  have hp := rationalPoint 102348 101851 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100612177920 / 100123607040 : ℚ) = 102348/101851 by norm_num,
    logI, hp]
  rfl

theorem w1032_exact : logarithmicWidth 100154572800 100245258240 =
    ⟨1094132433081615408308,1094132433081615408375⟩ := by
  change logI (100245258240 / 100154572800 : ℚ) = _
  have hp := rationalPoint 407899 407530 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100245258240 / 100154572800 : ℚ) = 407899/407530 by norm_num,
    logI, hp]
  rfl

theorem w1033_exact : logarithmicWidth 100154572800 100335943680 =
    ⟨2187275522259717509686,2187275522259717509753⟩ := by
  change logI (100335943680 / 100154572800 : ℚ) = _
  have hp := rationalPoint 204134 203765 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100335943680 / 100154572800 : ℚ) = 204134/203765 by norm_num,
    logI, hp]
  rfl

theorem w1034_exact : logarithmicWidth 100245258240 100335943680 =
    ⟨1093143089178102101372,1093143089178102101439⟩ := by
  change logI (100335943680 / 100245258240 : ℚ) = _
  have hp := rationalPoint 408268 407899 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100335943680 / 100245258240 : ℚ) = 408268/407899 by norm_num,
    logI, hp]
  rfl

theorem w1035_exact : logarithmicWidth 100335943680 100426629120 =
    ⟨1092155532840951841780,1092155532840951841845⟩ := by
  change logI (100426629120 / 100335943680 : ℚ) = _
  have hp := rationalPoint 408637 408268 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100426629120 / 100335943680 : ℚ) = 408637/408268 by norm_num,
    logI, hp]
  rfl

theorem w1036_exact : logarithmicWidth 100335943680 100517314560 =
    ⟨2183325292070772942436,2183325292070772942503⟩ := by
  change logI (100517314560 / 100335943680 : ℚ) = _
  have hp := rationalPoint 204503 204134 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100517314560 / 100335943680 : ℚ) = 204503/204134 by norm_num,
    logI, hp]
  rfl

theorem w1037_exact : logarithmicWidth 100335943680 100698685440 =
    ⟨4362714596504062986012,4362714596504062986077⟩ := by
  change logI (100698685440 / 100335943680 : ℚ) = _
  have hp := rationalPoint 102436 102067 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100698685440 / 100335943680 : ℚ) = 102436/102067 by norm_num,
    logI, hp]
  rfl

theorem w1038_exact : logarithmicWidth 100367892480 100612177920 =
    ⟨2938829911025690748706,2938829911025690748773⟩ := by
  change logI (100612177920 / 100367892480 : ℚ) = _
  have hp := rationalPoint 204696 204199 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100612177920 / 100367892480 : ℚ) = 204696/204199 by norm_num,
    logI, hp]
  rfl

theorem w1039_exact : logarithmicWidth 100426629120 100517314560 =
    ⟨1091169759229821100654,1091169759229821100719⟩ := by
  change logI (100517314560 / 100426629120 : ℚ) = _
  have hp := rationalPoint 409006 408637 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100517314560 / 100426629120 : ℚ) = 409006/408637 by norm_num,
    logI, hp]
  rfl

theorem w1040_exact : logarithmicWidth 100517314560 100608000000 =
    ⟨1090185763521826064014,1090185763521826064079⟩ := by
  change logI (100608000000 / 100517314560 : ℚ) = _
  have hp := rationalPoint 409375 409006 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100608000000 / 100517314560 : ℚ) = 409375/409006 by norm_num,
    logI, hp]
  rfl

theorem w1041_exact : logarithmicWidth 100517314560 100698685440 =
    ⟨2179389304433290043568,2179389304433290043635⟩ := by
  change logI (100698685440 / 100517314560 : ℚ) = _
  have hp := rationalPoint 204872 204503 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100698685440 / 100517314560 : ℚ) = 204872/204503 by norm_num,
    logI, hp]
  rfl

theorem w1042_exact : logarithmicWidth 100608000000 100698685440 =
    ⟨1089203540911463979550,1089203540911463979617⟩ := by
  change logI (100698685440 / 100608000000 : ℚ) = _
  have hp := rationalPoint 409744 409375 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100698685440 / 100608000000 : ℚ) = 409744/409375 by norm_num,
    logI, hp]
  rfl

theorem w1043_exact : logarithmicWidth 100612177920 100856463360 =
    ⟨2931703104016400268662,2931703104016400268727⟩ := by
  change logI (100856463360 / 100612177920 : ℚ) = _
  have hp := rationalPoint 205193 204696 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100856463360 / 100612177920 : ℚ) = 205193/204696 by norm_num,
    logI, hp]
  rfl

theorem w1044_exact : logarithmicWidth 100612177920 101100748800 =
    ⟨5856313883134267384236,5856313883134267384301⟩ := by
  change logI (101100748800 / 100612177920 : ℚ) = _
  have hp := rationalPoint 102845 102348 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101100748800 / 100612177920 : ℚ) = 102845/102348 by norm_num,
    logI, hp]
  rfl

theorem w1045_exact : logarithmicWidth 100612177920 101589319680 =
    ⟨11684395149262370953790,11684395149262370953857⟩ := by
  change logI (101589319680 / 100612177920 : ℚ) = _
  have hp := rationalPoint 51671 51174 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101589319680 / 100612177920 : ℚ) = 51671/51174 by norm_num,
    logI, hp]
  rfl

theorem w1046_exact : logarithmicWidth 100612177920 102566461440 =
    ⟨23256939577558669729416,23256939577558669729481⟩ := by
  change logI (102566461440 / 100612177920 : ℚ) = _
  have hp := rationalPoint 26084 25587 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102566461440 / 100612177920 : ℚ) = 26084/25587 by norm_num,
    logI, hp]
  rfl

theorem w1047_exact : logarithmicWidth 100698685440 100789370880 =
    ⟨1088223086610534928146,1088223086610534928213⟩ := by
  change logI (100789370880 / 100698685440 : ℚ) = _
  have hp := rationalPoint 410113 409744 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100789370880 / 100698685440 : ℚ) = 410113/409744 by norm_num,
    logI, hp]
  rfl

theorem w1048_exact : logarithmicWidth 100698685440 100880056320 =
    ⟨2175467482458598945730,2175467482458598945795⟩ := by
  change logI (100880056320 / 100698685440 : ℚ) = _
  have hp := rationalPoint 205241 204872 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100880056320 / 100698685440 : ℚ) = 205241/204872 by norm_num,
    logI, hp]
  rfl

theorem w1049_exact : logarithmicWidth 100698685440 101061427200 =
    ⟨4347027232269081221512,4347027232269081221577⟩ := by
  change logI (101061427200 / 100698685440 : ℚ) = _
  have hp := rationalPoint 102805 102436 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101061427200 / 100698685440 : ℚ) = 102805/102436 by norm_num,
    logI, hp]
  rfl

theorem w1050_exact : logarithmicWidth 100698685440 101424168960 =
    ⟨8678479512851004568566,8678479512851004568633⟩ := by
  change logI (101424168960 / 100698685440 : ℚ) = _
  have hp := rationalPoint 51587 51218 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101424168960 / 100698685440 : ℚ) = 51587/51218 by norm_num,
    logI, hp]
  rfl

theorem w1051_exact : logarithmicWidth 100789370880 100880056320 =
    ⟨1087244395848064017576,1087244395848064017641⟩ := by
  change logI (100880056320 / 100789370880 : ℚ) = _
  have hp := rationalPoint 410482 410113 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100880056320 / 100789370880 : ℚ) = 410482/410113 by norm_num,
    logI, hp]
  rfl

theorem w1052_exact : logarithmicWidth 100856463360 101100748800 =
    ⟨2924610779117867115570,2924610779117867115635⟩ := by
  change logI (101100748800 / 100856463360 : ℚ) = _
  have hp := rationalPoint 205690 205193 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101100748800 / 100856463360 : ℚ) = 205690/205193 by norm_num,
    logI, hp]
  rfl

theorem w1053_exact : logarithmicWidth 100880056320 100970741760 =
    ⟨1086267463870223995636,1086267463870223995703⟩ := by
  change logI (100970741760 / 100880056320 : ℚ) = _
  have hp := rationalPoint 410851 410482 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (100970741760 / 100880056320 : ℚ) = 410851/410482 by norm_num,
    logI, hp]
  rfl

theorem w1054_exact : logarithmicWidth 100880056320 101061427200 =
    ⟨2171559749810482275780,2171559749810482275845⟩ := by
  change logI (101061427200 / 100880056320 : ℚ) = _
  have hp := rationalPoint 205610 205241 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101061427200 / 100880056320 : ℚ) = 205610/205241 by norm_num,
    logI, hp]
  rfl

theorem w1055_exact : logarithmicWidth 100970741760 101061427200 =
    ⟨1085292285940258280140,1085292285940258280207⟩ := by
  change logI (101061427200 / 100970741760 : ℚ) = _
  have hp := rationalPoint 411220 410851 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101061427200 / 100970741760 : ℚ) = 411220/410851 by norm_num,
    logI, hp]
  rfl

#print axioms w0928_exact
#print axioms w0929_exact
#print axioms w0930_exact
#print axioms w0931_exact
#print axioms w0932_exact
#print axioms w0933_exact
#print axioms w0934_exact
#print axioms w0935_exact
#print axioms w0936_exact
#print axioms w0937_exact
#print axioms w0938_exact
#print axioms w0939_exact
#print axioms w0940_exact
#print axioms w0941_exact
#print axioms w0942_exact
#print axioms w0943_exact
#print axioms w0944_exact
#print axioms w0945_exact
#print axioms w0946_exact
#print axioms w0947_exact
#print axioms w0948_exact
#print axioms w0949_exact
#print axioms w0950_exact
#print axioms w0951_exact
#print axioms w0952_exact
#print axioms w0953_exact
#print axioms w0954_exact
#print axioms w0955_exact
#print axioms w0956_exact
#print axioms w0957_exact
#print axioms w0958_exact
#print axioms w0959_exact
#print axioms w0960_exact
#print axioms w0961_exact
#print axioms w0962_exact
#print axioms w0963_exact
#print axioms w0964_exact
#print axioms w0965_exact
#print axioms w0966_exact
#print axioms w0967_exact
#print axioms w0968_exact
#print axioms w0969_exact
#print axioms w0970_exact
#print axioms w0971_exact
#print axioms w0972_exact
#print axioms w0973_exact
#print axioms w0974_exact
#print axioms w0975_exact
#print axioms w0976_exact
#print axioms w0977_exact
#print axioms w0978_exact
#print axioms w0979_exact
#print axioms w0980_exact
#print axioms w0981_exact
#print axioms w0982_exact
#print axioms w0983_exact
#print axioms w0984_exact
#print axioms w0985_exact
#print axioms w0986_exact
#print axioms w0987_exact
#print axioms w0988_exact
#print axioms w0989_exact
#print axioms w0990_exact
#print axioms w0991_exact
#print axioms w0992_exact
#print axioms w0993_exact
#print axioms w0994_exact
#print axioms w0995_exact
#print axioms w0996_exact
#print axioms w0997_exact
#print axioms w0998_exact
#print axioms w0999_exact
#print axioms w1000_exact
#print axioms w1001_exact
#print axioms w1002_exact
#print axioms w1003_exact
#print axioms w1004_exact
#print axioms w1005_exact
#print axioms w1006_exact
#print axioms w1007_exact
#print axioms w1008_exact
#print axioms w1009_exact
#print axioms w1010_exact
#print axioms w1011_exact
#print axioms w1012_exact
#print axioms w1013_exact
#print axioms w1014_exact
#print axioms w1015_exact
#print axioms w1016_exact
#print axioms w1017_exact
#print axioms w1018_exact
#print axioms w1019_exact
#print axioms w1020_exact
#print axioms w1021_exact
#print axioms w1022_exact
#print axioms w1023_exact
#print axioms w1024_exact
#print axioms w1025_exact
#print axioms w1026_exact
#print axioms w1027_exact
#print axioms w1028_exact
#print axioms w1029_exact
#print axioms w1030_exact
#print axioms w1031_exact
#print axioms w1032_exact
#print axioms w1033_exact
#print axioms w1034_exact
#print axioms w1035_exact
#print axioms w1036_exact
#print axioms w1037_exact
#print axioms w1038_exact
#print axioms w1039_exact
#print axioms w1040_exact
#print axioms w1041_exact
#print axioms w1042_exact
#print axioms w1043_exact
#print axioms w1044_exact
#print axioms w1045_exact
#print axioms w1046_exact
#print axioms w1047_exact
#print axioms w1048_exact
#print axioms w1049_exact
#print axioms w1050_exact
#print axioms w1051_exact
#print axioms w1052_exact
#print axioms w1053_exact
#print axioms w1054_exact
#print axioms w1055_exact

end ImbalancedChen.P2OriginalCompactQ80LogWidths0928To1055

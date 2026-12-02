import ImbalancedChen.P5OriginalLowerGainThirdCertificate
import ImbalancedChen.P5OriginalLowerGainThirdBlock00

/-! Two original history grid boxes with their constant-core slabs clipped
at `36863 / 16384` so their numerator queries use only checked Block00. -/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope.LowerGainThreeCertificate.Block00Prefix

open P2OriginalLowerCompactStartCapConstructor (CompactStart)

private noncomputable def page000 : Page block00Reader 36864 where
  groups := [
    { bin := (128, 123), rows := [
      { row := { xl := 32/225, xr := 41/288, yl := 11/80, yr := 31/225, l := 214528/1658835, r := 11/80, a := 257/450, b := 0, diagonal := false, mask := some {0} }, credit := 467718697769577176884165859067749821523774 },
      { row := { xl := 32/225, xr := 57/400, yl := 247/1800, yr := 11/80, l := 1073152/8294175, r := 247/1800, a := 257/450, b := 0, diagonal := false, mask := some {0} }, credit := 886483567675586312052212429823046052281698 },
      { row := { xl := 32/225, xr := 257/1800, yl := 41/300, yr := 247/1800, l := 1073152/8294175, r := 41/300, a := 257/450, b := 0, diagonal := false, mask := some {0} }, credit := 3159443882505301967400317268500140577272287 },
      { row := { xl := 41/288, xr := 2051/14400, yl := 991/7200, yr := 31/225, l := 214528/1658835, r := 991/7200, a := 329/576, b := 0, diagonal := false, mask := some {0} }, credit := 121272500632138615974410525606385258837659 },
      { row := { xl := 41/288, xr := 57/400, yl := 11/80, yr := 991/7200, l := 357632/2764725, r := 11/80, a := 329/576, b := 0, diagonal := false, mask := some {0} }, credit := 236271218592301085382990844614904607539780 },
      { row := { xl := 2051/14400, xr := 57/400, yl := 991/7200, yr := 661/4800, l := 1072768/8294175, r := 991/7200, a := 16451/28800, b := 0, diagonal := false, mask := some {0} }, credit := 60943954335879692856928692056079361016370 },
      { row := { xl := 57/400, xr := 2053/14400, yl := 991/7200, yr := 661/4800, l := 214528/1658835, r := 991/7200, a := 457/800, b := 0, diagonal := false, mask := some {0} }, credit := 61207002476961522677949607608834251832452 },
      { row := { xl := 57/400, xr := 1027/7200, yl := 11/80, yr := 991/7200, l := 214528/1658835, r := 11/80, a := 457/800, b := 0, diagonal := false, mask := some {0} }, credit := 238341920559039368211132185584386604688828 },
      { row := { xl := 57/400, xr := 257/1800, yl := 247/1800, yr := 11/80, l := 214528/1658835, r := 247/1800, a := 457/800, b := 0, diagonal := false, mask := some {0} }, credit := 902513065860966733608776601992624135407224 },
      { row := { xl := 2053/14400, xr := 1027/7200, yl := 991/7200, yr := 661/4800, l := 119168/921575, r := 991/7200, a := 16453/28800, b := 0, diagonal := false, mask := some {0} }, credit := 61470690468320835945777875860746762821828 },
      { row := { xl := 1027/7200, xr := 257/1800, yl := 11/80, yr := 991/7200, l := 1072384/8294175, r := 11/80, a := 8227/14400, b := 0, diagonal := false, mask := some {0} }, credit := 240422753985758224538829060345701648574534 },
      { row := { xl := 257/1800, xr := 2057/14400, yl := 11/80, yr := 991/7200, l := 1072384/8294175, r := 11/80, a := 2057/3600, b := 0, diagonal := false, mask := some {0} }, credit := 121337079500161026540756553369061331129444 },
      { row := { xl := 257/1800, xr := 103/720, yl := 247/1800, yr := 11/80, l := 357376/2764725, r := 247/1800, a := 2057/3600, b := 0, diagonal := false, mask := some {0} }, credit := 918703228368876710822728011858239889518215 },
      { row := { xl := 257/1800, xr := 43/300, yl := 41/300, yr := 247/1800, l := 357376/2764725, r := 41/300, a := 2057/3600, b := 0, diagonal := false, mask := some {0} }, credit := 3280459016362660810384414717919612150363615 },
      { row := { xl := 2057/14400, xr := 343/2400, yl := 11/80, yr := 1981/14400, l := 119168/921575, r := 11/80, a := 16457/28800, b := 0, diagonal := false, mask := some {0} }, credit := 60969428632745773017303215379939788094788 },
      { row := { xl := 343/2400, xr := 2059/14400, yl := 11/80, yr := 1981/14400, l := 1072384/8294175, r := 11/80, a := 2743/4800, b := 0, diagonal := false, mask := some {0} }, credit := 61232339321226730368459564440055024517277 },
      { row := { xl := 2059/14400, xr := 103/720, yl := 11/80, yr := 1981/14400, l := 1072256/8294175, r := 11/80, a := 16459/28800, b := 0, diagonal := false, mask := some {0} }, credit := 61495887079264669563190265538708412000648 },
      { row := { xl := 103/720, xr := 1031/7200, yl := 247/1800, yr := 11/80, l := 357376/2764725, r := 247/1800, a := 823/1440, b := 0, diagonal := false, mask := some {0} }, credit := 468072628753523062154821901152283358522878 },
      { row := { xl := 1031/7200, xr := 2063/14400, yl := 989/7200, yr := 11/80, l := 357376/2764725, r := 989/7200, a := 8231/14400, b := 0, diagonal := false, mask := some {0} }, credit := 121359821241080683033103326928796347635137 },
      { row := { xl := 1031/7200, xr := 43/300, yl := 247/1800, yr := 989/7200, l := 1072384/8294175, r := 247/1800, a := 8231/14400, b := 0, diagonal := false, mask := some {0} }, credit := 236339177579256071635813495907127949098153 },
      { row := { xl := 2063/14400, xr := 43/300, yl := 989/7200, yr := 1979/14400, l := 1072256/8294175, r := 989/7200, a := 16463/28800, b := 0, diagonal := false, mask := some {0} }, credit := 60973986066949273378726984356395309318576 }
    ] }
  ]
  checked := by decide +kernel
  subtotal := 11827031847767576346432808987910818641995165
  subtotal_eq := by decide +kernel

private noncomputable def page001 : Page block00Reader 36864 where
  groups := [
    { bin := (131, 122), rows := [
      { row := { xl := 131/900, xr := 1049/7200, yl := 491/3600, yr := 41/300, l := 356864/2764725, r := 491/3600, a := 1031/1800, b := 0, diagonal := false, mask := some {0} }, credit := 465117078205648639874994533585503727447478 },
      { row := { xl := 131/900, xr := 7/48, yl := 49/360, yr := 491/3600, l := 1071104/8294175, r := 49/360, a := 1031/1800, b := 0, diagonal := false, mask := some {0} }, credit := 877876078720046543469725843756137388159073 },
      { row := { xl := 131/900, xr := 263/1800, yl := 61/450, yr := 49/360, l := 1071104/8294175, r := 61/450, a := 1031/1800, b := 0, diagonal := false, mask := some {0} }, credit := 3111493459214626023413729668498248701948751 },
      { row := { xl := 1049/7200, xr := 2099/14400, yl := 983/7200, yr := 41/300, l := 356864/2764725, r := 983/7200, a := 8249/14400, b := 0, diagonal := false, mask := some {0} }, credit := 120617465424918574383449316766515762278896 },
      { row := { xl := 1049/7200, xr := 7/48, yl := 491/3600, yr := 983/7200, l := 1070848/8294175, r := 491/3600, a := 8249/14400, b := 0, diagonal := false, mask := some {0} }, credit := 234534541282021848358362085372472248061504 },
      { row := { xl := 2099/14400, xr := 7/48, yl := 983/7200, yr := 1967/14400, l := 214144/1658835, r := 983/7200, a := 16499/28800, b := 0, diagonal := false, mask := some {0} }, credit := 60561941486818978819809647867726453428513 },
      { row := { xl := 7/48, xr := 2101/14400, yl := 983/7200, yr := 1967/14400, l := 356864/2764725, r := 983/7200, a := 55/96, b := 0, diagonal := false, mask := some {0} }, credit := 60823849009474801038420734643819677031527 },
      { row := { xl := 7/48, xr := 1051/7200, yl := 491/3600, yr := 983/7200, l := 356864/2764725, r := 491/3600, a := 55/96, b := 0, diagonal := false, mask := some {0} }, credit := 236595813555687303279682076758803106489138 },
      { row := { xl := 7/48, xr := 263/1800, yl := 49/360, yr := 491/3600, l := 356864/2764725, r := 49/360, a := 55/96, b := 0, diagonal := false, mask := some {0} }, credit := 893825250273677988961421230581023174086691 },
      { row := { xl := 2101/14400, xr := 1051/7200, yl := 983/7200, yr := 1967/14400, l := 1070464/8294175, r := 983/7200, a := 16501/28800, b := 0, diagonal := false, mask := some {0} }, credit := 61086399439443533444764501458636309439260 },
      { row := { xl := 1051/7200, xr := 263/1800, yl := 491/3600, yr := 983/7200, l := 1070336/8294175, r := 491/3600, a := 8251/14400, b := 0, diagonal := false, mask := some {0} }, credit := 238667299262684424627218723007641943425038 },
      { row := { xl := 263/1800, xr := 421/2880, yl := 491/3600, yr := 983/7200, l := 1070336/8294175, r := 491/3600, a := 2063/3600, b := 0, diagonal := false, mask := some {0} }, credit := 120347157043381329643548493231839703904627 },
      { row := { xl := 263/1800, xr := 527/3600, yl := 49/360, yr := 491/3600, l := 214016/1658835, r := 49/360, a := 2063/3600, b := 0, diagonal := false, mask := some {0} }, credit := 909936755381671666956571063174632866839979 },
      { row := { xl := 263/1800, xr := 11/75, yl := 61/450, yr := 49/360, l := 214016/1658835, r := 61/450, a := 2063/3600, b := 0, diagonal := false, mask := some {0} }, credit := 3231804865755614378788338680612119313507814 },
      { row := { xl := 421/2880, xr := 117/800, yl := 491/3600, yr := 131/960, l := 1070464/8294175, r := 491/3600, a := 3301/5760, b := 0, diagonal := false, mask := some {0} }, credit := 60419975230037373757805357473822891388076 },
      { row := { xl := 117/800, xr := 2107/14400, yl := 491/3600, yr := 131/960, l := 1070336/8294175, r := 491/3600, a := 917/1600, b := 0, diagonal := false, mask := some {0} }, credit := 60681732441014330581537682884549119075100 },
      { row := { xl := 2107/14400, xr := 527/3600, yl := 491/3600, yr := 131/960, l := 118912/921575, r := 491/3600, a := 16507/28800, b := 0, diagonal := false, mask := some {0} }, credit := 60944133273397379332516426821052528281694 },
      { row := { xl := 527/3600, xr := 211/1440, yl := 49/360, yr := 491/3600, l := 214016/1658835, r := 49/360, a := 4127/7200, b := 0, diagonal := false, mask := some {0} }, credit := 462791567997899006051517134517981633979302 },
      { row := { xl := 211/1440, xr := 2111/14400, yl := 109/800, yr := 491/3600, l := 214016/1658835, r := 109/800, a := 1651/2880, b := 0, diagonal := false, mask := some {0} }, credit := 120034919243823105583057176438769970078992 },
      { row := { xl := 211/1440, xr := 11/75, yl := 49/360, yr := 109/800, l := 1070336/8294175, r := 49/360, a := 1651/2880, b := 0, diagonal := false, mask := some {0} }, credit := 233262821559530076479533608740846619344975 },
      { row := { xl := 2111/14400, xr := 11/75, yl := 109/800, yr := 1963/14400, l := 118912/921575, r := 109/800, a := 16511/28800, b := 0, diagonal := false, mask := some {0} }, credit := 60257043192558475964710907912529031653792 }
    ] }
  ]
  checked := by decide +kernel
  subtotal := 11681680146993975782810714894104672169850220
  subtotal_eq := by decide +kernel

private noncomputable def pages : List (Page block00Reader 36864) :=
  [page000, page001]

theorem lowerGainFullThreeIntegral_second_block00_pages_credit (S : CompactStart)
    (hstart : S.start = .second) :
    (23508711994761552129243523882015490811845385 : ℝ) / 2 ^ 160 ≤ lowerGainFullThreeIntegral S := by
  have hkeys : ((pages.map Page.groups).flatten.map Group.key).SortedLT := by decide +kernel
  have htotal : (pages.map Page.subtotal).sum = 23508711994761552129243523882015490811845385 := by decide +kernel
  have h := lower_bound_of_pages S hstart
    (fun _ hi => block00Reader_eq_original hi) pages hkeys
  rwa [htotal] at h

end ImbalancedChen.P5OriginalRestoreThirdEnvelope.LowerGainThreeCertificate.Block00Prefix

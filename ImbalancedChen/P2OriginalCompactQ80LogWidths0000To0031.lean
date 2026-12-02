import ImbalancedChen.P2OriginalCompactQ80Arithmetic
import Mathlib.Tactic.NormNum

/-!
Finite F031 log32 candidate: the first 32 stable width IDs from all positive
leaves of the immutable full-2000000 terminal export. IDs sort the 2366 unique
(lo, hi) integer coordinate inputs lexicographically, starting at zero.
Canonical input-map SHA256: 4e91b1970e40f689f2ec3a84f2d6165c79bd0c3b5924354fd566f7745cba634e.
These declarations target exact source logarithmicWidth values only.
No leaf enclosure, full-forest coverage, or compact integral endpoint is asserted.
-/
namespace ImbalancedChen.P2OriginalCompactQ80LogWidths0000To0031

open P2OriginalCompactQ80EncloserSourceOnly
open Certificates.P2HistoricQ80DefectLookup

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem rationalPoint (a b : ℤ) (hb : 0 < b)
    (hc : Nat.Coprime a.natAbs b.natAbs) :
    I80.point ((a : ℚ)/b) = ⟨a*scale/b,up (a*scale) b⟩ := by
  rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,
    Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc]

theorem w0000_exact : logarithmicWidth 8053063680 45361397760 =
    ⟨2089759899026304610673410,2089759899026304610673605⟩ := by
  change logI (45361397760 / 8053063680 : ℚ) = _
  have hp := rationalPoint 721 128 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (45361397760 / 8053063680 : ℚ) = 721/128 by norm_num,
    logI, hp]
  rfl

theorem w0001_exact : logarithmicWidth 8053063680 82669731840 =
    ⟨2815347579215231328089794,2815347579215231328090054⟩ := by
  change logI (82669731840 / 8053063680 : ℚ) = _
  have hp := rationalPoint 657 64 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (82669731840 / 8053063680 : ℚ) = 657/64 by norm_num,
    logI, hp]
  rfl

theorem w0002_exact : logarithmicWidth 16106127360 24929894400 =
    ⟨528140860752973478059932,528140860752973478059997⟩ := by
  change logI (24929894400 / 16106127360 : ℚ) = _
  have hp := rationalPoint 1585 1024 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (24929894400 / 16106127360 : ℚ) = 1585/1024 by norm_num,
    logI, hp]
  rfl

theorem w0003_exact : logarithmicWidth 16106127360 33753661440 =
    ⟨894471057907874945939488,894471057907874945939618⟩ := by
  change logI (33753661440 / 16106127360 : ℚ) = _
  have hp := rationalPoint 1073 512 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (33753661440 / 16106127360 : ℚ) = 1073/512 by norm_num,
    logI, hp]
  rfl

theorem w0004_exact : logarithmicWidth 20518010880 24929894400 =
    ⟨235455931605399160349440,235455931605399160349505⟩ := by
  change logI (24929894400 / 20518010880 : ℚ) = _
  have hp := rationalPoint 3170 2609 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (24929894400 / 20518010880 : ℚ) = 3170/2609 by norm_num,
    logI, hp]
  rfl

theorem w0005_exact : logarithmicWidth 24929894400 29341777920 =
    ⟨196988062675835173623242,196988062675835173623307⟩ := by
  change logI (29341777920 / 24929894400 : ℚ) = _
  have hp := rationalPoint 3731 3170 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (29341777920 / 24929894400 : ℚ) = 3731/3170 by norm_num,
    logI, hp]
  rfl

theorem w0006_exact : logarithmicWidth 24929894400 33753661440 =
    ⟨366330197154901467879552,366330197154901467879617⟩ := by
  change logI (33753661440 / 24929894400 : ℚ) = _
  have hp := rationalPoint 2146 1585 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (33753661440 / 24929894400 : ℚ) = 2146/1585 by norm_num,
    logI, hp]
  rfl

theorem w0007_exact : logarithmicWidth 27135836160 29341777920 =
    ⟨94486191980824430814324,94486191980824430814389⟩ := by
  change logI (29341777920 / 27135836160 : ℚ) = _
  have hp := rationalPoint 7462 6901 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (29341777920 / 27135836160 : ℚ) = 7462/6901 by norm_num,
    logI, hp]
  rfl

theorem w0008_exact : logarithmicWidth 29341777920 31547719680 =
    ⟨87633753587165730719736,87633753587165730719801⟩ := by
  change logI (31547719680 / 29341777920 : ℚ) = _
  have hp := rationalPoint 8023 7462 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (31547719680 / 29341777920 : ℚ) = 8023/7462 by norm_num,
    logI, hp]
  rfl

theorem w0009_exact : logarithmicWidth 29341777920 33753661440 =
    ⟨169342134479066294256302,169342134479066294256369⟩ := by
  change logI (33753661440 / 29341777920 : ℚ) = _
  have hp := rationalPoint 4292 3731 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (33753661440 / 29341777920 : ℚ) = 4292/3731 by norm_num,
    logI, hp]
  rfl

theorem w0010_exact : logarithmicWidth 31547719680 33753661440 =
    ⟨81708380891900563536560,81708380891900563536627⟩ := by
  change logI (33753661440 / 31547719680 : ℚ) = _
  have hp := rationalPoint 8584 8023 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (33753661440 / 31547719680 : ℚ) = 8584/8023 by norm_num,
    logI, hp]
  rfl

theorem w0011_exact : logarithmicWidth 32212254720 34166538240 =
    ⟨71205476368851797668514,71205476368851797668579⟩ := by
  change logI (34166538240 / 32212254720 : ℚ) = _
  have hp := rationalPoint 8689 8192 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (34166538240 / 32212254720 : ℚ) = 8689/8192 by norm_num,
    logI, hp]
  rfl

theorem w0012_exact : logarithmicWidth 32212254720 36120821760 =
    ⟨138449228461708043117172,138449228461708043117237⟩ := by
  change logI (36120821760 / 32212254720 : ℚ) = _
  have hp := rationalPoint 4593 4096 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (36120821760 / 32212254720 : ℚ) = 4593/4096 by norm_num,
    logI, hp]
  rfl

theorem w0013_exact : logarithmicWidth 32212254720 40029388800 =
    ⟨262659616930149562804990,262659616930149562805055⟩ := by
  change logI (40029388800 / 32212254720 : ℚ) = _
  have hp := rationalPoint 2545 2048 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (40029388800 / 32212254720 : ℚ) = 2545/2048 by norm_num,
    logI, hp]
  rfl

theorem w0014_exact : logarithmicWidth 33753661440 38165544960 =
    ⟨148509580362960910692390,148509580362960910692455⟩ := by
  change logI (38165544960 / 33753661440 : ℚ) = _
  have hp := rationalPoint 4853 4292 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (38165544960 / 33753661440 : ℚ) = 4853/4292 by norm_num,
    logI, hp]
  rfl

theorem w0015_exact : logarithmicWidth 33753661440 42577428480 =
    ⟨280755330697223757401488,280755330697223757401555⟩ := by
  change logI (42577428480 / 33753661440 : ℚ) = _
  have hp := rationalPoint 2707 2146 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (42577428480 / 33753661440 : ℚ) = 2707/2146 by norm_num,
    logI, hp]
  rfl

theorem w0016_exact : logarithmicWidth 33753661440 51401195520 =
    ⟨508440993909644222508158,508440993909644222508223⟩ := by
  change logI (51401195520 / 33753661440 : ℚ) = _
  have hp := rationalPoint 1634 1073 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (51401195520 / 33753661440 : ℚ) = 1634/1073 by norm_num,
    logI, hp]
  rfl

theorem w0017_exact : logarithmicWidth 34166538240 36120821760 =
    ⟨67243752092856245448652,67243752092856245448719⟩ := by
  change logI (36120821760 / 34166538240 : ℚ) = _
  have hp := rationalPoint 9186 8689 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (36120821760 / 34166538240 : ℚ) = 9186/8689 by norm_num,
    logI, hp]
  rfl

theorem w0018_exact : logarithmicWidth 36120821760 37097963520 =
    ⟨32269370119356810047864,32269370119356810047929⟩ := by
  change logI (37097963520 / 36120821760 : ℚ) = _
  have hp := rationalPoint 18869 18372 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (37097963520 / 36120821760 : ℚ) = 18869/18372 by norm_num,
    logI, hp]
  rfl

theorem w0019_exact : logarithmicWidth 36120821760 38075105280 =
    ⟨63699733681094350636146,63699733681094350636211⟩ := by
  change logI (38075105280 / 36120821760 : ℚ) = _
  have hp := rationalPoint 9683 9186 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (38075105280 / 36120821760 : ℚ) = 9683/9186 by norm_num,
    logI, hp]
  rfl

theorem w0020_exact : logarithmicWidth 36120821760 40029388800 =
    ⟨124210388468441519687814,124210388468441519687879⟩ := by
  change logI (40029388800 / 36120821760 : ℚ) = _
  have hp := rationalPoint 5090 4593 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (40029388800 / 36120821760 : ℚ) = 5090/4593 by norm_num,
    logI, hp]
  rfl

theorem w0021_exact : logarithmicWidth 37097963520 38075105280 =
    ⟨31430363561737540588274,31430363561737540588341⟩ := by
  change logI (38075105280 / 37097963520 : ℚ) = _
  have hp := rationalPoint 19366 18869 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (38075105280 / 37097963520 : ℚ) = 19366/18869 by norm_num,
    logI, hp]
  rfl

theorem w0022_exact : logarithmicWidth 38075105280 39052247040 =
    ⟨30633882173894545160602,30633882173894545160669⟩ := by
  change logI (39052247040 / 38075105280 : ℚ) = _
  have hp := rationalPoint 19863 19366 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (39052247040 / 38075105280 : ℚ) = 19863/19366 by norm_num,
    logI, hp]
  rfl

theorem w0023_exact : logarithmicWidth 38075105280 40029388800 =
    ⟨60510654787347169051660,60510654787347169051727⟩ := by
  change logI (40029388800 / 38075105280 : ℚ) = _
  have hp := rationalPoint 10180 9683 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (40029388800 / 38075105280 : ℚ) = 10180/9683 by norm_num,
    logI, hp]
  rfl

theorem w0024_exact : logarithmicWidth 38165544960 42577428480 =
    ⟨132245750334262846709088,132245750334262846709155⟩ := by
  change logI (42577428480 / 38165544960 : ℚ) = _
  have hp := rationalPoint 5414 4853 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (42577428480 / 38165544960 : ℚ) = 5414/4853 by norm_num,
    logI, hp]
  rfl

theorem w0025_exact : logarithmicWidth 39052247040 40029388800 =
    ⟨29876772613452623891054,29876772613452623891119⟩ := by
  change logI (40029388800 / 39052247040 : ℚ) = _
  have hp := rationalPoint 20360 19863 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (40029388800 / 39052247040 : ℚ) = 20360/19863 by norm_num,
    logI, hp]
  rfl

theorem w0026_exact : logarithmicWidth 40029388800 41006530560 =
    ⟨29156185802928131752892,29156185802928131752959⟩ := by
  change logI (41006530560 / 40029388800 : ℚ) = _
  have hp := rationalPoint 20857 20360 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (41006530560 / 40029388800 : ℚ) = 20857/20360 by norm_num,
    logI, hp]
  rfl

theorem w0027_exact : logarithmicWidth 40029388800 41983672320 =
    ⟨57625726897380434448644,57625726897380434448711⟩ := by
  change logI (41983672320 / 40029388800 : ℚ) = _
  have hp := rationalPoint 10677 10180 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (41983672320 / 40029388800 : ℚ) = 10677/10180 by norm_num,
    logI, hp]
  rfl

theorem w0028_exact : logarithmicWidth 40029388800 43937955840 =
    ⟨112629138667835840948394,112629138667835840948461⟩ := by
  change logI (43937955840 / 40029388800 : ℚ) = _
  have hp := rationalPoint 5587 5090 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (43937955840 / 40029388800 : ℚ) = 5587/5090 by norm_num,
    logI, hp]
  rfl

theorem w0029_exact : logarithmicWidth 40029388800 47846522880 =
    ⟨215653680861843741055402,215653680861843741055467⟩ := by
  change logI (47846522880 / 40029388800 : ℚ) = _
  have hp := rationalPoint 3042 2545 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (47846522880 / 40029388800 : ℚ) = 3042/2545 by norm_num,
    logI, hp]
  rfl

theorem w0030_exact : logarithmicWidth 41006530560 41983672320 =
    ⟨28469541094452302695748,28469541094452302695815⟩ := by
  change logI (41983672320 / 41006530560 : ℚ) = _
  have hp := rationalPoint 21354 20857 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (41983672320 / 41006530560 : ℚ) = 21354/20857 by norm_num,
    logI, hp]
  rfl

theorem w0031_exact : logarithmicWidth 41983672320 42960814080 =
    ⟨27814495382825677566786,27814495382825677566851⟩ := by
  change logI (42960814080 / 41983672320 : ℚ) = _
  have hp := rationalPoint 21851 21354 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (42960814080 / 41983672320 : ℚ) = 21851/21354 by norm_num,
    logI, hp]
  rfl

#print axioms w0000_exact
#print axioms w0001_exact
#print axioms w0002_exact
#print axioms w0003_exact
#print axioms w0004_exact
#print axioms w0005_exact
#print axioms w0006_exact
#print axioms w0007_exact
#print axioms w0008_exact
#print axioms w0009_exact
#print axioms w0010_exact
#print axioms w0011_exact
#print axioms w0012_exact
#print axioms w0013_exact
#print axioms w0014_exact
#print axioms w0015_exact
#print axioms w0016_exact
#print axioms w0017_exact
#print axioms w0018_exact
#print axioms w0019_exact
#print axioms w0020_exact
#print axioms w0021_exact
#print axioms w0022_exact
#print axioms w0023_exact
#print axioms w0024_exact
#print axioms w0025_exact
#print axioms w0026_exact
#print axioms w0027_exact
#print axioms w0028_exact
#print axioms w0029_exact
#print axioms w0030_exact
#print axioms w0031_exact

end ImbalancedChen.P2OriginalCompactQ80LogWidths0000To0031

import ImbalancedChen.P1OriginalFourthDenseHullAdmission
import ImbalancedChen.P1OriginalFourthGapCheck

/-!
The checked same-mask hulls used by rows 876000 through 878999 of
original fourth manifest segment 58.
-/
namespace ImbalancedChen.P1OriginalFourthManifest58HullSlice

open P1OriginalFourthHullBinding (CheckedHull)
open P1OriginalFourthHullGeometry (PositiveOldResidualOn)
open P1OriginalFourthGapCheck (passesGeometryDirect passesGeometryDirect_eq)

private noncomputable def checkedHull (lo hi : Fin 4 → ℕ) (mask : ℕ) (old : Fin 6)
    (h : passesGeometryDirect ⟨lo, hi, mask⟩ = true)
    (hr : PositiveOldResidualOn ⟨lo, hi, mask⟩ old) : CheckedHull :=
  ⟨⟨lo, hi, mask⟩, old, by simpa only [passesGeometryDirect_eq] using h, hr⟩

set_option maxHeartbeats 24000000 in
noncomputable def manifest58Hulls : Array CheckedHull :=
  #[
    checkedHull ![27392, 26368, 14208, 11008] ![27648, 26624, 14336, 11264] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 15360, 11264] ![27648, 26624, 16384, 12288] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 16384, 9216] ![27648, 26624, 17408, 10240] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 16384, 10240] ![27648, 26624, 17408, 11264] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 16384, 11264] ![27648, 26624, 17408, 12288] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 16384, 12288] ![27648, 26624, 17408, 13312] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 17408, 9216] ![27648, 26624, 18432, 10240] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 17408, 10240] ![27648, 26624, 18432, 11264] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 17408, 11264] ![27648, 26624, 18432, 12288] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 17408, 12288] ![27648, 26624, 18432, 13312] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 18432, 9216] ![27648, 26624, 19456, 10240] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 18432, 10240] ![27648, 26624, 19456, 11264] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 18432, 11264] ![27648, 26624, 19456, 12288] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 18432, 12288] ![27648, 26624, 19456, 13312] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 19456, 8192] ![27648, 26624, 20480, 9216] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 19456, 9216] ![27648, 26624, 20480, 10240] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 19456, 10240] ![27648, 26624, 20480, 11264] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 19456, 11264] ![27648, 26624, 20480, 12288] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 19456, 12288] ![27648, 26624, 20480, 13312] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26752, 25600, 15360, 12672] ![27648, 26624, 16384, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 15360, 13312] ![27648, 26624, 16384, 14336] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 16384, 12672] ![27648, 26624, 17408, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 16384, 13312] ![27648, 26624, 17408, 14336] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 16384, 14336] ![27648, 26624, 17408, 15360] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 17408, 12672] ![27648, 26624, 18432, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 17408, 13312] ![27648, 26624, 18432, 14336] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 17408, 14336] ![27648, 26624, 18432, 15360] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 17408, 15360] ![27648, 26624, 18432, 16256] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26752, 25600, 18432, 12672] ![27648, 26624, 19456, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 18432, 13312] ![27648, 26624, 19456, 14336] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 18432, 14336] ![27648, 26624, 19456, 15360] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 18432, 15360] ![27648, 26496, 19456, 16128] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26752, 25600, 19456, 12672] ![27648, 26624, 20480, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 19456, 13312] ![27648, 26624, 20480, 14336] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 19456, 14336] ![27648, 26624, 20480, 15360] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 26368, 16256, 16128] ![27648, 26624, 16384, 16256] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 17408, 15488] ![27648, 26624, 18432, 16384] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 17408, 16384] ![27648, 26624, 18432, 17408] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 26368, 18944, 15232] ![27648, 26624, 19456, 15360] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 18432, 15360] ![27648, 26624, 19456, 16384] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 18432, 16384] ![27648, 26624, 19456, 17408] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 18432, 17408] ![27648, 26624, 19456, 18432] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 26112, 19456, 14976] ![27648, 26624, 20480, 15360] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 19456, 15360] ![27648, 26624, 20480, 16384] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 19456, 16384] ![27648, 26624, 20480, 17408] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 19456, 17408] ![27648, 26624, 20480, 18432] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![26624, 25600, 19456, 18432] ![27648, 26624, 20480, 19456] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 14336, 11776] ![27648, 26624, 14848, 12288] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 14848, 10240] ![27648, 26624, 15360, 10752] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 14848, 10752] ![27648, 26624, 15360, 11264] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 14848, 11264] ![27648, 26624, 15360, 11776] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 14848, 11776] ![27648, 26624, 15360, 12288] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 14848, 12288] ![27648, 26624, 15360, 12800] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 15360, 9728] ![27648, 26624, 15872, 10240] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 15360, 10240] ![27648, 26624, 15872, 10752] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 15360, 10752] ![27648, 26624, 15872, 11264] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 15360, 12288] ![27648, 26624, 15872, 12800] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 15872, 8576] ![27648, 26624, 16384, 8704] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 15872, 9216] ![27648, 26624, 16384, 9728] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 15872, 9728] ![27648, 26624, 16384, 10240] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 15872, 10240] ![27648, 26624, 16384, 10752] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 15872, 10752] ![27648, 26624, 16384, 11264] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 15872, 12288] ![27648, 26624, 16384, 12800] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 16384, 8448] ![27648, 26624, 16896, 8704] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 16384, 8704] ![27648, 26624, 16896, 9216] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 16896, 8704] ![27648, 26624, 17408, 9216] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 17408, 8704] ![27648, 26624, 17920, 9216] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 17920, 8192] ![27648, 26624, 18432, 8704] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 17920, 8704] ![27648, 26624, 18432, 9216] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 18432, 8064] ![27648, 26624, 18944, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 18432, 8192] ![27648, 26624, 18944, 8704] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 18432, 8704] ![27648, 26624, 18944, 9216] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 18944, 8192] ![27648, 26624, 19456, 8704] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 18944, 8704] ![27648, 26624, 19456, 9216] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 14208, 13824] ![27648, 26624, 14336, 14080] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26112, 14336, 12672] ![27648, 26624, 14848, 12800] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 14336, 12800] ![27648, 26624, 14848, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 14336, 13312] ![27648, 26624, 14848, 13824] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26112, 14848, 12672] ![27648, 26624, 15360, 12800] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 14848, 12800] ![27648, 26624, 15360, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 14848, 13312] ![27648, 26624, 15360, 13824] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 14848, 13824] ![27648, 26624, 15360, 14336] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 15616, 8448] ![27648, 26624, 15872, 8704] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 15360, 14336] ![27648, 26624, 15872, 14848] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 15872, 8448] ![27648, 26624, 16384, 8576] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 15872, 14336] ![27648, 26624, 16384, 14848] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 15872, 14848] ![27648, 26624, 16384, 15360] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 16384, 15360] ![27648, 26624, 16896, 15872] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 16896, 15360] ![27648, 26624, 17408, 15872] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 16640, 16384] ![27648, 26624, 16896, 16640] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26368, 17152, 15744] ![27648, 26624, 17408, 15872] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 16896, 15872] ![27648, 26624, 17408, 16384] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 16896, 16384] ![27648, 26624, 17408, 16896] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 17920, 17408] ![27648, 26624, 18432, 17920] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 18944, 18432] ![27648, 26624, 19456, 18944] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27136, 26112, 19968, 19456] ![27648, 26624, 20480, 19968] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14080, 11520] ![27648, 26624, 14336, 11776] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14080, 11776] ![27648, 26624, 14336, 12032] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14080, 12032] ![27648, 26624, 14336, 12288] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14080, 12288] ![27648, 26624, 14336, 12544] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14080, 12544] ![27648, 26624, 14336, 12672] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14336, 10752] ![27648, 26624, 14592, 11008] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14336, 11008] ![27648, 26624, 14592, 11264] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14336, 11264] ![27648, 26624, 14592, 11520] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14336, 11520] ![27648, 26624, 14592, 11776] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14336, 12288] ![27648, 26624, 14592, 12544] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14336, 12544] ![27648, 26624, 14592, 12672] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14592, 9984] ![27648, 26624, 14848, 10240] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14592, 10240] ![27648, 26624, 14848, 10496] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14592, 10496] ![27648, 26624, 14848, 10752] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14592, 10752] ![27648, 26624, 14848, 11008] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14592, 11008] ![27648, 26624, 14848, 11264] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14592, 11264] ![27648, 26624, 14848, 11520] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14592, 11520] ![27648, 26624, 14848, 11776] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14592, 12288] ![27648, 26624, 14848, 12544] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14592, 12544] ![27648, 26624, 14848, 12672] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14848, 9216] ![27648, 26624, 15360, 9472] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14848, 9472] ![27648, 26624, 15360, 9728] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14848, 9728] ![27648, 26624, 15360, 9984] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14848, 9984] ![27648, 26624, 15360, 10240] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 16896, 8320] ![27648, 26624, 17152, 8448] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 16896, 8448] ![27648, 26624, 17152, 8704] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 17152, 8320] ![27648, 26624, 17408, 8448] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 17152, 8448] ![27648, 26624, 17408, 8704] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 17408, 8192] ![27648, 26624, 17664, 8448] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 17408, 8448] ![27648, 26624, 17664, 8704] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 17664, 8192] ![27648, 26624, 17920, 8448] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 17664, 8448] ![27648, 26624, 17920, 8704] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 18176, 8064] ![27648, 26624, 18304, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 18944, 7936] ![27648, 26624, 19200, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 19200, 7936] ![27648, 26624, 19456, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 19456, 7808] ![27648, 26624, 19712, 7936] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 19456, 7936] ![27648, 26624, 19712, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 13824, 13312] ![27648, 26624, 14080, 13568] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14080, 12672] ![27648, 26624, 14336, 12800] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14080, 12800] ![27648, 26624, 14336, 13056] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14080, 13056] ![27648, 26624, 14336, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14080, 13312] ![27648, 26624, 14336, 13568] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14080, 13568] ![27648, 26624, 14336, 13824] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14336, 13824] ![27648, 26624, 14592, 14080] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14592, 13824] ![27648, 26624, 14848, 14080] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14592, 14080] ![27648, 26624, 14848, 14336] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14848, 14336] ![27648, 26624, 15104, 14592] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 15104, 14336] ![27648, 26624, 15360, 14592] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 15104, 14592] ![27648, 26624, 15360, 14848] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 15360, 14848] ![27648, 26624, 15616, 15104] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 15616, 14848] ![27648, 26624, 15872, 15104] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 15616, 15104] ![27648, 26624, 15872, 15360] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 15872, 15360] ![27648, 26624, 16128, 15616] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 16128, 15360] ![27648, 26624, 16384, 15616] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 16128, 15616] ![27648, 26624, 16384, 15872] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 16384, 8320] ![27648, 26624, 16896, 8448] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 16896, 8192] ![27648, 26624, 17152, 8320] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 17152, 8192] ![27648, 26624, 17408, 8320] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 18304, 7936] ![27648, 26624, 18432, 8192] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 18432, 7936] ![27648, 26624, 18688, 8064] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 18688, 7936] ![27648, 26624, 18944, 8064] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 18944, 7808] ![27648, 26624, 19200, 7936] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 19200, 7808] ![27648, 26624, 19456, 7936] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 19456, 7744] ![27648, 26624, 19712, 7808] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 19712, 7680] ![27648, 26624, 19968, 8192] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26112, 17664, 17408] ![27648, 26368, 17920, 17664] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26112, 18688, 18432] ![27648, 26368, 18944, 18688] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26112, 19200, 18944] ![27648, 26368, 19456, 19200] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26112, 19712, 19456] ![27648, 26368, 19968, 19712] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 16384, 15872] ![27648, 26624, 16640, 16128] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 16384, 16128] ![27648, 26624, 16640, 16384] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 16640, 15872] ![27648, 26624, 16896, 16128] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 16640, 16128] ![27648, 26624, 16896, 16384] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 17152, 16896] ![27648, 26624, 17408, 17152] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 17280, 17152] ![27648, 26624, 17408, 17280] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 17536, 17408] ![27648, 26624, 17664, 17536] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 17664, 17408] ![27648, 26624, 17920, 17664] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 17792, 17664] ![27648, 26624, 17920, 17792] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 18048, 17920] ![27648, 26624, 18176, 18048] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 18176, 17920] ![27648, 26624, 18432, 18176] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 18304, 18176] ![27648, 26624, 18432, 18304] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 18560, 18432] ![27648, 26624, 18688, 18560] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 18688, 18432] ![27648, 26624, 18944, 18688] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 18816, 18688] ![27648, 26624, 18944, 18816] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 19072, 18944] ![27648, 26624, 19200, 19072] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 19200, 18944] ![27648, 26624, 19456, 19200] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 19328, 19200] ![27648, 26624, 19456, 19328] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 19584, 19456] ![27648, 26624, 19712, 19584] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 19712, 19456] ![27648, 26624, 19968, 19712] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 19840, 19712] ![27648, 26624, 19968, 19840] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26240, 20608, 7680] ![27520, 26368, 20736, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26240, 20608, 8192] ![27520, 26368, 20736, 8448] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 13952, 11776] ![27648, 26496, 14080, 12288] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 13952, 12288] ![27648, 26496, 14080, 12544] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26240, 20480, 13696] ![27520, 26368, 20736, 13824] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 13824, 13568] ![27648, 26624, 13952, 13696] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 13952, 12800] ![27648, 26496, 14080, 13056] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 13952, 13056] ![27648, 26496, 14080, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 13952, 13568] ![27648, 26624, 14080, 13824] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14336, 14080] ![27648, 26624, 14464, 14208] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14464, 14080] ![27648, 26624, 14592, 14336] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14592, 14336] ![27648, 26624, 14720, 14464] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14720, 14336] ![27648, 26624, 14848, 14592] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14848, 14592] ![27648, 26624, 14976, 14720] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 14976, 14592] ![27648, 26624, 15104, 14848] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 15104, 14848] ![27648, 26624, 15232, 14976] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 15232, 14848] ![27648, 26624, 15360, 15104] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 15360, 15104] ![27648, 26624, 15488, 15232] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 15488, 15104] ![27648, 26624, 15616, 15360] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 15616, 15360] ![27648, 26624, 15744, 15488] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 15744, 15360] ![27648, 26624, 15872, 15616] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 15872, 15616] ![27648, 26624, 16000, 15744] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 16000, 15616] ![27648, 26624, 16128, 15872] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 16128, 15872] ![27648, 26624, 16256, 16000] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26368, 16256, 15872] ![27648, 26624, 16384, 16128] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26240, 20480, 18176] ![27520, 26368, 20736, 18432] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26240, 20480, 18432] ![27520, 26368, 20736, 18688] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26240, 20480, 18688] ![27520, 26368, 20736, 18944] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26240, 20480, 18944] ![27520, 26368, 20736, 19200] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26240, 20480, 19968] ![27520, 26368, 20736, 20096] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26240, 20480, 20096] ![27520, 26368, 20608, 20224] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26240, 20480, 20224] ![27520, 26368, 20544, 20288] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26240, 20480, 20288] ![27520, 26304, 20544, 20352] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26240, 20608, 20096] ![27520, 26368, 20672, 20160] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHull ![27392, 26240, 20608, 20160] ![27520, 26304, 20672, 20224] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide)]

end ImbalancedChen.P1OriginalFourthManifest58HullSlice

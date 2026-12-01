import ImbalancedChen.P1OriginalFourthGeometryS059Bank000

namespace ImbalancedChen.P1OriginalFourthGeometryS059

open P1OriginalFourthOwnerWords16 (checkedHullFromEndpoints)
open P1OriginalFourthPartitionedHullAdmission (HullPartition)
open P1OriginalFourthHullBinding (CheckedHull)
open P1OriginalFourthHullGeometry (PositiveOldResidualOn)

set_option maxHeartbeats 24000000 in
private noncomputable def bank : Array CheckedHull := #[
    checkedHullFromEndpoints ![27392, 27008, 20224, 18944] ![27520, 27136, 20480, 19200] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 20224, 19200] ![27520, 27136, 20480, 19456] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 20224, 19712] ![27520, 27136, 20352, 19840] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 20224, 19840] ![27520, 27136, 20288, 19936] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 20288, 19840] ![27456, 27136, 20352, 19904] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 20352, 7680] ![27520, 27136, 20480, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 20352, 8192] ![27520, 27136, 20480, 8448] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 20352, 19712] ![27520, 27136, 20416, 19808] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 20416, 19712] ![27456, 27136, 20480, 19776] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 13056, 12288] ![27648, 27392, 13312, 12416] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 13056, 12416] ![27648, 27392, 13312, 12800] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 13184, 11776] ![27648, 27264, 13312, 12288] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 13312, 11520] ![27648, 27392, 13568, 11776] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 13312, 12800] ![27648, 27392, 13568, 13184] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 13440, 11008] ![27648, 27392, 13568, 11264] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 13440, 13056] ![27648, 27392, 13568, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 13568, 10752] ![27648, 27392, 13824, 11264] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 13568, 13312] ![27648, 27392, 13696, 13440] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 13696, 13312] ![27648, 27392, 13824, 13568] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 13824, 11264] ![27648, 27392, 14336, 12288] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26624, 13824, 12288] ![27648, 27392, 14336, 12544] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 13824, 13312] ![27648, 27392, 14080, 13696] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 13952, 13312] ![27648, 27392, 14336, 13824] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 14080, 9728] ![27648, 27392, 14336, 10240] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 14080, 13824] ![27648, 27392, 14208, 13952] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 14208, 13824] ![27648, 27392, 14336, 14080] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 14336, 9216] ![27648, 27392, 15360, 10240] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 14336, 10240] ![27648, 27392, 15360, 11264] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 14336, 13824] ![27648, 27392, 14592, 14208] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 14464, 14080] ![27648, 27392, 14592, 14336] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 14592, 14336] ![27648, 27392, 14720, 14464] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 14720, 14336] ![27648, 27392, 14848, 14592] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 14848, 8704] ![27648, 27392, 15360, 9216] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 14848, 14336] ![27648, 27392, 15104, 14720] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 14976, 14336] ![27648, 27392, 15360, 14848] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 15104, 14848] ![27648, 27392, 15232, 14976] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 15232, 14848] ![27648, 27392, 15360, 15104] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 15360, 8448] ![27648, 27392, 15872, 9216] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 15360, 14848] ![27648, 27392, 15616, 15232] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 15488, 15104] ![27648, 27392, 15616, 15360] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 15616, 15360] ![27648, 27392, 15744, 15488] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 15744, 15360] ![27648, 27392, 15872, 15616] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 15872, 8320] ![27648, 27392, 16384, 9216] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 15872, 15360] ![27648, 27392, 16128, 15488] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 15872, 15488] ![27648, 27392, 16384, 15872] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 16128, 8256] ![27648, 27392, 16384, 8320] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 16384, 8256] ![27648, 27392, 16640, 8704] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 16640, 8192] ![27648, 27392, 16896, 8704] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 16640, 16384] ![27648, 27392, 16768, 16640] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 16768, 16384] ![27648, 27392, 16896, 16768] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 16896, 16384] ![27648, 27392, 17024, 16896] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 17024, 16896] ![27648, 27392, 17152, 17024] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 16896, 15104] ![27648, 27392, 17408, 15360] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 17152, 16768] ![27648, 27392, 17408, 17152] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 17536, 17408] ![27648, 27392, 17664, 17536] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 17664, 8000] ![27648, 27392, 17920, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 17664, 17408] ![27648, 27392, 17792, 17664] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 17792, 17408] ![27648, 27392, 17920, 17792] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 17920, 7936] ![27648, 27392, 18176, 8064] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 17920, 17408] ![27648, 27392, 18048, 17920] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 18048, 17792] ![27648, 27392, 18176, 18048] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 18176, 7936] ![27648, 27392, 18432, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 18176, 17792] ![27648, 27392, 18304, 18176] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 18560, 7808] ![27648, 27392, 18688, 7936] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 18560, 18432] ![27648, 27392, 18688, 18560] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 18688, 7808] ![27648, 27392, 18944, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 18688, 18432] ![27648, 27392, 18944, 18688] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 18816, 18688] ![27648, 27392, 18944, 18816] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 18944, 7744] ![27648, 27392, 19200, 7808] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 18944, 18432] ![27648, 27392, 19200, 18944] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 19072, 18944] ![27648, 27392, 19200, 19072] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 19200, 7744] ![27648, 27392, 19456, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 19200, 18432] ![27648, 27392, 19456, 18816] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 19200, 18816] ![27648, 27392, 19456, 19200] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 19328, 19200] ![27648, 27392, 19456, 19328] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 19456, 7680] ![27648, 27392, 19712, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 19584, 19456] ![27648, 27392, 19712, 19584] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 19712, 7680] ![27648, 27392, 19968, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 19712, 19456] ![27648, 27392, 19968, 19712] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 19840, 19712] ![27648, 27392, 19968, 19840] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 19968, 12288] ![27648, 27392, 20224, 12544] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 19968, 19456] ![27648, 27264, 20224, 19712] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 19968, 19712] ![27648, 27264, 20096, 19968] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 20096, 19712] ![27648, 27264, 20224, 19840] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20096, 19840] ![27520, 27264, 20224, 19904] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20096, 19904] ![27520, 27264, 20160, 19968] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20224, 7680] ![27648, 27392, 20352, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20224, 8192] ![27648, 27392, 20352, 8704] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20224, 8704] ![27648, 27392, 20352, 9216] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20224, 9216] ![27648, 27392, 20352, 9728] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20224, 9728] ![27648, 27392, 20352, 10240] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20224, 10240] ![27648, 27392, 20352, 10752] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20224, 10752] ![27648, 27392, 20352, 11264] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20224, 11264] ![27648, 27392, 20352, 11776] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20224, 11776] ![27648, 27392, 20352, 12288] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 20224, 12288] ![27648, 27264, 20352, 12544] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 20224, 12544] ![27648, 27264, 20352, 12800] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20224, 12800] ![27648, 27264, 20352, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20224, 13312] ![27648, 27392, 20352, 13824] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20224, 13824] ![27648, 27392, 20352, 14336] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20224, 14336] ![27648, 27264, 20352, 14592] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20224, 14336] ![27648, 27392, 20352, 14848] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20224, 14848] ![27648, 27392, 20352, 15360] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20224, 15360] ![27648, 27392, 20352, 15872] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20224, 15872] ![27648, 27392, 20352, 16384] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20224, 16384] ![27648, 27392, 20352, 16896] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20224, 16896] ![27648, 27392, 20352, 17408] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20224, 17408] ![27648, 27392, 20352, 17920] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20224, 17920] ![27648, 27392, 20352, 18432] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20224, 18432] ![27648, 27392, 20352, 18944] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20224, 18944] ![27648, 27392, 20352, 19456] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20224, 19456] ![27648, 27264, 20352, 19712] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20224, 19712] ![27520, 27264, 20288, 19840] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20288, 19712] ![27520, 27264, 20352, 19776] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 7936] ![27648, 27264, 20416, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 8192] ![27648, 27264, 20416, 8704] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 8704] ![27648, 27264, 20416, 8960] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 8960] ![27648, 27264, 20416, 9216] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 9216] ![27648, 27264, 20416, 9472] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 9472] ![27648, 27264, 20416, 9728] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 9728] ![27648, 27264, 20416, 9984] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 9984] ![27648, 27264, 20416, 10240] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 10240] ![27648, 27264, 20416, 10496] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 10496] ![27648, 27264, 20416, 10752] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 10752] ![27648, 27264, 20416, 11008] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 11008] ![27648, 27264, 20416, 11264] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 11264] ![27648, 27264, 20416, 11520] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 11520] ![27648, 27264, 20416, 11776] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 11776] ![27648, 27264, 20416, 12032] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 12032] ![27648, 27264, 20416, 12288] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 12288] ![27648, 27264, 20416, 12544] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 12416] ![27648, 27264, 20416, 12672] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 12672] ![27648, 27264, 20416, 12800] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 12800] ![27520, 27264, 20416, 13056] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 13056] ![27520, 27264, 20416, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 13312] ![27648, 27264, 20416, 13568] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 13568] ![27648, 27264, 20416, 13824] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 13824] ![27648, 27264, 20416, 14080] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 14080] ![27648, 27264, 20416, 14336] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 14336] ![27520, 27264, 20416, 14592] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 14592] ![27648, 27264, 20416, 14848] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 14848] ![27648, 27264, 20416, 15104] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 15104] ![27648, 27264, 20416, 15360] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 15360] ![27648, 27264, 20416, 15616] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 15616] ![27648, 27264, 20416, 15872] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 15872] ![27648, 27264, 20416, 16128] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 16128] ![27648, 27264, 20416, 16384] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 16384] ![27648, 27264, 20416, 16640] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 16640] ![27648, 27264, 20416, 16896] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 16896] ![27648, 27264, 20416, 17152] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 17152] ![27648, 27264, 20416, 17408] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 17408] ![27648, 27264, 20416, 17664] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 17664] ![27648, 27264, 20416, 17920] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 17920] ![27648, 27264, 20416, 18176] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 18176] ![27648, 27264, 20416, 18432] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 18432] ![27648, 27264, 20416, 18688] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 18688] ![27648, 27264, 20416, 18944] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 18944] ![27648, 27264, 20416, 19200] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 19200] ![27648, 27264, 20416, 19456] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 19456] ![27648, 27264, 20416, 19584] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20352, 19584] ![27520, 27264, 20416, 19712] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 8704] ![27520, 27264, 20448, 8960] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 8960] ![27520, 27264, 20448, 9216] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 9216] ![27520, 27264, 20448, 9472] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 9472] ![27520, 27264, 20448, 9728] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 9728] ![27520, 27264, 20448, 9984] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 9984] ![27520, 27264, 20448, 10240] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 10240] ![27520, 27264, 20448, 10496] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 10496] ![27520, 27264, 20448, 10752] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 10752] ![27520, 27264, 20448, 11008] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 11008] ![27520, 27264, 20448, 11264] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 11264] ![27520, 27264, 20448, 11520] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 11520] ![27520, 27264, 20448, 11776] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 11776] ![27520, 27264, 20448, 12032] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 12032] ![27520, 27264, 20448, 12288] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 12288] ![27520, 27264, 20448, 12544] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 12544] ![27520, 27264, 20448, 12672] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 12672] ![27520, 27264, 20448, 12800] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 12800] ![27520, 27264, 20448, 13056] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 13056] ![27520, 27264, 20448, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 13312] ![27520, 27264, 20448, 13568] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 13568] ![27520, 27264, 20448, 13824] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 13824] ![27520, 27264, 20448, 14080] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 14080] ![27520, 27264, 20448, 14336] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 14336] ![27520, 27264, 20448, 14592] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 14592] ![27520, 27264, 20448, 14848] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 14848] ![27520, 27264, 20448, 15104] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 15104] ![27520, 27264, 20448, 15360] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 15360] ![27520, 27264, 20448, 15616] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 15616] ![27520, 27264, 20448, 15872] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 15872] ![27520, 27264, 20448, 16128] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27136, 20416, 16128] ![27520, 27264, 20448, 16384] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide)]

set_option maxRecDepth 100000 in
noncomputable def partsThrough001 : List HullPartition :=
  partsThrough000 ++ [⟨192, bank, by decide⟩]

end ImbalancedChen.P1OriginalFourthGeometryS059

#print axioms ImbalancedChen.P1OriginalFourthGeometryS059.partsThrough001

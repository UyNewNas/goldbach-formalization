import ImbalancedChen.P1OriginalFourthPartitionedHullAdmission

namespace ImbalancedChen.P1OriginalFourthGeometryS059

open P1OriginalFourthOwnerWords16 (checkedHullFromEndpoints)
open P1OriginalFourthPartitionedHullAdmission (HullPartition)
open P1OriginalFourthHullBinding (CheckedHull)
open P1OriginalFourthHullGeometry (PositiveOldResidualOn)

set_option maxHeartbeats 24000000 in
private noncomputable def bank : Array CheckedHull := #[
    checkedHullFromEndpoints ![27392, 26880, 15360, 9216] ![27648, 27392, 16384, 10240] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 15360, 10240] ![27648, 27392, 16384, 11264] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 15360, 11264] ![27648, 27392, 16384, 12288] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 15360, 12288] ![27648, 27392, 16384, 12544] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26624, 15360, 12416] ![27648, 27392, 16384, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 15360, 13312] ![27648, 27392, 16384, 14336] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 15872, 14336] ![27648, 27392, 16384, 15360] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 16128, 15360] ![27648, 27392, 16384, 15616] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 16128, 15616] ![27648, 27392, 16384, 16128] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 16384, 8256] ![27648, 27136, 16640, 8320] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 16384, 8320] ![27648, 27136, 16640, 8704] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 16384, 8704] ![27648, 27392, 16896, 9216] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 16384, 9216] ![27648, 27392, 17408, 10240] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 16384, 10240] ![27648, 27392, 17408, 11264] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 16384, 11264] ![27648, 27392, 17408, 12288] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26624, 16384, 12288] ![27648, 27392, 17408, 12544] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26624, 16384, 12288] ![27648, 27392, 17408, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 16384, 13312] ![27648, 27392, 17408, 14336] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 16384, 14336] ![27648, 27392, 17408, 15360] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 16384, 15360] ![27648, 27136, 16896, 15616] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 16384, 15360] ![27648, 27392, 17408, 16384] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 16640, 8192] ![27648, 27136, 16896, 8320] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 16640, 8320] ![27648, 27136, 16896, 8704] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 16640, 16384] ![27648, 27136, 16896, 16640] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 16896, 8192] ![27648, 27392, 17408, 9216] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 16896, 16384] ![27648, 27136, 17024, 16896] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 17024, 16384] ![27648, 27392, 17408, 16896] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 17024, 16896] ![27648, 27136, 17152, 17024] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 17152, 16896] ![27648, 27136, 17280, 17152] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 17280, 16384] ![27648, 27392, 17408, 17280] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 17408, 8192] ![27648, 27392, 18432, 9216] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 17408, 9216] ![27648, 27392, 18432, 10240] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 17408, 10240] ![27648, 27392, 18432, 11264] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 17408, 11264] ![27648, 27392, 18432, 12288] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26624, 17408, 12288] ![27648, 27392, 18432, 12544] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26624, 17408, 12416] ![27648, 27392, 18432, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 17408, 13312] ![27648, 27392, 18432, 14336] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 17408, 14336] ![27648, 27392, 18432, 15360] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 17408, 15360] ![27648, 27392, 18432, 16384] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 17408, 16384] ![27648, 27392, 18432, 17408] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 17536, 17408] ![27648, 27136, 17664, 17536] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 17408, 14976] ![27648, 27392, 18432, 15360] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 17664, 17408] ![27648, 27136, 17792, 17664] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 17792, 17408] ![27648, 27136, 17920, 17792] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 17920, 8064] ![27648, 27392, 18176, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 17920, 17408] ![27648, 27136, 18048, 17920] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 18048, 7936] ![27648, 27136, 18176, 8192] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 18048, 17408] ![27648, 27392, 18304, 17792] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 18048, 17792] ![27648, 27136, 18176, 18048] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 18176, 7936] ![27648, 27136, 18432, 8064] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 18176, 8064] ![27648, 27136, 18432, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 18176, 17792] ![27648, 27136, 18304, 18176] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 18304, 17408] ![27648, 27392, 18432, 18304] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 18432, 7936] ![27648, 27392, 18688, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 18432, 8192] ![27648, 27392, 19456, 9216] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 18432, 9216] ![27648, 27392, 19456, 10240] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 18432, 10240] ![27648, 27392, 19456, 11264] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 18432, 11264] ![27648, 27392, 19456, 12288] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26624, 18432, 12288] ![27648, 27392, 19456, 12544] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26624, 18432, 12416] ![27648, 27392, 19456, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 18432, 13312] ![27648, 27392, 19456, 14336] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 18432, 14336] ![27648, 27392, 19456, 15104] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 18432, 14592] ![27648, 27392, 19456, 15360] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 18432, 15360] ![27648, 27392, 19456, 16384] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 18432, 16384] ![27648, 27392, 19456, 17408] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 18432, 17408] ![27648, 27392, 19456, 18432] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 18560, 18432] ![27648, 27136, 18688, 18560] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 18688, 7808] ![27648, 27136, 18944, 7936] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 18688, 7936] ![27648, 27136, 18944, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 18688, 18432] ![27648, 27136, 18944, 18688] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 18816, 18688] ![27648, 27136, 18944, 18816] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 18944, 7808] ![27648, 27392, 19200, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 18944, 18432] ![27648, 27136, 19200, 18944] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19072, 18944] ![27648, 27136, 19200, 19072] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19200, 7744] ![27648, 27136, 19456, 7808] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19200, 7808] ![27648, 27136, 19456, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19200, 18432] ![27648, 27136, 19456, 18816] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19200, 18816] ![27648, 27136, 19456, 19200] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19328, 19200] ![27648, 27136, 19456, 19328] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19456, 7680] ![27648, 27136, 19968, 7744] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19456, 7744] ![27648, 27136, 19968, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19456, 8192] ![27648, 27392, 19968, 9216] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19456, 9216] ![27648, 27392, 19968, 10240] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19456, 10240] ![27648, 27392, 19968, 11264] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19456, 11264] ![27648, 27392, 19968, 12288] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26624, 19456, 12288] ![27648, 27392, 19968, 12544] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26624, 19456, 12416] ![27648, 27392, 19968, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19456, 13312] ![27648, 27392, 19968, 14336] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19456, 14336] ![27648, 27392, 19968, 14848] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19456, 14464] ![27648, 27392, 19968, 15360] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19456, 15360] ![27648, 27392, 19968, 16384] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19456, 16384] ![27648, 27392, 19968, 17408] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19456, 17408] ![27648, 27392, 19968, 18432] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19456, 18432] ![27648, 27392, 19968, 19456] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19584, 19456] ![27648, 27136, 19712, 19584] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19712, 19456] ![27648, 27136, 19968, 19712] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19840, 19712] ![27648, 27136, 19968, 19840] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19968, 7680] ![27648, 27392, 20224, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19968, 8192] ![27648, 27392, 20224, 9216] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19968, 9216] ![27648, 27392, 20224, 10240] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19968, 10240] ![27648, 27392, 20224, 11264] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19968, 11264] ![27648, 27392, 20224, 12288] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26624, 19968, 12288] ![27648, 27136, 20224, 12544] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26624, 19968, 12544] ![27648, 27136, 20224, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19968, 13312] ![27648, 27392, 20224, 14336] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19968, 14336] ![27648, 27392, 20224, 14720] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19968, 14464] ![27648, 27392, 20224, 15360] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19968, 15360] ![27648, 27392, 20224, 16384] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19968, 16384] ![27648, 27392, 20224, 17408] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19968, 17408] ![27648, 27392, 20224, 18432] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19968, 18432] ![27648, 27392, 20224, 19456] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19968, 19456] ![27648, 27136, 20224, 19712] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 19968, 19712] ![27520, 27136, 20224, 19968] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20096, 19840] ![27520, 27136, 20224, 19968] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20096, 19968] ![27520, 27008, 20224, 20096] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 7680] ![27648, 27136, 20352, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 8192] ![27648, 27136, 20352, 8448] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 8448] ![27520, 27136, 20480, 8704] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 8704] ![27520, 27136, 20480, 8960] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 8960] ![27520, 27136, 20480, 9216] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 9216] ![27520, 27136, 20480, 9472] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 9472] ![27520, 27136, 20480, 9728] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 9728] ![27520, 27136, 20480, 9984] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 9984] ![27520, 27136, 20480, 10240] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 10240] ![27520, 27136, 20480, 10496] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 10496] ![27520, 27136, 20480, 10752] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 10752] ![27520, 27136, 20480, 11008] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 11008] ![27520, 27136, 20480, 11264] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 11264] ![27520, 27136, 20480, 11520] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 11520] ![27520, 27136, 20480, 11776] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 11776] ![27520, 27136, 20480, 12032] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 12032] ![27520, 27136, 20480, 12288] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 12288] ![27520, 27136, 20480, 12544] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 12544] ![27520, 27136, 20480, 12672] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 12672] ![27520, 27136, 20480, 12800] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 12800] ![27520, 27136, 20480, 12928] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 12928] ![27520, 27136, 20480, 13184] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 13184] ![27520, 27136, 20480, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 13312] ![27520, 27136, 20480, 13568] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 13568] ![27520, 27136, 20480, 13824] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 13824] ![27520, 27136, 20480, 14080] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 14080] ![27520, 27136, 20480, 14336] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 14336] ![27520, 27136, 20480, 14592] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 14592] ![27520, 27136, 20480, 14848] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 14848] ![27520, 27136, 20480, 15104] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 15104] ![27520, 27136, 20480, 15360] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 15360] ![27520, 27136, 20480, 15616] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 15616] ![27520, 27136, 20480, 15872] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 15872] ![27520, 27136, 20480, 16128] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 16128] ![27520, 27136, 20480, 16384] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 16384] ![27520, 27136, 20480, 16640] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 16640] ![27520, 27136, 20480, 16896] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 16896] ![27520, 27136, 20480, 17152] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 17152] ![27520, 27136, 20480, 17408] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 17408] ![27520, 27136, 20480, 17664] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 17664] ![27520, 27136, 20480, 17920] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 17920] ![27520, 27136, 20480, 18176] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 18176] ![27520, 27136, 20480, 18432] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 18432] ![27648, 27008, 20480, 18944] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 18944] ![27648, 27008, 20480, 19456] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 19456] ![27520, 27136, 20480, 19712] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20224, 19712] ![27520, 27008, 20352, 19968] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20352, 7680] ![27648, 27008, 20480, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20352, 8192] ![27648, 27008, 20480, 8704] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20352, 19584] ![27520, 27136, 20480, 19712] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20352, 19712] ![27520, 27008, 20480, 19840] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20352, 19840] ![27520, 27008, 20416, 19904] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20352, 19904] ![27520, 26944, 20416, 19968] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20480, 19200] ![27456, 27008, 20544, 19456] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26880, 20480, 19456] ![27456, 27008, 20544, 19712] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 13184, 12800] ![27648, 27392, 13312, 13056] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 13312, 11776] ![27648, 27392, 13824, 12288] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 13312, 12288] ![27648, 27392, 13824, 12544] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 13312, 12416] ![27648, 27392, 13568, 12800] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 13568, 11264] ![27648, 27392, 13824, 11776] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 13568, 12416] ![27648, 27392, 13824, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 13824, 10240] ![27648, 27392, 14336, 11264] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 13824, 12416] ![27648, 27392, 14336, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26624, 14336, 12416] ![27648, 27392, 15360, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 14336, 13312] ![27648, 27392, 14592, 13824] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 14592, 13312] ![27648, 27392, 14848, 14336] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 14848, 13312] ![27648, 27392, 15360, 14336] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26624, 14336, 12288] ![27648, 27392, 15360, 12544] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 14336, 11264] ![27648, 27392, 15360, 12288] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 15360, 14336] ![27648, 27392, 15616, 14848] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 15616, 14336] ![27648, 27392, 15872, 15360] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 19968, 12416] ![27648, 27392, 20224, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 20096, 19968] ![27520, 27136, 20160, 20064] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 20160, 19968] ![27456, 27136, 20224, 20032] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 20224, 12928] ![27520, 27136, 20480, 13056] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 20224, 18432] ![27520, 27136, 20480, 18688] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 27008, 20224, 18688] ![27520, 27136, 20480, 18944] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide)]

set_option maxRecDepth 100000 in
noncomputable def partsThrough000 : List HullPartition :=
  [⟨192, bank, by decide⟩]

end ImbalancedChen.P1OriginalFourthGeometryS059

#print axioms ImbalancedChen.P1OriginalFourthGeometryS059.partsThrough000

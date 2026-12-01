import ImbalancedChen.P1OriginalFourthPartitionedHullAdmission
import ImbalancedChen.P1OriginalFourthManifest58HullBank

namespace ImbalancedChen.P1OriginalFourthManifest58HullSlice

open P1OriginalFourthOwnerWords16 (checkedHullFromEndpoints)
open P1OriginalFourthPartitionedHullAdmission (HullPartition)
open P1OriginalFourthHullBinding (CheckedHull)
open P1OriginalFourthHullGeometry (PositiveOldResidualOn)

set_option maxHeartbeats 24000000 in
noncomputable def manifest58FreshHullsLeftInner : Array CheckedHull :=
  #[
    checkedHullFromEndpoints ![26624, 25600, 19456, 15360] ![27648, 26240, 20480, 15872] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27136, 26112, 15360, 9216] ![27648, 26624, 15872, 9728] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27136, 26112, 15872, 8704] ![27648, 26624, 16384, 9216] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27136, 26112, 16384, 15872] ![27648, 26368, 16896, 16256] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27136, 26112, 16896, 15872] ![27648, 26368, 17408, 16000] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27136, 26112, 17408, 8192] ![27648, 26624, 17920, 8320] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26240, 14336, 11264] ![27648, 26368, 14592, 11520] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26240, 14592, 10240] ![27648, 26368, 14848, 10752] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 15104, 9216] ![27648, 26368, 15360, 9728] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 15104, 9728] ![27648, 26368, 15360, 9984] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 16896, 8320] ![27648, 26368, 17152, 8448] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 16896, 8448] ![27648, 26368, 17152, 8704] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 17152, 8320] ![27648, 26368, 17408, 8448] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 17152, 8448] ![27648, 26368, 17408, 8704] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 17408, 8320] ![27648, 26368, 17664, 8448] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 17408, 8448] ![27648, 26368, 17664, 8704] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 17664, 8192] ![27648, 26368, 17920, 8448] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 17664, 8448] ![27648, 26368, 17920, 8704] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 18304, 8064] ![27648, 26368, 18432, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 18944, 8064] ![27648, 26368, 19200, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 19200, 7936] ![27648, 26368, 19456, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 19456, 7936] ![27648, 26368, 19712, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 19712, 7808] ![27648, 26368, 19968, 7936] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 19712, 7936] ![27648, 26368, 19968, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 19968, 7808] ![27648, 26624, 20224, 7936] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 19968, 7936] ![27648, 26624, 20224, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20224, 7744] ![27648, 26624, 20480, 7936] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20224, 7936] ![27648, 26624, 20480, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26240, 13952, 13312] ![27648, 26368, 14080, 13824] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26240, 14208, 12544] ![27648, 26368, 14336, 12800] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26240, 14208, 12800] ![27648, 26368, 14336, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 14592, 13824] ![27648, 26368, 14848, 14080] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 14848, 14336] ![27648, 26368, 15104, 14592] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 15104, 14336] ![27648, 26368, 15360, 14592] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 15104, 14592] ![27648, 26368, 15360, 14848] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 15360, 14848] ![27648, 26368, 15616, 15104] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 15616, 14848] ![27648, 26368, 15872, 15104] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 15616, 15104] ![27648, 26368, 15872, 15360] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 15872, 15360] ![27648, 26368, 16128, 15616] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 16128, 15360] ![27648, 26368, 16384, 15616] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 16128, 15616] ![27648, 26368, 16384, 15872] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 16384, 8320] ![27648, 26368, 16896, 8448] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 17152, 8192] ![27648, 26368, 17408, 8320] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 18176, 8064] ![27648, 26368, 18304, 8192] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 18432, 7936] ![27648, 26368, 18688, 8064] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 18688, 7936] ![27648, 26368, 18944, 8064] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 19072, 7808] ![27648, 26368, 19200, 7936] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 18944, 7936] ![27648, 26368, 19200, 8064] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 19200, 7808] ![27648, 26368, 19456, 7936] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 19456, 7744] ![27648, 26368, 19712, 7936] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 19712, 7744] ![27648, 26368, 19968, 7808] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 19968, 7680] ![27648, 26624, 20224, 7808] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20224, 7680] ![27648, 26624, 20480, 7744] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 16384, 16256] ![27648, 26368, 16640, 16384] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 16640, 16128] ![27648, 26368, 16896, 16384] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 17152, 16896] ![27648, 26368, 17408, 17152] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 17536, 17408] ![27648, 26368, 17664, 17536] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 17792, 17664] ![27648, 26368, 17920, 17792] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 18048, 17920] ![27648, 26368, 18176, 18048] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 18176, 17920] ![27648, 26368, 18432, 18176] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 18304, 18176] ![27648, 26368, 18432, 18304] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 18560, 18432] ![27648, 26368, 18688, 18560] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 18816, 18688] ![27648, 26368, 18944, 18816] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 19072, 18944] ![27648, 26368, 19200, 19072] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 19328, 19200] ![27648, 26368, 19456, 19328] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 19584, 19456] ![27648, 26368, 19712, 19584] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 19840, 19712] ![27648, 26368, 19968, 19840] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20096, 19968] ![27648, 26368, 20224, 20096] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20224, 19968] ![27648, 26368, 20480, 20224] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 7680] ![27648, 26368, 20608, 7936] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 7936] ![27648, 26368, 20608, 8064] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 8064] ![27648, 26368, 20608, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 8192] ![27648, 26368, 20608, 8320] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 8320] ![27648, 26368, 20608, 8448] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 8448] ![27520, 26368, 20736, 8704] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 8704] ![27520, 26368, 20736, 8960] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 8960] ![27520, 26368, 20736, 9216] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 9216] ![27520, 26368, 20736, 9472] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 9472] ![27520, 26368, 20736, 9728] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 9728] ![27520, 26368, 20736, 9984] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 9984] ![27520, 26368, 20736, 10240] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 10240] ![27520, 26368, 20736, 10496] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 10496] ![27520, 26368, 20736, 10752] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 10752] ![27520, 26368, 20736, 11008] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 11008] ![27520, 26368, 20736, 11264] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 11264] ![27520, 26368, 20736, 11520] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 11520] ![27520, 26368, 20736, 11776] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 11776] ![27520, 26368, 20608, 11904] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 11904] ![27520, 26368, 20736, 12032] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 12032] ![27520, 26368, 20736, 12160] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 12160] ![27520, 26368, 20736, 12288] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 12288] ![27520, 26368, 20736, 12416] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 12416] ![27520, 26368, 20736, 12544] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 12544] ![27520, 26368, 20736, 12672] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 12672] ![27520, 26368, 20736, 12800] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20608, 7680] ![27648, 26240, 20736, 7936] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20608, 7936] ![27648, 26240, 20736, 8192] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20608, 8192] ![27648, 26240, 20736, 8448] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20608, 11776] ![27520, 26368, 20736, 11904] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26240, 14080, 11776] ![27648, 26368, 14336, 12288] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26240, 14080, 12288] ![27648, 26368, 14336, 12544] 9 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 14848, 14592] ![27648, 26368, 14976, 14720] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 14976, 14592] ![27648, 26368, 15104, 14848] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 15104, 14848] ![27648, 26368, 15232, 14976] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 15232, 14848] ![27648, 26368, 15360, 15104] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 15360, 15104] ![27648, 26368, 15488, 15232] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 15488, 15104] ![27648, 26368, 15616, 15360] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 15616, 15360] ![27648, 26368, 15744, 15488] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 15744, 15360] ![27648, 26368, 15872, 15616] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 15872, 15616] ![27648, 26368, 16000, 15744] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 16000, 15616] ![27648, 26368, 16128, 15872] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 16128, 15872] ![27648, 26368, 16256, 16000] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 16256, 15872] ![27648, 26368, 16384, 16128] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 12800] ![27520, 26368, 20736, 12928] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 12928] ![27520, 26368, 20736, 13056] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 13056] ![27520, 26368, 20736, 13184] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 13184] ![27520, 26368, 20736, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 13312] ![27520, 26368, 20736, 13440] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 13440] ![27520, 26368, 20736, 13568] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 13568] ![27520, 26368, 20736, 13696] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 13696] ![27520, 26240, 20736, 13824] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 13824] ![27520, 26368, 20736, 13952] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 13952] ![27520, 26368, 20736, 14080] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 14080] ![27520, 26368, 20736, 14208] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 14208] ![27520, 26368, 20736, 14336] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 14336] ![27520, 26368, 20736, 14464] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 14464] ![27520, 26368, 20736, 14592] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 14592] ![27520, 26368, 20736, 14720] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 14720] ![27520, 26368, 20736, 14848] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 14848] ![27520, 26368, 20736, 14976] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 14976] ![27520, 26368, 20736, 15104] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26240, 14080, 13056] ![27648, 26368, 14208, 13312] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26240, 14080, 13312] ![27648, 26368, 14336, 13568] 10 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20352, 20224] ![27520, 26368, 20480, 20352] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 15104] ![27520, 26368, 20736, 15232] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 15232] ![27520, 26368, 20736, 15360] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 15360] ![27520, 26368, 20736, 15488] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 15488] ![27520, 26368, 20736, 15616] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 15616] ![27520, 26368, 20736, 15744] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 15744] ![27520, 26368, 20736, 15872] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 15872] ![27520, 26368, 20736, 16000] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 16000] ![27520, 26368, 20736, 16128] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 16128] ![27520, 26368, 20736, 16256] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 16256] ![27520, 26368, 20736, 16384] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 16384] ![27520, 26368, 20736, 16512] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 16512] ![27520, 26368, 20736, 16640] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 16640] ![27520, 26368, 20736, 16768] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 16768] ![27520, 26368, 20736, 16896] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 16896] ![27520, 26368, 20736, 17024] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 17024] ![27520, 26368, 20736, 17152] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 17152] ![27520, 26368, 20736, 17280] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 17280] ![27520, 26368, 20736, 17408] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 17408] ![27520, 26368, 20736, 17536] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 17536] ![27520, 26368, 20736, 17664] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 17664] ![27520, 26368, 20736, 17792] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 17792] ![27520, 26368, 20736, 17920] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 17920] ![27520, 26368, 20736, 18048] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 18048] ![27520, 26368, 20736, 18176] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 18176] ![27520, 26240, 20736, 18432] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 18432] ![27520, 26240, 20736, 18688] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 18688] ![27520, 26240, 20736, 18944] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 18944] ![27520, 26240, 20736, 19200] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 19200] ![27520, 26368, 20736, 19328] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 19328] ![27520, 26368, 20608, 19456] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 19456] ![27520, 26368, 20608, 19584] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 19584] ![27520, 26368, 20608, 19712] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 19712] ![27520, 26368, 20608, 19840] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 19840] ![27520, 26368, 20736, 19968] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 19968] ![27520, 26240, 20736, 20096] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 20096] ![27520, 26240, 20608, 20224] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 20352] ![27456, 26240, 20544, 20416] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20608, 19328] ![27520, 26368, 20736, 19456] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20608, 19456] ![27520, 26368, 20736, 19584] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20608, 19584] ![27520, 26368, 20736, 19712] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20608, 19712] ![27520, 26368, 20736, 19840] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20480, 20224] ![27520, 26240, 20544, 20352] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20544, 20224] ![27520, 26240, 20608, 20288] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20544, 20288] ![27520, 26240, 20608, 20320] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20608, 20096] ![27520, 26240, 20736, 20160] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20608, 20160] ![27520, 26240, 20672, 20224] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide),
    checkedHullFromEndpoints ![27392, 26112, 20672, 20160] ![27520, 26240, 20736, 20192] 12 0 (by decide)
      (by unfold PositiveOldResidualOn; decide)]

noncomputable def manifest58PartitionsAfterLeftInner : List HullPartition :=
  [⟨221, manifest58Hulls, by decide⟩, ⟨181, manifest58FreshHullsLeftInner, by decide⟩]

end ImbalancedChen.P1OriginalFourthManifest58HullSlice

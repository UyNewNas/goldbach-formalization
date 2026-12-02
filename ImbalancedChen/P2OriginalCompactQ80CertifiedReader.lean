import ImbalancedChen.P2OriginalCompactQ80NodeBlocks0624To0639

/-!
Exact F031 reader of the existing certified 256-node source blocks.
Median routing performs logarithmically many block comparisons; each final
lookup traverses at most one existing block. All 640 Rows suppliers are reused.
Unmatched indices retain the original sourceTable value. The constant prefix
uses its already proved source identity. No recurrence or node is recertified.
-/
namespace ImbalancedChen.P2OriginalCompactQ80CertifiedReader

open P2OriginalCompactQ80EncloserSourceOnly
open P2OriginalCompactQ80NodeBlockCertificate
open P2OriginalCompactQ80CertifiedNodes

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

inductive ReaderTree where
  | leaf (start : ℕ) (values : List Node)
      (hrows : Rows start values) (hlen : values.length = 256)
      (hmax : start+256 ≤ 196609)
  | branch (pivot : ℕ) (left right : ReaderTree)

def ReaderTree.read : ReaderTree → ℕ → Node
  | .leaf start values _ _ _, i =>
      if start ≤ i ∧ i < start+256 then
        values[i-start]?.getD initialNode
      else sourceTable i
  | .branch pivot left right, i =>
      if i < pivot then left.read i else right.read i

theorem ReaderTree.read_eq (tree : ReaderTree) (i : ℕ) :
    tree.read i = sourceTable i := by
  induction tree with
  | leaf start values hrows hlen hmax =>
      by_cases hi : start ≤ i ∧ i < start+256
      · have hj : i-start < values.length := by omega
        have hs : start+(i-start) = i := by omega
        have hv := rows_sourceTable_at start values hrows (i-start) values[i-start]
          (by omega) (List.getElem?_eq_getElem hj)
        simpa only [ReaderTree.read, if_pos hi, List.getElem?_eq_getElem hj,
          Option.getD_some, hs] using hv.symm
      · simp only [ReaderTree.read, if_neg hi]
  | branch pivot left right ihLeft ihRight =>
      simp only [ReaderTree.read, ihLeft, ihRight, ite_self]

@[noinline] private def readerPart0000 : ReaderTree :=
  (ReaderTree.branch 35329
  (ReaderTree.branch 34049
  (ReaderTree.branch 33281
  (ReaderTree.branch 33025
  (ReaderTree.leaf 32769 b0000 b0000_sound (by rfl) (by decide))
  (ReaderTree.leaf 33025 b0001 b0001_sound (by rfl) (by decide)))
  (ReaderTree.branch 33537
  (ReaderTree.leaf 33281 b0002 b0002_sound (by rfl) (by decide))
  (ReaderTree.branch 33793
  (ReaderTree.leaf 33537 b0003 b0003_sound (by rfl) (by decide))
  (ReaderTree.leaf 33793 b0004 b0004_sound (by rfl) (by decide)))))
  (ReaderTree.branch 34561
  (ReaderTree.branch 34305
  (ReaderTree.leaf 34049 b0005 b0005_sound (by rfl) (by decide))
  (ReaderTree.leaf 34305 b0006 b0006_sound (by rfl) (by decide)))
  (ReaderTree.branch 34817
  (ReaderTree.leaf 34561 b0007 b0007_sound (by rfl) (by decide))
  (ReaderTree.branch 35073
  (ReaderTree.leaf 34817 b0008 b0008_sound (by rfl) (by decide))
  (ReaderTree.leaf 35073 b0009 b0009_sound (by rfl) (by decide))))))
  (ReaderTree.branch 36609
  (ReaderTree.branch 35841
  (ReaderTree.branch 35585
  (ReaderTree.leaf 35329 b0010 b0010_sound (by rfl) (by decide))
  (ReaderTree.leaf 35585 b0011 b0011_sound (by rfl) (by decide)))
  (ReaderTree.branch 36097
  (ReaderTree.leaf 35841 b0012 b0012_sound (by rfl) (by decide))
  (ReaderTree.branch 36353
  (ReaderTree.leaf 36097 b0013 b0013_sound (by rfl) (by decide))
  (ReaderTree.leaf 36353 b0014 b0014_sound (by rfl) (by decide)))))
  (ReaderTree.branch 37121
  (ReaderTree.branch 36865
  (ReaderTree.leaf 36609 b0015 b0015_sound (by rfl) (by decide))
  (ReaderTree.leaf 36865 b0016 b0016_sound (by rfl) (by decide)))
  (ReaderTree.branch 37377
  (ReaderTree.leaf 37121 b0017 b0017_sound (by rfl) (by decide))
  (ReaderTree.branch 37633
  (ReaderTree.leaf 37377 b0018 b0018_sound (by rfl) (by decide))
  (ReaderTree.leaf 37633 b0019 b0019_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0001 : ReaderTree :=
  (ReaderTree.branch 40449
  (ReaderTree.branch 39169
  (ReaderTree.branch 38401
  (ReaderTree.branch 38145
  (ReaderTree.leaf 37889 b0020 b0020_sound (by rfl) (by decide))
  (ReaderTree.leaf 38145 b0021 b0021_sound (by rfl) (by decide)))
  (ReaderTree.branch 38657
  (ReaderTree.leaf 38401 b0022 b0022_sound (by rfl) (by decide))
  (ReaderTree.branch 38913
  (ReaderTree.leaf 38657 b0023 b0023_sound (by rfl) (by decide))
  (ReaderTree.leaf 38913 b0024 b0024_sound (by rfl) (by decide)))))
  (ReaderTree.branch 39681
  (ReaderTree.branch 39425
  (ReaderTree.leaf 39169 b0025 b0025_sound (by rfl) (by decide))
  (ReaderTree.leaf 39425 b0026 b0026_sound (by rfl) (by decide)))
  (ReaderTree.branch 39937
  (ReaderTree.leaf 39681 b0027 b0027_sound (by rfl) (by decide))
  (ReaderTree.branch 40193
  (ReaderTree.leaf 39937 b0028 b0028_sound (by rfl) (by decide))
  (ReaderTree.leaf 40193 b0029 b0029_sound (by rfl) (by decide))))))
  (ReaderTree.branch 41729
  (ReaderTree.branch 40961
  (ReaderTree.branch 40705
  (ReaderTree.leaf 40449 b0030 b0030_sound (by rfl) (by decide))
  (ReaderTree.leaf 40705 b0031 b0031_sound (by rfl) (by decide)))
  (ReaderTree.branch 41217
  (ReaderTree.leaf 40961 b0032 b0032_sound (by rfl) (by decide))
  (ReaderTree.branch 41473
  (ReaderTree.leaf 41217 b0033 b0033_sound (by rfl) (by decide))
  (ReaderTree.leaf 41473 b0034 b0034_sound (by rfl) (by decide)))))
  (ReaderTree.branch 42241
  (ReaderTree.branch 41985
  (ReaderTree.leaf 41729 b0035 b0035_sound (by rfl) (by decide))
  (ReaderTree.leaf 41985 b0036 b0036_sound (by rfl) (by decide)))
  (ReaderTree.branch 42497
  (ReaderTree.leaf 42241 b0037 b0037_sound (by rfl) (by decide))
  (ReaderTree.branch 42753
  (ReaderTree.leaf 42497 b0038 b0038_sound (by rfl) (by decide))
  (ReaderTree.leaf 42753 b0039 b0039_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0002 : ReaderTree :=
  (ReaderTree.branch 37889
  readerPart0000
  readerPart0001)

@[noinline] private def readerPart0003 : ReaderTree :=
  (ReaderTree.branch 45569
  (ReaderTree.branch 44289
  (ReaderTree.branch 43521
  (ReaderTree.branch 43265
  (ReaderTree.leaf 43009 b0040 b0040_sound (by rfl) (by decide))
  (ReaderTree.leaf 43265 b0041 b0041_sound (by rfl) (by decide)))
  (ReaderTree.branch 43777
  (ReaderTree.leaf 43521 b0042 b0042_sound (by rfl) (by decide))
  (ReaderTree.branch 44033
  (ReaderTree.leaf 43777 b0043 b0043_sound (by rfl) (by decide))
  (ReaderTree.leaf 44033 b0044 b0044_sound (by rfl) (by decide)))))
  (ReaderTree.branch 44801
  (ReaderTree.branch 44545
  (ReaderTree.leaf 44289 b0045 b0045_sound (by rfl) (by decide))
  (ReaderTree.leaf 44545 b0046 b0046_sound (by rfl) (by decide)))
  (ReaderTree.branch 45057
  (ReaderTree.leaf 44801 b0047 b0047_sound (by rfl) (by decide))
  (ReaderTree.branch 45313
  (ReaderTree.leaf 45057 b0048 b0048_sound (by rfl) (by decide))
  (ReaderTree.leaf 45313 b0049 b0049_sound (by rfl) (by decide))))))
  (ReaderTree.branch 46849
  (ReaderTree.branch 46081
  (ReaderTree.branch 45825
  (ReaderTree.leaf 45569 b0050 b0050_sound (by rfl) (by decide))
  (ReaderTree.leaf 45825 b0051 b0051_sound (by rfl) (by decide)))
  (ReaderTree.branch 46337
  (ReaderTree.leaf 46081 b0052 b0052_sound (by rfl) (by decide))
  (ReaderTree.branch 46593
  (ReaderTree.leaf 46337 b0053 b0053_sound (by rfl) (by decide))
  (ReaderTree.leaf 46593 b0054 b0054_sound (by rfl) (by decide)))))
  (ReaderTree.branch 47361
  (ReaderTree.branch 47105
  (ReaderTree.leaf 46849 b0055 b0055_sound (by rfl) (by decide))
  (ReaderTree.leaf 47105 b0056 b0056_sound (by rfl) (by decide)))
  (ReaderTree.branch 47617
  (ReaderTree.leaf 47361 b0057 b0057_sound (by rfl) (by decide))
  (ReaderTree.branch 47873
  (ReaderTree.leaf 47617 b0058 b0058_sound (by rfl) (by decide))
  (ReaderTree.leaf 47873 b0059 b0059_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0004 : ReaderTree :=
  (ReaderTree.branch 50689
  (ReaderTree.branch 49409
  (ReaderTree.branch 48641
  (ReaderTree.branch 48385
  (ReaderTree.leaf 48129 b0060 b0060_sound (by rfl) (by decide))
  (ReaderTree.leaf 48385 b0061 b0061_sound (by rfl) (by decide)))
  (ReaderTree.branch 48897
  (ReaderTree.leaf 48641 b0062 b0062_sound (by rfl) (by decide))
  (ReaderTree.branch 49153
  (ReaderTree.leaf 48897 b0063 b0063_sound (by rfl) (by decide))
  (ReaderTree.leaf 49153 b0064 b0064_sound (by rfl) (by decide)))))
  (ReaderTree.branch 49921
  (ReaderTree.branch 49665
  (ReaderTree.leaf 49409 b0065 b0065_sound (by rfl) (by decide))
  (ReaderTree.leaf 49665 b0066 b0066_sound (by rfl) (by decide)))
  (ReaderTree.branch 50177
  (ReaderTree.leaf 49921 b0067 b0067_sound (by rfl) (by decide))
  (ReaderTree.branch 50433
  (ReaderTree.leaf 50177 b0068 b0068_sound (by rfl) (by decide))
  (ReaderTree.leaf 50433 b0069 b0069_sound (by rfl) (by decide))))))
  (ReaderTree.branch 51969
  (ReaderTree.branch 51201
  (ReaderTree.branch 50945
  (ReaderTree.leaf 50689 b0070 b0070_sound (by rfl) (by decide))
  (ReaderTree.leaf 50945 b0071 b0071_sound (by rfl) (by decide)))
  (ReaderTree.branch 51457
  (ReaderTree.leaf 51201 b0072 b0072_sound (by rfl) (by decide))
  (ReaderTree.branch 51713
  (ReaderTree.leaf 51457 b0073 b0073_sound (by rfl) (by decide))
  (ReaderTree.leaf 51713 b0074 b0074_sound (by rfl) (by decide)))))
  (ReaderTree.branch 52481
  (ReaderTree.branch 52225
  (ReaderTree.leaf 51969 b0075 b0075_sound (by rfl) (by decide))
  (ReaderTree.leaf 52225 b0076 b0076_sound (by rfl) (by decide)))
  (ReaderTree.branch 52737
  (ReaderTree.leaf 52481 b0077 b0077_sound (by rfl) (by decide))
  (ReaderTree.branch 52993
  (ReaderTree.leaf 52737 b0078 b0078_sound (by rfl) (by decide))
  (ReaderTree.leaf 52993 b0079 b0079_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0005 : ReaderTree :=
  (ReaderTree.branch 48129
  readerPart0003
  readerPart0004)

@[noinline] private def readerPart0006 : ReaderTree :=
  (ReaderTree.branch 55809
  (ReaderTree.branch 54529
  (ReaderTree.branch 53761
  (ReaderTree.branch 53505
  (ReaderTree.leaf 53249 b0080 b0080_sound (by rfl) (by decide))
  (ReaderTree.leaf 53505 b0081 b0081_sound (by rfl) (by decide)))
  (ReaderTree.branch 54017
  (ReaderTree.leaf 53761 b0082 b0082_sound (by rfl) (by decide))
  (ReaderTree.branch 54273
  (ReaderTree.leaf 54017 b0083 b0083_sound (by rfl) (by decide))
  (ReaderTree.leaf 54273 b0084 b0084_sound (by rfl) (by decide)))))
  (ReaderTree.branch 55041
  (ReaderTree.branch 54785
  (ReaderTree.leaf 54529 b0085 b0085_sound (by rfl) (by decide))
  (ReaderTree.leaf 54785 b0086 b0086_sound (by rfl) (by decide)))
  (ReaderTree.branch 55297
  (ReaderTree.leaf 55041 b0087 b0087_sound (by rfl) (by decide))
  (ReaderTree.branch 55553
  (ReaderTree.leaf 55297 b0088 b0088_sound (by rfl) (by decide))
  (ReaderTree.leaf 55553 b0089 b0089_sound (by rfl) (by decide))))))
  (ReaderTree.branch 57089
  (ReaderTree.branch 56321
  (ReaderTree.branch 56065
  (ReaderTree.leaf 55809 b0090 b0090_sound (by rfl) (by decide))
  (ReaderTree.leaf 56065 b0091 b0091_sound (by rfl) (by decide)))
  (ReaderTree.branch 56577
  (ReaderTree.leaf 56321 b0092 b0092_sound (by rfl) (by decide))
  (ReaderTree.branch 56833
  (ReaderTree.leaf 56577 b0093 b0093_sound (by rfl) (by decide))
  (ReaderTree.leaf 56833 b0094 b0094_sound (by rfl) (by decide)))))
  (ReaderTree.branch 57601
  (ReaderTree.branch 57345
  (ReaderTree.leaf 57089 b0095 b0095_sound (by rfl) (by decide))
  (ReaderTree.leaf 57345 b0096 b0096_sound (by rfl) (by decide)))
  (ReaderTree.branch 57857
  (ReaderTree.leaf 57601 b0097 b0097_sound (by rfl) (by decide))
  (ReaderTree.branch 58113
  (ReaderTree.leaf 57857 b0098 b0098_sound (by rfl) (by decide))
  (ReaderTree.leaf 58113 b0099 b0099_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0007 : ReaderTree :=
  (ReaderTree.branch 60929
  (ReaderTree.branch 59649
  (ReaderTree.branch 58881
  (ReaderTree.branch 58625
  (ReaderTree.leaf 58369 b0100 b0100_sound (by rfl) (by decide))
  (ReaderTree.leaf 58625 b0101 b0101_sound (by rfl) (by decide)))
  (ReaderTree.branch 59137
  (ReaderTree.leaf 58881 b0102 b0102_sound (by rfl) (by decide))
  (ReaderTree.branch 59393
  (ReaderTree.leaf 59137 b0103 b0103_sound (by rfl) (by decide))
  (ReaderTree.leaf 59393 b0104 b0104_sound (by rfl) (by decide)))))
  (ReaderTree.branch 60161
  (ReaderTree.branch 59905
  (ReaderTree.leaf 59649 b0105 b0105_sound (by rfl) (by decide))
  (ReaderTree.leaf 59905 b0106 b0106_sound (by rfl) (by decide)))
  (ReaderTree.branch 60417
  (ReaderTree.leaf 60161 b0107 b0107_sound (by rfl) (by decide))
  (ReaderTree.branch 60673
  (ReaderTree.leaf 60417 b0108 b0108_sound (by rfl) (by decide))
  (ReaderTree.leaf 60673 b0109 b0109_sound (by rfl) (by decide))))))
  (ReaderTree.branch 62209
  (ReaderTree.branch 61441
  (ReaderTree.branch 61185
  (ReaderTree.leaf 60929 b0110 b0110_sound (by rfl) (by decide))
  (ReaderTree.leaf 61185 b0111 b0111_sound (by rfl) (by decide)))
  (ReaderTree.branch 61697
  (ReaderTree.leaf 61441 b0112 b0112_sound (by rfl) (by decide))
  (ReaderTree.branch 61953
  (ReaderTree.leaf 61697 b0113 b0113_sound (by rfl) (by decide))
  (ReaderTree.leaf 61953 b0114 b0114_sound (by rfl) (by decide)))))
  (ReaderTree.branch 62721
  (ReaderTree.branch 62465
  (ReaderTree.leaf 62209 b0115 b0115_sound (by rfl) (by decide))
  (ReaderTree.leaf 62465 b0116 b0116_sound (by rfl) (by decide)))
  (ReaderTree.branch 62977
  (ReaderTree.leaf 62721 b0117 b0117_sound (by rfl) (by decide))
  (ReaderTree.branch 63233
  (ReaderTree.leaf 62977 b0118 b0118_sound (by rfl) (by decide))
  (ReaderTree.leaf 63233 b0119 b0119_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0008 : ReaderTree :=
  (ReaderTree.branch 58369
  readerPart0006
  readerPart0007)

@[noinline] private def readerPart0009 : ReaderTree :=
  (ReaderTree.branch 66049
  (ReaderTree.branch 64769
  (ReaderTree.branch 64001
  (ReaderTree.branch 63745
  (ReaderTree.leaf 63489 b0120 b0120_sound (by rfl) (by decide))
  (ReaderTree.leaf 63745 b0121 b0121_sound (by rfl) (by decide)))
  (ReaderTree.branch 64257
  (ReaderTree.leaf 64001 b0122 b0122_sound (by rfl) (by decide))
  (ReaderTree.branch 64513
  (ReaderTree.leaf 64257 b0123 b0123_sound (by rfl) (by decide))
  (ReaderTree.leaf 64513 b0124 b0124_sound (by rfl) (by decide)))))
  (ReaderTree.branch 65281
  (ReaderTree.branch 65025
  (ReaderTree.leaf 64769 b0125 b0125_sound (by rfl) (by decide))
  (ReaderTree.leaf 65025 b0126 b0126_sound (by rfl) (by decide)))
  (ReaderTree.branch 65537
  (ReaderTree.leaf 65281 b0127 b0127_sound (by rfl) (by decide))
  (ReaderTree.branch 65793
  (ReaderTree.leaf 65537 b0128 b0128_sound (by rfl) (by decide))
  (ReaderTree.leaf 65793 b0129 b0129_sound (by rfl) (by decide))))))
  (ReaderTree.branch 67329
  (ReaderTree.branch 66561
  (ReaderTree.branch 66305
  (ReaderTree.leaf 66049 b0130 b0130_sound (by rfl) (by decide))
  (ReaderTree.leaf 66305 b0131 b0131_sound (by rfl) (by decide)))
  (ReaderTree.branch 66817
  (ReaderTree.leaf 66561 b0132 b0132_sound (by rfl) (by decide))
  (ReaderTree.branch 67073
  (ReaderTree.leaf 66817 b0133 b0133_sound (by rfl) (by decide))
  (ReaderTree.leaf 67073 b0134 b0134_sound (by rfl) (by decide)))))
  (ReaderTree.branch 67841
  (ReaderTree.branch 67585
  (ReaderTree.leaf 67329 b0135 b0135_sound (by rfl) (by decide))
  (ReaderTree.leaf 67585 b0136 b0136_sound (by rfl) (by decide)))
  (ReaderTree.branch 68097
  (ReaderTree.leaf 67841 b0137 b0137_sound (by rfl) (by decide))
  (ReaderTree.branch 68353
  (ReaderTree.leaf 68097 b0138 b0138_sound (by rfl) (by decide))
  (ReaderTree.leaf 68353 b0139 b0139_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0010 : ReaderTree :=
  (ReaderTree.branch 71169
  (ReaderTree.branch 69889
  (ReaderTree.branch 69121
  (ReaderTree.branch 68865
  (ReaderTree.leaf 68609 b0140 b0140_sound (by rfl) (by decide))
  (ReaderTree.leaf 68865 b0141 b0141_sound (by rfl) (by decide)))
  (ReaderTree.branch 69377
  (ReaderTree.leaf 69121 b0142 b0142_sound (by rfl) (by decide))
  (ReaderTree.branch 69633
  (ReaderTree.leaf 69377 b0143 b0143_sound (by rfl) (by decide))
  (ReaderTree.leaf 69633 b0144 b0144_sound (by rfl) (by decide)))))
  (ReaderTree.branch 70401
  (ReaderTree.branch 70145
  (ReaderTree.leaf 69889 b0145 b0145_sound (by rfl) (by decide))
  (ReaderTree.leaf 70145 b0146 b0146_sound (by rfl) (by decide)))
  (ReaderTree.branch 70657
  (ReaderTree.leaf 70401 b0147 b0147_sound (by rfl) (by decide))
  (ReaderTree.branch 70913
  (ReaderTree.leaf 70657 b0148 b0148_sound (by rfl) (by decide))
  (ReaderTree.leaf 70913 b0149 b0149_sound (by rfl) (by decide))))))
  (ReaderTree.branch 72449
  (ReaderTree.branch 71681
  (ReaderTree.branch 71425
  (ReaderTree.leaf 71169 b0150 b0150_sound (by rfl) (by decide))
  (ReaderTree.leaf 71425 b0151 b0151_sound (by rfl) (by decide)))
  (ReaderTree.branch 71937
  (ReaderTree.leaf 71681 b0152 b0152_sound (by rfl) (by decide))
  (ReaderTree.branch 72193
  (ReaderTree.leaf 71937 b0153 b0153_sound (by rfl) (by decide))
  (ReaderTree.leaf 72193 b0154 b0154_sound (by rfl) (by decide)))))
  (ReaderTree.branch 72961
  (ReaderTree.branch 72705
  (ReaderTree.leaf 72449 b0155 b0155_sound (by rfl) (by decide))
  (ReaderTree.leaf 72705 b0156 b0156_sound (by rfl) (by decide)))
  (ReaderTree.branch 73217
  (ReaderTree.leaf 72961 b0157 b0157_sound (by rfl) (by decide))
  (ReaderTree.branch 73473
  (ReaderTree.leaf 73217 b0158 b0158_sound (by rfl) (by decide))
  (ReaderTree.leaf 73473 b0159 b0159_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0011 : ReaderTree :=
  (ReaderTree.branch 68609
  readerPart0009
  readerPart0010)

@[noinline] private def readerPart0012 : ReaderTree :=
  (ReaderTree.branch 76289
  (ReaderTree.branch 75009
  (ReaderTree.branch 74241
  (ReaderTree.branch 73985
  (ReaderTree.leaf 73729 b0160 b0160_sound (by rfl) (by decide))
  (ReaderTree.leaf 73985 b0161 b0161_sound (by rfl) (by decide)))
  (ReaderTree.branch 74497
  (ReaderTree.leaf 74241 b0162 b0162_sound (by rfl) (by decide))
  (ReaderTree.branch 74753
  (ReaderTree.leaf 74497 b0163 b0163_sound (by rfl) (by decide))
  (ReaderTree.leaf 74753 b0164 b0164_sound (by rfl) (by decide)))))
  (ReaderTree.branch 75521
  (ReaderTree.branch 75265
  (ReaderTree.leaf 75009 b0165 b0165_sound (by rfl) (by decide))
  (ReaderTree.leaf 75265 b0166 b0166_sound (by rfl) (by decide)))
  (ReaderTree.branch 75777
  (ReaderTree.leaf 75521 b0167 b0167_sound (by rfl) (by decide))
  (ReaderTree.branch 76033
  (ReaderTree.leaf 75777 b0168 b0168_sound (by rfl) (by decide))
  (ReaderTree.leaf 76033 b0169 b0169_sound (by rfl) (by decide))))))
  (ReaderTree.branch 77569
  (ReaderTree.branch 76801
  (ReaderTree.branch 76545
  (ReaderTree.leaf 76289 b0170 b0170_sound (by rfl) (by decide))
  (ReaderTree.leaf 76545 b0171 b0171_sound (by rfl) (by decide)))
  (ReaderTree.branch 77057
  (ReaderTree.leaf 76801 b0172 b0172_sound (by rfl) (by decide))
  (ReaderTree.branch 77313
  (ReaderTree.leaf 77057 b0173 b0173_sound (by rfl) (by decide))
  (ReaderTree.leaf 77313 b0174 b0174_sound (by rfl) (by decide)))))
  (ReaderTree.branch 78081
  (ReaderTree.branch 77825
  (ReaderTree.leaf 77569 b0175 b0175_sound (by rfl) (by decide))
  (ReaderTree.leaf 77825 b0176 b0176_sound (by rfl) (by decide)))
  (ReaderTree.branch 78337
  (ReaderTree.leaf 78081 b0177 b0177_sound (by rfl) (by decide))
  (ReaderTree.branch 78593
  (ReaderTree.leaf 78337 b0178 b0178_sound (by rfl) (by decide))
  (ReaderTree.leaf 78593 b0179 b0179_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0013 : ReaderTree :=
  (ReaderTree.branch 81409
  (ReaderTree.branch 80129
  (ReaderTree.branch 79361
  (ReaderTree.branch 79105
  (ReaderTree.leaf 78849 b0180 b0180_sound (by rfl) (by decide))
  (ReaderTree.leaf 79105 b0181 b0181_sound (by rfl) (by decide)))
  (ReaderTree.branch 79617
  (ReaderTree.leaf 79361 b0182 b0182_sound (by rfl) (by decide))
  (ReaderTree.branch 79873
  (ReaderTree.leaf 79617 b0183 b0183_sound (by rfl) (by decide))
  (ReaderTree.leaf 79873 b0184 b0184_sound (by rfl) (by decide)))))
  (ReaderTree.branch 80641
  (ReaderTree.branch 80385
  (ReaderTree.leaf 80129 b0185 b0185_sound (by rfl) (by decide))
  (ReaderTree.leaf 80385 b0186 b0186_sound (by rfl) (by decide)))
  (ReaderTree.branch 80897
  (ReaderTree.leaf 80641 b0187 b0187_sound (by rfl) (by decide))
  (ReaderTree.branch 81153
  (ReaderTree.leaf 80897 b0188 b0188_sound (by rfl) (by decide))
  (ReaderTree.leaf 81153 b0189 b0189_sound (by rfl) (by decide))))))
  (ReaderTree.branch 82689
  (ReaderTree.branch 81921
  (ReaderTree.branch 81665
  (ReaderTree.leaf 81409 b0190 b0190_sound (by rfl) (by decide))
  (ReaderTree.leaf 81665 b0191 b0191_sound (by rfl) (by decide)))
  (ReaderTree.branch 82177
  (ReaderTree.leaf 81921 b0192 b0192_sound (by rfl) (by decide))
  (ReaderTree.branch 82433
  (ReaderTree.leaf 82177 b0193 b0193_sound (by rfl) (by decide))
  (ReaderTree.leaf 82433 b0194 b0194_sound (by rfl) (by decide)))))
  (ReaderTree.branch 83201
  (ReaderTree.branch 82945
  (ReaderTree.leaf 82689 b0195 b0195_sound (by rfl) (by decide))
  (ReaderTree.leaf 82945 b0196 b0196_sound (by rfl) (by decide)))
  (ReaderTree.branch 83457
  (ReaderTree.leaf 83201 b0197 b0197_sound (by rfl) (by decide))
  (ReaderTree.branch 83713
  (ReaderTree.leaf 83457 b0198 b0198_sound (by rfl) (by decide))
  (ReaderTree.leaf 83713 b0199 b0199_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0014 : ReaderTree :=
  (ReaderTree.branch 78849
  readerPart0012
  readerPart0013)

@[noinline] private def readerPart0015 : ReaderTree :=
  (ReaderTree.branch 86529
  (ReaderTree.branch 85249
  (ReaderTree.branch 84481
  (ReaderTree.branch 84225
  (ReaderTree.leaf 83969 b0200 b0200_sound (by rfl) (by decide))
  (ReaderTree.leaf 84225 b0201 b0201_sound (by rfl) (by decide)))
  (ReaderTree.branch 84737
  (ReaderTree.leaf 84481 b0202 b0202_sound (by rfl) (by decide))
  (ReaderTree.branch 84993
  (ReaderTree.leaf 84737 b0203 b0203_sound (by rfl) (by decide))
  (ReaderTree.leaf 84993 b0204 b0204_sound (by rfl) (by decide)))))
  (ReaderTree.branch 85761
  (ReaderTree.branch 85505
  (ReaderTree.leaf 85249 b0205 b0205_sound (by rfl) (by decide))
  (ReaderTree.leaf 85505 b0206 b0206_sound (by rfl) (by decide)))
  (ReaderTree.branch 86017
  (ReaderTree.leaf 85761 b0207 b0207_sound (by rfl) (by decide))
  (ReaderTree.branch 86273
  (ReaderTree.leaf 86017 b0208 b0208_sound (by rfl) (by decide))
  (ReaderTree.leaf 86273 b0209 b0209_sound (by rfl) (by decide))))))
  (ReaderTree.branch 87809
  (ReaderTree.branch 87041
  (ReaderTree.branch 86785
  (ReaderTree.leaf 86529 b0210 b0210_sound (by rfl) (by decide))
  (ReaderTree.leaf 86785 b0211 b0211_sound (by rfl) (by decide)))
  (ReaderTree.branch 87297
  (ReaderTree.leaf 87041 b0212 b0212_sound (by rfl) (by decide))
  (ReaderTree.branch 87553
  (ReaderTree.leaf 87297 b0213 b0213_sound (by rfl) (by decide))
  (ReaderTree.leaf 87553 b0214 b0214_sound (by rfl) (by decide)))))
  (ReaderTree.branch 88321
  (ReaderTree.branch 88065
  (ReaderTree.leaf 87809 b0215 b0215_sound (by rfl) (by decide))
  (ReaderTree.leaf 88065 b0216 b0216_sound (by rfl) (by decide)))
  (ReaderTree.branch 88577
  (ReaderTree.leaf 88321 b0217 b0217_sound (by rfl) (by decide))
  (ReaderTree.branch 88833
  (ReaderTree.leaf 88577 b0218 b0218_sound (by rfl) (by decide))
  (ReaderTree.leaf 88833 b0219 b0219_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0016 : ReaderTree :=
  (ReaderTree.branch 91649
  (ReaderTree.branch 90369
  (ReaderTree.branch 89601
  (ReaderTree.branch 89345
  (ReaderTree.leaf 89089 b0220 b0220_sound (by rfl) (by decide))
  (ReaderTree.leaf 89345 b0221 b0221_sound (by rfl) (by decide)))
  (ReaderTree.branch 89857
  (ReaderTree.leaf 89601 b0222 b0222_sound (by rfl) (by decide))
  (ReaderTree.branch 90113
  (ReaderTree.leaf 89857 b0223 b0223_sound (by rfl) (by decide))
  (ReaderTree.leaf 90113 b0224 b0224_sound (by rfl) (by decide)))))
  (ReaderTree.branch 90881
  (ReaderTree.branch 90625
  (ReaderTree.leaf 90369 b0225 b0225_sound (by rfl) (by decide))
  (ReaderTree.leaf 90625 b0226 b0226_sound (by rfl) (by decide)))
  (ReaderTree.branch 91137
  (ReaderTree.leaf 90881 b0227 b0227_sound (by rfl) (by decide))
  (ReaderTree.branch 91393
  (ReaderTree.leaf 91137 b0228 b0228_sound (by rfl) (by decide))
  (ReaderTree.leaf 91393 b0229 b0229_sound (by rfl) (by decide))))))
  (ReaderTree.branch 92929
  (ReaderTree.branch 92161
  (ReaderTree.branch 91905
  (ReaderTree.leaf 91649 b0230 b0230_sound (by rfl) (by decide))
  (ReaderTree.leaf 91905 b0231 b0231_sound (by rfl) (by decide)))
  (ReaderTree.branch 92417
  (ReaderTree.leaf 92161 b0232 b0232_sound (by rfl) (by decide))
  (ReaderTree.branch 92673
  (ReaderTree.leaf 92417 b0233 b0233_sound (by rfl) (by decide))
  (ReaderTree.leaf 92673 b0234 b0234_sound (by rfl) (by decide)))))
  (ReaderTree.branch 93441
  (ReaderTree.branch 93185
  (ReaderTree.leaf 92929 b0235 b0235_sound (by rfl) (by decide))
  (ReaderTree.leaf 93185 b0236 b0236_sound (by rfl) (by decide)))
  (ReaderTree.branch 93697
  (ReaderTree.leaf 93441 b0237 b0237_sound (by rfl) (by decide))
  (ReaderTree.branch 93953
  (ReaderTree.leaf 93697 b0238 b0238_sound (by rfl) (by decide))
  (ReaderTree.leaf 93953 b0239 b0239_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0017 : ReaderTree :=
  (ReaderTree.branch 89089
  readerPart0015
  readerPart0016)

@[noinline] private def readerPart0018 : ReaderTree :=
  (ReaderTree.branch 96769
  (ReaderTree.branch 95489
  (ReaderTree.branch 94721
  (ReaderTree.branch 94465
  (ReaderTree.leaf 94209 b0240 b0240_sound (by rfl) (by decide))
  (ReaderTree.leaf 94465 b0241 b0241_sound (by rfl) (by decide)))
  (ReaderTree.branch 94977
  (ReaderTree.leaf 94721 b0242 b0242_sound (by rfl) (by decide))
  (ReaderTree.branch 95233
  (ReaderTree.leaf 94977 b0243 b0243_sound (by rfl) (by decide))
  (ReaderTree.leaf 95233 b0244 b0244_sound (by rfl) (by decide)))))
  (ReaderTree.branch 96001
  (ReaderTree.branch 95745
  (ReaderTree.leaf 95489 b0245 b0245_sound (by rfl) (by decide))
  (ReaderTree.leaf 95745 b0246 b0246_sound (by rfl) (by decide)))
  (ReaderTree.branch 96257
  (ReaderTree.leaf 96001 b0247 b0247_sound (by rfl) (by decide))
  (ReaderTree.branch 96513
  (ReaderTree.leaf 96257 b0248 b0248_sound (by rfl) (by decide))
  (ReaderTree.leaf 96513 b0249 b0249_sound (by rfl) (by decide))))))
  (ReaderTree.branch 98049
  (ReaderTree.branch 97281
  (ReaderTree.branch 97025
  (ReaderTree.leaf 96769 b0250 b0250_sound (by rfl) (by decide))
  (ReaderTree.leaf 97025 b0251 b0251_sound (by rfl) (by decide)))
  (ReaderTree.branch 97537
  (ReaderTree.leaf 97281 b0252 b0252_sound (by rfl) (by decide))
  (ReaderTree.branch 97793
  (ReaderTree.leaf 97537 b0253 b0253_sound (by rfl) (by decide))
  (ReaderTree.leaf 97793 b0254 b0254_sound (by rfl) (by decide)))))
  (ReaderTree.branch 98561
  (ReaderTree.branch 98305
  (ReaderTree.leaf 98049 b0255 b0255_sound (by rfl) (by decide))
  (ReaderTree.leaf 98305 b0256 b0256_sound (by rfl) (by decide)))
  (ReaderTree.branch 98817
  (ReaderTree.leaf 98561 b0257 b0257_sound (by rfl) (by decide))
  (ReaderTree.branch 99073
  (ReaderTree.leaf 98817 b0258 b0258_sound (by rfl) (by decide))
  (ReaderTree.leaf 99073 b0259 b0259_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0019 : ReaderTree :=
  (ReaderTree.branch 101889
  (ReaderTree.branch 100609
  (ReaderTree.branch 99841
  (ReaderTree.branch 99585
  (ReaderTree.leaf 99329 b0260 b0260_sound (by rfl) (by decide))
  (ReaderTree.leaf 99585 b0261 b0261_sound (by rfl) (by decide)))
  (ReaderTree.branch 100097
  (ReaderTree.leaf 99841 b0262 b0262_sound (by rfl) (by decide))
  (ReaderTree.branch 100353
  (ReaderTree.leaf 100097 b0263 b0263_sound (by rfl) (by decide))
  (ReaderTree.leaf 100353 b0264 b0264_sound (by rfl) (by decide)))))
  (ReaderTree.branch 101121
  (ReaderTree.branch 100865
  (ReaderTree.leaf 100609 b0265 b0265_sound (by rfl) (by decide))
  (ReaderTree.leaf 100865 b0266 b0266_sound (by rfl) (by decide)))
  (ReaderTree.branch 101377
  (ReaderTree.leaf 101121 b0267 b0267_sound (by rfl) (by decide))
  (ReaderTree.branch 101633
  (ReaderTree.leaf 101377 b0268 b0268_sound (by rfl) (by decide))
  (ReaderTree.leaf 101633 b0269 b0269_sound (by rfl) (by decide))))))
  (ReaderTree.branch 103169
  (ReaderTree.branch 102401
  (ReaderTree.branch 102145
  (ReaderTree.leaf 101889 b0270 b0270_sound (by rfl) (by decide))
  (ReaderTree.leaf 102145 b0271 b0271_sound (by rfl) (by decide)))
  (ReaderTree.branch 102657
  (ReaderTree.leaf 102401 b0272 b0272_sound (by rfl) (by decide))
  (ReaderTree.branch 102913
  (ReaderTree.leaf 102657 b0273 b0273_sound (by rfl) (by decide))
  (ReaderTree.leaf 102913 b0274 b0274_sound (by rfl) (by decide)))))
  (ReaderTree.branch 103681
  (ReaderTree.branch 103425
  (ReaderTree.leaf 103169 b0275 b0275_sound (by rfl) (by decide))
  (ReaderTree.leaf 103425 b0276 b0276_sound (by rfl) (by decide)))
  (ReaderTree.branch 103937
  (ReaderTree.leaf 103681 b0277 b0277_sound (by rfl) (by decide))
  (ReaderTree.branch 104193
  (ReaderTree.leaf 103937 b0278 b0278_sound (by rfl) (by decide))
  (ReaderTree.leaf 104193 b0279 b0279_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0020 : ReaderTree :=
  (ReaderTree.branch 99329
  readerPart0018
  readerPart0019)

@[noinline] private def readerPart0021 : ReaderTree :=
  (ReaderTree.branch 107009
  (ReaderTree.branch 105729
  (ReaderTree.branch 104961
  (ReaderTree.branch 104705
  (ReaderTree.leaf 104449 b0280 b0280_sound (by rfl) (by decide))
  (ReaderTree.leaf 104705 b0281 b0281_sound (by rfl) (by decide)))
  (ReaderTree.branch 105217
  (ReaderTree.leaf 104961 b0282 b0282_sound (by rfl) (by decide))
  (ReaderTree.branch 105473
  (ReaderTree.leaf 105217 b0283 b0283_sound (by rfl) (by decide))
  (ReaderTree.leaf 105473 b0284 b0284_sound (by rfl) (by decide)))))
  (ReaderTree.branch 106241
  (ReaderTree.branch 105985
  (ReaderTree.leaf 105729 b0285 b0285_sound (by rfl) (by decide))
  (ReaderTree.leaf 105985 b0286 b0286_sound (by rfl) (by decide)))
  (ReaderTree.branch 106497
  (ReaderTree.leaf 106241 b0287 b0287_sound (by rfl) (by decide))
  (ReaderTree.branch 106753
  (ReaderTree.leaf 106497 b0288 b0288_sound (by rfl) (by decide))
  (ReaderTree.leaf 106753 b0289 b0289_sound (by rfl) (by decide))))))
  (ReaderTree.branch 108289
  (ReaderTree.branch 107521
  (ReaderTree.branch 107265
  (ReaderTree.leaf 107009 b0290 b0290_sound (by rfl) (by decide))
  (ReaderTree.leaf 107265 b0291 b0291_sound (by rfl) (by decide)))
  (ReaderTree.branch 107777
  (ReaderTree.leaf 107521 b0292 b0292_sound (by rfl) (by decide))
  (ReaderTree.branch 108033
  (ReaderTree.leaf 107777 b0293 b0293_sound (by rfl) (by decide))
  (ReaderTree.leaf 108033 b0294 b0294_sound (by rfl) (by decide)))))
  (ReaderTree.branch 108801
  (ReaderTree.branch 108545
  (ReaderTree.leaf 108289 b0295 b0295_sound (by rfl) (by decide))
  (ReaderTree.leaf 108545 b0296 b0296_sound (by rfl) (by decide)))
  (ReaderTree.branch 109057
  (ReaderTree.leaf 108801 b0297 b0297_sound (by rfl) (by decide))
  (ReaderTree.branch 109313
  (ReaderTree.leaf 109057 b0298 b0298_sound (by rfl) (by decide))
  (ReaderTree.leaf 109313 b0299 b0299_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0022 : ReaderTree :=
  (ReaderTree.branch 112129
  (ReaderTree.branch 110849
  (ReaderTree.branch 110081
  (ReaderTree.branch 109825
  (ReaderTree.leaf 109569 b0300 b0300_sound (by rfl) (by decide))
  (ReaderTree.leaf 109825 b0301 b0301_sound (by rfl) (by decide)))
  (ReaderTree.branch 110337
  (ReaderTree.leaf 110081 b0302 b0302_sound (by rfl) (by decide))
  (ReaderTree.branch 110593
  (ReaderTree.leaf 110337 b0303 b0303_sound (by rfl) (by decide))
  (ReaderTree.leaf 110593 b0304 b0304_sound (by rfl) (by decide)))))
  (ReaderTree.branch 111361
  (ReaderTree.branch 111105
  (ReaderTree.leaf 110849 b0305 b0305_sound (by rfl) (by decide))
  (ReaderTree.leaf 111105 b0306 b0306_sound (by rfl) (by decide)))
  (ReaderTree.branch 111617
  (ReaderTree.leaf 111361 b0307 b0307_sound (by rfl) (by decide))
  (ReaderTree.branch 111873
  (ReaderTree.leaf 111617 b0308 b0308_sound (by rfl) (by decide))
  (ReaderTree.leaf 111873 b0309 b0309_sound (by rfl) (by decide))))))
  (ReaderTree.branch 113409
  (ReaderTree.branch 112641
  (ReaderTree.branch 112385
  (ReaderTree.leaf 112129 b0310 b0310_sound (by rfl) (by decide))
  (ReaderTree.leaf 112385 b0311 b0311_sound (by rfl) (by decide)))
  (ReaderTree.branch 112897
  (ReaderTree.leaf 112641 b0312 b0312_sound (by rfl) (by decide))
  (ReaderTree.branch 113153
  (ReaderTree.leaf 112897 b0313 b0313_sound (by rfl) (by decide))
  (ReaderTree.leaf 113153 b0314 b0314_sound (by rfl) (by decide)))))
  (ReaderTree.branch 113921
  (ReaderTree.branch 113665
  (ReaderTree.leaf 113409 b0315 b0315_sound (by rfl) (by decide))
  (ReaderTree.leaf 113665 b0316 b0316_sound (by rfl) (by decide)))
  (ReaderTree.branch 114177
  (ReaderTree.leaf 113921 b0317 b0317_sound (by rfl) (by decide))
  (ReaderTree.branch 114433
  (ReaderTree.leaf 114177 b0318 b0318_sound (by rfl) (by decide))
  (ReaderTree.leaf 114433 b0319 b0319_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0023 : ReaderTree :=
  (ReaderTree.branch 109569
  readerPart0021
  readerPart0022)

@[noinline] private def readerPart0024 : ReaderTree :=
  (ReaderTree.branch 117249
  (ReaderTree.branch 115969
  (ReaderTree.branch 115201
  (ReaderTree.branch 114945
  (ReaderTree.leaf 114689 b0320 b0320_sound (by rfl) (by decide))
  (ReaderTree.leaf 114945 b0321 b0321_sound (by rfl) (by decide)))
  (ReaderTree.branch 115457
  (ReaderTree.leaf 115201 b0322 b0322_sound (by rfl) (by decide))
  (ReaderTree.branch 115713
  (ReaderTree.leaf 115457 b0323 b0323_sound (by rfl) (by decide))
  (ReaderTree.leaf 115713 b0324 b0324_sound (by rfl) (by decide)))))
  (ReaderTree.branch 116481
  (ReaderTree.branch 116225
  (ReaderTree.leaf 115969 b0325 b0325_sound (by rfl) (by decide))
  (ReaderTree.leaf 116225 b0326 b0326_sound (by rfl) (by decide)))
  (ReaderTree.branch 116737
  (ReaderTree.leaf 116481 b0327 b0327_sound (by rfl) (by decide))
  (ReaderTree.branch 116993
  (ReaderTree.leaf 116737 b0328 b0328_sound (by rfl) (by decide))
  (ReaderTree.leaf 116993 b0329 b0329_sound (by rfl) (by decide))))))
  (ReaderTree.branch 118529
  (ReaderTree.branch 117761
  (ReaderTree.branch 117505
  (ReaderTree.leaf 117249 b0330 b0330_sound (by rfl) (by decide))
  (ReaderTree.leaf 117505 b0331 b0331_sound (by rfl) (by decide)))
  (ReaderTree.branch 118017
  (ReaderTree.leaf 117761 b0332 b0332_sound (by rfl) (by decide))
  (ReaderTree.branch 118273
  (ReaderTree.leaf 118017 b0333 b0333_sound (by rfl) (by decide))
  (ReaderTree.leaf 118273 b0334 b0334_sound (by rfl) (by decide)))))
  (ReaderTree.branch 119041
  (ReaderTree.branch 118785
  (ReaderTree.leaf 118529 b0335 b0335_sound (by rfl) (by decide))
  (ReaderTree.leaf 118785 b0336 b0336_sound (by rfl) (by decide)))
  (ReaderTree.branch 119297
  (ReaderTree.leaf 119041 b0337 b0337_sound (by rfl) (by decide))
  (ReaderTree.branch 119553
  (ReaderTree.leaf 119297 b0338 b0338_sound (by rfl) (by decide))
  (ReaderTree.leaf 119553 b0339 b0339_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0025 : ReaderTree :=
  (ReaderTree.branch 122369
  (ReaderTree.branch 121089
  (ReaderTree.branch 120321
  (ReaderTree.branch 120065
  (ReaderTree.leaf 119809 b0340 b0340_sound (by rfl) (by decide))
  (ReaderTree.leaf 120065 b0341 b0341_sound (by rfl) (by decide)))
  (ReaderTree.branch 120577
  (ReaderTree.leaf 120321 b0342 b0342_sound (by rfl) (by decide))
  (ReaderTree.branch 120833
  (ReaderTree.leaf 120577 b0343 b0343_sound (by rfl) (by decide))
  (ReaderTree.leaf 120833 b0344 b0344_sound (by rfl) (by decide)))))
  (ReaderTree.branch 121601
  (ReaderTree.branch 121345
  (ReaderTree.leaf 121089 b0345 b0345_sound (by rfl) (by decide))
  (ReaderTree.leaf 121345 b0346 b0346_sound (by rfl) (by decide)))
  (ReaderTree.branch 121857
  (ReaderTree.leaf 121601 b0347 b0347_sound (by rfl) (by decide))
  (ReaderTree.branch 122113
  (ReaderTree.leaf 121857 b0348 b0348_sound (by rfl) (by decide))
  (ReaderTree.leaf 122113 b0349 b0349_sound (by rfl) (by decide))))))
  (ReaderTree.branch 123649
  (ReaderTree.branch 122881
  (ReaderTree.branch 122625
  (ReaderTree.leaf 122369 b0350 b0350_sound (by rfl) (by decide))
  (ReaderTree.leaf 122625 b0351 b0351_sound (by rfl) (by decide)))
  (ReaderTree.branch 123137
  (ReaderTree.leaf 122881 b0352 b0352_sound (by rfl) (by decide))
  (ReaderTree.branch 123393
  (ReaderTree.leaf 123137 b0353 b0353_sound (by rfl) (by decide))
  (ReaderTree.leaf 123393 b0354 b0354_sound (by rfl) (by decide)))))
  (ReaderTree.branch 124161
  (ReaderTree.branch 123905
  (ReaderTree.leaf 123649 b0355 b0355_sound (by rfl) (by decide))
  (ReaderTree.leaf 123905 b0356 b0356_sound (by rfl) (by decide)))
  (ReaderTree.branch 124417
  (ReaderTree.leaf 124161 b0357 b0357_sound (by rfl) (by decide))
  (ReaderTree.branch 124673
  (ReaderTree.leaf 124417 b0358 b0358_sound (by rfl) (by decide))
  (ReaderTree.leaf 124673 b0359 b0359_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0026 : ReaderTree :=
  (ReaderTree.branch 119809
  readerPart0024
  readerPart0025)

@[noinline] private def readerPart0027 : ReaderTree :=
  (ReaderTree.branch 127489
  (ReaderTree.branch 126209
  (ReaderTree.branch 125441
  (ReaderTree.branch 125185
  (ReaderTree.leaf 124929 b0360 b0360_sound (by rfl) (by decide))
  (ReaderTree.leaf 125185 b0361 b0361_sound (by rfl) (by decide)))
  (ReaderTree.branch 125697
  (ReaderTree.leaf 125441 b0362 b0362_sound (by rfl) (by decide))
  (ReaderTree.branch 125953
  (ReaderTree.leaf 125697 b0363 b0363_sound (by rfl) (by decide))
  (ReaderTree.leaf 125953 b0364 b0364_sound (by rfl) (by decide)))))
  (ReaderTree.branch 126721
  (ReaderTree.branch 126465
  (ReaderTree.leaf 126209 b0365 b0365_sound (by rfl) (by decide))
  (ReaderTree.leaf 126465 b0366 b0366_sound (by rfl) (by decide)))
  (ReaderTree.branch 126977
  (ReaderTree.leaf 126721 b0367 b0367_sound (by rfl) (by decide))
  (ReaderTree.branch 127233
  (ReaderTree.leaf 126977 b0368 b0368_sound (by rfl) (by decide))
  (ReaderTree.leaf 127233 b0369 b0369_sound (by rfl) (by decide))))))
  (ReaderTree.branch 128769
  (ReaderTree.branch 128001
  (ReaderTree.branch 127745
  (ReaderTree.leaf 127489 b0370 b0370_sound (by rfl) (by decide))
  (ReaderTree.leaf 127745 b0371 b0371_sound (by rfl) (by decide)))
  (ReaderTree.branch 128257
  (ReaderTree.leaf 128001 b0372 b0372_sound (by rfl) (by decide))
  (ReaderTree.branch 128513
  (ReaderTree.leaf 128257 b0373 b0373_sound (by rfl) (by decide))
  (ReaderTree.leaf 128513 b0374 b0374_sound (by rfl) (by decide)))))
  (ReaderTree.branch 129281
  (ReaderTree.branch 129025
  (ReaderTree.leaf 128769 b0375 b0375_sound (by rfl) (by decide))
  (ReaderTree.leaf 129025 b0376 b0376_sound (by rfl) (by decide)))
  (ReaderTree.branch 129537
  (ReaderTree.leaf 129281 b0377 b0377_sound (by rfl) (by decide))
  (ReaderTree.branch 129793
  (ReaderTree.leaf 129537 b0378 b0378_sound (by rfl) (by decide))
  (ReaderTree.leaf 129793 b0379 b0379_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0028 : ReaderTree :=
  (ReaderTree.branch 132609
  (ReaderTree.branch 131329
  (ReaderTree.branch 130561
  (ReaderTree.branch 130305
  (ReaderTree.leaf 130049 b0380 b0380_sound (by rfl) (by decide))
  (ReaderTree.leaf 130305 b0381 b0381_sound (by rfl) (by decide)))
  (ReaderTree.branch 130817
  (ReaderTree.leaf 130561 b0382 b0382_sound (by rfl) (by decide))
  (ReaderTree.branch 131073
  (ReaderTree.leaf 130817 b0383 b0383_sound (by rfl) (by decide))
  (ReaderTree.leaf 131073 b0384 b0384_sound (by rfl) (by decide)))))
  (ReaderTree.branch 131841
  (ReaderTree.branch 131585
  (ReaderTree.leaf 131329 b0385 b0385_sound (by rfl) (by decide))
  (ReaderTree.leaf 131585 b0386 b0386_sound (by rfl) (by decide)))
  (ReaderTree.branch 132097
  (ReaderTree.leaf 131841 b0387 b0387_sound (by rfl) (by decide))
  (ReaderTree.branch 132353
  (ReaderTree.leaf 132097 b0388 b0388_sound (by rfl) (by decide))
  (ReaderTree.leaf 132353 b0389 b0389_sound (by rfl) (by decide))))))
  (ReaderTree.branch 133889
  (ReaderTree.branch 133121
  (ReaderTree.branch 132865
  (ReaderTree.leaf 132609 b0390 b0390_sound (by rfl) (by decide))
  (ReaderTree.leaf 132865 b0391 b0391_sound (by rfl) (by decide)))
  (ReaderTree.branch 133377
  (ReaderTree.leaf 133121 b0392 b0392_sound (by rfl) (by decide))
  (ReaderTree.branch 133633
  (ReaderTree.leaf 133377 b0393 b0393_sound (by rfl) (by decide))
  (ReaderTree.leaf 133633 b0394 b0394_sound (by rfl) (by decide)))))
  (ReaderTree.branch 134401
  (ReaderTree.branch 134145
  (ReaderTree.leaf 133889 b0395 b0395_sound (by rfl) (by decide))
  (ReaderTree.leaf 134145 b0396 b0396_sound (by rfl) (by decide)))
  (ReaderTree.branch 134657
  (ReaderTree.leaf 134401 b0397 b0397_sound (by rfl) (by decide))
  (ReaderTree.branch 134913
  (ReaderTree.leaf 134657 b0398 b0398_sound (by rfl) (by decide))
  (ReaderTree.leaf 134913 b0399 b0399_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0029 : ReaderTree :=
  (ReaderTree.branch 130049
  readerPart0027
  readerPart0028)

@[noinline] private def readerPart0030 : ReaderTree :=
  (ReaderTree.branch 137729
  (ReaderTree.branch 136449
  (ReaderTree.branch 135681
  (ReaderTree.branch 135425
  (ReaderTree.leaf 135169 b0400 b0400_sound (by rfl) (by decide))
  (ReaderTree.leaf 135425 b0401 b0401_sound (by rfl) (by decide)))
  (ReaderTree.branch 135937
  (ReaderTree.leaf 135681 b0402 b0402_sound (by rfl) (by decide))
  (ReaderTree.branch 136193
  (ReaderTree.leaf 135937 b0403 b0403_sound (by rfl) (by decide))
  (ReaderTree.leaf 136193 b0404 b0404_sound (by rfl) (by decide)))))
  (ReaderTree.branch 136961
  (ReaderTree.branch 136705
  (ReaderTree.leaf 136449 b0405 b0405_sound (by rfl) (by decide))
  (ReaderTree.leaf 136705 b0406 b0406_sound (by rfl) (by decide)))
  (ReaderTree.branch 137217
  (ReaderTree.leaf 136961 b0407 b0407_sound (by rfl) (by decide))
  (ReaderTree.branch 137473
  (ReaderTree.leaf 137217 b0408 b0408_sound (by rfl) (by decide))
  (ReaderTree.leaf 137473 b0409 b0409_sound (by rfl) (by decide))))))
  (ReaderTree.branch 139009
  (ReaderTree.branch 138241
  (ReaderTree.branch 137985
  (ReaderTree.leaf 137729 b0410 b0410_sound (by rfl) (by decide))
  (ReaderTree.leaf 137985 b0411 b0411_sound (by rfl) (by decide)))
  (ReaderTree.branch 138497
  (ReaderTree.leaf 138241 b0412 b0412_sound (by rfl) (by decide))
  (ReaderTree.branch 138753
  (ReaderTree.leaf 138497 b0413 b0413_sound (by rfl) (by decide))
  (ReaderTree.leaf 138753 b0414 b0414_sound (by rfl) (by decide)))))
  (ReaderTree.branch 139521
  (ReaderTree.branch 139265
  (ReaderTree.leaf 139009 b0415 b0415_sound (by rfl) (by decide))
  (ReaderTree.leaf 139265 b0416 b0416_sound (by rfl) (by decide)))
  (ReaderTree.branch 139777
  (ReaderTree.leaf 139521 b0417 b0417_sound (by rfl) (by decide))
  (ReaderTree.branch 140033
  (ReaderTree.leaf 139777 b0418 b0418_sound (by rfl) (by decide))
  (ReaderTree.leaf 140033 b0419 b0419_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0031 : ReaderTree :=
  (ReaderTree.branch 142849
  (ReaderTree.branch 141569
  (ReaderTree.branch 140801
  (ReaderTree.branch 140545
  (ReaderTree.leaf 140289 b0420 b0420_sound (by rfl) (by decide))
  (ReaderTree.leaf 140545 b0421 b0421_sound (by rfl) (by decide)))
  (ReaderTree.branch 141057
  (ReaderTree.leaf 140801 b0422 b0422_sound (by rfl) (by decide))
  (ReaderTree.branch 141313
  (ReaderTree.leaf 141057 b0423 b0423_sound (by rfl) (by decide))
  (ReaderTree.leaf 141313 b0424 b0424_sound (by rfl) (by decide)))))
  (ReaderTree.branch 142081
  (ReaderTree.branch 141825
  (ReaderTree.leaf 141569 b0425 b0425_sound (by rfl) (by decide))
  (ReaderTree.leaf 141825 b0426 b0426_sound (by rfl) (by decide)))
  (ReaderTree.branch 142337
  (ReaderTree.leaf 142081 b0427 b0427_sound (by rfl) (by decide))
  (ReaderTree.branch 142593
  (ReaderTree.leaf 142337 b0428 b0428_sound (by rfl) (by decide))
  (ReaderTree.leaf 142593 b0429 b0429_sound (by rfl) (by decide))))))
  (ReaderTree.branch 144129
  (ReaderTree.branch 143361
  (ReaderTree.branch 143105
  (ReaderTree.leaf 142849 b0430 b0430_sound (by rfl) (by decide))
  (ReaderTree.leaf 143105 b0431 b0431_sound (by rfl) (by decide)))
  (ReaderTree.branch 143617
  (ReaderTree.leaf 143361 b0432 b0432_sound (by rfl) (by decide))
  (ReaderTree.branch 143873
  (ReaderTree.leaf 143617 b0433 b0433_sound (by rfl) (by decide))
  (ReaderTree.leaf 143873 b0434 b0434_sound (by rfl) (by decide)))))
  (ReaderTree.branch 144641
  (ReaderTree.branch 144385
  (ReaderTree.leaf 144129 b0435 b0435_sound (by rfl) (by decide))
  (ReaderTree.leaf 144385 b0436 b0436_sound (by rfl) (by decide)))
  (ReaderTree.branch 144897
  (ReaderTree.leaf 144641 b0437 b0437_sound (by rfl) (by decide))
  (ReaderTree.branch 145153
  (ReaderTree.leaf 144897 b0438 b0438_sound (by rfl) (by decide))
  (ReaderTree.leaf 145153 b0439 b0439_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0032 : ReaderTree :=
  (ReaderTree.branch 140289
  readerPart0030
  readerPart0031)

@[noinline] private def readerPart0033 : ReaderTree :=
  (ReaderTree.branch 147969
  (ReaderTree.branch 146689
  (ReaderTree.branch 145921
  (ReaderTree.branch 145665
  (ReaderTree.leaf 145409 b0440 b0440_sound (by rfl) (by decide))
  (ReaderTree.leaf 145665 b0441 b0441_sound (by rfl) (by decide)))
  (ReaderTree.branch 146177
  (ReaderTree.leaf 145921 b0442 b0442_sound (by rfl) (by decide))
  (ReaderTree.branch 146433
  (ReaderTree.leaf 146177 b0443 b0443_sound (by rfl) (by decide))
  (ReaderTree.leaf 146433 b0444 b0444_sound (by rfl) (by decide)))))
  (ReaderTree.branch 147201
  (ReaderTree.branch 146945
  (ReaderTree.leaf 146689 b0445 b0445_sound (by rfl) (by decide))
  (ReaderTree.leaf 146945 b0446 b0446_sound (by rfl) (by decide)))
  (ReaderTree.branch 147457
  (ReaderTree.leaf 147201 b0447 b0447_sound (by rfl) (by decide))
  (ReaderTree.branch 147713
  (ReaderTree.leaf 147457 b0448 b0448_sound (by rfl) (by decide))
  (ReaderTree.leaf 147713 b0449 b0449_sound (by rfl) (by decide))))))
  (ReaderTree.branch 149249
  (ReaderTree.branch 148481
  (ReaderTree.branch 148225
  (ReaderTree.leaf 147969 b0450 b0450_sound (by rfl) (by decide))
  (ReaderTree.leaf 148225 b0451 b0451_sound (by rfl) (by decide)))
  (ReaderTree.branch 148737
  (ReaderTree.leaf 148481 b0452 b0452_sound (by rfl) (by decide))
  (ReaderTree.branch 148993
  (ReaderTree.leaf 148737 b0453 b0453_sound (by rfl) (by decide))
  (ReaderTree.leaf 148993 b0454 b0454_sound (by rfl) (by decide)))))
  (ReaderTree.branch 149761
  (ReaderTree.branch 149505
  (ReaderTree.leaf 149249 b0455 b0455_sound (by rfl) (by decide))
  (ReaderTree.leaf 149505 b0456 b0456_sound (by rfl) (by decide)))
  (ReaderTree.branch 150017
  (ReaderTree.leaf 149761 b0457 b0457_sound (by rfl) (by decide))
  (ReaderTree.branch 150273
  (ReaderTree.leaf 150017 b0458 b0458_sound (by rfl) (by decide))
  (ReaderTree.leaf 150273 b0459 b0459_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0034 : ReaderTree :=
  (ReaderTree.branch 153089
  (ReaderTree.branch 151809
  (ReaderTree.branch 151041
  (ReaderTree.branch 150785
  (ReaderTree.leaf 150529 b0460 b0460_sound (by rfl) (by decide))
  (ReaderTree.leaf 150785 b0461 b0461_sound (by rfl) (by decide)))
  (ReaderTree.branch 151297
  (ReaderTree.leaf 151041 b0462 b0462_sound (by rfl) (by decide))
  (ReaderTree.branch 151553
  (ReaderTree.leaf 151297 b0463 b0463_sound (by rfl) (by decide))
  (ReaderTree.leaf 151553 b0464 b0464_sound (by rfl) (by decide)))))
  (ReaderTree.branch 152321
  (ReaderTree.branch 152065
  (ReaderTree.leaf 151809 b0465 b0465_sound (by rfl) (by decide))
  (ReaderTree.leaf 152065 b0466 b0466_sound (by rfl) (by decide)))
  (ReaderTree.branch 152577
  (ReaderTree.leaf 152321 b0467 b0467_sound (by rfl) (by decide))
  (ReaderTree.branch 152833
  (ReaderTree.leaf 152577 b0468 b0468_sound (by rfl) (by decide))
  (ReaderTree.leaf 152833 b0469 b0469_sound (by rfl) (by decide))))))
  (ReaderTree.branch 154369
  (ReaderTree.branch 153601
  (ReaderTree.branch 153345
  (ReaderTree.leaf 153089 b0470 b0470_sound (by rfl) (by decide))
  (ReaderTree.leaf 153345 b0471 b0471_sound (by rfl) (by decide)))
  (ReaderTree.branch 153857
  (ReaderTree.leaf 153601 b0472 b0472_sound (by rfl) (by decide))
  (ReaderTree.branch 154113
  (ReaderTree.leaf 153857 b0473 b0473_sound (by rfl) (by decide))
  (ReaderTree.leaf 154113 b0474 b0474_sound (by rfl) (by decide)))))
  (ReaderTree.branch 154881
  (ReaderTree.branch 154625
  (ReaderTree.leaf 154369 b0475 b0475_sound (by rfl) (by decide))
  (ReaderTree.leaf 154625 b0476 b0476_sound (by rfl) (by decide)))
  (ReaderTree.branch 155137
  (ReaderTree.leaf 154881 b0477 b0477_sound (by rfl) (by decide))
  (ReaderTree.branch 155393
  (ReaderTree.leaf 155137 b0478 b0478_sound (by rfl) (by decide))
  (ReaderTree.leaf 155393 b0479 b0479_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0035 : ReaderTree :=
  (ReaderTree.branch 150529
  readerPart0033
  readerPart0034)

@[noinline] private def readerPart0036 : ReaderTree :=
  (ReaderTree.branch 158209
  (ReaderTree.branch 156929
  (ReaderTree.branch 156161
  (ReaderTree.branch 155905
  (ReaderTree.leaf 155649 b0480 b0480_sound (by rfl) (by decide))
  (ReaderTree.leaf 155905 b0481 b0481_sound (by rfl) (by decide)))
  (ReaderTree.branch 156417
  (ReaderTree.leaf 156161 b0482 b0482_sound (by rfl) (by decide))
  (ReaderTree.branch 156673
  (ReaderTree.leaf 156417 b0483 b0483_sound (by rfl) (by decide))
  (ReaderTree.leaf 156673 b0484 b0484_sound (by rfl) (by decide)))))
  (ReaderTree.branch 157441
  (ReaderTree.branch 157185
  (ReaderTree.leaf 156929 b0485 b0485_sound (by rfl) (by decide))
  (ReaderTree.leaf 157185 b0486 b0486_sound (by rfl) (by decide)))
  (ReaderTree.branch 157697
  (ReaderTree.leaf 157441 b0487 b0487_sound (by rfl) (by decide))
  (ReaderTree.branch 157953
  (ReaderTree.leaf 157697 b0488 b0488_sound (by rfl) (by decide))
  (ReaderTree.leaf 157953 b0489 b0489_sound (by rfl) (by decide))))))
  (ReaderTree.branch 159489
  (ReaderTree.branch 158721
  (ReaderTree.branch 158465
  (ReaderTree.leaf 158209 b0490 b0490_sound (by rfl) (by decide))
  (ReaderTree.leaf 158465 b0491 b0491_sound (by rfl) (by decide)))
  (ReaderTree.branch 158977
  (ReaderTree.leaf 158721 b0492 b0492_sound (by rfl) (by decide))
  (ReaderTree.branch 159233
  (ReaderTree.leaf 158977 b0493 b0493_sound (by rfl) (by decide))
  (ReaderTree.leaf 159233 b0494 b0494_sound (by rfl) (by decide)))))
  (ReaderTree.branch 160001
  (ReaderTree.branch 159745
  (ReaderTree.leaf 159489 b0495 b0495_sound (by rfl) (by decide))
  (ReaderTree.leaf 159745 b0496 b0496_sound (by rfl) (by decide)))
  (ReaderTree.branch 160257
  (ReaderTree.leaf 160001 b0497 b0497_sound (by rfl) (by decide))
  (ReaderTree.branch 160513
  (ReaderTree.leaf 160257 b0498 b0498_sound (by rfl) (by decide))
  (ReaderTree.leaf 160513 b0499 b0499_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0037 : ReaderTree :=
  (ReaderTree.branch 163329
  (ReaderTree.branch 162049
  (ReaderTree.branch 161281
  (ReaderTree.branch 161025
  (ReaderTree.leaf 160769 b0500 b0500_sound (by rfl) (by decide))
  (ReaderTree.leaf 161025 b0501 b0501_sound (by rfl) (by decide)))
  (ReaderTree.branch 161537
  (ReaderTree.leaf 161281 b0502 b0502_sound (by rfl) (by decide))
  (ReaderTree.branch 161793
  (ReaderTree.leaf 161537 b0503 b0503_sound (by rfl) (by decide))
  (ReaderTree.leaf 161793 b0504 b0504_sound (by rfl) (by decide)))))
  (ReaderTree.branch 162561
  (ReaderTree.branch 162305
  (ReaderTree.leaf 162049 b0505 b0505_sound (by rfl) (by decide))
  (ReaderTree.leaf 162305 b0506 b0506_sound (by rfl) (by decide)))
  (ReaderTree.branch 162817
  (ReaderTree.leaf 162561 b0507 b0507_sound (by rfl) (by decide))
  (ReaderTree.branch 163073
  (ReaderTree.leaf 162817 b0508 b0508_sound (by rfl) (by decide))
  (ReaderTree.leaf 163073 b0509 b0509_sound (by rfl) (by decide))))))
  (ReaderTree.branch 164609
  (ReaderTree.branch 163841
  (ReaderTree.branch 163585
  (ReaderTree.leaf 163329 b0510 b0510_sound (by rfl) (by decide))
  (ReaderTree.leaf 163585 b0511 b0511_sound (by rfl) (by decide)))
  (ReaderTree.branch 164097
  (ReaderTree.leaf 163841 b0512 b0512_sound (by rfl) (by decide))
  (ReaderTree.branch 164353
  (ReaderTree.leaf 164097 b0513 b0513_sound (by rfl) (by decide))
  (ReaderTree.leaf 164353 b0514 b0514_sound (by rfl) (by decide)))))
  (ReaderTree.branch 165121
  (ReaderTree.branch 164865
  (ReaderTree.leaf 164609 b0515 b0515_sound (by rfl) (by decide))
  (ReaderTree.leaf 164865 b0516 b0516_sound (by rfl) (by decide)))
  (ReaderTree.branch 165377
  (ReaderTree.leaf 165121 b0517 b0517_sound (by rfl) (by decide))
  (ReaderTree.branch 165633
  (ReaderTree.leaf 165377 b0518 b0518_sound (by rfl) (by decide))
  (ReaderTree.leaf 165633 b0519 b0519_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0038 : ReaderTree :=
  (ReaderTree.branch 160769
  readerPart0036
  readerPart0037)

@[noinline] private def readerPart0039 : ReaderTree :=
  (ReaderTree.branch 168449
  (ReaderTree.branch 167169
  (ReaderTree.branch 166401
  (ReaderTree.branch 166145
  (ReaderTree.leaf 165889 b0520 b0520_sound (by rfl) (by decide))
  (ReaderTree.leaf 166145 b0521 b0521_sound (by rfl) (by decide)))
  (ReaderTree.branch 166657
  (ReaderTree.leaf 166401 b0522 b0522_sound (by rfl) (by decide))
  (ReaderTree.branch 166913
  (ReaderTree.leaf 166657 b0523 b0523_sound (by rfl) (by decide))
  (ReaderTree.leaf 166913 b0524 b0524_sound (by rfl) (by decide)))))
  (ReaderTree.branch 167681
  (ReaderTree.branch 167425
  (ReaderTree.leaf 167169 b0525 b0525_sound (by rfl) (by decide))
  (ReaderTree.leaf 167425 b0526 b0526_sound (by rfl) (by decide)))
  (ReaderTree.branch 167937
  (ReaderTree.leaf 167681 b0527 b0527_sound (by rfl) (by decide))
  (ReaderTree.branch 168193
  (ReaderTree.leaf 167937 b0528 b0528_sound (by rfl) (by decide))
  (ReaderTree.leaf 168193 b0529 b0529_sound (by rfl) (by decide))))))
  (ReaderTree.branch 169729
  (ReaderTree.branch 168961
  (ReaderTree.branch 168705
  (ReaderTree.leaf 168449 b0530 b0530_sound (by rfl) (by decide))
  (ReaderTree.leaf 168705 b0531 b0531_sound (by rfl) (by decide)))
  (ReaderTree.branch 169217
  (ReaderTree.leaf 168961 b0532 b0532_sound (by rfl) (by decide))
  (ReaderTree.branch 169473
  (ReaderTree.leaf 169217 b0533 b0533_sound (by rfl) (by decide))
  (ReaderTree.leaf 169473 b0534 b0534_sound (by rfl) (by decide)))))
  (ReaderTree.branch 170241
  (ReaderTree.branch 169985
  (ReaderTree.leaf 169729 b0535 b0535_sound (by rfl) (by decide))
  (ReaderTree.leaf 169985 b0536 b0536_sound (by rfl) (by decide)))
  (ReaderTree.branch 170497
  (ReaderTree.leaf 170241 b0537 b0537_sound (by rfl) (by decide))
  (ReaderTree.branch 170753
  (ReaderTree.leaf 170497 b0538 b0538_sound (by rfl) (by decide))
  (ReaderTree.leaf 170753 b0539 b0539_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0040 : ReaderTree :=
  (ReaderTree.branch 173569
  (ReaderTree.branch 172289
  (ReaderTree.branch 171521
  (ReaderTree.branch 171265
  (ReaderTree.leaf 171009 b0540 b0540_sound (by rfl) (by decide))
  (ReaderTree.leaf 171265 b0541 b0541_sound (by rfl) (by decide)))
  (ReaderTree.branch 171777
  (ReaderTree.leaf 171521 b0542 b0542_sound (by rfl) (by decide))
  (ReaderTree.branch 172033
  (ReaderTree.leaf 171777 b0543 b0543_sound (by rfl) (by decide))
  (ReaderTree.leaf 172033 b0544 b0544_sound (by rfl) (by decide)))))
  (ReaderTree.branch 172801
  (ReaderTree.branch 172545
  (ReaderTree.leaf 172289 b0545 b0545_sound (by rfl) (by decide))
  (ReaderTree.leaf 172545 b0546 b0546_sound (by rfl) (by decide)))
  (ReaderTree.branch 173057
  (ReaderTree.leaf 172801 b0547 b0547_sound (by rfl) (by decide))
  (ReaderTree.branch 173313
  (ReaderTree.leaf 173057 b0548 b0548_sound (by rfl) (by decide))
  (ReaderTree.leaf 173313 b0549 b0549_sound (by rfl) (by decide))))))
  (ReaderTree.branch 174849
  (ReaderTree.branch 174081
  (ReaderTree.branch 173825
  (ReaderTree.leaf 173569 b0550 b0550_sound (by rfl) (by decide))
  (ReaderTree.leaf 173825 b0551 b0551_sound (by rfl) (by decide)))
  (ReaderTree.branch 174337
  (ReaderTree.leaf 174081 b0552 b0552_sound (by rfl) (by decide))
  (ReaderTree.branch 174593
  (ReaderTree.leaf 174337 b0553 b0553_sound (by rfl) (by decide))
  (ReaderTree.leaf 174593 b0554 b0554_sound (by rfl) (by decide)))))
  (ReaderTree.branch 175361
  (ReaderTree.branch 175105
  (ReaderTree.leaf 174849 b0555 b0555_sound (by rfl) (by decide))
  (ReaderTree.leaf 175105 b0556 b0556_sound (by rfl) (by decide)))
  (ReaderTree.branch 175617
  (ReaderTree.leaf 175361 b0557 b0557_sound (by rfl) (by decide))
  (ReaderTree.branch 175873
  (ReaderTree.leaf 175617 b0558 b0558_sound (by rfl) (by decide))
  (ReaderTree.leaf 175873 b0559 b0559_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0041 : ReaderTree :=
  (ReaderTree.branch 171009
  readerPart0039
  readerPart0040)

@[noinline] private def readerPart0042 : ReaderTree :=
  (ReaderTree.branch 178689
  (ReaderTree.branch 177409
  (ReaderTree.branch 176641
  (ReaderTree.branch 176385
  (ReaderTree.leaf 176129 b0560 b0560_sound (by rfl) (by decide))
  (ReaderTree.leaf 176385 b0561 b0561_sound (by rfl) (by decide)))
  (ReaderTree.branch 176897
  (ReaderTree.leaf 176641 b0562 b0562_sound (by rfl) (by decide))
  (ReaderTree.branch 177153
  (ReaderTree.leaf 176897 b0563 b0563_sound (by rfl) (by decide))
  (ReaderTree.leaf 177153 b0564 b0564_sound (by rfl) (by decide)))))
  (ReaderTree.branch 177921
  (ReaderTree.branch 177665
  (ReaderTree.leaf 177409 b0565 b0565_sound (by rfl) (by decide))
  (ReaderTree.leaf 177665 b0566 b0566_sound (by rfl) (by decide)))
  (ReaderTree.branch 178177
  (ReaderTree.leaf 177921 b0567 b0567_sound (by rfl) (by decide))
  (ReaderTree.branch 178433
  (ReaderTree.leaf 178177 b0568 b0568_sound (by rfl) (by decide))
  (ReaderTree.leaf 178433 b0569 b0569_sound (by rfl) (by decide))))))
  (ReaderTree.branch 179969
  (ReaderTree.branch 179201
  (ReaderTree.branch 178945
  (ReaderTree.leaf 178689 b0570 b0570_sound (by rfl) (by decide))
  (ReaderTree.leaf 178945 b0571 b0571_sound (by rfl) (by decide)))
  (ReaderTree.branch 179457
  (ReaderTree.leaf 179201 b0572 b0572_sound (by rfl) (by decide))
  (ReaderTree.branch 179713
  (ReaderTree.leaf 179457 b0573 b0573_sound (by rfl) (by decide))
  (ReaderTree.leaf 179713 b0574 b0574_sound (by rfl) (by decide)))))
  (ReaderTree.branch 180481
  (ReaderTree.branch 180225
  (ReaderTree.leaf 179969 b0575 b0575_sound (by rfl) (by decide))
  (ReaderTree.leaf 180225 b0576 b0576_sound (by rfl) (by decide)))
  (ReaderTree.branch 180737
  (ReaderTree.leaf 180481 b0577 b0577_sound (by rfl) (by decide))
  (ReaderTree.branch 180993
  (ReaderTree.leaf 180737 b0578 b0578_sound (by rfl) (by decide))
  (ReaderTree.leaf 180993 b0579 b0579_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0043 : ReaderTree :=
  (ReaderTree.branch 183809
  (ReaderTree.branch 182529
  (ReaderTree.branch 181761
  (ReaderTree.branch 181505
  (ReaderTree.leaf 181249 b0580 b0580_sound (by rfl) (by decide))
  (ReaderTree.leaf 181505 b0581 b0581_sound (by rfl) (by decide)))
  (ReaderTree.branch 182017
  (ReaderTree.leaf 181761 b0582 b0582_sound (by rfl) (by decide))
  (ReaderTree.branch 182273
  (ReaderTree.leaf 182017 b0583 b0583_sound (by rfl) (by decide))
  (ReaderTree.leaf 182273 b0584 b0584_sound (by rfl) (by decide)))))
  (ReaderTree.branch 183041
  (ReaderTree.branch 182785
  (ReaderTree.leaf 182529 b0585 b0585_sound (by rfl) (by decide))
  (ReaderTree.leaf 182785 b0586 b0586_sound (by rfl) (by decide)))
  (ReaderTree.branch 183297
  (ReaderTree.leaf 183041 b0587 b0587_sound (by rfl) (by decide))
  (ReaderTree.branch 183553
  (ReaderTree.leaf 183297 b0588 b0588_sound (by rfl) (by decide))
  (ReaderTree.leaf 183553 b0589 b0589_sound (by rfl) (by decide))))))
  (ReaderTree.branch 185089
  (ReaderTree.branch 184321
  (ReaderTree.branch 184065
  (ReaderTree.leaf 183809 b0590 b0590_sound (by rfl) (by decide))
  (ReaderTree.leaf 184065 b0591 b0591_sound (by rfl) (by decide)))
  (ReaderTree.branch 184577
  (ReaderTree.leaf 184321 b0592 b0592_sound (by rfl) (by decide))
  (ReaderTree.branch 184833
  (ReaderTree.leaf 184577 b0593 b0593_sound (by rfl) (by decide))
  (ReaderTree.leaf 184833 b0594 b0594_sound (by rfl) (by decide)))))
  (ReaderTree.branch 185601
  (ReaderTree.branch 185345
  (ReaderTree.leaf 185089 b0595 b0595_sound (by rfl) (by decide))
  (ReaderTree.leaf 185345 b0596 b0596_sound (by rfl) (by decide)))
  (ReaderTree.branch 185857
  (ReaderTree.leaf 185601 b0597 b0597_sound (by rfl) (by decide))
  (ReaderTree.branch 186113
  (ReaderTree.leaf 185857 b0598 b0598_sound (by rfl) (by decide))
  (ReaderTree.leaf 186113 b0599 b0599_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0044 : ReaderTree :=
  (ReaderTree.branch 181249
  readerPart0042
  readerPart0043)

@[noinline] private def readerPart0045 : ReaderTree :=
  (ReaderTree.branch 188929
  (ReaderTree.branch 187649
  (ReaderTree.branch 186881
  (ReaderTree.branch 186625
  (ReaderTree.leaf 186369 b0600 b0600_sound (by rfl) (by decide))
  (ReaderTree.leaf 186625 b0601 b0601_sound (by rfl) (by decide)))
  (ReaderTree.branch 187137
  (ReaderTree.leaf 186881 b0602 b0602_sound (by rfl) (by decide))
  (ReaderTree.branch 187393
  (ReaderTree.leaf 187137 b0603 b0603_sound (by rfl) (by decide))
  (ReaderTree.leaf 187393 b0604 b0604_sound (by rfl) (by decide)))))
  (ReaderTree.branch 188161
  (ReaderTree.branch 187905
  (ReaderTree.leaf 187649 b0605 b0605_sound (by rfl) (by decide))
  (ReaderTree.leaf 187905 b0606 b0606_sound (by rfl) (by decide)))
  (ReaderTree.branch 188417
  (ReaderTree.leaf 188161 b0607 b0607_sound (by rfl) (by decide))
  (ReaderTree.branch 188673
  (ReaderTree.leaf 188417 b0608 b0608_sound (by rfl) (by decide))
  (ReaderTree.leaf 188673 b0609 b0609_sound (by rfl) (by decide))))))
  (ReaderTree.branch 190209
  (ReaderTree.branch 189441
  (ReaderTree.branch 189185
  (ReaderTree.leaf 188929 b0610 b0610_sound (by rfl) (by decide))
  (ReaderTree.leaf 189185 b0611 b0611_sound (by rfl) (by decide)))
  (ReaderTree.branch 189697
  (ReaderTree.leaf 189441 b0612 b0612_sound (by rfl) (by decide))
  (ReaderTree.branch 189953
  (ReaderTree.leaf 189697 b0613 b0613_sound (by rfl) (by decide))
  (ReaderTree.leaf 189953 b0614 b0614_sound (by rfl) (by decide)))))
  (ReaderTree.branch 190721
  (ReaderTree.branch 190465
  (ReaderTree.leaf 190209 b0615 b0615_sound (by rfl) (by decide))
  (ReaderTree.leaf 190465 b0616 b0616_sound (by rfl) (by decide)))
  (ReaderTree.branch 190977
  (ReaderTree.leaf 190721 b0617 b0617_sound (by rfl) (by decide))
  (ReaderTree.branch 191233
  (ReaderTree.leaf 190977 b0618 b0618_sound (by rfl) (by decide))
  (ReaderTree.leaf 191233 b0619 b0619_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0046 : ReaderTree :=
  (ReaderTree.branch 194049
  (ReaderTree.branch 192769
  (ReaderTree.branch 192001
  (ReaderTree.branch 191745
  (ReaderTree.leaf 191489 b0620 b0620_sound (by rfl) (by decide))
  (ReaderTree.leaf 191745 b0621 b0621_sound (by rfl) (by decide)))
  (ReaderTree.branch 192257
  (ReaderTree.leaf 192001 b0622 b0622_sound (by rfl) (by decide))
  (ReaderTree.branch 192513
  (ReaderTree.leaf 192257 b0623 b0623_sound (by rfl) (by decide))
  (ReaderTree.leaf 192513 b0624 b0624_sound (by rfl) (by decide)))))
  (ReaderTree.branch 193281
  (ReaderTree.branch 193025
  (ReaderTree.leaf 192769 b0625 b0625_sound (by rfl) (by decide))
  (ReaderTree.leaf 193025 b0626 b0626_sound (by rfl) (by decide)))
  (ReaderTree.branch 193537
  (ReaderTree.leaf 193281 b0627 b0627_sound (by rfl) (by decide))
  (ReaderTree.branch 193793
  (ReaderTree.leaf 193537 b0628 b0628_sound (by rfl) (by decide))
  (ReaderTree.leaf 193793 b0629 b0629_sound (by rfl) (by decide))))))
  (ReaderTree.branch 195329
  (ReaderTree.branch 194561
  (ReaderTree.branch 194305
  (ReaderTree.leaf 194049 b0630 b0630_sound (by rfl) (by decide))
  (ReaderTree.leaf 194305 b0631 b0631_sound (by rfl) (by decide)))
  (ReaderTree.branch 194817
  (ReaderTree.leaf 194561 b0632 b0632_sound (by rfl) (by decide))
  (ReaderTree.branch 195073
  (ReaderTree.leaf 194817 b0633 b0633_sound (by rfl) (by decide))
  (ReaderTree.leaf 195073 b0634 b0634_sound (by rfl) (by decide)))))
  (ReaderTree.branch 195841
  (ReaderTree.branch 195585
  (ReaderTree.leaf 195329 b0635 b0635_sound (by rfl) (by decide))
  (ReaderTree.leaf 195585 b0636 b0636_sound (by rfl) (by decide)))
  (ReaderTree.branch 196097
  (ReaderTree.leaf 195841 b0637 b0637_sound (by rfl) (by decide))
  (ReaderTree.branch 196353
  (ReaderTree.leaf 196097 b0638 b0638_sound (by rfl) (by decide))
  (ReaderTree.leaf 196353 b0639 b0639_sound (by rfl) (by decide)))))))

@[noinline] private def readerPart0047 : ReaderTree :=
  (ReaderTree.branch 191489
  readerPart0045
  readerPart0046)

@[noinline] private def readerPart0048 : ReaderTree :=
  (ReaderTree.branch 114689
  (ReaderTree.branch 73729
  (ReaderTree.branch 53249
  (ReaderTree.branch 43009
  readerPart0002
  readerPart0005)
  (ReaderTree.branch 63489
  readerPart0008
  readerPart0011))
  (ReaderTree.branch 94209
  (ReaderTree.branch 83969
  readerPart0014
  readerPart0017)
  (ReaderTree.branch 104449
  readerPart0020
  readerPart0023)))
  (ReaderTree.branch 155649
  (ReaderTree.branch 135169
  (ReaderTree.branch 124929
  readerPart0026
  readerPart0029)
  (ReaderTree.branch 145409
  readerPart0032
  readerPart0035))
  (ReaderTree.branch 176129
  (ReaderTree.branch 165889
  readerPart0038
  readerPart0041)
  (ReaderTree.branch 186369
  readerPart0044
  readerPart0047))))

def readerTree : ReaderTree := readerPart0048

def certifiedReader (i : ℕ) : Node :=
  if i ≤ 32768 then initialNode else readerTree.read i

theorem certifiedReader_eq : certifiedReader = sourceTable := by
  funext i
  by_cases hi : i ≤ 32768
  · have hs := (sourceTable_of_completed i (by omega)).trans (completedNode_initial i hi)
    simpa only [certifiedReader, if_pos hi] using hs.symm
  · simpa only [certifiedReader, if_neg hi] using ReaderTree.read_eq readerTree i

#print axioms ReaderTree.read_eq
#print axioms readerTree
#print axioms certifiedReader_eq

end ImbalancedChen.P2OriginalCompactQ80CertifiedReader

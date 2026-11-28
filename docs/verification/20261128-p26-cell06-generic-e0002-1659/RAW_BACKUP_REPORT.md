# Independent raw-backup verification for e0002

**Passed for publication as a delta against the e0001 archive at commit `f448e3022ad8b1c708cc9cd174365a726f9fe2ae`.** All 224 payloads matched their named originals byte for byte and by SHA-256 across 70,354,991 bytes. The 225th entry reproduces the external 143,187-byte manifest exactly. Findings were zero Critical, Important and Minor.

## Coverage across both archives

| Required raw originals | Files | Bytes |
| --- | ---: | ---: |
| Stored in e0002 | 221 | 69,038,605 |
| Reused from e0001 | 2,098 | 376,362,778 |
| Combined unique originals | 2,319 | 445,401,383 |

I derived the required paths from the 439 selected D pins, all 176 e0002 files, the 1,833 fixed project sources, two raw input copies, seven family controls, the environment lock, 33 operator records and four independent review files. These groups overlap. Each of the 2,098 reused entries matched the original path, length, digest and stored member name in the authenticated e0001 manifest. Each of the 221 new originals appears once in the e0002 ZIP. Three additional control payloads store the ancestor references, input and backup program.

The e0001 ZIP was rehashed in full and matched its earlier independent byte review. Its 448,522,088 bytes of original payload had already been compared in that review. The two archives together provide the selected raw evidence. The inherited compiled, native and restore objects and the complete physical G payload fall outside the archived data.

## File checks

| Artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| e0002 ZIP | 7,520,583 | `410be0b6271f9c147d4c6102ee6cc332575f0e39523ec565825644a575fad863` |
| Manifest | 143,187 | `62e80c7f5834bdeb7b3e08c716603711dc90178363352d39bec9df1eae959097` |
| Capsule | 2,453 | `26151d9764018b8b5cc28ee0761c319bcfb3bd2594c09f42a4285e5f284ac66a` |
| Input | 142,241 | `96ddcb1699b8459f2757a21254aa8110118d954dfc869d2b8c60ca5fe4357e3c` |
| Backup program | 5,370 | `c7193fdd020545140b331ea6ba319340fe05b154a154b88164281391e1ff4fac` |
| Ancestor references | 1,168,775 | `bba4e4676cd2fbc74d76d7a50bb685fb5cbbb6d989145c7c9eccfadc0ba237bb` |
| e0001 ZIP | 77,067,638 | `d824e2ddf81e78e264c66c746fecf047358823a45765ace378f63222563dfeaf` |
| e0001 manifest | 1,285,347 | `0dc0f2b2e6c388c852699651eee2c1d848d53ca8dbcf20264c56c5868d46c6de` |
| e0001 byte review | 15,009 | `80669eeefa01f28bed4a02b39a8e630f4fba150f10c3d5f703223c88bf569361` |

The 225 ZIP entries have unique, safe relative names and regular-file modes. I checked the central directory and read each entry to its end. Source comparisons used no-follow descriptors and bounded chunks. Every original retained its device, inode, file mode, link count, size and timestamps throughout the comparison. The two program versions differ only in the three epoch labels and two prefix labels.

The family matched the accepted 6,130 files and 207 directories. The certificate and execution lock retained single-link inodes 3311307 and 3311305. The accepted family, batch, seal and final context agree with the e0002 acceptance record. Backup job `e35eb28868ee41b4ac6e72674f40bbe1` exited 0 in 1.227345603 seconds. Its 703-byte terminal output identifies the archive, manifest and capsule.

The accepted prefix is **1,659** with **18,616 canonical declarations** since prefix 1,512. The 174 source-only owners have no acceptance credit, and 17 postfinite owners are tracked separately. Cell06 integral completion, P2.6 completion and original-full-snapshot verification are false. This review performed zero proof executions, full G reads or publication actions.

[Machine readback](/workspace/p26-cell06-generic-e0002-backup-review-20261128/READBACK.json) · 15,210 bytes · SHA-256 `cc04e0e2255454fa944536c4a9d542bb74d2b6bebb0542a82dd6ae0917e751c5`

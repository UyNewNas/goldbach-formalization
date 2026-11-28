# Independent raw-backup verification for e0001

**PASS for raw publication to `UyNewNas/goldbach-formalization`.** The ZIP's 2,360 payload files matched their selected originals byte for byte and by SHA-256 across **448,522,088 bytes**. The 2,361st entry is the manifest; its 1,285,347 bytes match the external MANIFEST.json exactly. Findings were zero Critical, Important or Minor.

## Archive and controls

| Artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| RAW_E0001_1651.zip | 77,067,638 | `d824e2ddf81e78e264c66c746fecf047358823a45765ace378f63222563dfeaf` |
| MANIFEST.json | 1,285,347 | `0dc0f2b2e6c388c852699651eee2c1d848d53ca8dbcf20264c56c5868d46c6de` |
| CAPSULE.json | 1,962 | `3576740d3516bb268c87936872b4608c53afafdfc74cd43e0a150cbc0d2fd0dc` |
| INPUT_002.json | 1,284,820 | `1c80eb01ca18b53c354b888dcaa9f55fa4126fe72854effa0e3b813aa4386cf1` |
| backup_raw.py | 5,370 | `a9e90edf5162929d241e8364602b0bd2703eb847cc9e02ae4a5ad3249ef6c43a` |

I checked the ZIP directory and every local entry through a complete read without extraction. Each entry is a regular Unix file with a unique, safe relative name. No directory, symlink, missing, duplicate or unexpected member was present. Source and uncompressed ZIP streams were compared in bounded chunks and hashed independently. Every selected original retained its device, inode, size, file mode, link count, mtime and ctime during readback. Its recorded content identity also matches the accepted input manifest.

The fixed input specifies 2,358 files and 447,231,898 bytes. The two added controls are the bytes of INPUT_002.json stored at `control/INPUT.json` and the backup program. The earlier draft INPUT.json has no member. The capsule’s pending-QA status is the original producer observation; this report records the independent decision.

## Scope and unchanged milestone

The archive includes all 439 final D pins, every file in the 176-file e0001 epoch, all eight accepted contexts, the seal, both copies of each new normal object, all seven family controls and the original single-link parent certificate. It also contains 1,833 pinned project sources, two raw inputs, the environment control, the accepted snapshot and the selected reviews and execution receipts. Of the 1,833 source owners, 1,651 are accepted and 182 are source-only. The 17 separate postfinite owners remain outstanding.

The original full G selector, maps and pin evidence are archived. The full 22 GB physical G payload, the 1,643 inherited selected objects, the 555 inherited native files and the 1,643 restore objects remain outside this raw archive. Explicit file selection excludes the execution lock, private homes and service profiles.

The protected parent certificate remains on inode 3311307 with one link. The empty execution lock remains on inode 3311305 with one link. Their hashes, modes and mtimes agree with the previous protected-artifact records. FAMILY, BATCH, seal and final-context pins match the independent acceptance review. The family still contains exactly 5,946 files and 144 directories, with just the 24 accepted proof commands.

Backup job `3ee8f39004924c38be0dc288c0c80cb5` exited 0 in 10.040279991 seconds, using 9.43 CPU seconds and 35,688,448 peak bytes. Its 708-byte terminal output binds the ZIP, manifest and capsule. Neither the producer nor the reviewer ran a proof or a G pass.

The accepted prefix remains **1,651**, with **18,442 canonical declarations since prefix 1,512**, 182 core owners and 17 separate postfinite owners remaining. Cell06 integral completion, P2.6 completion and original-full-snapshot verification remain false. Any published chunks must reassemble to the canonical ZIP pin above. Remote publication remains a separate operation.

[Machine readback](/workspace/p26-cell06-generic-e0001-backup-review-20261128/READBACK.json) · 15,009 bytes · SHA-256 `80669eeefa01f28bed4a02b39a8e630f4fba150f10c3d5f703223c88bf569361`

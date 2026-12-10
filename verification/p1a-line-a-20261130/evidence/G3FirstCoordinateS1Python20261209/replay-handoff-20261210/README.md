# G3 S1 replay handoff — binary archive

Seven raw binary Git blobs (not base64 text) hold the exact archive previously produced on the compiler. Each returned Git blob ID matches the compiler's precomputed Git object hash. No new Lean proof acceptance; no F/S1 closure. Infrastructure remains blocked; alternate worker returned 429. This is a small recovery package, not a full dependency bundle or GitHub Release.

From this directory after checkout:

```bash
set -euo pipefail
{
printf '%s  %s\n' 'f68a10fe4f0b625e8c22b2e888f92102fbba5fc7fdb2da6e9cd7356c109fd0e5' 'replay.tar.gz.part00'
printf '%s  %s\n' '731cb653c3c35512eb79c981a182675396fa653921d6549f37eeb36bad2ac4e9' 'replay.tar.gz.part01'
printf '%s  %s\n' '405476757031aff94369c59de39fd1604995ab88671682710eec84dd5c8b0e68' 'replay.tar.gz.part02'
printf '%s  %s\n' 'd9fe321876fa8c58f7c0ee32d822abcc69f57e1c30fbd7daee02421941e05055' 'replay.tar.gz.part03'
printf '%s  %s\n' '5be4d367e889877573b639c385967d54a3cbe5d25908a0109f3a36e4e6fb94c6' 'replay.tar.gz.part04'
printf '%s  %s\n' 'e5cb831799c096aea1abb153cef6212ad09e69ecbedea8e1bfc303d988b68c61' 'replay.tar.gz.part05'
printf '%s  %s\n' '42a1fe678de44b4eb9629db45d171d9145f0e4723147a1dc7d5ce9145a2cef62' 'replay.tar.gz.part06'
} > /tmp/g3-replay-part-sha256.txt
sha256sum -c /tmp/g3-replay-part-sha256.txt
cat replay.tar.gz.part0[0-6] > /tmp/g3-s1-replay-handoff-20261210.E7XqmV.tar.gz
printf '%s  %s\n' '7e0b19b17f7625f898bbb1ca5c16016ccf8f7648b938aa93b3936487b99730ab' '/tmp/g3-s1-replay-handoff-20261210.E7XqmV.tar.gz' | sha256sum -c -
mkdir -p /tmp/g3-s1-replay-handoff
 tar -xzf /tmp/g3-s1-replay-handoff-20261210.E7XqmV.tar.gz -C /tmp/g3-s1-replay-handoff
(cd /tmp/g3-s1-replay-handoff && sha256sum -c SHA256SUMS)
```

Before using any object, verify exact toolchain, manifest and external dependency identities (Mathlib, MathlibNt and original project suppliers). Then import AtomPrimeLimit and check its existing declaration on a healthy compatible worker. Compile only src/First.lean with matching external search paths and lib/ prepended. First.lean is unaccepted. Do not infer mathematical or kernel acceptance merely from file hashes. Do not mutate C/G19 caches or restart bulk builds. No new assumptions. Full original module build, complete provenance and independent kernel verification remain open.

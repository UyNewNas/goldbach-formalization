# F041: fixed-level continuous regular spectrum of the literal coprime packet

Baseline: `ad15fc37cf2cae5dbc70f811fd6388b137b4f644`. Branch: `codex/line-b-m001-actual-s1-20261201`.

Manuscript source: frozen 2026-11-06, ana:spectral-polynomial and the
continuous term of the original positive regular norm. This module
instantiates the proved regular height summation on the printed
Eisenstein coefficient rows at the actual incoming cusps, with counting
measure times dt/pi. The same physical Y0, signs, level, coprime packet,
and common Poisson block are retained. The original period-64 phase and
signed ABL correction are used. It pays the n-side coefficient norm by
`f041ActualCoprimePacketBeta_mass_eq_fibre` and the m-side norm by the
actual common block cardinality bound. It directly consumes
`regular_R1_integrable`.

The classical cumulative bounds, local L2 and measurability, and Bessel
bounds for the physical signed transform are explicit premises. No
new axiom, external large-sieve theorem, or spectral decomposition is
asserted. The identification of this integral as the continuous term of
the full signed geometric block, the applicability of the classical
inputs, the remaining regular components, the exceptional contribution,
and final (24) assembly remain open. No F041, F043 or hUpper closure is claimed.

Root:
`ImbalancedChen.Part3.M001.f041ActualCoprimePacket_regular_continuous`.

Verification: Lean 4.33.0-rc1, Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1.
Strict compilation, named axiom audit and independent target leanchecker:
`6f3aa87fd13e4ffaa7fb2b9ab73deab0`, exit 0, 36.44036192899512 seconds,
peak RSS 6703230976 bytes.
```sh
lean -j1 -DwarningAsError=true -o lib/ImbalancedChen/P3BM001ActualSquareE2W4RegularContinuous.olean ImbalancedChen/P3BM001ActualSquareE2W4RegularContinuous.lean
leanchecker --verbose ImbalancedChen.P3BM001ActualSquareE2W4RegularContinuous
```
Root axioms: propext, Classical.choice, Quot.sound.
Source SHA256: `1bdc2daee178adfcd8dbb0edc3fc084b66dcf0f34ee6f6ff437d6da8c46165b7`.
Object SHA256: `6159cf70565de137669afee7bc6e3f5f265dc7820712e8767b952918eba30da9`.
Source Git blob: `ecda70689ba5030e65719cadb4ea1bfcacc3f900`.

Reused pinned compiled objects in an isolated overlay; not a fresh
transitive rebuild. The earlier cached transform object lacked the
current signed transform. The matching previously compiled source
was located in the central-K worker and its Git hash
`c5a6d1b60f3a773649f6c9a5cb23ccb037282172` matched the branch file.
Ambiguous phase notation and one unused simp argument were repaired.
No existing repository declaration or frozen statement was changed.

# Lean cache tooling validation — 2026-12-04

## Scope

Infrastructure only. No existing mathematical declaration, formula status, production runner,
Full87 cache or G19 Release was changed. Cache reuse earns no new proof credit.

Base: `dev@477b2a329d47e33a0e38a986e229fecb5cbf68fc`.

## Offline regression

Command:

```bash
python3 -m unittest discover -s tests -p 'test_lean_cache*.py' -v
```

Result: **48 tests passed**: 20 core transport/integrity/state tests, 11 legacy inventory
tests, and 17 Release transfer tests. The core tests use an explicitly simulated runtime;
Release tests mock `gh`. These are not real Lean or real GitHub transfer receipts.

Covered failure cases include missing/truncated/corrupt chunks, member corruption even
after updating chunk hashes, missing transitive objects, wrong toolchain or Lake controls,
disk exhaustion, existing target conflicts, symlinks, traversal, duplicate tar members,
source changes during snapshot, receipt-only selection, duplicate JSON keys, import failure,
package-root shadowing, conflicting Release assets, failed authorization and interrupted
downloads. Historical receipts and distinct verification states remain separate.

## Real compiler and isolated recovery

Environment: P3 / Workspace Compile 27f68009.

Toolchain:

```text
leanprover/lean4:v4.33.0-rc1
Lean commit 62eed1db4d67327ec8120be05f1a1b0847d74561
x86_64-unknown-linux-gnu
```

Compiler task: `1e6d23c33ddb42f5b3a3bc93c10bbf70`, exit **0**.

Command:

```bash
python3 /workspace/lean-cache-tool-20261204/tests/lean_cache_smoke.py \
  --lean /workspace/toolchains/lean-4.33.0-rc1-linux/bin/lean \
  --work-dir /workspace/lean-cache-smoke-20261204-r2
```

| Check | Observed result |
| --- | --- |
| Strict compilation | Three real modules, `-DwarningAsError=true`, all exit 0 |
| Dependency collection | Exactly `Demo.Base`, `Demo.Middle`, `Demo.Top`, read from compiled headers |
| Sidecars | Real `.olean.private`, `.olean.server`, `.ilean`, `.ir` and `.ir.sig` included |
| Snapshot | 27 files, 385,866 uncompressed bytes, 23 chunks at 4 KiB |
| Clean target | Initially only the three matching Lake/toolchain control files |
| Restore | 24 files installed, 3 matching control files reused |
| Import | Actual pinned Lean import of `Demo.Top`, exit 0 |
| Independent replay | Actual pinned `leanchecker Demo.Top`, exit 0 |
| Per-file roundtrip | All 27 source/object/evidence files match size and SHA-256 |
| Repeated restore | 0 files installed; all 27 reused |
| Total smoke time | 7.800309 seconds |

Manifest SHA-256:

```text
b91ea8c659c757da731466e832b4afe0dbe7207f0ccbb63d5a5dbb3cfa444954
```

Exact tested source SHA-256 values:

| Source | SHA-256 |
| --- | --- |
| `tools/lean_cache.py` | `2b13fe9afbd64a12799e0a1dac8b7e501efdd95e0cea20bd72a5d0f719ac6cd5` |
| `tools/lean_cache_imports.lean` | `881ac1704a72e7ed24d3b433e4f7844f4863aebac1f2cd87b7809c63e443a087` |
| `tests/lean_cache_smoke.py` | `b9325ca0b01587e695bd2879e3c213d4ea371a4303615be8c14b9d7bcfb3b824` |

Raw successful evidence: [real-lean-smoke.json](real-lean-smoke.json).
The first fixture attempt used a new-style module importing an old-style fixture Base;
Lean correctly rejected that mixture. The fixture was corrected to use the module system
consistently before the successful run. This changed only test fixture source generation.

`sample-manifest.json` and `sample-SHA256SUMS` describe the retained test bundle on P3.
They are **test evidence, not a recoverable object archive**: no claim is made that these
metadata files alone preserve the demo objects. The smoke runner reproduces the small
fixture. Production expensive caches must be transferred and tested as actual bundles.

## Full87 compatibility check

The small authoritative `validation-full.json.gz` was read from
`ffa1886656a1bd9f47dde64fdddccabf60fbe898` under
`verification/p1a-line-a-20261130/evidence/S1UpperBudgetAndRetainedEighth20261202/`.

Input size: **120,690 bytes**; SHA-256:
`974c3c9ebf6fb227379aa0baf6a39351fd70ba91ab66ce23b1f9a3fa736666e4`.
The inventory tool parsed **470 expected objects**, total **2,958,888,992 bytes**, and
the four declaration-audit subsets of 2, 2, 23 and 468 modules. These remain explicitly
declaration subsets, not complete module import closures.

This checked the real schema against an empty temporary candidate directory. No Full87
object was downloaded or restored, and the historical 39/431 local difference was not
remeasured. P1 reported no free workspace bytes and an occupied queue; no new job was
submitted there and no job was cancelled.

## GitHub transfer gate

The local workspace and P3 had `gh` installed but **no authorized gh session**.
A read-only attempt to fetch the public G19 Release metadata through `gh api` stopped at
that authentication gate. No login was started and no Release was created, uploaded,
overwritten or deleted.

Therefore real Release upload, remote byte readback and download recovery remain **NOT RUN**.
The implemented transfer code and its 17 mocked regression tests are delivered; they must
not be represented as a completed production cache publication. Existing G19 assets remain
unchanged. GitHub connector authorization for source commits is separate from shell `gh`
authorization for binary Release transfer.

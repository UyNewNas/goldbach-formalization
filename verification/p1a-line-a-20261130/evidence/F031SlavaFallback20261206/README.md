# Slava computer added as an F031 compiler fallback

**Status: REGISTERED_FALLBACK_COMPILER_VERIFIED_F031_MIGRATION_PENDING.** On 2026-12-06 (Asia/Shanghai), the user authorized adding Slava's Compile Env as an additional mainline-A compiler fallback. The connection, exact Lean toolchain and a bounded existing-Mathlib import test passed. Assembly296246 has not been submitted.

The operator dispatch profile is [f031-slava-compiler-fallback.json](../../../../automation/p1a/f031-slava-compiler-fallback.json). This registers the additional choice; it does not install a background dispatcher or replace the existing compiler choices.

## Observed environment

| Item | Result |
| --- | --- |
| Effective sandbox CPU limit | 12 |
| Effective sandbox memory limit | 20000 MiB |
| Job execution | One task at a time; queue limit 8 |
| Network | Reported isolated |
| Lean | 4.33.0-rc1, commit 62eed1db4d67327ec8120be05f1a1b0847d74561 |
| Lean and leanchecker | /opt/lean/bin/lean and /opt/lean/bin/leanchecker |
| Mathlib source commit | e4c91783ca8e6a7c693ae624ade32fd22d4e43c1 |
| Goldbach dependency source commit | 09b97db5764ade1246bfb77206baa1b124760958 |
| Future bounded task settings | cpus=4, memory_mib=16384, timeout_seconds=3600 |
| Numerical concurrency | 2 workers, 1 Lean thread per worker |

The resource limits describe the compile sandbox, not a measurement of the physical computer's full hardware. Slava's command API uses `cpus` and `memory_mib`; P4's parameter names are not interchangeable.

## Executed checks

An import-only module loaded the existing `Mathlib.MeasureTheory.Integral.Bochner.Basic` object, checked the integral interfaces and printed the axioms of the existing `MeasureTheory.integral_add`. It declares no new theorem.

The first test's explicit `-M2048` limit caused a Lean memory exception; the failure is retained in INITIAL_2G_SMOKE.json. A retry with the established `-M8192` limit passed strict `warningAsError` compilation, `leanchecker -v F031SlavaCompilerSmoke`, and `lean --deps`. All three exit codes were 0. The dependency output resolves to the existing pinned Mathlib cache. The reported axioms were only `propext`, `Classical.choice`, and `Quot.sound`.

This checks compiler/import/kernel-command connectivity. It does not replay any F031 proof or revalidate every imported Mathlib object. Full commands, output, durations and hashes are in IMPORT_SMOKE_RESULT.json.

## Preparation transferred; proof-state migration remains required

The unchanged Assembly296246 preparation packet was staged and hash-checked at:

`/workspace/f031-slava-fallback-20261206/prepared-assembly296246`

Packet SHA256: `2670573ebb91acf32e444fd4c59ac3018fca5b4294ebc82fc539c4474a48808f`.

Runner SHA256: `d959a287e0cf30e546722bfcc19d47586296612ec1b5a3739eee838025e64953`.

The runner has not run. The original P4 FULL/BASE/INPUT/toolchain locations are absent. No F031 payload was found in the inspected line-A source/build/evidence locations; this is not a search of the user's whole computer.

Before proof dispatch, supply and verify the original frozen topology, bounds and forest receipt; the pinned ROOT08 plan and Bundle249–262/Assembly296246 candidates; the actual accepted object cache and receipts, including Bundle248 and unchanged providers; and the pinned main source baseline. The existing project worktree metadata points outside the sandbox mount, so its Git identity is currently unverified. The shared worktree metadata was left intact.

The staged runner retains its P4 paths. Any necessary bounded path adaptation and actual compatible cache restoration/import check must pass before using it. The preparation packet and source/evidence archives cannot substitute for compiled-object backups. Registration does not authorize an unbounded rebuild.

## Proof scope and accepted ledger

The sole next target remains original root08 Assembly296246, integral leaves 153847–162947 (9101 leaves), 90 parts and 97 dependency edges. Its inferred path RLRRLLRRL must still be checked against raw frozen topology. The exact upper numerator is 766818465515865848242 with denominator 2^80.

Reuse Bundle248; only new bundles249–262 are in scope. The existing numerical boundary calculation remains 384 + 8828 - 111 = 9101. The planned 17 modules have not been newly accepted.

| Accepted measure | Before | After registration |
| --- | ---: | ---: |
| Root08 numerical batches | 249/1270 | 249/1270 |
| Unique original integral leaves | 250337/2000021 | 250337/2000021 |
| Complete original roots | 19/21 | 19/21 |
| New formula closures | 0 | 0 |

F031, F032-S1 and F037-S1 remain OPEN. The last proof acceptance is da9fb17076df8f1ed4cf45136df87387b631ee22; the registration starts from preparation head 6c93cb8520a03e43d053e81e24598438a0ecca62. Neither compiler registration nor preparation transfer changes mathematical acceptance.

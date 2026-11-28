# Public commands

Use the externally reviewed controller, source lock and delivery hashes from the Task 4 handoff. The operator pins each newly generated reference from the preceding reviewed result. The five invocations below are separate jobs. The shell variables denote explicit already-verified identities. Acquire each new SHA independently before advancing.

```sh
R=/workspace/p26-cell06-generic-continuation-20261128
PY=/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12
C="$R/generic_controller.py"
F="$R/families/main"
IP=/workspace/p26-cell06-generic-root-execution-20261128/INPUT_CONTRACT_001.json
IP_SHA=fd8e2af8e51ed87fd7caf197d20510980631f10b91c19da44998ae51629fb539
BOOT=(--controller-sha256 "$SELF_SHA" --source-lock-file "$R/SOURCE_LOCK.json" --source-lock-sha256 "$LOCK_SHA")
PROD=("${BOOT[@]}" --delivery-sha256 "$DELIVERY_SHA")
```

The Python executable is 30894944 bytes with SHA-256 `fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7`. Run with its absolute path and both flags. Source-only bootstrap performs no producer, G, seed or Lean work.

```sh
"$PY" -I -B "$C" check-bootstrap "${BOOT[@]}"
```

After independent Task 4 and whole-branch approval, use the actual 2449-byte authority contract above. The certificate destination must be a fresh, explicit JSON file directly under the root certificates directory. A failed or partial output remains for inspection.

```sh
"$PY" -I -B "$C" collect-parent "${PROD[@]}" --input-contract "$IP" --input-contract-sha256 "$IP_SHA" --output "$CERT"
```

Review that certificate independently and retain its original regular, single-link inode. Seed checks the links and pinned bytes before reconstructing the parent or reserving the family.

```sh
"$PY" -I -B "$C" seed "${PROD[@]}" --certificate "$CERT" --certificate-sha256 "$CERT_SHA" --family "$F"
```

Review FAMILY and its cold evidence. Use the exact copied base context for the first parent or the actual last successor-authority context for a later parent. Supply an unused epoch name and count 1–8. Names match `[A-Za-z0-9][A-Za-z0-9_-]{0,63}`.

```sh
"$PY" -I -B "$C" freeze "${PROD[@]}" --family "$F" --family-sha256 "$FAMILY_SHA" --parent-context "$PARENT" --parent-sha256 "$PARENT_SHA" --epoch "$EPOCH" --count "$COUNT"
```

Review BATCH before starting. The same exact BATCH and parent identities are required on budget-deferred reentry. A blocked command exits unsuccessfully. A deferred command reports UNSTARTED_MODE_DEFERRED and records no COMMAND for the deferred mode. Review its durable DEFER receipt alongside completed receipts. An accepted batch reports both the seal and last context.

```sh
"$PY" -I -B "$C" run "${PROD[@]}" --epoch-directory "$F/batches/$EPOCH" --family-sha256 "$FAMILY_SHA" --batch-sha256 "$BATCH_SHA" --parent-sha256 "$PARENT_SHA"
```

Request MCP 13107 MiB, one CPU, 3600 seconds. The engine grants a 2400-second wall limit and 12 GiB aggregate tree RSS, reserves 1 GiB per mode and enforces the 512 MiB emergency stop. The invocation clock starts at bootstrap. After local verification, a new COMMAND requires at least 2700 seconds until invocation start + 3570 seconds. Cold copy requires its actual upper bound plus 2 GiB free. Code flags are trust 0, warningAsError, j1, M12288, maxRecDepth 1000000 and maxHeartbeats 0. The command binds actual argv, cwd, environment and exact environment hash. HOME and TMPDIR are epoch-local. LANG/LC_ALL are C.UTF-8, TZ UTC, LEAN_NUM_THREADS/OMP_NUM_THREADS 1. LEAN_SYSROOT and PATH use the reviewed sysroot. LEAN_PATH starts at this family’s objects and preserves the full reviewed tail.

Before **each** real job, verify the single-active MCP manager, no prior surviving descendants and exclusive cooperative workspace ownership. While it runs, make no other workspace writes, including root journals or copying responses/submissions. Keep status and responses outside /workspace until the job ends, then copy only whitelisted evidence. Hold when exclusivity cannot be established. Hostile same-UID empty-directory replacement between mkdir and first open, arbitrary rename and power loss exceed the guarantee of these descriptor checks and advisory locks.

Production commands authenticate DELIVERY and cross-check its source lock and host member before the first private compilation. A later freeze or run verifies the fixed B1 metadata, exact certificate domain and the independent cold transport projection including the baseline selector and inherited mode records. Use the original independently reviewed, single-link certificate in the certificates directory. Stage-specific timings and resource observations remain attributable to the original collecting or seeding job.

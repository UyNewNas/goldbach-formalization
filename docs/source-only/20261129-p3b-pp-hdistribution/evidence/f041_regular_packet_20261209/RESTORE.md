# Restore the accepted regular packet increment

This archive contains the two new strictly compiled modules and their four real `.olean` / `.ilean` objects, along with exact source/object identities, kernel records, complete type/value closure and actual proof-value paths. It does not copy or rebuild the accepted parent dependency cache.

The parent is commit `235fefcc2d50d7fd536f92e18cf7e179d010798d`, with workspace `/workspace/b-f041-holomorphic-trace-20261209-r1`. Its `lean-path.txt` SHA256 is `0ac1746fef86b2259d6f26418f06e4156ac8b7437235706b3b556ff11e58708c`. The accepted parent increment is `f041-holomorphic-trace-20261209.zip`, SHA256 `5f92de94b0949846668909fde4dcd880b23cb6c11ce55e0238f398531b5f1de9`.

Use the pinned Lean 4.33.0-rc1 executable, commit `62eed1db4d67327ec8120be05f1a1b0847d74561`, and the accepted Mathlib cache at commit `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`.

```sh
python3 restore_increment.py \
  f041-regular-packet-20261209.zip \
  /workspace/fresh-regular-packet-restore \
  /workspace/b-f041-holomorphic-trace-20261209-r1/lean-path.txt
```

The extraction directory must not already exist. The verifier checks ZIP paths and integrity, every payload hash, source/Git/object identities, strict commands, both independent kernel receipts, the type/value closure, the seven required ordered proof-value paths, and the exact accepted-parent dependency objects. It then imports both new objects using a fresh overlay. The original new workspace's object directory is excluded from `LEAN_PATH`; only unchanged dependencies are linked from the accepted parent roots.

The import runs with `-DElab.async=false -DwarningAsError=true`, writes `restore-import.log` and `restore-record.json`, and performs no dependency rebuild. A successful import validates this conditional increment. The original Maass packet and actual uniform H classical applicability remain explicit; a successful restore does not establish a complete actual `ClassicalInputs` instance or close F041, F043, hUpper or S1.

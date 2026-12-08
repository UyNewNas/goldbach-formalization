# B14 original conductor log-half increment

This incremental archive contains one new production module, one private
application to the accepted B12 upper check, their four real `.olean`/`.ilean`
objects, exact sources, strict and independent kernel receipts, and the
type/value dependency graph of the private original-upper consumer.

It proves the original difference `Above(D_N,D_N)-Above(H_N,D_N)` at
logarithmic accuracy 17, where `D_N=floor(N^(191/384))` and
`H_N=floor(sqrt(N)/log(N)^2097177)`. The physical cutoff remains `D_N`.
The same-coefficient estimate for `Above(H_N,D_N)` is still unproved.
Complete F043, hAbove, hUpper and S1 remain OPEN; ClassicalInputs and the
frozen 1106 formulas have not changed.

## Required accepted dependencies

- Lean 4.33.0-rc1, commit `62eed1db4d67327ec8120be05f1a1b0847d74561`.
- Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`.
- Goldbach base `09b97db5764ade1246bfb77206baa1b124760958` and the original
  accepted B dependency cache.
- B12 increment `f043-conductor-band-20261208.zip`, SHA256
  `953908bc1412ac324249f312595581c8f3f666b8073430ac286b51e136974ae3`,
  accepted in commit `d0964ea5dc07684bd2ae15194871349550cdb06b`.

This is not a complete dependency cache. Keep the B12 object directory and
its unchanged dependencies in their original resolution order. If relocated,
write the adjusted paths, colon separated, to a new path file. Extract the
restore script and run:

```sh
python3 restore_increment.py f043-conductor-loghalf-20261208.zip /path/to/new-directory /path/to/b12-lean-path.txt /opt/lean/bin/lean
```

The extraction destination must not exist. The script checks ZIP integrity
and every payload hash, keeps the four new objects as real extracted files,
creates only missing aliases to unchanged project imports and strictly
imports the new original-upper check. It does not rebuild any dependency.
It records missing old path components without changing resolution order;
the strict import verifies availability of the required actual imports.

The new object's original directory must not appear in the supplied old
path file. This prevents an apparent successful restoration from silently
using the original objects instead of the extracted copies.

`source-object-manifest.json` binds each source and object to its exact
compile and kernel records. `ROOT_CONSUMPTION.json` records actual proof
consumption, separately from mere imports. The archive hash and the fresh
restore receipt are published beside the archive; the archive cannot
include its own final hash. Release upload status is reported separately.

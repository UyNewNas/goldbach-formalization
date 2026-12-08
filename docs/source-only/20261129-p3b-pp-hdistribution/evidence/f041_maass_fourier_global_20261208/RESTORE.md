# Restore the accepted Maass Fourier increment

This is an incremental proof-object archive for the current mainline B branch.
It contains 20 source modules and their 40 real `.olean` / `.ilean` files:
18 necessary old modules restored in the active pinned compiler, one new
global Fourier supplier, and one private application to the original B15.
Two of the old source modules have only the documented import/name-resolution
compatibility repair; seven old modules were recompiled after that repair.
Those restored and revalidated modules are not counted as new mathematics.

Required pins: Lean 4.33.0-rc1, Lean commit
`62eed1db4d67327ec8120be05f1a1b0847d74561`, Mathlib commit
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`. The base source commit is
`f279e1c85229a0104da877ee335d61bc60ce913e` on
`codex/line-b-m001-actual-s1-20261201`.

The unchanged parent dependency cache is required. In the acceptance
environment its path list is
`/workspace/b-f043-loghalf-20261208-n7o15ka5/lean-path.txt`.
This archive does not claim to contain the full Mathlib or B dependency cache.

```sh
python3 restore_increment.py f041-maass-fourier-global-20261208.zip \
  /absolute/fresh/extraction/path /absolute/parent/lean-path.txt
```

The script verifies ZIP integrity, safe extraction paths, every payload SHA256,
and all actual object hashes, links only unchanged parent imports, and strictly
imports `RestoreCheck.lean` in a fresh directory. The original new-object
directory is excluded from the supplied parent path. No source compilation or
download is used to replace an archived object during this restore check.

`source-object-manifest.json` binds each final source to its compilation record,
independent `leanchecker` record and both real proof objects. Earlier failed
feedback and the old recovery records remain in the archive for comparison.
The dependency audit is scoped to the actual private B15 application. It does
not certify a complete native eigenbasis, a full `ClassicalInputs` value,
the original signed high-conductor tail, or an S1 terminal closure.

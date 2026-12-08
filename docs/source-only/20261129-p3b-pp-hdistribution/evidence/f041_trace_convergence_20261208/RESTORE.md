# Restore the accepted trace-convergence increment

This is an increment against the accepted pinned parent cache. It is not a
standalone distribution of Mathlib or the entire project.

Required parent: the accepted B cache at commit
268ec3e2f6c85e27c7902b3e10d2d8e6b92c9e53, including the preceding
f041-maass-fourier-global-20261208.zip increment
(SHA-256 a449b83e022d134457dd374042bf38e5cdbdbcc577dcd2ad1b6705fe62453681).

Pinned Lean: 4.33.0-rc1, commit 62eed1db4d67327ec8120be05f1a1b0847d74561.
Pinned Mathlib: e4c91783ca8e6a7c693ae624ade32fd22d4e43c1.

Run the bundled restore_increment.py with the archive, a new extraction
directory, and the accepted parent's lean-path.txt. An optional fourth
argument selects the exact pinned Lean executable.

```bash
python3 restore_increment.py f041-trace-convergence-20261208.zip NEW_DIRECTORY PARENT_LEAN_PATH_FILE
```

The script checks safe archive paths, every payload hash, the two real .olean
and two real .ilean files, and the module/source/object records. It adds
aliases for unchanged imports from the parent in their original precedence.
The original new-object directory is excluded. RestoreCheck imports the
extracted application and checks the original-consuming proof and its axioms.
No old dependency is rebuilt or counted as new proof progress.

archive-summary.json and restore-record.json record the actual accepted run.
GitHub Release upload is only true if ARCHIVE_AVAILABILITY.json says it was
completed and gives a real release asset; this round uses the available
persistent archive path instead when that endpoint is unavailable.

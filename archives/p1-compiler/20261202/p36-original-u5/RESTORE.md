# P3.6 validation archive

The parent commit preserves the original local P3.6 checkout. The archive commit also captures the two previously untracked proof-evidence scripts at their original repository paths.

The three numbered parts contain the original JSON, JSONL and log files from the checkout's `.lake` directory. From this directory, check each part and reconstruct the archive:

```sh
sha256sum -c --ignore-missing SHA256SUMS
cat P36-validation.tar.zst.part-{000,001,002} > P36-validation.tar.zst
sha256sum -c SHA256SUMS
```

From a clean restoration directory, run `zstd -dc /path/to/P36-validation.tar.zst | tar -xf -`. This also restores the original relative paths and timestamps. Lean object files are outside the scope of this archive.

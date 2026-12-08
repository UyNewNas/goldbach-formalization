# C15 candidate 1: FAILED compile, not accepted

This is the frozen first candidate and its failure evidence. Its Lean source
has no accepted object or formal credit and is deliberately outside the
accepted source directory. Task `85441e27cb4743dd9a00ef14e0fa7d4d` failed with compile
exit 1 after 241.219426 measured seconds. The actual compiler
log is 207 bytes, SHA-256 `bedad1207cc1d47c2409c46b1a71fb737d167810e78ba131b8940c1e938c00cb`.

## Exact error

```text
ImbalancedChen/P5OriginalWDyadicNumericGates.lean:42:44: error: Application type mismatch: The argument
  hQ
has type
  1 ≤ Q
but is expected to have type
  ↑1 ≤ Q
in the application
  Nat.le_floor hQ
```

The accepted second source changes only `Nat.le_floor hQ` to `Nat.le_floor (by simpa only [Nat.cast_one] using hQ)`.
Its public header is unchanged. This local cast normalization does not add
an assumption or change the proof scope. The full first task output, task
state, candidate manifest and failed source remain available here.

Failed source SHA-256: `bd68eea9bf9726632c3af1c6d353fdf5e12ad339ce0d5b4af318b82750cf4bc0`.
Accepted second source SHA-256: `b4ec10fe336d0b100a09d393d781d15c2dd0899b7849e09a13cdc7ca67e02b52`.
Compiler-log recovery: Exact archived failed compile.log; original receipt SHA matched.

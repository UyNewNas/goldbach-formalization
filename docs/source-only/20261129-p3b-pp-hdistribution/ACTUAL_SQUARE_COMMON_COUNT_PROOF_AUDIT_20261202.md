# Actual S3 common-factor counting suppliers

`squareCommonAlpha_count_le` bounds the number of original alpha labels in the same residue class modulo $\ell$ that share a prime $p>z$ with a fixed primitive alpha label $n_1$. The bound is $\tau(n_1)(2U/(\ell z)+1)$. The common prime is coprime to $\ell$. The counted labels lie in one progression modulo $\ell p$, and the witnesses belong to the prime divisors of $n_1$.

`squareDeletedPair_right_square_dvd_shift` uses the original signed right congruence to place $p^2$ in the signed shift $a-n_2m$ when $p$ divides both $\ell$ and $s$. The original right exact-product exclusion remains in the statement. `squareShiftExceptions_card_le` bounds the shifted-square events in $1\le v\le N$ with $L\le p\le P$ by $N/(L-1)+P$. The $+P$ term comes from the single end term per progression.

## Verification

Lean `4.33.0-rc1`, Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`, and goldbach `09b97db5764ade1246bfb77206baa1b124760958`.

| Module | Source SHA-256 | Cloud Compile Private job |
| --- | --- | --- |
| `P3BM001ActualSquareCommonAlphaCount` | `23680c7131cc392d28f3a232870b173f16222461351b2bd7c8f417d9d7c789fd` | `4b5e0e50ecb94ee995abcab29cf24e8a` |
| `P3BM001ActualSquareRoughShiftCount` | `5f855537e6ee2f3a6eb8a531ee4ce4f74d1acf3e724bf309f11d5f326c6f82e9` | `8fd640d9c5d14392ae7f149fa8b16d60` |

Both jobs exited 0 after target compilation, declaration-level `#print axioms`, independent target replay, and the Lake target check. Public declarations depend only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

The original signed weighted cleaning estimates remain to be assembled with these counting suppliers.

# Mainline B · Signed PP → actual P4 distribution adapter

**State: SOURCE ONLY — NOT LEAN COMPILED / NOT KERNEL ACCEPTED.**

This patch deliberately does *not* close P3.5, P3.6, or P4B.4.

## Reused mathematics

- `P4BLabelledPairDictionary.primeProductSignedError_eq_realPhysicalDistributionError` already proves exact equality of the genuine ordered labelled rank-two prime error and `realPhysicalDistributionError`, with identical `Q` and `rho`. No duplicate dictionary is introduced.
- `singularNormalization_lower` and `twinPrimeConstant_pos` already supply the needed lower normalization.

## Exact conditional output

`eventually_realPhysicalDistributionError_le_of_actual_PP` reduces P4's `hdistribution` to the genuine, **signed**, rank-two estimate

`|primeProductSignedError 2 N N (Q delta N) (rho delta N) (W b N (manuscriptHalfProductCutoff kappa N))| <= C * N / (log N)^3`

for every positive delta, with a fixed C per delta and a common eventual threshold for even N.

The proof uses only the existing exact rank-two dictionary and the eventual inequality
`C / log N <= delta * twinPrimeConstant`.
No coefficient substitution, hidden positivity, artificial auxiliary W, or new axiom is allowed.

## Remaining work

1. **Compile** this exact source with Lean 4.33.0-rc1 / pinned Mathlib, then check all declarations and transitive axioms using the existing independent checker. This commit has **not** passed compilation or kernel replay.
2. Prove the displayed actual `hPP` premise from the P3.5/P3.6 analytic machinery on the same `attachedUpperModuli` / `attachedUpperCoefficient` and literal `W`. Its truth is the genuine unfinished mathematical obligation.
3. Instantiate this theorem as the `hdistribution` argument of `eventually_RealB_le_currentK_log_of_actual_density_distribution`, preserving the order of delta, constants, policy selection, and N.
4. Recheck `hdensity` independently: a PP argument does not discharge the P4A density bound.

Compile environments were unavailable during this contribution (P3/backup: HTTP 429; P1/P2 sessions terminated). Do not mark any P3/P4 proof node green on the basis of this source-only commit.

No `sorry`, `admit`, `native_decide`, `unsafe` or new mathematical axioms are used.

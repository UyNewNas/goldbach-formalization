# F002 — Singular series correction

Original frozen formula (ledger lines 114):

$$C_N=C_2\prod_{\ell\mid N,\ \ell>2,\ \ell\ \mathrm{prime}}(\ell-1)/(\ell-2)$$

Finite product over distinct odd prime divisors; membership iff for N≠0. Every correction factor >=1, so C_N>=C_2>0 using the actual F001 product.

## Boundaries

At N=0 Nat.primeFactors is empty by totalization; literal divisor formula is for N≠0, including all relevant positive even targets.

## Acceptance

Accepted by reuse of the matching historical Part A root audit on the locked source/configuration version. This commit adds evidence mapping only; no Lean run is represented as new. The original complete log archive is retained at [evidence.zip](../../part-a/current/evidence.zip). See [ACCEPTANCE.json](ACCEPTANCE.json), [DECLARATIONS.json](DECLARATIONS.json), [DEPENDENCIES.json](DEPENDENCIES.json), and [environment lock](../ENVIRONMENT_LOCK.json). Audit.lean is an optional unexecuted replay recipe, not a new proof or acceptance log.

# F001 — Twin prime constant

Original frozen formula (ledger lines 112):

$$C_2=\prod_{\ell>2,\ \ell\ \mathrm{prime}}(1-1/(\ell-1)^2)$$

Exact odd-prime subtype and infinite product without a leading factor 2. Inverse-square summability and summable logs prove convergence (HasProd), and exp positivity proves C_2>0. No default nonconvergent tprod or prime-distribution hypothesis.

## Boundaries

No numerical approximation is needed; no asymptotic prime count is established.

## Acceptance

Accepted by reuse of the matching historical Part A root audit on the locked source/configuration version. This commit adds evidence mapping only; no Lean run is represented as new. The original complete log archive is retained at [evidence.zip](../../part-a/current/evidence.zip). See [ACCEPTANCE.json](ACCEPTANCE.json), [DECLARATIONS.json](DECLARATIONS.json), [DEPENDENCIES.json](DEPENDENCIES.json), and [environment lock](../ENVIRONMENT_LOCK.json). Audit.lean is an optional unexecuted replay recipe, not a new proof or acceptance log.

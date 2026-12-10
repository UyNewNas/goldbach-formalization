# F003 — Normalization growth

Original frozen formula (ledger lines 116):

$$H_N=C_N N/(\log N)^2$$

Exact normalization; comparison with C_2*N/log(N)^2 and exponential-vs-polynomial growth yield divergence along all naturals, hence even targets, eventual strict positivity and unit-error absorption.

## Boundaries

Accepted scope is the asymptotic even-target obligation. The existing source exports eventual positivity, not a separate theorem for every N≥2; pointwise positivity follows mathematically from singularSeries_pos and log positivity, but no new pointwise Lean theorem is claimed or compiled. N=0,1 totalized values irrelevant.

## Acceptance

Accepted by reuse of the matching historical Part A root audit on the locked source/configuration version. This commit adds evidence mapping only; no Lean run is represented as new. The original complete log archive is retained at [evidence.zip](../../part-a/current/evidence.zip). See [ACCEPTANCE.json](ACCEPTANCE.json), [DECLARATIONS.json](DECLARATIONS.json), [DEPENDENCIES.json](DEPENDENCIES.json), and [environment lock](../ENVIRONMENT_LOCK.json). Audit.lean is an optional unexecuted replay recipe, not a new proof or acceptance log.

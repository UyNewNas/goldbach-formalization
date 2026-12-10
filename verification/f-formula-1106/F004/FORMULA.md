# F004 — Chen counting with multiplicity

Original frozen formula (ledger line 118):

$$D_{1,2}(N)=\#\{p<N:\ p\text{ prime},\ N-p>1,\ \Omega(N-p)\le2\}$$

The count is indexed by the additive prime p, not factor witnesses. p<N ensures positive receiver. The proved Omega equivalence for positive m, exclusion of m=1, and prime-or-semiprime predicate give exactly the frozen count. Prime squares retain multiplicity. The alternate Omega count differs by exactly the indicator that N-1 is prime, at most one.

## Boundaries

F004 is a finite count, not the F008 lower estimate. F003 is used only downstream to absorb the unit correction; no analytic premise needed here. Literal frozen membership equivalence is derived by composing existing audited declarations; no new standalone combined theorem claimed.

## Acceptance

Accepted by reuse of the matching historical Part A root audit at the locked source/configuration version. This commit adds evidence mapping only. No new Lean execution or individual declaration archive re-extraction. The original log archive is retained at [evidence.zip](../../part-a/current/evidence.zip). See [ACCEPTANCE.json](ACCEPTANCE.json), [DECLARATIONS.json](DECLARATIONS.json), [DEPENDENCIES.json](DEPENDENCIES.json), and [environment lock](../ENVIRONMENT_LOCK.json). Audit.lean is an optional unexecuted replay recipe.

# F006 — Ordered bad representation count

Original frozen formula (ledger line 122):

$$B_b(N)=\#\{p<N:\ p,r,q\text{ prime},\ N-p=rq,\ q^b<r\le q\}$$

The complement of real good receivers among prime-or-semiprime receivers is exactly the ordered strict bad region for b<1. Both permutations of every prime factorization are checked; repeated factors are allowed, and squares are bad because q^b<q for prime q and b<1. Finset cardinality is by additive prime p. Ordered witness uniqueness and exact set/cardinality equality are proved.

## Boundaries

Equivalence requires b<1, as in the frozen range. No F009 bad-region asymptotic estimate is accepted. The square case follows directly from the audited ordered predicate, rpow inequality and uniqueness; no new separate square theorem is claimed.

## Acceptance

Accepted by reuse of the matching historical Part A root audit at the locked source/configuration version. This commit adds evidence mapping only. No new Lean execution or individual declaration archive re-extraction. The original log archive is retained at [evidence.zip](../../part-a/current/evidence.zip). See [ACCEPTANCE.json](ACCEPTANCE.json), [DECLARATIONS.json](DECLARATIONS.json), [DEPENDENCIES.json](DEPENDENCIES.json), and [environment lock](../ENVIRONMENT_LOCK.json). Audit.lean is an optional unexecuted replay recipe.

# F005 — Real-exponent accepted representations

Original frozen formula (ledger line 120):

$$D_b(N)=\#\{p<N:\ p,q\text{ prime},\ N-p=rq,\ r=1\text{ or prime},\ r\le q^b\}$$

RealDb counts additive primes once. For b>=0, the literal r=1 or prime witness is equivalent to RealImbalancedReceiver; p<N justifies N=p+rq. Exact rational-power equivalence for positive denominator supports arbitrary nonnegative rational exponents without floating arithmetic.

## Boundaries

The frozen range 1/2<b<1 meets b>=0. This is not positivity of Db for sufficiently large N, nor a numerical specialization theorem for b=0.74816865. No F004 mathematical result is required by this definition; shared Counting module is recorded separately.

## Acceptance

Accepted by reuse of the matching historical Part A root audit at the locked source/configuration version. This commit adds evidence mapping only. No new Lean execution or individual declaration archive re-extraction. The original log archive is retained at [evidence.zip](../../part-a/current/evidence.zip). See [ACCEPTANCE.json](ACCEPTANCE.json), [DECLARATIONS.json](DECLARATIONS.json), [DEPENDENCIES.json](DEPENDENCIES.json), and [environment lock](../ENVIRONMENT_LOCK.json). Audit.lean is an optional unexecuted replay recipe.

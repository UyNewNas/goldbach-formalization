# F043 compact fallback and the F041 physical range

The frozen 1106 locations are `eq:current-medium-ranges`,
`coef:three-monomials`, `coef:prime-product-insertion` and
`eq:current-PP`. The affected consumer is the unpaid part of
`P3BActualRetainedModeUpperTerminal`'s `hModes` on
`activeModuli \ shortOrRankTwoModuli`.

The historical T04 `P4AActualMediumProductCeiling` proof is reused on
the pinned toolchain. A physical modulus $q$ of a frozen Medium atom at
complete scale $x$ and residue of absolute value $N$ satisfies
$$
  8(\log q-\log 8)\le 5\log x-\frac7{32}\log N.
$$
In particular, for $x\le CN$ with fixed $C>0$, the support is bounded
by $8C^{5/8}N^{153/256}$. The factor 8 accounts for the exact dyadic
factor carriers.

`compact_unpaid_outside_medium` computes an obstruction for the
literal current compact coefficient with `roughPrimeCap`, using the
same strict small/rough cutoff and beta level as the consumer. For
$0<e<11/64000$, $h>0$, and a fixed mesh whose first label passes the
first-stop endpoint, there is a threshold $t>0$ such that any
$\epsilon>0$ with $\epsilon^2<t$ admits witnesses for every fixed
$C>0$ and arbitrarily large $N=2^D$. The witness belongs to the
unpaid active carrier, the original coefficient equals 1, and no
admissible F041 Medium atom in the stated local range contains it.

The construction places distinct odd primes in disjoint dyadic
intervals. All their exponents are below the positive compact cutoff
and inside the initial label. Every selected prefix satisfies the
ordinary cube tests at the actual fallback level $299/500-2e$.
The rough rank is even, so the Möbius coefficient is positive, and its
literal attached factor is the upper beta at 1. Uniqueness of the
small/rough product excludes membership in the rank-two carrier.

This removes the option of covering the entire residual coefficient by
the original F041 Medium atoms alone for this parameter range. The
remaining signed discrepancy on the excess support requires an
additional argument on the same coefficient. The signed sum is still open and newly closed frozen formulas are zero.

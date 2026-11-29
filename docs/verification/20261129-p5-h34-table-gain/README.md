# P5.6 h34: original H248→H430 weighted table saving

This directory contains an **external exact rational interval audit** of the
existing U3/U4 table data, not a Lean proof of the P5.6 hypothesis `h34`.

Verified source blobs, the original mathematical geometry, the open/closed
finite-floor atom semantics, and the P5 numerical ledger are SHA-pinned by the
script. It reads existing .lean sources, splitting U3 and U4 into the original
five affine branches (including the switch at 57/224), and splits at each
floor cell boundary. At max-two clamps it retains the literal **knot minimum**.

Run:

```bash
node verification/parts/p5/verify_h430_u34_table_gain.mjs
```

The 200 signed integer numerator differences H430−H248 are all positive,
and the exact five-branch weighted table difference is bracketed by:

```text
L = 0.000004977181706014011833704226595829151153378395110961942545
U = 0.000004977181706014011833704226595829151153378395110961942764
T = 4*(table248to312+table312to430)
  = 0.000004977181706014011833704226431830525711205332954686238144... (shown truncated down at 60 decimal places)
```

The checker verifies **using BigInt comparisons**, not double precision, that
`L > T + 163/10^33`. For each positive rational logarithm
`R=(u/l)*(r(l)/r(u))`, write `x=(R-1)/(R+1)`, then use
`log(R)=2 Σ_(k≥0) x^(2k+1)/(2k+1)` with 16 terms and the explicit
positive tail upper bound
`2*x^(33)/(33*(1-x^2))`. Term products and all roundings are directed
at integer scale 10^60. Therefore the numerical inequality is rigorously
bracketed under the stated source interpretation.

**Formalization gap:** translate the finite-partition/log bound into a Lean
certificate with the same source and table indices. Separately prove that
original selected U3/U4 physical counts, full Member, W1/W2, signed AP,
same-Q/rho and historical table-feedback receipts are licensed to use this
continuous coefficient. The numerical audit does **not** make this count
inequality automatic, does not discharge `h34`, and does not close P5.6.

Also note that H312 does not appear in this numerical comparison:
the original two staged gains telescope to the single H248→H430 gain; the
stage provenance and actual selected-history instance must still be checked.

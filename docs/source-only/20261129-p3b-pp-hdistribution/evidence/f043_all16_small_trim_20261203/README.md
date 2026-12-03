# F043 complete-product trim on the original ALL16 coefficient

The opening paragraph of the proof of `coef:prime-product-insertion` in
the frozen 1106 manuscript removes complete products below
`2 N^(1-κ)` before dyadic decomposition. The receiver is
`eventually_original_all16_small_trim_log_saving`. Its two terms use the
original `jointSupport` and `jointPresievedSigma` of the U10/U11
marked family, including W. The target residue and the exact primitive
coprime mean are those of `primeProductSignedError`.

The discarded weight is exactly the difference between the original
weight and its product with the cutoff profile. Its support is below N
for large targets. The labelled complete-product fibre is bounded by a
fixed divisor power. The progression count is bounded using divisors of the
nonzero distance to N. The primitive mean is bounded by the existing
reciprocal-totient estimate on the same coefficient. This gives a bound
of order `N^(1-κ/2) (log N)^(D+2)` for a weight of order `(log N)^D`.
The actual ALL16 physical coefficient supplies its own unit bound
and its `153/256` modulus cap. The outer finite sums keep the original
carrier, including zero weights.

The comparison uses the original common presieve and beta levels and
allows the actual adopted deletion mask. The cutoff comparison requires
the stated range and plateau of the profile. Its differentiability and the
analytic estimate on the retained part belong to later steps of the same
manuscript proof. This closes the trim error for the marked ALL16 consumer.
The signed PP estimate on the retained source and the original geometric
remainder still require verification. F043 remains open.

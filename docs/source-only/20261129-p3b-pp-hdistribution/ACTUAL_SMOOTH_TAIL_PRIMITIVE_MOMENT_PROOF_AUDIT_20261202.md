# Primitive divisor moment for the actual smooth tail

`exists_smoothTailPrimitiveDivisorMoment` proves the primitive-progression divisor-power estimate needed by the frozen `ana:smooth-tail` argument. For every fixed divisor order $r$ and $0<\delta\le1$, it gives

$$
\sum_{\substack{1\le v\le4x\\v\equiv a\;(\bmod\ell)}}\tau(v)^r
\le C\frac{x}{\ell}(\log x)^E
$$

for all sufficiently large $x$, $0<\ell\le x^{1-\delta}$, and signed residues with $\ell$ coprime to $|a|$. The constant, exponent, and threshold precede the varying modulus and signed residue.

The proof uses the verified short-divisor majorant. For every active short divisor, primitivity gives a coprime CRT fibre. The original modulus margin absorbs the one extra term in each fibre into its progression length. The harmonic generalized divisor mean then pays the total. This establishes the divisor-power special case used in the original tail without introducing a primitive-progression input.

## Verification

Pinned Lean `4.33.0-rc1`, Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`, and goldbach `09b97db5764ade1246bfb77206baa1b124760958`.

Cloud Compile Private job `d41ea1c1de974503ba3d6bf74675631b` exited 0 in 45.44 seconds. Exact source SHA-256 `f039d6587d6fcf9b21a6f52626b49381fe69babd2b55c0957e31560fa1338def`. Target object SHA-256 `ace4ae3eb556149873c898a4ee86dcbc201a59efaa6d3b28cb05b2896beca07f`. Exact target build, `#print axioms`, independent target kernel replay and Lake target check passed. The declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.

The original weighted modulus regrouping and its Rankin payment are separate steps.

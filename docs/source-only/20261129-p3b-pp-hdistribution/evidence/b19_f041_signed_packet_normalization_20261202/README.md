# F041 signed coprime packet normalization

For an original B15 beta key `q` in a B6 coprime fibre `ν`, let
`r = (q.1 / ν, q.2)`, `n = |r.1|`, `M = |a.residue| ν` and
`η = sign(h)`, where `h` is the original signed B15 cusp index.
The original level is `z = q.2`. The proved statement gives
`M,n > 0`, `n.Coprime M`, `M.Coprime z` and `h = η M n`.
It identifies `η` from the original residue sign and the two block signs.

The literal period-64 B15 coefficient, including `e(-h/z)`, is multiplied
by the signed ABL translation factor `e(η n (M-1)/z)`. The result is
`e((1-η)n/z)` times the unchanged B6 coefficient at phase scales
`16Y,16Z`, on the same signed dyadic beta fibre. This is a phase-only
rescaling and uses the same original beta and level. The unit correction
is 1 at positive frequency and `e(2n/z)` at negative frequency. The
existing B6 squared-mass identity applies to that coefficient.

The new theorem passed Lean compilation and independent leanchecker replay
in the fixed native B environment. The audit checks the B15 and B6 roots
along with the new theorem. All three report only propext, Classical.choice
and Quot.sound. The audit also records the actual declaring modules and
separate type and proof-value edges for the new theorem.

This discharges the packet argument coprimality and the signed coefficient
identity used at the ABL transformation. The signed full-modulus spectral
identity, its classical coefficient and measure normalization, and the
regular and exceptional spectrum bounds remain open. No new frozen F
formula, S1 variant, or numerical certificate ID is accepted here.

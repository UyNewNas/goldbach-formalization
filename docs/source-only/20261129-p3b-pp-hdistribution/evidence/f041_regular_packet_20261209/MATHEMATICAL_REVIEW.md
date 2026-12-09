# B / original regular packet: mathematical derivation and scope

Date: 2026-12-09 (Asia/Shanghai). Active scope remains B, S1 b=3/4,
the original shared F041/F043 route; S2 is unchanged.
Base commit: `235fefcc2d50d7fd536f92e18cf7e179d010798d`.

This note explains the single new inference in
`ImbalancedChen.Part3.M001.F041Drappeau20261203.regularPacket_of_maass`.
The reviewed final production source has SHA256
`e128aabcab842200490052b1538ab1da4995b28772480c29c5a69f4ebbf88387`
and Git blob `5d6df7c7a096f716bbd5baa3ef76b2de1467d822`.
Compilation and kernel/closure/restore evidence are separate records.

## 1. Original objects and desired comparison

Fix a positive integer level N, one of the original signs s=+1 or s=-1,
a height cutoff V>=1, a positive integer A coprime to N, and an arbitrary
finite set J of positive integers coprime to A. The same complex coefficient
function b occurs on both sides. Write

    F_A(v) = sum_(n in J) b(n)*dephase(s,A,N,n)*R_v(s*A*n),
    F_1(v) = sum_(n in J) b(n)*dephase(s,1,N,n)*R_v(s*n).

Here R is literally the original `signedRow`, and the H coordinates are
the accepted canonical `HolomorphicIndex`, `holomorphicWeight` and
`holomorphicRow`. In particular these coordinates use the complete existing
Petersson basis at every positive weight and the original printed Fourier
normalization. They are not a freely chosen family with a matching premise.

Let C_V be the original `spectralCut` of `regularHeight` at V. Define

    E_X(A) = integral_(C_V) norm(F_A(v))^2 d mu_X(v)

for the original Maass, holomorphic and continuous components M, H and E.
Their positive weights are, respectively,

    1/cosh(pi*t),       1/(2*pi),       dt/pi.

The full regular measure is their sum. The goal is one constant C, fixed
before all level and packet data, such that

    E_regular(A) <= C*(N*A)^delta*A^(7/32)*E_regular(1).

This is exactly the original regularPacket form. It has no J.card or
interval-length loss and does not change the coefficient b.

## 2. Inputs retained from the original application

The original Maass component is still explicitly assumed with a uniform
nonnegative constant CM:

    E_M(A) <= CM*(N*A)^delta*A^(7/32)*E_M(1).

The actual H classical applicability facts are also still explicit:
oldspace submodules of actual Forms, their orthonormal bases, orthogonality
and span of the concatenation, norm-one dilations, exact expansions,
cardinalities bounded by d(N), raw cusp-one ABL identities, and multipliers
bounded by d(A). These are the same low-level facts consumed by the
already accepted H cutoff theorem.

For uniformity in N the raw expansion coefficients satisfy

    norm xi(N,j,a,i,d) <= Xi0*N^(delta/4),

where Xi0>=0 and delta>0 are fixed before every level and weight. This
uses the subpower freedom stated in the frozen manuscript's Frobenius
coefficient estimate. No global absolute bound on xi is added. The present
theorem does not construct the actual classical family or prove this raw
external applicability statement from a new axiom.

Finally the original regularSieve MemLp clause is retained. It supplies
local L2 integrability on the actual regular measure. Its quantitative
energy bound is not used to manufacture the relative packet inequality.

## 3. The H relative energy is already paid

The accepted `holomorphic_packet_integral_le`, used at

    Xi_N = Xi0*N^(delta/4),

gives the actual full H energy comparison

    E_H(A) <= Xi_N^2*d(N)^3*d(A)^2*E_H(1).

It has already proved the fixed-weight full-basis energy comparison,
summed over the literal finite height cutoff, retained the original
1/(2*pi) weight and phases, and proved the negative-sign H contribution
zero. Those steps are reused unchanged. No H target-energy hypothesis,
row identity hypothesis, summability hypothesis, or H-integrability
hypothesis is introduced by the new public theorem.

## 4. Uniform scalar payment

Use the accepted `divisor_pow_subpower` twice. Since delta>0, choose
positive D3 and D2, both before N and A, such that

    d(N)^3 <= D3*N^(delta/2),
    d(A)^2 <= D2*A^delta.

For N,A>0, real-power multiplication therefore gives

    Xi_N^2*d(N)^3*d(A)^2
      <= Xi0^2 * N^(delta/2) * D3*N^(delta/2) * D2*A^delta
      =  (Xi0^2*D3*D2)*(N*A)^delta.

Set CH=Xi0^2*D3*D2 and CD=max CM CH. Because A>=1,
`1<=A^(7/32)`. Hence both components obey the same loss

    L_D = CD*(N*A)^delta*A^(7/32):

    E_M(A) <= L_D*E_M(1),
    E_H(A) <= L_D*E_H(1).

Every enlargement multiplies a nonnegative energy. There is no loss from
the number of oldspaces, the number of retained weights, or J.

The constants are chosen in the following order:

    fixed Xi0, CM, delta
      -> uniform D3 and D2 -> CH and CD
      -> final C supplied by the existing continuous assembly
      -> all N, weights, oldspace data, A, J, b, t, V and s.

The public theorem's quantifiers enforce this order. Selecting a fresh
arbitrary Xi0 after N or weight would not prove this result and is not
what the source does.

## 5. Positive-measure addition is justified by integrability

From the original regularSieve MemLp clause, the accepted
`regularPacket_memLp_of_sieve` gives L2 membership of F_A and F_1 on the
full regular cutoff measure. It works for arbitrary finite J by the
already-proved singleton-frequency argument. Consequently both squared
norms are integrable on that measure.

Each positive atomic component is a summand of that full measure, so the
square norms are integrable separately on the M and H cutoff measures.
The new private `discrete_packet_integral_combine` applies restriction of
a sum measure and the ordinary Bochner integral-addition identity. Thus

    E_discrete(A) = E_M(A)+E_H(A)
      <= L_D*E_M(1)+L_D*E_H(1)
      = L_D*E_discrete(1).

This derives the old combined-discrete argument. It does not keep that
argument as a free input, and it does not rely on Lean's zero convention
for a nonintegrable Bochner integral.

## 6. Reuse of the actual continuous component

The already accepted `regularPacket_of_discrete` supplies one C>=CD,
uniform before all levels and packets, and transports the derived
discrete inequality to the complete original regular measure. Its
continuous proof already controls the complete cusp-family energy with
the actual printed rows, divisor-square loss, original cutoff and dt/pi
measure. The new module does not rebuild that calculation or assume a
pointwise per-cusp comparison.

The resulting conclusion is the original full regularPacket estimate
with the same A^(7/32), phases, signs, b and support. Relative to the
explicit retained Maass/raw-H/sieve inputs, the combined M+H premise has
been removed.

## 7. Original F041 application and limits of the result

The separate acceptance-only application binds H to this same canonical
family throughout its original test, sieve, trace and packet statements.
It calls `regularPacket_of_maass`, places the resulting proof into the
existing `ClassicalInputs.regularPacket` field, and invokes the unchanged
`f041RestrictedMedium_of_classical_spectral_inputs`.

The other original fields remain explicit, with the trace-convergence
portion reused through the existing general supplier. No replacement
ClassicalInputs type, external axiom, weakened root, or new registry field
is introduced. The prior H trace-sum proof remains accepted independently
and is not counted again as new mathematical progress here.

At the time of this note, the parent reports a strict pass for the final
production source. The application has a separate elaboration/instance
repair in progress. Accordingly this note claims neither an application
strict pass nor an independent kernel/closure/restore pass. Final evidence
must bind the eventual accepted source bytes and actual proof-value paths.

If all gates pass, this work closes one necessary manuscript integration.
It does not prove the remaining Maass component, construct the actual
uniform H classical instance, discharge the other original ClassicalInputs
fields, prove Above signed tail, or close F041/F043/hUpper/S1. New complete
original F roots, S1 roots and numerical coverage are all zero.

## Frozen source anchor

Repository `UyNewNas/chen-imbalanced-semiprimes`, commit
`b09e5791235ea2249ebc100db9d728251b276efa`,
`paper/release-20261106/en/analytic-appendix.tex`, original CRLF Git blob
`7cf3bbb16cd8924565eb439e474e0674f04631da`, SHA256
`e2d46ac61f2ae2add02a9c432bc4defec3fd3449230e586d5445a44da01d1548`.
The exact source anchors are `ana:packet-coefficient`,
`ana:regular-norm`, and the classical appendix's original dilation
identity, coefficient Frobenius subpower bound, Cauchy comparison and
holomorphic/continuous theta=0 branches. Only their necessary application
and same-measure combination are within this increment.

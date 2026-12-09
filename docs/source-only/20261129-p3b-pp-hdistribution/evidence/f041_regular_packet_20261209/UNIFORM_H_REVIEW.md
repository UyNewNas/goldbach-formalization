# B / canonical H packet uniform constant: bounded reuse review

Date: 2026-12-09 (Asia/Shanghai). Parent-verified current HEAD:
`235fefcc2d50d7fd536f92e18cf7e179d010798d`, production entries 905.
Active scope: original shared F041/F043 route, S1 b=3/4, S2 frozen.
This is a read-only source review: four Lean modules, plus the original
frozen manuscript passage and existing application reviews. No Lean edit,
compile, restoration, registry change, or new external theorem is made.

## Selection decision

**Admissible as part of one necessary canonical-H/M integration, not as a
standalone new analytic project.** The exact divisor absorption supplier is
already proved, and the finite full-basis H cutoff energy comparison is
already accepted. Their scalar combination can remove the H target-energy
premise from an application of the existing `regularPacket_of_discrete`,
provided that application binds `H`, its weight, and both rows literally to
the accepted `HolomorphicIndex`, `holomorphicWeight`, and `holomorphicRow`.

The necessary remaining inference is the positive-measure addition of the
original Maass and now-proved canonical H bounds, followed by the existing
continuous assembly. A separate public divisor-payment wrapper without
that actual consumer would duplicate already-paid work. A wrapper which
continues assuming the entire M+H discrete target would make no progress.

This step **does not instantiate the actual H classical inputs**. The global
oldspace coefficient bound, actual normalized dilations, orthogonality and
span, Fourier expansion, cardinalities, and raw ABL applicability stay
explicit. It also does not prove the remaining Maass packet bound. It
cannot honestly be labeled full S03, full H classical applicability,
F041, F043, hUpper, or S1 closure.

## Exact accepted H supplier

`F041Drappeau20261203.holomorphic_packet_integral_le` fixes a nonnegative
`Xi`, positive level `N`, and the actual `Forms N (j+1)` at each weight.
It takes the following original low-level data for every weight:

- actual oldspace submodules and their orthonormal bases;
- orthogonality and spanning of the concatenated basis in the full Forms;
- norm-one dilations, the exact expansion, and `norm xi <= Xi`;
- both oldspace-basis and dilation cardinalities bounded by `d(N)`;
- for the fixed coprime positive A, raw multipliers bounded by `d(A)`;
- the raw cusp-one ABL coefficient identity at every positive n coprime A.

For arbitrary finite J, same coefficients b, original sign s=+1 or -1,
original cutoff `abs(k-1)<=V`, and original H measure `1/(2*pi)`, it proves

    E_H(A) <= Xi^2 * d(N)^3 * d(A)^2 * E_H(1).

There is no assumed H target-energy, row-matching, summability, or extra
integrability premise. The negative branch is proved zero. `V` need not
be >=1 in this supplier; the original consumer retains its V>=1 condition.
The H cutoff source also has the private, already-paid finite-support
integrability theorem `holomorphic_cut_integral`.

## Uniform absorption and correct quantifier order

**Final recommendation after the parent's source-boundary check:** use the
manuscript's explicit subpower coefficient bound, not a new absolute Xi
bound across all levels. The existing `PACKET_APPLICATIONS.md` section 3
claims that the ABL (3.3) coefficient estimate yields a global absolute Xi
after choosing epsilon_xi=1/8. The four-source review here does not
independently establish that external inference. The frozen manuscript
itself only needs the Frobenius norm to be bounded by a constant times
N^epsilon. The subpower route below avoids strengthening that raw input.

The existing public declaration is

```lean
ImbalancedChen.Part3.M001.divisor_pow_subpower
    (r : Nat) {epsilon : Real} (hepsilon : 0 < epsilon) :
  exists C : Real, 0 < C and forall n : Nat, 0 < n ->
    (n.divisors.card : Real)^r <= C * (n : Real)^epsilon
```

Fix **one global Cxi>=0**, a retained Maass constant CM>=0, and delta>0.
The raw coefficient hypothesis is

    norm xi(N,j,a,i,d) <= Cxi * (N : Real)^(delta/4).

The Frobenius-norm estimate in the frozen manuscript, with epsilon=delta/4,
implies this individual-entry estimate by its elementary finite norm
comparison. Its constant Cxi is chosen before any level, weight, actual
oldspace data, A, sign, V, J, or b. Actual existence/applicability of that
raw classical family remains explicit; this review supplies no instance.

Before all those data:

1. Invoke `divisor_pow_subpower 3` at epsilon=delta/2 to obtain positive C3
   for all N.
2. Invoke `divisor_pow_subpower 2 hdelta` to obtain positive C2 for all A.
3. Put `CH = Cxi^2*C3*C2` and `CD = max CM CH` in nonnegative reals.
4. Invoke the already accepted `regularPacket_of_discrete CD hdelta.le`
   once to obtain the final constant C, with CD<=C, before all data.

For each positive N instantiate the already accepted H cutoff theorem with
`Xi_N = Cxi * (N : Real)^(delta/4)`. The existing raw hCoeff is then exactly
its coefficient premise. For N,A>0, the ordinary `Real.mul_rpow`,
`Real.rpow_add`, and square/rpow identities give

    Xi_N^2 * d(N)^3 * d(A)^2
      <= Cxi^2 * N^(delta/2) * C3*N^(delta/2) * C2*A^delta
      = CH*(N*A)^delta.

Because A>=1, its original common packet factor satisfies
`1 <= A^(7/32)`. Thus

    E_H(A) <= CD*(N*A)^delta*A^(7/32)*E_H(1).

No extra factor depending on number of weights, oldspaces, J.card, interval
length, or b is introduced. Raising CH to CD uses nonnegativity of E_H(1),
which follows from the actual square-norm integrand and positive measure.

Do **not** choose a new arbitrary Cxi after N or j and then claim a uniform
C. The local Xi_N is allowed to depend on N through this specified subpower
formula, while Cxi and the final C are fixed globally. For arbitrary
level-dependent Xi with no specified subpower control, the desired
conclusion does not follow. This is the cheapest manuscript-valid
uniformization: only exponent allocation changes, and no accepted theorem
needs modification. A stronger absolute Xi route would be mathematically
valid if separately justified, but is not the recommended admission here.

The current H supplier has spare Hecke exponent, but using delta>0 matches
the original Maass branch and actual F041 choice. The Maass loss has already
used A^(7/32), so the full discrete route must not be generalized to delta=0.
The original continuous supplier supports delta>=0 for its own separate
reason; that does not pay d(N)^3 at delta=0.

## Original measure assembly and actual consumer

`regularDiscreteMeasure t` is definitionally the original Maass sum measure
plus the original H sum measure. Under the canonical H choice, the latter
is exactly `holomorphicMeasure N`. There is no free measure-identification
hypothesis to add. The norms retain the same `signedRow`, `dephase`,
spectral cutoff, and b on both sides.

Use the already accepted private
`regularPacket_memLp_of_sieve` on A and 1 to obtain integrable square norms
for the full regular measure. Restrict/deduce integrability for the two
positive discrete components. Then `Measure.restrict_add` and
`integral_add_measure` combine their inequalities with the common CD loss.
The proof must really construct the old `hDiscrete` argument and pass it
to `regularPacket_of_discrete`; retaining it as a premise defeats the goal.

The retained Maass-only estimate is the still-unpaid component of the
original discrete input. It must be labeled explicitly and not hidden
inside a newly named complete classical input or claimed as newly proved.
The prior continuous estimate, positive-measure setup, and singleton-sieve
integrability are already paid and should be reused without rebuilding.

The desired audited value path is

    original raw H facts -> holomorphic_packet_integral_le
      -> actual M+H measure addition
      -> regularPacket_of_discrete
      -> original ClassicalInputs.regularPacket
      -> original f041RestrictedMedium_of_classical_spectral_inputs.

A private original-F041 application must bind the same canonical H family
for trace/test/sieve/remaining fields as well. These original fields remain
explicit as appropriate; a successful application cannot make their
actual validity automatic. The type/value audit must show the new H proof
on an actual value-only path, not merely its occurrence in a type or an
unused `have`.

## Frozen manuscript justification

Exact frozen source: repository `UyNewNas/chen-imbalanced-semiprimes`,
commit `b09e5791235ea2249ebc100db9d728251b276efa`,
`paper/release-20261106/en/analytic-appendix.tex`, Git blob
`7cf3bbb16cd8924565eb439e474e0674f04631da`, original CRLF bytes SHA256
`e2d46ac61f2ae2add02a9c432bc4defec3fd3449230e586d5445a44da01d1548`.

`ana:packet-coefficient` fixes the same coefficient and dephase after
removing the multiplier. Appendix lines 964-979 give the raw oldform
identity, explain cancellation of the cusp phase, finite packet Cauchy,
divisor absorption, and the holomorphic/continuous theta=0 branches.
Lines 984 onward define the actual positive regular norm and its three
weights. The existing `PACKET_APPLICATIONS.md` sections 3-4 record the
explicit sufficient fixed-level `Xi^2*d(N)^3*d(A)^2` bound. Its stronger
absolute Xi claim is not needed for the recommended subpower application.
The current task should formalize only the remaining same-measure
integration implied by those passages, not the ABL theorem body.

## Four-source budget and byte identities

| Module | Git blob | SHA256 |
|---|---|---|
| Part3ActualHolomorphicPacketMeasure | 61e87ad47a5bee5bafbca628df41197dbe5d392c | c16ef5e8332a0c94ea836983d828cdcf65b774df38337939236f3b4f96214882 |
| Part3ActualHolomorphicPacketAssembly | bd4532ed90beee5b1bd1cf692fcbcf8adb04273f | ae55c73ea5754c5313de3ab9310bdae5cdb5c9c05bd00cdf7ac11ee4b684e4c7 |
| P3BM001ResidueSubpower | 86d461b20b3b40010f98dbddbae6ff3dcceafec1 | f00e97ecc342967939b6fe75b0b6f9d024ef9310c0de2ba5b5e10af2bb0b0271 |
| P3BM001ActualContinuousPacket | 0755680b8de97df99b65d2ad2ca58ecff4079dce | 3ae6b0ba0459e11697cdf0fe311bff0a383d1dc5ab51d8e8c2c7ac0ccc331edb |

All identities above were recomputed from the existing local accepted or
pinned copies. No general repository absence claim is made.

## Suggested terminal delta for an eventual accepted implementation

Before: canonical H cutoff and continuous packet are paid separately;
original consumer still receives the combined M+H target-energy estimate.
After: original consumer receives only the explicitly retained Maass part
and original raw actual-H classical facts; canonical H norm, divisor
absorption, and positive-measure addition are computed and consumed.
Necessary inference: one integration. New classical instances: zero.
Full original F/S1 roots: zero. Finite numerical coverage: zero.
Original eight-field contract/registry: unchanged. S2: unchanged.

This review itself establishes no new compiled theorem or kernel result.

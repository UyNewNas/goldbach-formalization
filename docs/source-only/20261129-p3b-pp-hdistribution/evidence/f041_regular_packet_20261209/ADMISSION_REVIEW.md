# B / regular packet assembly: independent admission review

Date: 2026-12-09 (Asia/Shanghai).
Baseline supplied and verified by parent:
`235fefcc2d50d7fd536f92e18cf7e179d010798d`.

**Verdict: SOURCE_REVIEW_PASS, subject to the separate strict compilation,
independent kernel, declaration-closure, value-consumption, source/object,
and restore gates.** No mathematical or manuscript-scope blocker was found
in the two candidate Lean files and their ADMISSION.md. This is not a
compiler verdict or an actual classical-input instance proof.

## Reviewed candidate identities

| File | Bytes | SHA256 | Git blob |
|---|---:|---|---|
| src/ImbalancedChen/Part3ActualRegularPacketAssembly.lean | 10930 | 74f7b440e461f5355565d4dafcc4312865e348204fe09ec6cdc5c3bb6319d271 | 4e994cb809303722497211e2e96285bdad43c382 |
| src/RegularPacketApplicationCheck.lean | 11941 | f528f26dd57e942c052f7dd263bc648d738a9e07373dbd649e473a30f82afb2a | a7257007b2f48dec3fafb37b98d3a51a03e2783f |
| ADMISSION.md | 3090 | 56d52895891b7e00ffa5553139ea9c0d0cc4ad25ad9d9dd34f9d33a3b32ba847 | 7f79873bab28f5556e1e816e79a49e4d8aeabc4b |

These identities bind this review to the inspected candidate. If proof
repair changes either source, final release metadata must bind the actual
compiled bytes, and substantive changes require review of the delta.

## 1. Exact new inference and manuscript boundary

The existing canonical H cutoff comparison and actual continuous packet
comparison were already proved. The new public theorem
`F041Drappeau20261203.regularPacket_of_maass` adds only the necessary
same-positive-measure M+H combination, with a uniform constant, and feeds
it into the existing `regularPacket_of_discrete`.

This is the finite packet operation and regular positive norm of the
frozen manuscript (`ana:packet-coefficient`, `ana:regular-norm`, and the
classical appendix's raw oldform identity and Cauchy/divisor discussion).
It does not formalize the external ABL, Deligne, Kim-Sarnak, full Maass
spectral decomposition, or native full trace theorem bodies.

The raw H facts concern actual `Forms N (j+1)`, its full Petersson basis,
oldspace submodules, normalized dilations, the exact expansion, cardinality
bounds, original `sieveCoeff`, and the cusp-one ABL coefficient identity.
There is no arbitrary replacement row bank or unconnected Hilbert-space
model in the new public theorem.

## 2. Subpower allocation is correct and does not require absolute Xi

The public theorem fixes `Xi0 CM : Real>=0` and `delta>0`, and then returns
one C before introducing N, its raw classical data, A, J, b, t, RM, V, and s.
The coefficient hypothesis is exactly

    norm xi <= Xi0 * N^(delta/4).

The private `holomorphic_packet_subpower` obtains the existing divisor
bounds at exponents delta/2 (third divisor power in N) and delta (second
divisor power in A). Its elementary scalar calculation is

    (Xi0*N^(delta/4))^2*d(N)^3*d(A)^2
      <= Xi0^2*D3*D2*(N*A)^delta.

The two Xi_N powers contribute delta/2 in N, and the N divisor bound
contributes the other delta/2. A receives delta once. N,A>0 justify the
real-power identities. No exponent is charged twice or silently discarded.

The theorem then sets `CD=max CM CH`, calls old
`regularPacket_of_discrete CD hdelta.le`, and obtains the final C before
introducing any level or packet. In particular no N-dependent constant is
mistaken for a uniform one. The additional original common factor
`A^(7/32)` is introduced only using A>=1 and its nonnegative exponent.

The private F041 application uses the original strictly positive delta
choice and explicitly retains the global raw coefficient bound at
delta/4. It does not assert that the external source has already supplied
such an actual-family instance. No global absolute Xi bound is required.

## 3. Original signs, carriers, coefficients, weights and measures

The source preserves the same arbitrary finite J, same complex b on both
sides, positivity and coprimality of its frequencies, A>0 and A.Coprime N,
and the complete two-sign condition s=1 or s=-1. It adds no interval-length,
support-cardinality, squarefree, or packet-count condition.

The exact canonical H family is fixed to `HolomorphicIndex`,
`holomorphicWeight`, and `holomorphicRow`. The signed row, original dephase,
and cutoff `abs(regularHeight)<=V` are reused. The original H theorem
already proves the negative-sign zero branch and the complete positive
weight/basis sum, so the new proof makes no truncation or summability
substitution.

The Maass component retains its original `1/cosh(pi*t)` atomic weight.
`holomorphicMeasure N` is the original `1/(2*pi)` H atomic component.
`regularDiscreteMeasure t` is definitionally their sum. The old continuous
supplier retains the original complete cusp family and dt/pi measure.

The private `discrete_packet_integral_combine` obtains integrability of
both atomic pieces from the full regular measure, using restriction and
addition of positive measures. It applies `integral_add_measure` to both
packet energies and `add_le_add` to the two estimates. This avoids treating
an undefined Bochner integral as an energy estimate.

In the public theorem, the necessary full-measure integrability is itself
derived through the accepted `regularPacket_memLp_of_sieve` at A and 1,
using only the original regularSieve MemLp clause. There is no added free
integrability hypothesis in the public statement.

## 4. Premise reduction is genuine, with retained gaps explicit

The only relative target-energy assumption in the public theorem is the
still-open original Maass atomic component. Neither the H relative bound
nor the combined M+H relative bound is an input. The code actually calls
`holomorphic_packet_integral_le`, absorbs its coefficient loss, combines
its result with the Maass component, and passes the derived combined bound
to the old public continuous assembly.

The raw H input families are geometric decomposition, normalized vectors,
expansion coefficients and their bound, cardinalities, Hecke multiplier
bound, and Fourier coefficient equality. These are explicitly retained
original applicability facts; none is a renamed H or combined energy
estimate. ABL validity or a full H classical input instance is not proved
by accepting them as parameters.

Maass applicability, actual uniform H classical facts, the other original
classical fields, native trace equality, Above signed tail, and hUpper
remain open. ADMISSION.md accurately preserves these boundaries and
reports full F041/F043/hUpper/S1 and numerical coverage increments as zero.

## 5. Actual original consumer is present in the proof body

`checked_f041_from_maass_and_original_holomorphic_bounds` constructs the
existing `ClassicalInputs` with the same canonical H choice throughout.
It does not receive a full `ClassicalInputs` or the combined discrete bound
as a premise. Its `regularPacket` field is filled by the actual
`regularPacket_of_maass` result at each original level/packet.

The other original proof fields remain:

- trace, derived by existing `sourceTrace_of_classical_bounds` from the
  original test/sieve content and explicit original trace equality;
- test and regularSieve;
- gap, exceptionalPacket, exceptionalFixed, exceptionalAverage.

Together with the derived regularPacket, these are the original eight
proof fields. The existing original constant fields are supplied without
introducing a replacement contract. The proof finally calls the unchanged
`f041RestrictedMedium_of_classical_spectral_inputs` on that constructed
value. At source level, the new H and old continuous paths are used in the
actual field construction, rather than in unused `have` declarations.

The independent declaration audit must still confirm their actual
value-only reachability after elaboration. Source inspection alone cannot
replace that gate. This application intentionally reuses the previously
accepted general trace-convergence supplier and does not recount the
earlier canonical H trace-sum result as new work.

## 6. Registry, restrictions and required release evidence

The two candidate modules import the existing contract and never redefine
or mutate it. The reviewed patch scope contains no external registry edit.
The parent must still verify the exact original registry blob and the
unchanged existing production entries in its final Git tree.

A token scan of the two Lean candidates found no `axiom`, `sorry`, `admit`,
`native_decide`, or `unsafe`. This is a source restriction check, not a
transitive axiom audit. No compiler, independent kernel, or restoration
was run by this reviewer.

Acceptance remains conditional on exact-byte strict builds, two target
leanchecker passes, full type/value closure and allowed axioms only,
unresolved-zero result, actual original-F041 value paths through both H
and continuous suppliers, pinned source/object bindings, four genuine new
objects, and a fresh-directory restore. Historical accepted objects should
be reused; no wider proof or cache project is justified by this inference.

## Terminal delta classification

Expected necessary progress if all independent gates pass: one manuscript
integration, replacing the full M+H target-energy input by its remaining
Maass component plus original raw canonical-H applicability.

Actual H classical instance closed: no. Maass packet proved: no.
Full S03 unconditional closure: no. New original F or S1 roots: zero.
New finite numerical coverage: zero. S2 scope: unchanged.

## Final production source binding after strict-build repair

The production source was rechecked at 10,958 bytes, SHA256
`e128aabcab842200490052b1538ab1da4995b28772480c29c5a69f4ebbf88387`,
Git blob `5d6df7c7a096f716bbd5baa3ef76b2de1467d822`.
The parent reports this exact production source passed its strict build.
This reviewer did not rerun that build.

The delta from the historical reviewed candidate is verified exactly:
15 public forall proof-binder labels received an underscore prefix, and
the final `simpa only` gained `z, PNat.val` for the definitionally equal
positive-natural level. Reversing only those two edit classes in memory
reproduced the historical candidate SHA256
`74f7b440e461f5355565d4dafcc4312865e348204fe09ec6cdc5c3bb6319d271`.
There is no further textual delta. The mathematical statement, constants,
hypotheses, signs, measures and inference reviewed above are unchanged.

The source verdict therefore applies to this final production identity.
The private application still has a separate elaboration/instance repair
under investigation at this review point. This addendum makes no claim
that the private application compiled, that either target passed an
independent kernel, or that a completed value-path audit exists.

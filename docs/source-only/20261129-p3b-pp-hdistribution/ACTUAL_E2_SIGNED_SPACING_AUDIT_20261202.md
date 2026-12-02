# Main line B: actual E2 prefix signed-spacing audit

Accepted on 2026-12-02 at 09:25:29 Asia/Shanghai.

## Accepted result and boundary

This checkpoint proves the exact signed-spacing rewrite of the original
anchored bare prefixes used in the actual E2 reduction. It cancels `q*d`
inside the original reciprocal character and proves a finite bijection
between the gated physical q sum and its signed, nonzero spacing sum.
The recovered q stays in the same prefix and retains the original clean
gate and its exact integer equation.

The three public declarations listed below have passed strict compilation,
transitive axiom audits, and independent replay of their target module.
The complete locked-formula closure count increases by **0**. This is a
finite identity consumed by the actual source quantity; it is not an E2
spectral saving, the complete first Cauchy inequality, or closure of
M001/F041, actual same-rho PP distribution, or unconditional `hUpper`.

## Source lock

- Repository: `UyNewNas/goldbach-formalization`.
- Branch: `codex/line-b-m001-actual-s1-20261201`.
- Base commit: `1692f13921944dd7f0fbd36eb1e3a617c2d11054`.
- Modified Lean module: [P3BM001ActualSquareE2Rectangles.lean](ImbalancedChen/P3BM001ActualSquareE2Rectangles.lean).
- Accepted source SHA-256: `473ea255db9e042408e8e90011f12d3c47a7f30625fdcec105550ce3070eedcd`.
- Accepted source Git blob: `3a9cb0c02f9018003032c2b395b6d7729999fa6b`.
- Manuscript repository: `UyNewNas/chen-imbalanced-semiprimes`.
- Frozen manuscript commit: `a988cba584d803ae2856a0de50efb582f4f3dd6a`.
- Frozen path: `paper/release-20261106/en/analytic-appendix.tex`.
- Frozen Git blob: `7cf3bbb16cd8924565eb439e474e0674f04631da`.

The source passage is the opening of “The first Cauchy inequality”,
including `ana:f-phase`: the spacing is signed and nonzero, is bounded by
`2*U/(d*q0)`, and the recovered q is required to be integral and in the
original interval. The local frozen copy is
[analytic-appendix.tex](evidence/exact_product_payment_20261201/frozen/analytic-appendix.tex).
For an anchored actual prefix the interval endpoint is its particular
`y qPosition`, not the upper endpoint of the entire cell.

## Public declarations

All names are in `ImbalancedChen.Part3.M001`.

| Declaration | Exact result |
|---|---|
| `actualE3Spacing_reciprocalAt_of_cleanGate` | Cancels `q*d` in the original reciprocal character using invertibility derived from the original clean gate. |
| `actualSquareE3_prefix_q_reindex_signedSpacing` | Reindexes one actual anchored q-line by signed nonzero f, keeping the original coefficient, recovered-q interval, integer equation, and gate. |
| `actualSquareE3_prefix_eq_signedSpacing` | Applies the q-line identity to the complete actual bare prefix at the original E2 cutoff and logarithmic separation. |

There are also two private finite-combinatorial helpers. One splits the q
coordinate out of the original rectangle. The other supplies a finite
gated q-to-f bijection. Its hypotheses are discharged by the actual
geometric and coefficient consumer; they do not introduce an analytic
estimate as a premise.

## Exact mathematics preserved

For each fixed actual `(r,s,n1,h,n2)`, write

```text
f  = actualE3Spacing q d n1 n2
F  = floor_nat (2*U / (q0*d))
qf = natAbs (n1-n2) / (d*natAbs f).
```

The target sum ranges over the integer interval `[-F,F]` with zero removed.
Every summand is guarded by all three conditions:

```text
qf is in Icc (lo qPosition) (y qPosition)
((qf*d : Nat) : Int)*f = (n1 : Int)-n2
E3Finite.cleanGate d residue H T qf r s n1 n2 h.
```

The second condition is an exact integer identity. In conjunction with
the nonzero spacing and positive physical q and d, it prevents natural
division from admitting a spurious truncated inverse. Negative spacing
is retained: taking `natAbs` to recover the natural q does not discard
the signed integer relation or the signed character argument.

The phase equality is

```text
reciprocalAt (n1*s) (n2*q*d*r) (residue*h*(n1-n2))
  = reciprocalAt (n1*s) (n2*r) (residue*h*f).
```

Both required units modulo `n1*s` follow from the original clean-gate
coprimality conditions. The proof applies the existing modular inverse
cancellation lemma and then the original `ZMod.stdAddChar`. The modulus,
residue, signed frequency, and signed spacing are unchanged.

The coefficient after this rewrite is still

```text
(actualSquareE3BoxCoefficient a d (Function.update v qPosition qf) n2
  / ((qf*r*s : Nat) : Complex))
  * reciprocalAt (n1*s) (n2*r) (residue*h*f).
```

In particular, q is cancelled only in the reciprocal character. The
original denominator `qf*r*s`, both Lambda factors, alpha/conjugate
factors, carrier masks, n2 carrier, and all clean conditions survive.

The full-prefix theorem fixes the original parameters:

```text
H = actualSquareE2Cutoff a j k
T = a.U / (Real.log a.scale)^sep.
```

It derives `0 < T` from the original `MediumAdmissible` bounds; it does
not add non-diagonality as a fresh assumption. This positivity and the
original separation gate imply `n1 != n2`. The common F depends on the
atom, d, and q cell, and is independent of the prefix endpoint, outer
coordinates, and n2.

To split the rectangle, the outer v has its q coordinate fixed at
`lo qPosition`. The maps

```text
x      -> (Function.update x qPosition (lo qPosition), x qPosition)
(v,q)  -> Function.update v qPosition q
```

are proved inverse on the relevant finite domains. There is no extra
q-coordinate multiplicity. The left-hand side of the public full-prefix
theorem is precisely the original prefix occurring inside
`actualSquareE3BarePrefixMax`; it is not a replacement model sum.

## Reuse and review

The implementation reuses the existing project declarations
`actualE3Spacing_zmod_inverse_cancel`,
`actualE3Spacing_nonzero_recover_q_of_modEq`,
`actualE3Spacing_mul_of_modEq`, and
`actualE3Spacing_abs_bounds_of_modEq`, together with the existing actual
cell bounds and `e1FactorCarrier_bounds`. Finite transport uses Mathlib's
`Finset.sum_bij'`, `sum_product`, `sum_filter`, and `sum_comm`.

Independent mathematical review checked the rectangle multiplicity,
signed q/f inverse, prefix endpoint, coefficient and gate retention,
common spacing cap, and original H/T specialization. It found no required
correction to the accepted source. This review is supplementary to the
recorded compiler and kernel evidence.

## Verification evidence

Evidence directory:
[actual_e2_signed_spacing_20261202](evidence/actual_e2_signed_spacing_20261202/).

| Check | Observed result and scope |
|---|---|
| Final compiler task | `job_63b0b9ec580148d2831067e2812e4aa7`, exit 0, `FINAL_PASS`, 35.402532 seconds. |
| Project source closure | 57 modules; final attempt freshly compiled the modified module and reused 56 modules after source/object hash checks. |
| Strict target compilation | Passed with `-DwarningAsError=true`. |
| Transitive axiom audit | All three public declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. |
| Independent kernel replay | `leanchecker` passed for the one target module in the recorded import environment. |
| Lake environment check | Explicit isolated `LEAN_PATH` after `lake env`; target source passed strict Lean compilation. |
| Forbidden-token screen | Passed on the 57 comment-stripped project sources; supplemented by the three transitive axiom audits. |
| External dependency evidence | 203 registered goldbach-source objects; 0 new external source builds in this round; 37 objects came from prior isolated builds. |
| Object fingerprint snapshot | 997 object/sidecar path-hash entries; aliases can identify the same physical file. |

This is not a claim that all Mathlib or all external dependencies were
freshly rebuilt, that all dependency modules were independently replayed,
or that a full repository `lake build` was performed. The project closure
and imported cached objects were fingerprinted; the independent replay
scope is the target module. The prior owned workspace already contained
verified dependencies, and the signed-spacing dependency was compiled
during the first attempt of this round.

The shared goldbach Git checkout has a broken alternates pointer. An
owned object store and `GIT_ALTERNATE_OBJECT_DIRECTORIES` resolved exact
source lookups without modifying that shared checkout. The isolated
overlay was explicitly set after `lake env` because its default path
would prepend an incomplete cache. The accepted command has the form:

```text
lake env env LEAN_PATH=<recorded isolated overlay and package path> \
  lean -j2 -M16000 -DwarningAsError=true <target source>
```

Toolchain and dependency identities:

| Item | Identity |
|---|---|
| Lean | `4.33.0-rc1`, commit `62eed1db4d67327ec8120be05f1a1b0847d74561` |
| Mathlib pin | `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1` |
| Goldbach dependency pin | `09b97db5764ade1246bfb77206baa1b124760958` |
| Final verifier SHA-256 | `0f8d6e2e82e388ac715e85ee4df0c7e74045ab228bc9cbb580e089062fa5bfeb` |
| Final input SHA-256 | `85e3eff4808c2b026c5481e606f3133c82b849be4511fbb1a9fab7c2220cd3d6` |
| Verification bundle SHA-256 | `432716bc2efa284e736b3839d15bd2141a1de7020c458af8ba81e572c53a7532` |

The [verification bundle](evidence/actual_e2_signed_spacing_20261202/verification-bundle.tar.gz)
contains the exact per-attempt scripts and inputs, compiler/axiom/kernel/
Lake logs, command receipts, dependency pins, and object fingerprints.
[Task history](evidence/actual_e2_signed_spacing_20261202/task-history.json)
and the [lossless compiler output archive](evidence/actual_e2_signed_spacing_20261202/compiler-task-history.tar.gz)
retain all three attempts. The first two failed on elaboration details
and an explicit existing-supplier import; neither is counted as accepted.
The accepted source hash above belongs only to the third, successful run.

The [verification summary](evidence/actual_e2_signed_spacing_20261202/verification-summary.json),
[axiom output](evidence/actual_e2_signed_spacing_20261202/axioms.log), and
[source manifest and screen](evidence/actual_e2_signed_spacing_20261202/source-manifest-and-screen.json)
are also available separately.

## Remaining mathematics and calibrated B status

The actual E2 term still occurs on the right-hand side of the accepted
Cauchy consumer. Its saving requires the actual Lambda expansions,
product-endpoint separation, cross-coprime partition/polarization, the
positive-square Cauchy steps through W2/W3/W4, and a genuine uniform
spectral estimate with the subsequent block sum. Conditions may be
removed only at the manuscript's positivity-justified stages.
`Part3SpectralReturn25` supplies scalar cost comparisons, not this actual
bare-prefix estimate.

The prior actual E1 saving and its original Cauchy consumer remain
accepted at the base commit; see
[ACTUAL_RETAINED_E1_PROOF_AUDIT_20261202.md](ACTUAL_RETAINED_E1_PROOF_AUDIT_20261202.md).
The current B terminal still explicitly requires its actual `hDensity`
and retained `hModes` hypotheses for the same attached coefficient and
policy. This statement does not classify the separate global state of
line A.

| 任务 | 状态 |
|---|---|
| P3.1 / P3.4: analytic suppliers used by B | Reciprocal/Poisson, rectangular Abel, signed-spacing arithmetic, and scalar spectral-cost comparisons are available; the uniform actual bare-prefix spectral bound remains open. |
| P3.5 / M001: actual finite E1 | Previously accepted: power saving and its original Cauchy consumer. |
| P3.5 / M001: actual E2 finite reindexing | Accepted this round: clean-gate phase cancellation, q-line bijection, and full actual anchored-prefix identity. |
| P3.5 / M001: full restricted-medium estimate | Open: the actual E2 spectral estimate and block summation remain. |
| P3.6: actual PP with the same rho | Local suppliers exist for occupied no-medium modes, actual medium atom reindexing, actual HB box SW, and the row-4 W licence; full medium supply, other required physical licences, and same-rho assembly remain open. |
| P4B.4: original physical upper-bound consumer | Conditional consumers and wall budgets exist; the actual smooth PP estimate and same-policy/same-coefficient density input still need to be connected. |
| hUpper | Conditional terminal only; no unconditional closure. |

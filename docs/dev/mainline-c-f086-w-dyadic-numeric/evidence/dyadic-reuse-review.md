# C15 dyadic reuse review

Status: source review only. No Lean compilation, remote compiler call, Git operation, or edit of an accepted proof was performed in this review.

Baseline: C14 commit `3ef1bcc85c9b992a0b1f55ec996582b036de7100`.

## Admission decision

**INTEGRATE_OR_REUSE / MINIMAL_ADAPTER.** The exact C13 finite dyadic bank can inherit the exact C14 whole-atom numeric gates. The needed new bridge is only a local fact

```lean
1 ≤ Q → k ∈ UniqueHalfOpenDyadicFactors.indices Q →
  UniqueHalfOpenDyadicFactors.length k ≤ Q
```

followed by the already accepted `UniqueHalfOpenDyadicFactors.numeric_downward`. This bridge requires no nonzero coefficient, no inhabited block, no additional original-W caller hypothesis, and no change of dyadic partition or numerical reserve. C14 already returns `1 ≤ abc.1`, `1 ≤ abc.2.1`, and `1 ≤ abc.2.2` at every relevant actual outer cell on its chosen mesh.

The review itself earns no compiled closure credit. The parent may admit the bounded implementation and compile the resulting new actual consumer. The report does not certify a new Lean theorem.

## Exact existing APIs

The accepted C13 supplier is `work13/supplier/src/ImbalancedChen/P5UniqueHalfOpenDyadicFactors.lean`, namespace `ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors`.

```lean
def length (k : ℕ) : ℝ := ((2 ^ k : ℕ) : ℝ)

def indices (Q : ℝ) : Finset ℕ :=
  Finset.range (Nat.log2 (Nat.floor Q) + 1)

theorem active_length_le {f : ℕ → ℝ} {Q : ℝ} {k n : ℕ}
    (h : piece f k n ≠ 0) (hQ : (n : ℝ) ≤ Q) :
    length k ≤ Q

theorem length_one_le (k : ℕ) : 1 ≤ length k

theorem numeric_downward {N : ℕ} {x U A B C a b c s : ℝ}
    (hU : 0 ≤ U) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (haA : a ≤ A) (hbB : b ≤ B) (hcC : c ≤ C)
    (hg : NumericGates N x U A B C s) :
    NumericGates N x U a b c s
```

`active_length_le` is useful when the information available is a nonzero coefficient at an actual integer. It is not the minimal route once `k ∈ indices Q` and `1 ≤ Q` are available. Passing index membership to it would not typecheck: index membership does not assert that any coefficient in that block is nonzero.

No theorem with the required index-only endpoint conclusion was found in the bounded local source search through `work11`–`work14`. The exact Mathlib bridge needed for it is already used in the accepted supplier's `active_index_bound`:

```lean
(Nat.le_log2 hfpos).mpr hpower
```

with `hfpos : Nat.floor Q ≠ 0` and `hpower : 2 ^ k ≤ Nat.floor Q`. Its reverse direction supplies the missing bound directly. `Nat.le_floor` is already used in the supplier; `Nat.floor_le` is already used in the accepted C11 physical support proof. Thus this is a few-line adapter using already consumed APIs, not new dyadic mathematics.

## Exact candidate for the local bridge

The following candidate is **uncompiled**. It is intended to be private in the new actual consumer module, after opening `UniqueHalfOpenDyadicFactors`; old supplier code need not be edited.

```lean
private theorem dyadic_length_le_of_mem_indices
    {Q : ℝ} (hQ : 1 ≤ Q) {k : ℕ} (hk : k ∈ indices Q) :
    length k ≤ Q := by
  have hf : 1 ≤ Nat.floor Q := Nat.le_floor hQ
  have hfpos : Nat.floor Q ≠ 0 := by omega
  have hk' : k ≤ Nat.log2 (Nat.floor Q) :=
    Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hp : 2 ^ k ≤ Nat.floor Q := (Nat.le_log2 hfpos).mp hk'
  have hl : length k ≤ (Nat.floor Q : ℝ) := by
    dsimp only [length]
    exact_mod_cast hp
  exact hl.trans (Nat.floor_le (zero_le_one.trans hQ))
```

The mathematical argument is exactly

\[
k\in\{0,\ldots,\lfloor\log_2\lfloor Q\rfloor\rfloor\}
\Longrightarrow 2^k\le\lfloor Q\rfloor\le Q.
\]

The hypothesis `1 ≤ Q` is substantive for this definition of the finite bank: at `Q = 0`, `indices Q` still contains `0`, while `length 0 = 1`. C14 supplies the needed hypothesis for every actual endpoint, so the candidate does not add a caller premise. Empty coefficient pieces remain allowed and require no case split.

## Reusing the four gates

Once `h1 : 1 ≤ abc.1`, `h2 : 1 ≤ abc.2.1`, `h3 : 1 ≤ abc.2.2`, and `hg : NumericGates N x U abc.1 abc.2.1 abc.2.2 s` have been obtained from C14, the bounded extension is

```lean
∀ k1 ∈ indices abc.1,
  ∀ k2 ∈ indices abc.2.1,
    ∀ k3 ∈ indices abc.2.2,
      NumericGates N x U (length k1) (length k2) (length k3) s
```

with an uncompiled proof body of the following form:

```lean
intro k1 hk1 k2 hk2 k3 hk3
exact numeric_downward hU
  (zero_le_one.trans (length_one_le k1))
  (zero_le_one.trans (length_one_le k2))
  (zero_le_one.trans (length_one_le k3))
  (dyadic_length_le_of_mem_indices h1 hk1)
  (dyadic_length_le_of_mem_indices h2 hk2)
  (dyadic_length_le_of_mem_indices h3 hk3)
  hg
```

Here `hU : 0 ≤ U` is derived from the original C14 lower U window. Given C14's `hx : 1 < x` and `hUlo : x ^ (2 * zeta n eta) ≤ U`, one can use

```lean
have hU : 0 ≤ U :=
  (Real.rpow_nonneg (zero_le_one.trans hx.le) _).trans hUlo
```

The accepted `numeric_downward` already proves each strict inequality by a weak monotonicity bound followed by `trans_lt` against the strict old gate. Do not reproduce this proof in C15. The exact original `NumericGates` is

```lean
a < U * x ^ (-s) ∧
U ^ 2 * b * c ^ 2 < x ^ (1 - 8 * s) ∧
(N : ℝ) ^ (7 / 32 : ℝ) * U * a * b ^ 5 * c ^ 2 <
  x ^ (2 - 15 * s) ∧
U ^ (23 / 16 : ℝ) * a * b ^ (73 / 16 : ℝ) * c ^ (39 / 16 : ℝ) <
  x ^ (2 - 15 * s)
```

All four strict signs and all exponents survive unchanged. The quantities supplied to the gates are the lower dyadic lengths `2^k`; the enclosing `factorCarrier (length k)` does not justify changing the gate input to `2 * length k`.

## Exact actual C14 provider

`OriginalWMeshNumericGates.exists_actual_outerSigma_all_rank_mesh_W_with_numeric_gates` returns one mesh and its original all-rank mesh budget. Its eventual numeric branch uses the original `c, C, kappa, kappa0, N, x, U` windows, native selected W cell, a single query

```lean
A := U1011OriginalFifteenMediumNumericGates.innerQuery x U
  (U1011OriginalFifteenMediumNumericGates.zeta n eta)
```

and the original `aP`, `bP`, width, separation, endpoint padding, rank, and `outerCells` constraints. At each such actual outer cell it returns

```lean
let abc := OriginalWWholeAtomMediumGates.betaEndpointFactors
  N (gridBox n j) eta bP v A (nu * epsilon)
1 ≤ abc.1 ∧ 1 ≤ abc.2.1 ∧ 1 ≤ abc.2.2 ∧
  NumericGates N x U abc.1 abc.2.1 abc.2.2
    (U1011OriginalFifteenMediumNumericGates.sigma n eta)
```

The beta exponent is **`nu * epsilon`**. The mesh scale `nu * epsilon ^ 2` and physical residual appear in their original distinct positions. Replacing beta inflation by either would be a scope/type error.

The smallest actual integration should consume this accepted public C14 theorem, reuse its mesh and numeric threshold, and add the all-bank conclusion at this exact `abc`. It need not repeat the C7 mesh choice, C6 fixed-rank assembly, C10 signed physical reconstruction, or C14 endpoint geometry. If preserving the full joint public result, forward the existing C14 physical-family branch and scalar bound unchanged.

## Genuine downstream consumer

C13's `OriginalWPhysicalDyadic.actual_W_atom_dyadic_reassembly` already concludes the exact full finite bank:

```lean
∑ k1 ∈ indices abc.1, ∑ k2 ∈ indices abc.2.1, ∑ k3 ∈ indices abc.2.2,
  ∑ a ∈ Part3.factorCarrier (length k1),
    ∑ b ∈ Part3.factorCarrier (length k2),
      ∑ q ∈ Part3.factorCarrier (length k3),
        scalar * piece gamma1 k1 a * piece gamma2 k2 b * piece rho3 k3 q *
          Fret (a * b * q)
```

It obtains original coefficient endpoint support from C11's `actual_W_atom_coefficient_support`. C12 separately supplies original target coprimality. Neither support nor coprimality needs to be re-proved or converted to existence of an active integer merely to transfer the numeric gates. The proposed all-bank gate is exactly indexed by the existing C13 sum, including zero pieces.

`Part3.MediumAtom.signedError` has the same three `factorCarrier` sums and modulus product, and `Part3.MediumAdmissible` contains the same four numerical inequalities. Its last real exponents are written as `1 + 2 * (7/32)`, `5 - 2 * (7/32)`, and `2 + 2 * (7/32)`, which are respectively `23/16`, `73/16`, and `39/16`. This identifies the true eventual numerical consumer; it does not close the other admissibility fields or the analytic estimate.

For C15's narrowly numerical adapter, use the existing actual C13 bank as the target and C14 as the witness source. Adding generic coefficient families, nonempty-block predicates, active-support filters, or extra universal partition frameworks would increase proof/API cost without helping this connection.

## Comparison of routes

| Route | Needed evidence | Additional cost | Decision |
| --- | --- | --- | --- |
| Existing `active_length_le` | A nonzero `piece f k n` and `(n : ℝ) ≤ Q` for each chosen block | Must split empty/nonempty pieces or filter the bank, unpack support, and thread actual coefficients | Correct for active blocks, unnecessary here |
| Index-only bound plus `numeric_downward` | C14's existing `1 ≤ Q`, literal C13 bank membership | One private few-line bridge; three uses; one old gate call | Admit as minimal adapter |
| Reprove log/dyadic partition or each monomial inequality | Much stronger duplicated infrastructure | Repeats accepted `half_open`, reconstruction, or monotonicity | Reject duplication |
| Immediately construct full `MediumAdmissible` / signed mean estimate | Missing alpha/beta/SW/analytic and uniformity inputs | Expands present numerical task and risks misreporting terminal progress | Outside this admission |

## Preservation and terminal boundary

The proposed extension preserves the original W branch, full original rank range, original physical identities and coefficients, the same mesh and eventual numerical threshold, beta exponent `nu * epsilon`, scalar sign/factorial factors, and `Fret (a * b * q)`. It changes neither the manuscript nor any accepted supplier.

No log-bank cardinality payment, squared-prime/collision payment, completion datum, uniform auxiliary SW, restricted medium signed-error estimate, or final original U10+U11 eventual mean estimate is proved by this numerical adapter. Full `MediumAdmissible` is also not a consequence of the four gates alone. The terminal `P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers` still requires the original `h1011` mean input.

## Read-source identities

The following SHA-256 values were checked locally during this review. They identify the reviewed source bytes; they do not constitute new build receipts.

| Source | SHA-256 |
| --- | --- |
| `work13/supplier/src/ImbalancedChen/P5UniqueHalfOpenDyadicFactors.lean` | `d28a24f92b0704a85313805ac89ab2368b207d9a7fec42f38cd10a531f3b6312` |
| `work13/src/ImbalancedChen/P5OriginalWPhysicalDyadic.lean` | `29a09c8282bdf251fbfc35ffdbf61689f01d47f1c87ca81fca91756011f89b19` |
| `work14/src/ImbalancedChen/P5OriginalWMeshNumericGates.lean` | `244a9bef2c3b0d52afc4e4171b55e97c9be89e08041f2351ea3eaa0cfa9cea25` |
| `work11/src/ImbalancedChen/P5OriginalWPhysicalSupport.lean` | `4cc23ce85017d7e9135ac70803276140316df21d08350385311b80d37fdddb63` |
| `work12/src/ImbalancedChen/P5OriginalWPhysicalCoprime.lean` | `1fb0ac4bb6d31af9a6d20dd8a2febd16fd032737983c70e5e996d1ebaf4c56df` |
| `work11/reuse-sources/Part3DistributionTargets.lean` | `a0b43f877bb7bcdf7606e19281521a0165538c08c0495a2a3e2d58b66aeb08cc` |

No old proof was edited and no further deliverable was created by this child review.

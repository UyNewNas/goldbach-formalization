# F096.additive — V4 mainline alignment (2026-12-13)

**Status: route correction / source-level alignment only; not a root acceptance.** This note supersedes the recent off-mainline framing that treated a global deleted-domain three-gain integral as the F096 root theorem.

## Frozen target and scope

The governing blueprint is `blueprint-1106-20261213-v4.zip`, not V3. The source manuscript remains pinned at `UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`. F096's main route is `F096.additive`, using the same original U11 switched density and the actual retained parent-cell complements.

Let (E=E_0\cup E_1). For each actual, unique, unrefined method-zero parent cell (D) touched by (E), put (E_D=D\cap E). The intended finite coverage is:
- E0 touches 34,405 parents;
- E1 touches 61,956 parents;
- overlap: 15,724;
- union: 80,637 distinct parents.

The parent-method and priority exclusions are already present in frozen, hash-bound source-repository receipts: E0 has 34,405 method-zero parents and zero priority overlap; E1 has 61,956 method-zero parents and zero priority overlap. Their saved-order parent-index stream hashes are recorded in `verification/f096-additive/v4_parent_ownership_binding.json`. The raw 1,190,700-row n48 witness and 40,000-parent priority witness were **not freshly downloaded or replayed this turn**; we reuse the existing receipts rather than claim a new replay. The original files are listed in the public `v2026.10.10` release asset `chen-numerical-evidence-20261010.zip` (323,605,374 bytes; SHA-256 `8f1bdf63e1aa972256b2422f824f3d177617b31bf41b6a2b8cf29b0562647ad1`), including `sharp-248-four-min-48.witness.json` (43,434,341 bytes), `four-min-priority40000-20261009.witness.json.gz` (8,139,098 bytes), `certify_sharp_248_four_min.py` (10,726 bytes), and `four-min-k-feedback-route-20261009.py` (8,686 bytes). The release manifest confirms their publication; the binary archive has not been materialized into this compiler workspace, so no fresh raw replay is claimed. Release: https://github.com/UyNewNas/chen-imbalanced-semiprimes/releases/tag/v2026.10.10

## Additive parent-cell inequality

Use the original parent-cell majorant integral (T(D)), original upper scalar (A_D), slope payment (s_D), and the frozen constants
[
K_0=6.7619,\qquad K=6.7617368,qquad 0<K\le K_0.
]
For every touched parent, the required inputs are
[
A_D\ge K_0T(D),\qquad 0\le s_D\le A_D/K_0.
]
Then
[
A'_D:=A_D-(K_0-K)s_D\ge KT(D).
]
On the actual retained complement, use the same integrand and same parent:
[
KT(D\setminus E_D)
=KT(D)-KT(E_D)
\le A'_D-KT(E_D).
]
This is the V4 additive route: re-estimate each actual (D\setminus E_D) directly. It is **not** a whole-domain arithmetic-count subtraction and does not infer a pointwise estimate from a grid average.

The generic accounting lemma in `ImbalancedChen/F096AdditiveSwitchBudget.lean` compiles and sums the integral inequality in Chen-quarter units. The more root-facing arithmetic interface is already staged in `ImbalancedChen/F096AdditiveParentwise.lean`: `parent_restricted_count_bound` applies the F086 count estimate on each actual `D\\setminus E_D`, and `sum_parent_restricted_count_bound` sums over a disjoint parent partition. That module is source-only until its own compile and axiom audit finish. It requires:
1. the exact actual parent family (D), with unique ownership / pairwise disjointness and no duplicated parent;
2. the per-parent full estimate (KT(D)\le A_D-(K_0-K)s_D);
3. integrability and measurability for the same (T);
4. the deleted-mass lower bound
[
\frac14\sum_D K\int_{D\cap E}T
\ge \texttt{crop0}+\texttt{crop1}+\texttt{extraLower}.
]
Only after these bindings may the summed retained complement be bounded by
[
\frac14\sum_D K\int_{D\setminus E}T
<
\frac14\sum_D A'_D-\texttt{crop0}-\texttt{crop1}-\texttt{extra}.
]
The factor (1/4) is applied once, in the frozen Chen-quarter normalization.

## Exact finite constants and witnesses

[
\texttt{crop0}=2095161/10^9,\quad
\texttt{crop1}=3799514/10^9,\quad
\texttt{extra}=558583/10^9,
]
and the directed lower endpoint is
[
\texttt{extraLower}=55858378943374979/10^{20}
>\texttt{extra}.
]
The extra gross is the original same-mask inner-fibre integral, not a new pointwise bound. The V4 blueprint records a Q160 C5 checker as the historical route. The current Q80 replay is a candidate independent alternative: it has a rowwise semantic binding to the original pairedQ80 interpreter, but only 160/186 strip rows are currently kernel-checked. Do not substitute it for the historical Q160 evidence until all rows, source identity, and exact mask/endpoint correspondence are independently checked.

The current half-baseline module proves a lower bound on the actual deleted region. That is useful supporting evidence, but the global deleted-region integral alone is not yet the parent-indexed (\sum_D\int_{D\cap E}T) input. The missing bridge is the actual parent partition/ownership and same-integrand binding.

## Generic additive suppliers now compiled

The following generic modules now compile and have been independently audited with only `[propext, Classical.choice, Quot.sound]`:
- `F096AdditiveSwitchBudget.affine_cell` and `retained_switch_budget`;
- `F096Additive.retained_integral_eq` and `retained_integral_lt`;
- `F096AdditiveParentPartition.integral_deleted_eq_parent_intersections`.

Receipt: `verification/f096-additive/v4_additive_generic_lean_receipt.json`. This closes the algebraic accounting and the abstract finite-disjoint-parent partition bridge. It does **not** instantiate the actual 80,637 parent cells, their method/priority labels, the 1,011,131 slope rows, or the F086 arithmetic-count supplier.

## Current evidence ledger

| Item | Current evidence | Remaining obligation |
|---|---|---|
| E0/E1 fine pair geometry | exact integer projection replay; 6,091 and 11,481 pairs | preserve as geometry evidence only |
| Parent projections | 35 and 70 projections; 34,405 and 61,956 parents; 80,637 union; 15,724 overlap | bind the two frozen parent-index streams to the Lean parent-cell family and prove unique half-open ownership |
| Method-zero / priority exclusion | frozen E0/E1 receipts bind the n48 and priority witness SHA-256 values, 34,405/61,956 method-zero counts, zero priority hits, and both parent-index stream hashes | reuse those historical classifications; prove the corresponding Lean parent-ID / stream identity. A fresh raw-witness replay is optional audit work, not a missing source artifact |
| Slope | V4 records 1,011,131 switched cells and aggregate U10/U11 slope sums | per-cell (0\le s_B\le A_B/K_0), exact parent aggregation, same parent identities |
| Extra integral | current Q80 semantic route, 160/186 strip rows accepted (blocks 00–09); V4 historical Q160 checker referenced | finish remaining 26 rows and independently bind to the frozen C5 endpoint |
| Full parent estimate | generic affine-cell inequality is algebraically encoded | actual (A_D,T(D),s_D) sources and F086.switch/restrict application on each parent |
| Deleted-mass to parent sum | global deleted-region half/extra evidence exists | partition the same (E) by actual parent cells and bind the same switched density (T) |
| Final count transfer | not established by the generic budget lemma | apply the actual F086.switch / F096.restrict arithmetic-count contract to each (D\setminus E_D) |
| Root / final scalar assembly | not accepted | connect retained positive-count theorem and unchanged F096.base ledger |

## Off-mainline artifacts

The recent files `F096ActualDeletedSwitchCore`, `F096FullDeletedHalfCore`, and `F096DeletedQ80Assembly` may be retained as supporting integral evidence. They do **not** by themselves prove the V4 F096 parent-cell complement theorem. In particular, a global lower bound on the deleted region is not enough until its equality with the sum over the actual disjoint parent intersections is proved and the integrand is bound to the F086 parent majorant.

Do not delete these artifacts; do not label them the F096 root; do not use a whole-domain count bound minus a deleted-domain count bound. The V4 route remains conditional until the raw parent witnesses, per-cell slope ledger, F086 switch supplier, same-integrand parent partition, and retained-domain arithmetic count are connected.

## Immediate next steps

1. Generic budget/accounting and abstract parent-partition lemmas are now Lean-compiled and standard-axiom audited; do not recount this as actual parent binding.
2. Finish the outstanding inner-fibre Q80 rows, keeping the Q160 historical endpoint as the authoritative cross-check.
3. Restore and replay the full n48 and priority witnesses from the 2026-10-10 numerical evidence release; the release manifest lists them, so do not call them nonexistent merely because the compact checkout omits them.
4. Bind the 80,637 touched parent IDs to the actual unrefined method-zero parent family, including unique ownership and zero priority overlap.
5. Prove the 1,011,131 per-cell slope inequalities and parentwise aggregation.
6. Instantiate the generic budget with the same (T) used by F086.switch, then prove the arithmetic upper estimate directly on each (D\setminus E_D).
7. Compile/audit `F096AdditiveParentwise`; instantiate its `hcount` with the actual F086.switch supplier on each `D\\setminus E_D` and its `hfull` with the per-parent A/slope data. Only then reconnect F096.base / F096.restrict and the original final scalar ledger.

No manuscript constants, masks, parent-selection rules, or external-input boundaries may be changed.

# F043 round 63 — exact ALL16 WholeCell scalar route

## Existing source-only exact suppliers (no inherited compile credit)
Pinned dev source:
- P5All16MarkedCommonFineSource.lean blob d466291241d28c3b2963a0a3f19dee0736e88d58.
- P5All16InnerCartesianDictionary.lean blob d2b26de0a91b95d8cffbf0453fdd2014498a6ff4.
- P5ActualInnerMeshSeparatedGamma.lean blob 1cf1698b616db494adefd2300378bbe39a887c17.
- LogPrimeBoxMesh.lean blob aa71d706a9f559e18fedfa77566012a310edc0db.

The marked source defines:
- `fullWord a j = List.ofFn a ++ List.ofFn j`;
- `occurrenceLabels a j = Sum.elim a j`;
- `wholeOccurrences r = List.ofFn Sum.inl ++ List.ofFn Sum.inr`;
- `whole_occurrences_labels` identifies occurrence labels with the exact full word.

Its `WholeCell` certificate supplies:
- marked prefix cell lies entirely in `prefixGeometry`, which contains `StrictAnti v`;
- residual cell belongs to `innerCells`;
- all residual upper endpoints lie at or below the physical cut `cellZeta`;
- all marked lower endpoints lie at or above the same cut.

Actual source facts already present in that source:
- `whole_tuple_actual_pair`: every complete marked+small+residual tuple in a WholeCell belongs to the independently defined actual PairMark source.
- `whole_tuple_actual_coefficient`: the actual row coefficient is exactly `(-1)^r * rawBetaWeight(..., e)`; the sign is residual length, and the original common beta attachment is retained.
- `whole_tuple_complete_modulus`: full physical modulus is `e * (List.ofFn p ++ List.ofFn u).prod`.
- `whole_cell_source_eq_raw_full_box`: the sum over the actual WholeCell Cartesian source equals the raw full prime box on `fullWord a j`, with the literal residual mesh multiplicity in the scalar. No marked factorial is inserted. The theorem explicitly does not cover the arithmetic wall remainder.

Residual multiplicity:
- `inner_mesh_labels_injective` from the inner dictionary proves residual label coordinates injective.
- `inner_mesh_multiplicity_one` proves `meshMultiplicity j = 1` for every inner cell.
- `inner_list_original_gates` gives strict ordering of every actual residual tuple.

## V4 role-scalar bridge to prove next
1. Prove the marked grid labels `a` are strictly decreasing. Use the lower-endpoint vector `logPrimeMeshLo 0 1 m a` in `cell 0 1 m a`; apply `WholeCell.prefix` and its `StrictAnti` field. The mesh endpoints are strictly increasing in their integer label, so the labels themselves must be strictly decreasing. Do not infer this merely from one selected tuple.
2. Prove marked labels exceed every residual label. For each marked i and residual k:
   `lo(a_i) >= cellZeta >= hi(j_k) > lo(j_k)`.
   Since mesh lower endpoints are strictly increasing in labels, obtain `a_i > j_k`.
3. For the residual word, the proof of `inner_mesh_labels_injective` obtains `StrictAnti (logPrimeMeshLo 0 1 m j)` from `roughRegion_dictionary`; since `logPrimeMeshPoint 0 1 m` has positive step, this transfers to `StrictAnti j`. For the marked word, apply `WholeCell.prefix` to the lower-endpoint vector `logPrimeMeshLo 0 1 m a`, which lies in the marked cell; its `StrictAnti` field and the same positive-step monotonicity give `StrictAnti a`. Cross-label separation gives every marked label greater than every residual label. Thus `fullWord a j` is strictly decreasing and Nodup.
4. Consequences: `actualPrimeFineWordMultiplicity (fullWord a j) = 1`; every label-preserving permutation is identity. Therefore the actual `allowedOrders` scalar has exactly one term (the identity), and no marked factorial correction is needed. This is the correct V4 resolution of the marked/residual factorial issue on certified WholeCells; it is NOT a universal claim for arbitrary marked queries.
5. Set the numeric word to `(fullWord a j).map Fin.val`. Its strict decrease gives the required `Pairwise (· ≥ ·)` input to `actualFineWord_order_scalar`; the occurrence-label map is the corresponding `get` function. Since the word is Nodup, `actualPrimeFineWordMultiplicity = 1` and label preservation forces `allowedOrders = {Equiv.refl}`. The scalar `(-1)^r rawBetaWeight` comes from `whole_tuple_actual_coefficient`, not from a full-word Mobius sign.
6. Preserve the arithmetic wall/uncovered source separately. `WholeCell` proves exactness only on certified Cartesian cells, not all actual PairMarks. No global source replacement or F043 node acceptance until the wall/remainder contract is discharged.

## Compile queue
Task f6c8f349a27c421fad21b009646acc05 remains the sole queued replay job at the last status read. No new compile result or theorem credit from this audit.

## Refined Lean-level proof details (round 63 continuation)

Pinned helper source `ImbalancedChen/P5PresievedRoughGateMeshReserve.lean` blob `27f9ca802734e169b58d114f66f13226242424f2` defines `roughRegion_dictionary`:
`v ∈ roughRegion r ell ↔ v ∈ region r ell ∧ StrictAnti v`.
It also defines `innerCells` as the cells whose every point belongs to `roughRegion`.

- Residual order: for `hj : j ∈ innerCells r 0 1 ell m`, the vector `logPrimeMeshLo 0 1 m j` belongs to its own cell (by `logPrimeMeshLoHi_bounds`). The filter predicate in `innerCells` and `roughRegion_dictionary` therefore give `StrictAnti (logPrimeMeshLo 0 1 m j)`. The mesh point map is strictly increasing in its natural index because its step is `1/(m+1)>0`. Hence `StrictAnti j`.
- Marked order: `logPrimeMeshLo 0 1 m a` belongs to the marked cell; `WholeCell.prefix` gives `prefixGeometry`, hence its `StrictAnti` field. The same strict increase of mesh points gives `StrictAnti a`.
- Cross order: for every marked coordinate i and residual coordinate k,
  `lo(a_i) ≥ cellZeta ≥ hi(j_k) > lo(j_k)`.
  The last inequality is `logPrimeMeshHi_eq_lo_add_step` and positive step. Strict increase of the mesh point map gives `a_i > j_k`.
- Therefore `fullWord a j = List.ofFn a ++ List.ofFn j` is `Pairwise (· > ·)`; its `map Fin.val` is `Pairwise (· ≥ ·)` and Nodup.

For the scalar collapse, `allowedOrders` is a filtered permutation set with (i) label preservation and (ii) `precedes i j → σ i < σ j`. If labels are injective, (i) forces `σ = Equiv.refl`. Identity belongs exactly when the supplied precedence relation is contained in the original index order (`precedes i j → i < j)); this must be proved from the frozen occurrence relation, not assumed silently. Once this is supplied, `allowedOrders = {Equiv.refl}`, and the sum over orders is the actual single original weight. The original word multiplicity is one by `List.nodup_iff_count_eq_one` and factorial simplification, or the existing `actualPrimeFineWordMultiplicity` block theorem.

This establishes the exact local route for a certified WholeCell only. It does not remove the actual arithmetic wall or prove all actual PairMarks are covered by WholeCells.

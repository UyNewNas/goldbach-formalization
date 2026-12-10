# G3 S1 — exact replay source provenance and smallest first acceptance node (2026-12-10)

Status: SOURCE_AUDITED / NOT_COMPILED. No F formula closed; no new numerical coverage. No change to frozen statements, source modules, G19, or S2.

Pinned working head: `da47334234ea4e2d54b81d4b5796e56dd3b0460d`; replay blob `23a013edcaca2588b64e07e3fdfb76370de2dd86`.
Pinned source base: `ff9e6a51d20c34dc999eef64d7d8c994522a0260`.

## Actual consumer and source check

`ImbalancedChen/P1ActualVariableFifthUntruncatedDomination.lean:87–98` (blob `2010d63a0e7b271cf58523de390887df62f7b549`) invokes `P1OriginalFifthUntruncatedIntegral.integrableOn_kernel_fullCell` with Finset.univ, coarseCap4/coarseCap5, coarse_h34/coarse_h45 and the selected cell; rewrites coarse_old5_eq_seed and coarseCap5_cast. The same-coarse mean equalities are not needed by this proof. Do not infer closure of the corrected variable-old actual integral.

Fetched and compared each original namespace prefix at both the pinned base and working head against the replay; base/head blob identities agree:
- UniformSmallRemainder: `49595b3c8f8ce32665c7f2d389b363183901cec2`; 9466 matching characters, omitted only the following 149-character whitespace/doc-comment before the first excluded theorem. Existing bodies unchanged.
- ZeroCutoffLimit: `1dfe6c3c26d72e86c7307884cd79ed59e87e9f69`; 5921 matching characters, exact.
- UntruncatedIntegral: `b7a588f4380f3b45fb9fab05a64e943bbcc397d6`; 7586 matching characters, exact.

Comparison removes appended namespace/section endings, trims boundary whitespace; module imports were hoisted by the prior replay. Text screen finds no forbidden proof-token occurrences (not a transitive axiom audit).

## Next single node: pointwise quadratic bound

Replay lines 65–145 contain `exists_eventually_cellDifference_quadratic`. It is used by `exists_eventually_smallRemainder_abs_le_linear` at line 148. Check only this first prefix before attempting later limits or building modules. From a compatible already-cached project at the pinned source identity:

```bash
set -o pipefail
f=verification/p1a-line-a-20261130/evidence/G3FirstCoordinateS1Python20261209/ExactMinimalIntegrabilityReplay.lean
{ sed -n '1,3p;35,145p' "$f"; printf '\nend\nend ImbalancedChen.P1OriginalFifthUniformSmallRemainder\n#print axioms ImbalancedChen.P1OriginalFifthUniformSmallRemainder.exists_eventually_cellDifference_quadratic\n'; } | lake env lean --stdin
```

This is a source-derived command, not an executed Lean check. Confirm imported object identities and exit 0; audit actual printed axioms against approved foundation. No new theorem or new cache tooling. Subsequent acceptance cuts (cumulative unchanged prefix, not separate new declarations):
1. Uniform small remainder O(a): lines 1–3,35–211; audit exists_eventually_smallRemainder_abs_le_linear.
2. Cutoff difference: first four imports, preceding full namespace, second namespace lines 225–295; close namespace/section; audit exists_cutoff_difference_le.
3. Cauchy criterion: extend second namespace through line 332; close namespace/section; audit cauchy_selectedIntegral_at_zero.
4. Zero cutoff limit: extend through line 346; audit exists_selectedIntegral_zero_cutoff_limit.
5. Exact exhaustion/nonnegativity: all five imports, preceding namespaces, third namespace lines 361–471; close namespace/section; audit truncatedCell_aecover and cellIntegral_nonneg.
6. Integrability: original full replay through line 518; audit integrableOn_kernel_fullCell.
7. Instantiate actual consumer at lines 87–98; acceptance requires correct imported objects and audited actual declarations, not just successful standalone replay.

These are checkpoints of the existing proof chain, not newly invented F IDs or a rewrite obligation. If the first check passes and imports are healthy, prefer the existing full replay for the remaining chain rather than mechanically rerunning all prefixes. The cuts are available to isolate a first error.

## Actual blocker

P1 system_info: Session terminated. Slava system_info/compiler_info, P2 system_info, P3 system_info, Cloud Compile compiler_info: HTTP 429. Local container has neither lean nor lake. No compilation, kernel replay, Python certificate revalidation, cache reconstruction, or changed proof supplier occurred in this round. The linked supplemental skill reference reuse-first-cost-calibration.md was not retrievable using the listed skill URI; follow the available main skill policy and do not start bulk jobs.

Missing premise set before/after: validated same-coarse integrability and its actual-variable consumer instantiation remain open; downstream G3 and S1 root not accepted. New source provenance check only. First indispensable action is bounded first-prefix check (or original replay if healthy cached compiler available), then actual consumer.

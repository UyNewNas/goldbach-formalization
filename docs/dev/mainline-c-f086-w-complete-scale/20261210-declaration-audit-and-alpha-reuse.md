# F086 complete-scale declaration audit and actual alpha reuse (2026-12-10)

Phase S1, b=3/4. Parent 264de2e82614a3fb498108afb7220e342ad019ff. Compiled source blob 81cc7b25025a8327bb6db0de4d4d5f7403648d36; olean SHA256 86200d5eb40bc84fd5f8e6f8984c8bc1fb70b8bb521401bd55236fbb8bc1fb22. No mathematical source or frozen formula changed. Prior compile/kernel/restoration receipt remains immutable.

## Local declaration audit
The first audit driver used a private-name prefix that omitted "src.", so its completeness assertion rejected the output. The corrected driver changes only that prefix and audits the same object without recompilation. It recursively follows private proof-value dependencies of the actual public theorem and records direct type/value constants separately. All 3 declarations have only the three standard foundational axioms. 212 type and 564 value edges (776 total); actual C15 and analytic_choice_bounds value dependencies confirmed. This is local declaration audit, not full production transitive closure or complete type/value text printing.

Actual task:
```json
{
  "task_id": "471a6603903f45d796f35d7bd68888b5",
  "state": "succeeded",
  "cwd": "/workspace",
  "timeout_seconds": 90,
  "cpus": 2,
  "memory_mib": 6144,
  "created": 1796862570.567716,
  "started": 1796862570.5755517,
  "ended": 1796862576.2915168,
  "exit_code": 0,
  "cancel": 0,
  "truncated": 0
}
```
Actual corrected output:
```

real	0m5.651s
user	0m3.661s
sys	0m1.862s
DECLS ['ImbalancedChen.P5Z.OriginalWCompleteScale.exists_actual_outerSigma_all_rank_mesh_W_with_complete_scale', '_private.src.ImbalancedChen.P5OriginalWCompleteScale.0.ImbalancedChen.P5Z.OriginalWCompleteScale.large_scale_of_residue_bound', '_private.src.ImbalancedChen.P5OriginalWCompleteScale.0.ImbalancedChen.P5Z.OriginalWCompleteScale.complete_length_fields']
{
  "declarations": [
    "ImbalancedChen.P5Z.OriginalWCompleteScale.exists_actual_outerSigma_all_rank_mesh_W_with_complete_scale",
    "_private.src.ImbalancedChen.P5OriginalWCompleteScale.0.ImbalancedChen.P5Z.OriginalWCompleteScale.large_scale_of_residue_bound",
    "_private.src.ImbalancedChen.P5OriginalWCompleteScale.0.ImbalancedChen.P5Z.OriginalWCompleteScale.complete_length_fields"
  ],
  "axioms": [
    [
      "ImbalancedChen.P5Z.OriginalWCompleteScale.exists_actual_outerSigma_all_rank_mesh_W_with_complete_scale",
      "propext,\n Classical.choice,\n Quot.sound"
    ],
    [
      "_private.src.ImbalancedChen.P5OriginalWCompleteScale.0.ImbalancedChen.P5Z.OriginalWCompleteScale.large_scale_of_residue_bound",
      "propext,\n Classical.choice,\n Quot.sound"
    ],
    [
      "_private.src.ImbalancedChen.P5OriginalWCompleteScale.0.ImbalancedChen.P5Z.OriginalWCompleteScale.complete_length_fields",
      "propext,\n Classical.choice,\n Quot.sound"
    ]
  ],
  "edge_count": 776,
  "type_edges": 212,
  "value_edges": 564
}
LOCAL_DECLARATION_AUDIT_PASS
10ac3ba4293578d8c68a48afd120e448787f3ab6815b4f77833605176d1902a6  AuditScaleV2.lean
747449215bb8b14986a5cb8d767c71779d2bdb19d4649272079aadb0d5faedc6  audit-v2.log
4c774a58e74ce2f5add35762634360aa3702627cea0557bcec328307d4fc0ace  direct-edges-v2.json

```
Audit driver, raw log and full edge JSON retained in /workspace/c-f086-w-scale-audit-20261210.U6vHs0; their hashes are above. First rejected audit task 033ee0945ddd49318575c11185c1ecbf retained. No old proof objects rebuilt.

## Reuse inventory and minimum remaining cut
Frozen manuscript b09e5791235ea2249ebc100db9d728251b276efa, paper/release-20261106/en/coefficient-appendix.tex, proof of coef:prime-product-insertion, coef:HB, coef:complete-scales, coef:rough-SW. Select the actual individual HB medium slot in the original X-window; retain common rough cutoff z=f(2^(6k_*+2)X^+), actual interval and real Mobius cutoff, log profile and Mellin mode. No replacement sequence or new assumptions.

- P5ActualHBMediumBranchPartition.firstMedium_some / actual_original_identity_partition and P5SmoothChartHBDyadicPartition.smooth_retained_partition are existing local audited HB chart suppliers. The local 20261208-v2 result.json records targeted build, complete printer, axioms and kernel PASS. Source hashes d86f519f26c0d7b88fac58a12cc36b254b7eaa594f2c7acb8e3d694b8be3666e and 75526601e62d131bf00f850725ee2ad9de2b34a0bd5baa57ab3147893ad69bec; object hashes f7b180168d65d55545de0b63a97c8669eff9ef9980ca7d66a3653a464cfd5190 and bbe5c56fab26579941b292c5099514bdea811fb4fd95c408be3cf48b57ba69e1. Do not reimplement.
- Part3RoughAuxiliarySW.roughOneSlot_norm_le, roughMoebiusSlot_norm_le and corresponding support results already appear in project source.
- Part3RoughAuxiliarySWChart.MediumAtom.alphaCarrier_eq_Ioc and uniformAuxiliarySW_of_chart_mellin_slot already give the correct carrier endpoint formula and conditional uniform SW, with exact prerequisites: strict U>1, V>=1, actual common cutoff bound f(scale)<=Z, normalized profile, exact coefficient identity, fixed polylog variation/frequency. A .olean for Part3RoughAuxiliarySWChart was found in b-f043-congruence-atomic-20261209-JpMlr0; source-object provenance and compatibility with the C actual consumer are not yet checked. Do not credit as newly accepted or reprove SW.
- Existing HB roles are mobius, one, logarithm, with actual role values roughMuTrunc, roughOneSlot and roughLog. Owns uses separate unit and (2^k,2^(k+1)] for nonunits, not the modulus-factor [Q,2Q) convention. The Mobius cutoff n<=y belongs to its actual interval; the log role is not one-bounded until normalized with its scalar retained outside. The original smooth group chart is not an extra sharp product wall. The directory c-f086-seed-alpha-20261209 actually contains P5OriginalEnhancedSeedCell and is not this alpha provider.

Next smallest real premise: bind the firstMedium-selected position of the existing fixed HB block word to its actual role and interval, including the original real Mobius cutoff. Then establish exact normalized coefficient identity with a separately retained log scalar, and bind actual common z and uniform Mellin profile/frequency; only then instantiate the existing Part3 SW supplier. Strict U>1 follows mathematically from x>1, zeta>0 and x^(2*zeta)<=U; no new global helper is needed. Preserve complete scale and exact dyadic banks. Complementary beta divisor bound, exact Fret-discrepancy and signed Medium/PP/density, independent errors and h1011 remain unclosed.

Consumer: MediumAdmissible and UniformAuxiliarySW for the SAME actual family, then P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers h1011. No new lemma or numerical coverage in this audit. Local audit gate +1, newly compiled modules +0, new production ancestor closure +0, original formula closure +0, S1 terminal closure +0. Full production integration and GitHub Release object attachment still pending. Reference bundle paths returned unavailable; applied main skill and existing locked source. No scope expansion.

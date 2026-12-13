# Round 49 — actual prime tuple envelope sums

Original V4 F076.mass.domain/F076.2 scope, manuscript b09e5791235ea2249ebc100db9d728251b276efa. No original numerical data, masks, ordering or labels changed.

New F076V4EnvelopeMass.lean commit 2588020baa48086907dcf4860550823900eb8c49. Uses checked RectangleMass and BoxEnvelope, actual log p/log N coordinates and tupleWeight. Three candidate declarations: weighted_box_sandwich, grid_sandwich, grid_gap. For each fixed cell, multiply actual pointwise coefficient bounds by nonnegative reciprocal tuple products and sum over literal boxPrimes. Sum over fixed cells without replacing finite prime masses by their limits. For any finite cells and nonnegative masses m_j, if hi_j-lo_j<=d on good cells and <=C otherwise, total weighted gap <=d*sum m_j+C*sum_bad m_j. Here intended d=2*S*k*h/ell^2 and C=S/ell; the bad mass still needs the actual disjoint cell union and true-wall strip payment. This does not assume original labels or arbitrary measurable masks are already bound.

Strict task 94fe8d765f1640c6b491337219dfc236 checks exact RectangleMass object 006940cf9344051edcb867765ae5c612cc3f1f5759f0cff2005a35257e9b03be before elaboration. Last observed state running. No new acceptance unless exit 0 is recorded. Output:

(none yet)

F082 cumulative 70/154, run 49084331257/job 150986194311 latest state in_progress. No new per-module acceptance inferred. Remaining actual disjoint grid union identity, true-wall strip sum over all ambiguous cells, continuous product integral inequalities, original sign/weight/label binding, repeated-slot pushforward and final squeeze. F078 historic recovery remains open. No formula status change, independent serialized replay or numerical regeneration.

# F075 V4 raw.rev2 — same-history restoration separation

## Exact scope

Retain the frozen 1106 manuscript, the actual sourceBank m800 boxes, their qA0/qA1 clips, and the original third/fourth/fifth cap readers. No new numerical inputs, policy choices, or distribution hypotheses.

Source: ImbalancedChen/F075V4RawRestoreDisjoint.lean (blob a47487c45c31952b4872a6bac46b6a530da2ece1; commit eb7960e085434c8638d0e1acfd903aa9322c268c).

## Mathematical steps

1. The diagonal third ideal envelope is dominated by the original thirdBoxUpper of any enclosing three-coordinate box: the baseline, W plane, and every mask in thirdMasks are treated separately. No restriction to a winning mask.
2. On each actual sourceBank slab, use mem_m800Region and sourceBank_row to obtain
   idealThird + 1/13977600 < t0+t1+t2+3*t3.
3. The fourth and fifth ordinary ideal kernels both require the opposite strict fourth gate on the same projected third history. Their values vanish on the slab or its prefix inverse image, respectively.
4. Use lowerGainThreeNew_le_ideal on the original projected mesh cell. The finite fourth incoming cap is definitionally the same cap3; lowerGainFiveThird is definitionally its prefix projection. Thus each ordinary finite fourth/fifth admitted region is disjoint from the corresponding restoration region, before passing to N or mesh limits.
5. Export f075_raw_rev2_restore_separation, one certificate for the same S,m,e,rho, all sourceBank boxes and all finite cells. The receiver can use the parameters from exists_f075_raw_common_history_witness unchanged.

This is separation of ordinary fourth/fifth history from the restoration at fourth rank. Third-rank gain is deliberately NOT excluded: its change to the rejected predecessor is part of the chronological raw telescope.

## Existing suppliers found in the current branch

P5OriginalLowerGainFullLimit.lean now has f075_six_actual_cutoff_explicit and exists_f075_explicit_cutoff_index. P5OriginalLowerGainIdealSuccessors.lean already has tendsto_lowerGain_joint_caps on a common sequence of projected cells. Do not rebuild these arguments independently. Remaining work: verify the complete same-history raw/physical receiver, strict compilation and replay, and the final separate-start and common-scale endpoints.

## Verification status

Source candidate, not ACCEPTED. Previous rev1 task 8fd5139cb6c3472d98943d9f914f2340 failed before elaboration: the input was outside the Lean root. New isolated replay task d90f9697e3074879b4f539fc69923bfc uses relative source paths in its own workspace and read-only existing caches. At submission it was queued. It attempts rev1 and the new separation module. It is not a full dependency rebuild or a source-matching transitive audit. No other production worktree is modified.

No full formula closure is claimed.

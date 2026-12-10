# F043: full low-conductor projection — focused compilation and independent kernel acceptance

Source commit d5bb0cbf4b9faf90a50497741649df5ceca9ef15; parent 28ffcbdfb09d781979acdf95877884923d5a76da. Active S1 b=3/4; F041/F043/S2 unchanged. Exact original row, owner, coefficient, modulus pool and quantifier order. This is the first necessary supplier of the previously recorded DIRECT_FULL_PROJECTION_20261210.md comparison, not a new analytic estimate or a proof of the full signed residual.

## Exact accepted supplier

ImbalancedChen.P3BActualTaggedSmoothRemainder.eventually_owner_full_lowProjection_logAccuracy
in ImbalancedChen/P3BActualFullLowProjection.lean (under this source-only project).

Take the threshold equal to the sum of norms over the finite beta carrier. Each carrier term is bounded by this threshold by single_le_sum. The amplitude is unchanged termwise; no equality of beta outside its carrier is required. Apply the existing uniform lowBeta projection theorem with this threshold after the universal row and owner quantifiers. The original full-beta low projection has the exact same C and P+2 logarithmic accuracy. No new external assumption.

## Verification

Slava's Compile Env, Lean 4.33.0-rc1, isolated scratch /workspace/b-f043-full-projection-20261210-nIqrTo. Existing low-projection cached source and object hashes match the earlier receipt at /workspace/b-f043-low-projection-20261209-r1/receipt.json:
- supplier source 961b35a55eb3fb0ba44be4edf15d5c9dbab137dba411e694d620d2b360c62c6f
- supplier olean 7053fcea3601a30e10766238ab6323ef36a248ed8c28dcba3bdadefc4300e114

Focused command:
```bash
P=/workspace/b-f043-low-projection-20261209-r1
D=/workspace/b-f043-full-projection-20261210-nIqrTo
cd "$D"
export LEAN_PATH="$P/lib:$(cat "$P/parent-lean-path.txt")"
lean -o P3BActualFullLowProjection.olean P3BActualFullLowProjection.lean
export LEAN_PATH="$D:$LEAN_PATH"
/usr/bin/time -f 'elapsed=%e rss_kb=%M exit=%x' leanchecker P3BActualFullLowProjection
```
- Build task 5dbcd05668f8403090eef8c36f0627c0: exit 0, 72.2659 s.
- #print axioms on exact public supplier: [propext, Classical.choice, Quot.sound].
- Independent kernel task 8f796ebf980b44c6b3e25ca4ff34df0f: exit 0, elapsed 33.30 s, rss_kb=7057912.
- Source SHA256 dd0bf949923a30e1fc19dff11bad264f5c0c82b0dc76b958236aa75dc19e7723; olean SHA256 4c11ffba1767fb9b4534a2283d6fde2cc2d73edf4db39b7b2df166fe8c9a0dd8 (102848 bytes).
- GitHub readback at source commit exactly equals compiled source; blob 14d53575658d12fe10ffbe2b7c3562713b36ebed.
- Object retained in scratch; no fresh Release archive/restore test this round. Do not label this object as durably archived. Whole root build not executed.

## Scope screen: previous two-long band proposal

The actual Row contains an occupied witness, not just abstract lower endpoints. On the log-half consumer's original hbelow (19/96 < baseline b trim), choose the already existential width sufficiently small that 2 width <= baseline b trim - 19/100. The source's chartWeight_ne_zero_geometry, smoothPrimeVariableProfile_nonzero_above_rpow and actual_block_six_slot_window imply each occupied coordinate is > N^(.19), and its group lower-product is >= that coordinate/64. (Each original group has at most six slots.) If both free long slots are in the same group, the frozen product M includes the entire other group, hence M > N^(.19)/64. For a band endpoint theta >= .54 the previous two-long criterion s+3 theta/2<1 requires s<.19. With fixed exponents this contradicts M<=N^s eventually. This excludes the same-group proposed sufficient slice in those bands under the chosen smaller width; it does not prove the original signed remainder zero. Across-group cases still need actual occupied residual and active owner coefficient checks. Do not generate a rectangle library or integrate the optional band route without those checks. No Lean declaration for this screen; no verified positive occupied witness.

## Terminal delta

Before: full-beta uniform projection supplier missing, finite conductor/physical comparison missing, signed full tail missing.
After: first necessary supplier compiled and independently checked; comparison and signed tail still open. F041 same-family spectral applicability unchanged; matching real density input unchanged. New accepted public necessary ancestor 1 (one private supporting identity); new frozen formula closure 0, new unique numerical coverage 0, F041/F043 OPEN. No G19, A, C, external input or frozen formula changes.

Next smallest necessary nodes (do not branch into optional helpers):
1. Exact finite highDiscrepancy 0 - highDiscrepancy R = lowDiscrepancy R on positive modulus; highDiscrepancy R vanishes for q<=R.
2. On original modeHighRemainderAbove, replace physical cutoff D by max(D,R) at conductor R.
3. Existing modeHighRemainderAbove_sub_conductor_le_pool plus this accepted full projection and existing <=13 owner and <=36 log^2 scalar bounds; integrate into original log-half hTail consumer.
4. Concentrate on the real remaining signed modeHighRemainderAbove 0 C estimate; do not claim a bound on it merely from the above equivalence.

Main accelerator and theorem reuse/audit/feedback/bounded skills read. Reference attachments unavailable through skills read. P3 SSE 404, but Slava worker succeeded; no broad rebuild.

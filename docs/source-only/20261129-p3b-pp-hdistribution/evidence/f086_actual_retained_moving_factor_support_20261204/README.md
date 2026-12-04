# F086: actual retained moving-pair rough vector square support

B baseline: `dfe9b2fd92c38e3fe78bcdcbb4042353a0b9a18f`; same pinned C dependency overlay as
f086_actual_retained_moving_short_paid. Phase I shared source step
towards F041/F043 distribution on seedRetainedMovingPresievedLong.
Frozen coefficient appendix: marked state, full and selected square
conditions, and sign-sensitive beta attachment. No coefficient change.

Root:
ImbalancedChen.P5Z.U1011OriginalSameQSeed.actual_retained_moving_rough_support.

For a nonzero actual attached coefficient on the retained moving pair,
reuse actualSmallRoughRho_ne_zero_factors and presieved_coefficient_value.
Keep k=e*d with e below the common beta level; d has the original
rough upper Rosser gates at R=Q/(b*r1*r2). Use the actual strictly
decreasing primeFactorsList.reverse of d and upper_set_dwell_support.
The two additional marks are in the literal original Gamma7/Gamma8
windows: relative upper exponents 100/353 and 10/29, respectively.
Hence the new two squares fit at U=Q/b. The exact residual product
identity allows attachment of the whole rough tail at U.
All appended primes are strictly below the fixed rowZ using the existing
same-Q short-seed cell condition.

Reuse the existing compiled W16 attach_square_support and the original
four-slot arithmetic reflections fullSquare_rpow, selectedSquare_rpow
with whole_box_nearcap_margins. At the original run level
D=N^(nu-2*delta), prove full indexed square support on the complete
original marked/rough vector, its exact product m*d, and for each
unselected old slot of original15 prove its literal selected square
gate. For every appended slot the full prefix square is already <=Q;
because the selected slots are all in the first four, its selected
square has exactly the same preceding product. The exact coefficient,
native rough residual and physical Q are unchanged. No small beta
factor is falsely included as a rough prime occurrence.

The actual full-vector support and indexed selected arithmetic gates
are now verified. The filtered original15 remainder-list bridge,
whole fine endpoint box grouping (including W), beta attachment
monomial budgets and actual signed long distribution estimate remain
open. The theorem does not assert a pointwise factorization is a
whole-atom factorization, or replace a fixed-box residual by the
moving one in the old W completion theorem. No new complete frozen
formula closure, no new numerical certificate.

Reuse audit: the historical original15 support source failed targeted
compilation (dependent list-index rewrite, nodup reverse, empty/short
list branches). A bounded repair was cancelled when it exceeded the
intended time budget, and the dependent candidate was cancelled.
Neither historical patch nor its failed proof is imported by the
successful source. The accepted implementation instead directly
uses the previously compiled W16 append and original arithmetic gates.
No edits to A or C branches, no changes to original historical modules.

Verification: isolated P3 overlay
/workspace/scratch/line-b-f086-moving-factors-20261204-ZgS1pc.
Lean 4.33.0-rc1; Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1.
Task 8fd306fd13a34b958d3163784678c351, exit 0, 36.415 seconds
(strict targeted compile, named axiom audit, independent leanchecker).
lean -j1 -DwarningAsError=true -o lib/ImbalancedChen/P3BActualRetainedMovingFactorSupport.olean ImbalancedChen/P3BActualRetainedMovingFactorSupport.lean
leanchecker --verbose ImbalancedChen.P3BActualRetainedMovingFactorSupport
Root axioms: propext, Classical.choice, Quot.sound.
Source SHA256 44736d297cedeb1fa79bac3fb70b333d57f720ee191a37f6bdfe04d7244230a5
Object SHA256 42548beff9a8f19b172588aec8c963591395dbd265f814b41a5743322490af3d
Imported cache reused, not all sources rebuilt. No full CI or terminal
DAG audit. New object 667 KiB retained locally. Release upload
authentication unavailable; no claim of durable remote cache restore.

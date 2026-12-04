# F086: BV payment on the actual retained moving-pair common-beta sum

B baseline: `9054446a4056f55748ba1de08a1c4bf10de1d568`. C geometry and compiled overlay inherited
from the accepted P3 checkpoint f086_actual_retained_moving_presieved_upper
(C source anchor 7275aa993f357bea88a06c8335ffc722abc2f9bb).
C remote at the start of this round was a5fae5e0e25f444783d512f007861f79358bba41.
No C or A changes.

New roots:
- ImbalancedChen.P5Z.U1011OriginalSameQSeed.exists_cell_moving_retained_presieved_short_paid
- ImbalancedChen.P5Z.U1011OriginalSameQSeed.exists_cell_moving_retained_presieved_upper_long

The literal seedRetainedMovingPresievedAP is split by the predicate
on the full physical modulus, not the residual divisor. No coefficient,
retained family, Q, cutoff, or normalizer is replaced. The short part
uses the existing pairSlot_prime_floor, pairLabel_eq_of_tag_slot and
prime_prefix_count_le (six marked primes, two tags). For each physical
modulus in the BV range, projection from its labelled fibre to the
six-prime label is injective because the remaining divisor is uniquely
determined. The actual attached coefficient has absolute value <= 1
and its support is coprime to N. Thus absolute fibre mass is at most
M = 2*floor(1/(a/(227/50)))^6+1. Reuse richert418 at log order 3
and the verified logarithmic budget. One cutoff exponent X and target
threshold work for all beta (for the fixed cell and mask E).
Use the prior actual upper with reserve/2 and this short payment with
reserve/2. The resulting actual retained moving-count upper consumes
only seedRetainedMovingPresievedLong. All previous feedback mass,
original Theta_Q and centre accounting are retained.

The complete long signed distribution estimate is still open.
The accepted P1 ALL16 singleton theorem is specialized to its own
jointPresievedSigma and P1 deletion mask; it does not bound this
six-prime feedback complement merely from its modulus cap. The next
necessary analytic step is the original full/selected square and
factorization license on the actual appended marked slots with beta,
followed by the existing F041/F043 estimate. No new spectral estimate
or complete F formula claimed. No new numerical coverage.

Verification in isolated P3 overlay
/workspace/scratch/line-b-f086-moving-short-20261204-WBTFuQ,
using /workspace/scratch/line-b-f086-moving-presieved-20261204-d3OIO6/lib
and its existing C and pinned Lean/Mathlib cache. Lean 4.33.0-rc1;
Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1.
Task b8cd4430e40b4839adedb11916b749b8, exit 0,
runtime 31.264 seconds (strict compile, axiom audit and independent
kernel replay combined). Command:
lean -j1 -DwarningAsError=true -o lib/ImbalancedChen/P3BActualRetainedMovingPresievedLong.olean ImbalancedChen/P3BActualRetainedMovingPresievedLong.lean
followed by strict Audit.lean and leanchecker --verbose ImbalancedChen.P3BActualRetainedMovingPresievedLong.
Both roots use only propext, Classical.choice, Quot.sound.
Source SHA256 f38f3fd25a4c69c870348a7fe768c99935cdf602d7dcd75a537c04976b049c40
Object SHA256 30fe423a9f562973e4cdbbd1f38be37aa1e547cec780c041535b3fdfbfa92120
Earlier candidate diagnostics: notation conflict, filtered sigma sum
rearrangement and unnecessary tactic sequence lint. Corrected without
changing theorem statements. No full CI or final terminal DAG audit.
The new approximately 595 KiB object remains in the isolated overlay;
GitHub Release upload authentication unavailable. No large cache
rebuild, no removal of existing reusable objects.

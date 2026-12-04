# F043: original fallback cover incompatibility

Baseline: `11cdc5b12d315c8591a2140ec096205456c5127a`, original frozen 1106 source
(`coef:three-monomials`, selected-subset interval in the three-factor
construction, `sv:third-envelope`, `eq:current-PP`).
This is a blocker audit, not a new distribution estimate or an
additional hypothesis of the theorem.

The existing `P4AActualMediumProductCeiling` eliminates three of the
literal Medium inequalities to give
8 log(Q1 Q2 Q3) <= 5 log(x) - (7/32) log(N).
With x=O(N) the asymptotic exponent ceiling is 153/256.
The existing `P3BOriginalFull87FallbackWitness.actual_full87_outside_medium`
at the baseline establishes actual retained positive coefficients
above that ceiling, not just an overly generous support bound.
`P3BActualTaggedRemainderCeiling.eventually_large_raw_word_in_owner_complement`
is the existing raw-word complement criterion.

New checked declarations:
- `ImbalancedChen.P3BF043FallbackCoverAudit.missed_lookup_cover_requires_buffer`
- `ImbalancedChen.P3BF043FallbackCoverAudit.missed_lookup_no_selected_cover`

Reuse `HistoricalThirdCoarse.exponent_outside` on the actual missed
lookup, where the exponent is 299/500-2e. Write
theta_cov=q0*ell+2*zeta with q0>=1, alpha0>=q0, ell>=0,
and ell covering the actual physical exponent. The literal selected
gate requires 2*theta_cov-1 <= b_I <=
(2-2*theta_cov-alpha0*(7/32))/3. Consequently
8*theta_cov+alpha0*(7/32)<=5 and e>=11/64000+zeta.
In particular e<=1/10000 and zeta>=0 exclude the gate on every
such missing lookup. This is a necessary restriction, not sufficient
for all the size gates. The statement does not assert that every
owner has nonzero discrepancy, or that F043 is false.

The old historical fallback remains unchanged. A repair of the
physical policy would require a genuinely licensed local cap on
uncovered cells and revalidation of the same coefficient's positivity,
density, signed PP and downstream consumers. A uniform decrease
below 153/256 is necessary for complete Medium support, but alone
does not establish all per-slot size tests. Merely increasing e or
replacing rho without a verified density budget is not authorized.
The existing no-Medium long-variable estimates do not bound the
remaining Medium-owner modeRemainder. No new auxiliary spectral
theorem, new independent distribution route, or frozen formula
closure is claimed.

Verification: pinned Lean 4.33.0-rc1 and Mathlib
e4c91783ca8e6a7c693ae624ade32fd22d4e43c1.
P2 isolated overlay, task cb3a9ceca0b4405fa280e2ddafb95834,
exit 0, 57.22046209601103 seconds, peak 6682152960 bytes.
Strict lean -j1 -DwarningAsError=true -o
lib/ImbalancedChen/P3BF043FallbackCoverAudit.olean
ImbalancedChen/P3BF043FallbackCoverAudit.lean;
strict named axiom audit and independent leanchecker replay.
Both roots use only propext, Classical.choice, Quot.sound.
Source SHA256: 765987fbc7c3cec1d03295f4da92eb1daeba8792b21fa0f4b6ed5e4521809faa.
Object SHA256: 4d5ea93bf4fbef7aead9fd63e8030948ac8f8ed2222b08a3bb3a4b6fa992e65a.
The object is retained locally (295 KiB); no large archive restored or
uploaded. No full CI or main theorem dependency audit in this round.

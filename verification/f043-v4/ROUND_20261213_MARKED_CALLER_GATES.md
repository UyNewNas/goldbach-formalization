# F043 round 40 — marked caller gates, no new proof declarations

Re-read the actual V4 ZIP blueprint.json nodes F043.6.roles, F043.6, F043.word.rev1, and frozen coefficient-appendix.tex lines 191–235 at b09e5791235ea2249ebc100db9d728251b276efa. The marked residual-factorial shortcut in the original exposition is explicitly restricted by V4; do not treat it as a universal identity.

Inspection of the compiled F043V4PhysicalRoles.lean: physicalFullWord_role_sum has separately supplied `input : List ℕ` and `label : Fin ps.length → ℕ`, plus arbitrary `precedes` and `W`. Its proof is correct for its stated finite identity but does not assert that label is the actual occurrence word, that precedence is precisely the frozen marked query, or that W has the actual residual sign and attachments.

For a frozen marked query the caller therefore must deliver:
- same occurrence index set: the full word has one position for each marked or residual slot, and the actual label map has that multiset (e.g. `(List.ofFn label).Perm input`, after proving the index length equality);
- actual partial order: all original residual ordering and actual marked-to-residual / marked-to-marked ordering constraints, with the labelled occurrence numbers preserved; no free marked-slot assumption;
- actual weight at each allowed order, including residual-length sign, same small-prime beta attachment and any fixed atom factors, not the sign of the full prime product;
- exact squarefree carrier and complete physical product, with no replacement by the residual quotient;
- apply full-word normalization first, then group per-label factorial restoration for each allowed order. Only if all allowed orders carry equal attachments and the count is exactly M_all/M_res may the residual-only scalar be recovered. The q=35 regression excludes this shortcut when one same-cell marked slot must exceed the residual slot.

The candidate ActualGroupTensor proves only unrestricted actual group regrouping if compiled; it cannot discharge these marked caller gates. Actual marked query source/consumer binding is still open. No theorem acceptance or new external premise from this audit.

Operational check: b71391012a944e2293db36289a5b1f04 remains QUEUED; attempted combined HB/group task rejected because queue full. No additional compilation or promotion, no production changes. Series remains 71/85 compiled.

# Actual Full87 tagged density: paid compiler defect

Base commit: `95648ac7dc168daae21e9f424cafe7952031d7d0`.
Frozen manuscript: `b09e5791235ea2249ebc100db9d728251b276efa`,
`paper/release-20261106/en/sieve-appendix.tex`, section `sv:finite-realization`.

**DEPENDENCY_AUDITED, with independent kernel replay for the 20 validated
modules. New whole locked formulas closed: 0. New G19 rows: 0.
A fresh whole-branch build was not performed.**

## Exact mathematical change

`P1Full87ActualTaggedDensity.exists_tagged_source_gain` removes the literal
`(B/(nu*beta^2))*changedMass` term from the previous source-level result.
It retains `records : List FourthWireRow` as the explicit fourth-record input.
For the same named actual tagged rho, the conclusion is

\[
 \frac{\log N}{\mathfrak S(N)}D_{\mathrm{tagged}}(N)
 < \frac{\log N}{\mathfrak S(N)}D_{\mathrm{ideal\ sixth}}(N)
    -\sum_{c=1}^{87} I_c+\eta.
\]

The ideal-sixth parent and 87 source integrals remain the actual previously
named objects. This is a one-sided source-level estimate. It does not supply
their complete All22 numerical endpoint or the original fourth archive bytes.

The parameter order is unchanged: coarse source data, finite fallback mesh m,
beta, positive width tau0, then N0. The conclusion holds for every even N>=N0
and every 0<tau<=tau0. In the proof, the previous density theorem gets eta/2.
With its already selected beta, set Omega=nu*beta^2 and pay the same
(B/Omega)*changedMass by eta/2. The final width is the minimum of the support
and density widths; the threshold is the maximum of the two thresholds.
The source-data parameter named omega is distinct from this positive Omega.

The same rho still has the all-integer sieve majorant, absolute value <=1,
squarefree and N-coprime carrier, and strict support b<N^(599/1000).

## Actual-policy proof chain

1. `P1Full87ActualNativeProgram` identifies the finite affine program with the
   actual saved-sixth, variable fourth/fifth, eleven-source and later-source
   continuation on its canonical sixth ancestor. No table data is replaced.
2. `changed_seen` extracts the first odd disagreement of an actual changed
   cell. Frozen historical modes agree by their recorded ancestor. Fixed-cap
   changes and genuine native changes enter the same finite wall catalogue.
   Native source-guard changes are covered as well as same-signature cap flips.
3. Actual one-prime deletion chooses a prime from the squarefree divisor,
   reconstructs the divisor and covers that prime by the moving interval.
   The wall count depends on the fixed coarse catalogue, not beta, N or tau.
4. `actual_rate` applies the existing finite wall rate to the complete changed
   set. `choose_width` pays this rate after beta is fixed, uniformly for all
   sufficiently small tau and all sufficiently large even N.

Writing M for the catalogue size, the paid bound has the explicit form

\[
 \frac{B}{\Omega}\operatorname{changedMass}(N,\tau)
 \le \frac{150MB\tau+10MBK/\log N}{\Omega^5},
 \qquad \Omega=\nu\beta^2.
\]

The small width and large N threshold absorb both terms. No native sign bits
are added to the tag and no second beta or coefficient is selected.

## Verification evidence and limits

Pinned Lean: `v4.33.0-rc1`, commit
`62eed1db4d67327ec8120be05f1a1b0847d74561`.
Pinned Mathlib: `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`.

- 20 modules have successful normal compilation and independent leanchecker
  receipts. Eight were freshly compiled/replayed this turn; twelve were reused
  only after exact source, direct-import and object hashes matched. The final
  combined batch freshly compiled the payment and density modules.
- 104 named public declarations were audited again in the combined context.
- `ModuleAudit.lean` additionally enumerated all 598 declarations owned
  by the 20 modules, including private/generated declarations. Every declaration
  passed the unsafe/axiom and transitive axiom checks. The only axioms found are
  `propext`, `Classical.choice` and `Quot.sound`.
- The local declaration graph from the final theorem reaches
  377 declarations in these modules and records
  1463 named boundary inputs. All eight required actual suppliers
  are reached; the previous same-rho defect theorem appears at the boundary.
  Edges include constants in types and values. This is not the full Goldbach
  main-theorem closure. Human-readable type records do not replace kernel replay.
- The 16 retained legacy wrappers have a static import/API review, not a fresh
  whole-wrapper build. Their 269 original public names remain. Of their source
  declarations, 129 theorem statements, 122 definitions and 17 abbreviations
  match modulo whitespace, comments and identifier quoting. The remaining
  abbreviation `Family` was corrected to use the actual finite subtype of caps.
  The formerly private `choose_width` was made public. Proof bodies include the
  necessary compilation repairs; no binary compatibility is asserted.

`VALIDATION_RESULTS.json` retains exact source and direct-import hashes, commands,
exits, timing, object hashes and original log hashes. `PROVENANCE_INDEX.json`
maps prior receipt paths to included files. Some intermediate predecessor
receipts record later failed modules; only their individually successful,
hash-matched modules were reused. Every module in the final receipt passed.
`module-audit.log.gz` preserves the full audit output; its uncompressed SHA-256
is in `MODULE_AUDIT_RESULTS.json`. `RUN_CONTEXT.json` states the reporting limits.

## Remaining calibrated A obligations

Complete original fourth payload authentication; complete All22 numerical
savings on the actual ideal-sixth parent; the same-rho selected/complement
factorization and signed prime-product estimates. These remain distinct inputs
to F037 and the main theorem. The accepted fine-grid density payment does not
award closure credit to any whole locked formula.

## Sources

- [Actual native program](../../sources/ImbalancedChen/P1Full87ActualNativeProgram.lean)
- [Complete changed-cell payment](../../sources/ImbalancedChen/P1Full87ActualCompilerPayment.lean)
- [Final source-gain theorem](../../sources/ImbalancedChen/P1Full87ActualTaggedDensity.lean)

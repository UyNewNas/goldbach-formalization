# dev P1–P5 integration: Lean validation receipts (2026-11-29)

**Validated GitHub head:** `878197d4126c0ff05827ac911678cdd610334f5b` on `dev`.

**Toolchain:** Lean 4.33.0-rc1, Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`, pinned goldbach-lean `09b97db5764ade1246bfb77206baa1b124760958`.

**Method and scope:** A separate worktree checked out this exact dev commit. Changed/previously uncached modules were elaborated with `lean -o`, using existing pinned prebuilt `.olean` modules when the source Git Blob SHA matched. This is genuine Lean module elaboration using the pinned kernel and reused dependencies; it **is not** an all-from-zero `lake build ImbalancedChen.DevAssembly` of every source file. No previous worker repository source files were rewritten.

## Verified conditional theorem modules

| Source | Reused compatible prebuilt .olean in dependency closure | Newly elaborated source modules in isolated build | Result | Mathematical scope |
|---|---:|---:|---|---|
| `ImbalancedChen.P5OriginalElevenEventualAssembly` | 28 | 6 | PASS, exit 0 | Assembles **conditional** 11-term signed lower estimate into `D12`; `h₁…h₁₁` and `hCoefficient` remain assumptions |
| `ImbalancedChen.P6ActualP4BP5Endpoint` | 71 | 10 | PASS, exit 0 | Connects the **conditional** P5 lower and P4-B upper exports to the eventual lower limit |
| `ImbalancedChen.Part3E1CompletedAggregate` | 57 | 0 | Cached source-match only | Existing E1 proof artifact reusable; does not establish `UniformPrimeProductTarget` |
| `ImbalancedChen.CurrentMainTheorem` | Prebuilt import | 0 | Import + `#check` succeeded | Conditionally assumes terminal `hLower` and `hUpper` |

Source-file verification for the first two rows was carried out using a direct topological module build in an isolated worktree. The counts apply to each run and overlap; do not sum them as distinct modules. Reused `.olean` files were not recompiled from scratch.

## Axiom audit (actual Lean output)

`#print axioms ImbalancedChen.P5OriginalElevenEventualAssembly.eventual_D12_of_eleven_suppliers`:
`[propext, Classical.choice, Quot.sound]`.

`#print axioms ImbalancedChen.P6.current_theorem_1_1_of_actual_P4B_outer_P5_eleven`:
`[propext, Classical.choice, Quot.sound]`.

No new project axioms appeared in these two compiled theorem dependency reports. This does **not** audit every uncompiled module.

## P2 certificate: partial compilation only

Target: `ImbalancedChen.P2PairedCertificateCompletion` (static closure 276 project modules). The isolated build compiled **27 additional modules successfully**, including:

- `PairedV2FullMask` / `PairedV2FullChecker`
- `PairedV2FullCertificateDataBlock00` through `...Block11`
- `PairedV2StripCertificatesAssemblyCore`
- `PairedV2StripCertificatesBlock00` through `...Block03`.

The long verification job was **deliberately cancelled after these checkpoints** to keep the integration pass bounded. No Lean source error was observed among these 27 modules, but **`P2PairedCertificateCompletion` itself was not compiled or accepted**. Built object outputs remain available in the isolated runtime; use them for incremental continuation rather than repeating earlier blocks.

## Proof-gap compression

A pre-existing, compiled alternative in `P5OriginalElevenEventualAssembly` is `eventual_D12_of_joint_suppliers`. It accepts a combined upper bound on `currentChenUpsilon10 + currentChenUpsilon11` instead of two separate bounds. **Prefer this 10-supplier interface if the actual manuscript/verified certificates provide a joint estimate at the correct numerical coefficient.** The joint bound remains to be proved; changing interface does not prove it.

Highest-priority unresolved requirements:

1. P3: actual signed `UniformPrimeProductTarget` with genuine rank-two geometry and uniform logarithmic saving (substantive analytic obligation).
2. P5: concrete Upsilon estimates (or nine individual plus one U10/U11 joint bound) and real signed coefficient margin.
3. P4: actual P4A `hdensity`, same-`rho` P3 upper estimate and all true geometry/cap parameters to eliminate P4B supplier arguments.
4. P1: true Full87 owner/row library, historical middle, full fourth/fifth joint mesh, signed gain and independent error budgets; much remains source-only.
5. P2: finish actual certificate/integral compiler checks, and link certified gain to genuine arithmetic source/parent injection.

**The manuscript's unconditional 2026-11-06 theorem is not kernel-closed yet.** Compile success of a conditional wrapper cannot be used as evidence that the assumed estimates hold.

## Minimal joint import closure (static count)

The new `ImbalancedChen.DevAssembly` imports only the selected P1/P2/P3/P4/P5/P6 terminal paths. In the frozen validated source snapshot:

- **3,821** Lean modules exist under `ImbalancedChen/`, including the dev entry.
- **462** modules are statically reachable from `DevAssembly`.
- **3,359** are outside this candidate root's import closure. They are **not automatically deletable**: some may be suppliers not yet connected.
- **91** reachable files contain source-only/uncompiled status markers in their headers. Those markers are not kernel verdicts, but identify proof pathways needing true validation.

Practical consequence: focus compilation and missing-supplier closure on these **462 modules**, and only pull other modules into the chain when they discharge an explicit manuscript obligation. Do not rebuild or refactor all 3,821 files.

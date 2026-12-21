# F041.M.complete: exact V4 external-input / typed binding audit

**No legal typed provider located. Do not compile a wrapper or declare an axiom.** The hApprox cusp-space identification is proved mathematically relative to the registered classical theorem (record 5706d503…). The classical theorem body remains outside scope; an accepted typed reference to its actual domain and same ON family is still missing. No user PC/Work/API/CI, source write, numerical job or compiler used.

## Original registry and naming

Verified direct read of authenticated V4 user attachment: 1,570,490 B; ZIP SHA-256 ca1f5bb0a6d0a08cad628eb6f9412048c9af8a740957db5f88ba97b4b5040f46; blueprint.json SHA-256 ba8d53af1655a7066f77f851622c52b3fefacfd76800371057104ea30fc8003f. Frozen manuscript commit b09e5791235ea2249ebc100db9d728251b276efa.

| Dotted V4 node | Actual frozen source | Existing Lean consumer contract, not provider |
|---|---|---|
| F041.ext01 | Drappeau 4.3/4.5 + Pascadi E, two-cusp trace, analytic appendix L951–962: level z, trivial character, original infinity/1 scalings and both signs/nonzero marked frequency. | B-EXT-S01 → ClassicalInputs.trace, L63–68. |
| F041.ext03 | ABL (3.3), Lemmas 3.1–3.2, ordinary spectral packet/oldform decomposition, Q=z, s=1, trivial character, original normalizations/coprimalities, L964–982. | B-EXT-S03 → ClassicalInputs.regularPacket, L92–102. |
| F041.ext04 | Same ABL subfamily/eigenvalue/Hecke packet restricted to λ<1/4, preserving nonnegative spectral weights, L964–982. | B-EXT-S04 → ClassicalInputs.exceptionalPacket, L106–116, not Kim–Sarnak gap or Pascadi J. |

V4 F041.M.basis expressly depends on those inputs and picks once per positive level the weight-zero trivial-character **complete** ON cusp eigenbasis given by Drappeau §4.1.2 before (4.6), uses the ABL §3.2 (3.3) blocks of that same family, and applies Pascadi §3.3 E there. It disallows inferring completeness from a large sieve. V4 F041.M.complete requires the inclusion from arbitrary zero-mode vectors via norm-preserving finite approximation. Dot V4 JSON nodes are not proof terms.

Global EXTERNAL_INPUTS.json uses **different IDs**: EXT01, EXT03 and EXT04 are Suzuki, Mertens and PNT. Its EXT18 is Pascadi E with spectral-existence background, explicitly external body, application retained, no accepted Lean supplier candidate, no new axiom authorized. [Actual B registry](https://github.com/UyNewNas/goldbach-formalization/blob/006f54eb3e989d6c91cbad2a97131019a7056dfd/docs/source-only/20261129-p3b-pp-hdistribution/B_EXTERNAL_INPUTS.json) blob 9bad6a2626cb8d25a7c1ba71bb43f5c738c8eca1 records the registered arguments. Its [ClassicalInputs Lean declaration](https://github.com/UyNewNas/goldbach-formalization/blob/006f54eb3e989d6c91cbad2a97131019a7056dfd/docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/P3BM001ActualMediumClassicalSpectralReturn.lean#L49-L125) blob 3176576378d6e4c145794a96984889b78229c589 has eight analytic field projections of a **given structure**; no field asserts the Maass basis existence, same-space identity or density. S01/S03/S04 applications are OPEN_OR_PARTIAL.

## Why existing accepted objects do not supply the input

- [Part3ActualMaassBasisBinding](https://github.com/UyNewNas/goldbach-formalization/blob/006f54eb3e989d6c91cbad2a97131019a7056dfd/docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/Part3ActualMaassBasisBinding.lean#L35-L48) blob 8462289b0db12880abcb735a5bd136dd00382c62, actual accepted object SHA-256 bbcb66d88c39812a304ca3dafc1c8e4a1d90b839c68bb3fcf876fb095ca1de6a, explicitly constructs HilbertBasis **from** hComplete, hZero, hU and hOrth. Verified individual basis membership cannot produce completeness.
- V4MaassComplete, accepted object SHA-256 cc7c7875eddd658e3726693e0f538509c6b694f9d9bc82038bb4a72388519cd7, exposes v4MaassComplete_of_classical_ae_cusp_approx; exact T and zero-mode iff transport the finite approximation. Public hApprox at L30–41 is still an input. V4MaassSameFamilyInputs and V4S07ClassicalFamilyRoot likewise carry hApprox. No value can be constructed by compiling these consumers without input.
- [V4S07PaidSameFamilyRoot](https://github.com/UyNewNas/goldbach-formalization/blob/006f54eb3e989d6c91cbad2a97131019a7056dfd/docs/source-only/20261129-p3b-pp-hdistribution/candidates/f041_v4_common_interval_20261213/V4S07PaidSameFamilyRoot.lean#L59-L75) historically accepted object SHA-256 ab69917e60ae2a327e263ad0c32ff6a8c574df0dea2a0e254cf5b77344e4bd1d. Its private checked_f041_same_family_root_with_S07_paid_energy takes hComplete at L74–75, not hApprox directly, and actually uses it in the basis and packet applications L234–248. Do not describe it as a public import API.
- Bounded source inspection covered exact F041 branch 006f54eb3e989d6c91cbad2a97131019a7056dfd and its retained evidence (9315 tree entries, untruncated); pinned official Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1 custodial modular/Petersson geometry, no identified actual Maass cusp L²-resolution; pinned custom goldbach-lean 09b97db5764ade1246bfb77206baa1b124760958 (7845 entries, untruncated), no Maass / Kuznetsov / automorphic-cusp-space or spectral-decomposition provider name hits. Historical accepted binding's evidence explicitly reported no exact provider after project, Mathlib API and PaperLib-oriented search. “Not found in pinned available sources” is not a universal claim about all libraries.

## Minimal independently sourced typed supply and exact consumption

Let H_z be QuotientL2 z.val with the existing carrierPushforward. Let E_z be the submodule spanned by the actual test vectors

    (g, ψ) ↦ frameZeroSeedL2 z.val (NeZero.pos z.val) g ψ.toHeightSeed
    g : SL(2, ℤ), ψ : SmoothHeightSeed

Complement of the span is the same as complement of its closure. Each generator is exactly the classical incomplete-Eisenstein compact smooth height seed by the already derived identification. The **one missing typed bundle** is a genuine source-pinned classical cusp-space resolution for the already selected family, with the following mathematical type signature (not newly declared hypotheses or code):

    Ccl : (z : ℕ+) → Submodule ℂ (QuotientL2 z.val)
    closedSpanTestsPerp_eq : ∀ z, (E_z)ᗮ = Ccl z
    basis : ∀ z, HilbertBasis (JMaass z) ℂ (Ccl z)
    basis_repr : ∀ z r, ((basis z r : Ccl z) : QuotientL2 z.val) =
                          (hU z r).toLp (U z r)

Ccl denotes the actual classical cusp space in the same quotient, not an arbitrary new space. The first identity is Iwaniec (3.16) on the verified identical tests, the basis is §4.3 Theorem 4.7 on the actual registered family, and the final equality prevents a different indexed basis from silently entering the original consumer. An existing typed import may instead supply the single equivalent closed-span identity directly, but must identify that real classical family and source. No new unregistered result or separate regular/exceptional estimate is part of this contract.

**Cheapest original consumer:** for v in K_z = allFrameCuspSubspace, mem_allFrameCuspSubspace_iff kills every HeightSeed pairing and therefore the listed smooth seeds, their span and closure. This gives K_z ≤ E_zᗮ = Ccl z. Genuine HilbertBasis.dense-span plus basis_repr yields the literal paid-root premise:

    ∀ z, allFrameCuspSubspace z.val (NeZero.pos z.val) ≤
      (Submodule.span ℂ (Set.range (fun r => (hU z r).toLp (U z r)))).topologicalClosure

This feeds V4S07PaidSameFamilyRoot L74–75 or actual_cuspidal_hilbertBasis_of_complete_family L45–46 (its caller already has the other inputs). If a chosen existing call path specifically needs hApprox instead, use v4_allFrameCuspSubspace_iff_zero_fourier_ae for the descended measurable f, approximate in the same basis and carry the finite sum through existing quotientL2ToReducedCarrier and v4MaassDescend_toCarrier. It is the exact binding of V4MaassSameFamilyInputs L44–55. Avoid implementing both. No global L² inverse, spectral theorem reproving, or downstream F043 work.

**Stop before coding:** only if a real typed provider is available or approved as the permitted formal external interface should a small composition be written/checked. Check its source, actual proof/axiom receipts, same measure, exact basis identity and import boundary. Otherwise retain hApprox mathematically verified relative to the named source; typed binding OPEN; do not promote a JSON ID, add an axiom, take a renamed hApprox assumption, or create another conditional wrapper.

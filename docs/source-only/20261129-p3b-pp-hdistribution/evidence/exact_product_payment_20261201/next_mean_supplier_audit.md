# Next B supplier audit: original `ana:mean`

Read-only audit, 2026-12-01. No Lean edits, compiler calls, production writes, or pushes were made for this audit. The accepted exact-product partition source remains frozen.

Primary source links: [locked manuscript](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/analytic-appendix.tex), [scalar smooth coprime supplier](https://github.com/UyNewNas/goldbach-formalization/blob/79cc679b7a85c817714dabb58c7280d1a5089163/ImbalancedChen/Part3TwoLongSmooth.lean), [fixed cutoff supplier](https://github.com/UyNewNas/goldbach-formalization/blob/79cc679b7a85c817714dabb58c7280d1a5089163/ImbalancedChen/Part3GevreyCutoff.lean), [locked Lean tree](https://github.com/UyNewNas/goldbach-formalization/tree/79cc679b7a85c817714dabb58c7280d1a5089163).

## Locked source and target

- Manuscript: `UyNewNas/chen-imbalanced-semiprimes` at `b09e5791235ea2249ebc100db9d728251b276efa`, `paper/release-20261106/en/analytic-appendix.tex`, `ana:mean` (lines 176–181), with definitions at `ana:variance` (lines 150–158).
- The local `b_cauchy/frozen/analytic-appendix.tex` matches the fetched manuscript Git blob `7cf3bbb16cd8924565eb439e474e0674f04631da`; its SHA-256 is `e2d46ac61f2ae2add02a9c432bc4defec3fd3449230e586d5445a44da01d1548`.
- Lean source audit head: `UyNewNas/goldbach-formalization@79cc679b7a85c817714dabb58c7280d1a5089163`. Current candidate signatures below were fetched at that exact head, including E4 files whose local cache hashes differ from the current Git blobs.

The exact target is

\[
 S_1=\mathcal M+O\!\left(U^2(\log x)^C/Y\right),\qquad
 \mathcal M=Vh_0\sum_{q,d}\psi(q/Q_1)
 \sum_{r,s}\eta_d(r)\overline{\eta_d(s)}
 c_{qd}(r,s)B_r\overline{B_s},
\]

where `eta = actualDispersionLambda a`, `B_r` is the coprime sum of the original complex alpha over `a.alphaCarrier`, and `Y = a.Q1 * 2^j`. All d values in the actual block remain inside the sum. The q carrier keeps `(q,residue)=1`.

**Conclusion:** an exact scalar smooth-coprime-count supplier exists in the current source. No inspected declaration evaluates the original `actualDyadicDispersionS1` at the required aggregate error. The next bridge is precise and does not require an E4 mean or a spectral estimate.

## Closest source supplier: exact signature

Namespace `ImbalancedChen.Part3`, file `ImbalancedChen/Part3TwoLongSmooth.lean`, line 155, blob `e493103b213788a27b912b64701bc8e84c78fdb8`:

```lean
theorem smoothProfile_primitiveMean_norm_le (q : ℕ) [NeZero q] (S : Finset ℕ)
    (F : 𝓢(ℝ, ℂ)) {U : ℝ} (hU : 0 < U)
    (hFneg : ∀ x : ℝ, x < 0 → F x = 0)
    (hS : ∀ n : ℕ, F ((n : ℝ) / U) ≠ 0 → n ∈ S)
    {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ x : ℝ, ‖(𝓕 F) x‖ ≤ C / (1 + |x|) ^ 2) :
    ‖(∑ n ∈ S, if n.Coprime q then F ((n : ℝ) / U) else 0) -
      (q.totient : ℂ) * ((U / (q : ℝ)) • (𝓕 F) 0)‖ ≤
      2 * C * (q.divisors.card : ℝ)
```

Intended substitution: supplier `q = ell*r*s`, supplier `U = a.V`, `S = smoothMajorantCarrier a.V`, and the same fixed real profile `psi`, realized as `F(t) = (psi(t) : ℂ)`. The two coprime masks in the S1 expansion combine to `Coprime m (ell*r*s)` without assuming pairwise coprimality or excluding `r=s`.

The source proof uses these exact lower suppliers:

```lean
theorem twoLongFourierProfile_primitiveMean_norm_le {q : ℕ} [NeZero q]
    {t : ℝ} (ht : 0 < t) (F : ℝ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ x : ℝ, ‖F x‖ ≤ C / (1 + |x|) ^ 2) :
    ‖(∑ u : (ZMod q)ˣ, twoLongFourierProfile t F (u : ZMod q)) -
      (q.totient : ℂ) * (t • F 0)‖ ≤ 2 * C * (q.divisors.card : ℝ)
```

This is in `Part3TwoLongCompletion.lean`, line 235, blob `466d102544e9f6d9ecdf58b2d4d7238106d57497`. The natural progression completion is `smoothProfile_progression_eq_tsum` in `Part3SmoothReciprocalWeil.lean`, line 123, blob `bc8aa6bbec4b10a3bb0c337aae1dac51e85e7db2`; it takes positive scale, Schwartz profile, negative-axis vanishing, and a finite carrier containing every nonzero sample. Both files import `Part3CompletedReciprocalWeil`. Therefore a source occurrence of the scalar theorem must not be counted as an accepted import until its exact dependency closure is checked, or the necessary existing proof is extracted and checked with justified direct imports.

## Available suppliers and limits

| Supplier | Exact result / fit | Verification status for this audit |
|---|---|---|
| `M001.dispersionS1`, `actualDyadicDispersionS1` in `P3BM001CauchyVariance` | The required literal finite square already exists, with actual Lambda, original alpha, and actual primitive q carrier. | In the accepted source/dependency inventory; original Cauchy verification exists. |
| `M001.mainBlock`, `gramCenter` in `P3BM001GramRestoration` | `mainBlock` is exactly the unscaled complex main sum with `gramCenter ell r s = φ(ell*r*s)/(ell*r*s*φ(ell*r)*φ(ell*s))`. Thus the intended common main term is `(V*∫psi : ℂ) * mainBlock` on the actual carriers. `block_full_eq_main_add_variance` concerns the different pair-mass block; it does not evaluate S1. | Historical source snapshot hash only (`HISTORICAL_SOURCE_SNAPSHOT_HASH_ONLY`). An object is present, but this environment has no recorded object digest or accepted compilation/replay receipt for this module. Reverification is required before accepting it as a supplier. |
| `M001.gramCenter_eq_period_average` in `P3BM001GramPositive` | For positive `ell,r,s,L` and `ell*r*s ∣ L`, proves `gramCenter ell r s = (∑ v∈range L, gramFeature ell r v * gramFeature ell s v)/(L:ℝ)`. No pairwise coprimality is assumed. This supplies the exact Gram kernel, not smooth-count error control. | Compiled/dependency-audited/replayed accepted supplier. |
| `CommonSmoothCutoff.scaledDyadicCutoff_finset_progression_eq_main_add_fourier` in `Part3CommonPoisson` | With `M>0`, `q>0`, full finite cutoff support, and integer residue `b`, gives `Σ_{m∈S, m≡b mod q} cutoff(M,m) = (M/q)*cutoffMass + (Σ' h, poissonNonzeroFrequency(M/q,b/q,h)).re`. Exact progression identity, with the whole nonzero series retained. | Source and proof inspected at the locked head; no current acceptance receipt for this exact declaration inspected. |
| `OriginalSmoothPoissonTail.Physical.original_physical_poisson` in `Part3PhysicalSmoothReciprocalPoisson` | Completes the reciprocal phase `e(a*y*inv(b*z)/c)` to the full Kloosterman series for `B>0`, `[NeZero c]`, and `Coprime z.natAbs c`. It does not bound the plain coprime count or the original S1 remainder. | Source and proof inspected at the locked head; no current acceptance receipt inspected. |
| `GevreyCutoff.cutoff_tsupport_subset`, `cutoff_contDiff`, `cutoffSchwartz` in `Part3GevreyCutoff` | Supplies a fixed real cutoff in `[0,1]`, plateau `[1,2]`, exact support `[1/2,5/2]`, and a complex Schwartz realization. This is a better profile candidate than repairing the ordinary bump support bridge. Its separate `cutoff_fourier_log_five_tail` also states the needed log-fifth Fourier tail consequence, using order-four estimates. | Newly located source supplier at blob `7adf176a6786b99e595393f3b6a34b8bb2c8511b`; not compiled or dependency-audited in this read-only task. |
| `smoothProfile_primitiveDivisorMean_norm_le` in `Part3E4PrimitiveMean` | Generalizes the scalar count to `part3DivisorExpansion D c n`, with main factor `Σ_{d∈D,(d,q)=1} c(d)/d` and error `(Σ ‖c(d)‖)*2Cτ(q)`. The plain scalar theorem above is the smaller fit. | Source inspected at current blob `8cdd7fc68c00dbfd251f3922bbe5b13d5dbbb8f2`; no current acceptance receipt inspected. |
| `twoLongJointMean_brunGap_smooth_le`, `sum_twoLongJointMean_brunGap_smooth_le` in `Part3E4PrimitiveMeanAssembly` | Bounds positive two-long Brun comparison means using `Even h`, prime set bounds, positive profile real parts, and an explicit Brun-tail budget. Its `twoLongJointMean` has different coefficients and denominators from S1. It is not original `ana:mean`. | Source inspected at current blob `7074b7476a1dd118978aeb81bcdc0312cb35f05e`; no current acceptance receipt inspected. |
| `P3BSmoothOuter.smooth_outer_labelled_coprime_sum_eq_zero` in source-only `P3BSmoothOuterCoprime` | Exact zero correction for a labelled prime-pair outer ramp against the attached upper sieve moduli; requires the actual outer support roughness gap. It does not count arbitrary m coprime to `ell*r*s`. | README reports historical isolated compilation of five finite declarations; this audit does not revalidate that gate. Wrong mathematical object for S1. |

The root Poisson blobs are `e4284455be4e6186bb43d2f9ce21eceab133655b` (CommonPoisson) and `3b5a32a63af7c62e4c2c20cd661c23ed58b933ab` (PhysicalSmoothReciprocalPoisson). The source-only coprime blob is `f68b7f9bc1908fdc1884fc8fdb41ac32ab725db3` at `docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/P3BSmoothOuterCoprime.lean`.

## Exact missing bridge and prerequisite order

1. **Same fixed smoothing and actual finite carrier.** The current Cauchy entrance allows arbitrary `psi` with positivity/plateau hypotheses; those hypotheses do not imply smooth coprime counting. Supply its Schwartz realization, negative-axis vanishing, global quadratic Fourier bound, and `F̂(0) = (∫psi : ℂ)` for the same fixed profile. `CommonSmoothCutoff.schwartz_norm_le_rapidDecay (F̂) 2` provides the qualitative fixed Fourier constant once the profile is fixed. A late targeted lookup found the better fixed-profile candidate `ImbalancedChen.Part3.GevreyCutoff.cutoff` with its `cutoffSchwartz`: the source already proves the exact support and plateau. Verify that module and instantiate the same cutoff in actual S1, rather than assuming arbitrary `psi` is smooth.

   The actual carrier is `Icc (ceil(V/2)) (floor(5*V/2))`. The Gevrey cutoff's exact `[1/2,5/2]` support leaves only the scaled natural-carrier dictionary to prove. By contrast, `CommonSmoothCutoff` advertises only support `[M/2,3M]`; if that older bump is chosen, its center `3/2` and outer radius `1` permit a sharper support proof, but that bridge is absent. Do not equate the two cutoff definitions. The ordinary bump's Schwartz decay does not establish the manuscript's Gevrey-2 derivative statement. The dedicated Gevrey module explicitly proves a coarser order-four derivative estimate and separately proves the log-fifth tail consequence; its stronger consequences require their own dependency/compilation acceptance, not inference from this audit.

   Exact additional candidate signature, in `ImbalancedChen.Part3.GevreyCutoff`:

   ```lean
   theorem cutoff_fourier_log_five_tail (D : ℕ) :
       ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, 0 < t → ∀ H : ℝ,
         (Real.log x) ^ 5 ≤ t * H →
         Summable (cutoffFourierTail t H) ∧
           (∑' h : ℤ, cutoffFourierTail t H h) ≤ 8 * x ^ (-(D : ℝ))
   ```

2. **Literal S1 pair expansion.** Expand `‖Σ_r eta(d,r) C_r(m)‖²` with conjugation on the s coefficient, combine the two m-coprimality indicators into modulus `N=ell*r*s`, and identify the alpha sums with `mass a.alphaCarrier a.alpha ell r`. This should yield an exact difference between the complex cast of actual S1 and `(V*h0 : ℂ)*mainBlock` as the original q,d,r,s sum times the scalar remainder
   `Σ_{m∈smoothMajorantCarrier V,(m,N)=1} psi(m/V) − V*h0*φ(N)/N`.

3. **Pay the original weighted scalar errors.** The scalar supplier leaves the explicit cost
   `2*Cpsi * Σ_{q,d,r,s} |psi(q/Q1)|*|eta(d,r)|*|eta(d,s)|*|B_r|*|B_s|*τ(ell*r*s)/(φ(ell*r)*φ(ell*s))`.
   It must be bounded by `C*U²*(log x)^E/(Q1*2^j)` uniformly over actual blocks. Available inputs are the original alpha norm bound, accepted `literalLambda_norm_le` (at most `τ(d)τ(r)`), ordinary divisor submultiplicativity, `n ≤ φ(n)τ(n)`, accepted `principalVariance_rough_divisor_mean`, and actual carrier lower bounds/caps. These can retain the reciprocal q,d factors and pay divisor powers by means. No inspected theorem performs this aggregate for S1. A pointwise `x^epsilon` or a free assumed block-error budget would not establish the displayed manuscript logarithmic error.

**Next bounded target:** verify/reuse the scalar primitive mean at its exact current dependency boundary, then prove the finite S1-to-`mainBlock` remainder identity and the explicit weighted error bound. Keep `ana:cross`, `ana:square`, E1/E2, the smooth tail, and the later Gevrey Fourier-tail supplier open.

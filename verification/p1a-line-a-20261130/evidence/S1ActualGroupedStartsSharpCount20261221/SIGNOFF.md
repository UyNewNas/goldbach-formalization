# S1 lower: actual grouped start-count consumer of F075 and sharp F043.lower

**Signoff, source mathematics relative to the registered inputs:** for the actual frozen starts and every $\eta>0$, all sufficiently large even $N$ satisfy

$
3\Upsilon_1(N)+\Upsilon_2(N)\ge
\left(G_{\rm ord}+\frac3{32}+\frac{5900940623085383187303}{2^{80}}-\eta\right)H_N,
\qquad H_N=\frac{C_NN}{(\log N)^2}.
$

This pays a genuine count, not only a raw or physical density. It is one positive group in the S1 lower ledger, not $h_{\rm Lower}$ or the full frozen F089. No compiler or new numerical replay.

## Actual source, common choice, and two independent coefficients

- Pinned common raw constructor: [P5OriginalLowerGainBaseline.lean L90–157](https://github.com/UyNewNas/goldbach-formalization/blob/5b7c4be930050e0b83852aa5cc0643682bf10d39/ImbalancedChen/P5OriginalLowerGainBaseline.lean#L90-L157), Git blob a3c3f2ad3c11b8801b01b09d6e117d57caa70e67. It fixes the common actual $T_a,T_h,m,e,r$ (write $r$ for the Lean root buffer named rho, not a divisor coefficient), strict licensed history and the exact original restored sourceBank in the second start. Use this constructor once at half the desired density tolerance.
- On this already fixed raw witness, choose $\zeta$ below the original positive whole-word reserves and then $\epsilon_{\max}\le\min(10^{-4},\zeta/(1000\nu))$, $\nu=249/448$, as required by [d0951dd](https://github.com/UyNewNas/goldbach-formalization/commit/d0951dd21c522164c13952c8660e8b6f5bd245e2). The checked original [P5OriginalLowerSourceCommonPhysical.lean L28–62](https://github.com/UyNewNas/goldbach-formalization/blob/3eb95ab77307524d718ac1028600e098b04ad84f/ImbalancedChen/P5OriginalLowerSourceCommonPhysical.lean#L28-L62), blob 3d4c664a7a44b458cc72c26a849ccf1dc77ffbea, chooses $\epsilon$ and is **then universal** in the actual raw $T_a,T_h,m,e,r$, so instantiate the same already fixed witness. It provides one common fine $\tau$, physical norm/pointwise minorants and density allowance. This proves the compatible pre-$N$ quantifier order; do not independently re-call a combined existential after choosing $\zeta$ and thereby silently change the raw witness. [F075 verified reuse](https://github.com/UyNewNas/goldbach-formalization/blob/21bdf105d946273d2882c615b30f5e6e0b8d9aff/verification/p1a-line-a-20261130/evidence/F075S1VerifiedReuse20261221/SIGNOFF.md) pins per-start physical block F075V4CommonPhysicalEach.lean Git blob 10919c8f309150201e7492dd522b992f432b0f61, L76–120, 211–257; that audit accounts for signs and the two separate beta and rounding directions.
- The same-order recombination is exactly the proof in [P5OriginalLowerSourceFullBaseline.lean L47–77, L89–138](https://github.com/UyNewNas/goldbach-formalization/blob/5b7c4be930050e0b83852aa5cc0643682bf10d39/ImbalancedChen/P5OriginalLowerSourceFullBaseline.lean#L47-L138), blob e65b570a8d264a7cf3b7be730f97c00e735960ff: raw and physical half-budgets add; its L69–73 is already the S1 grouped lower **density** with the second start third gain and restoration. The physical arrays $\rho_a,\rho_h$ are the two realised lower beta compilers (even ALL and odd ANY of integer fibres, with each correct sign-specific beta), and their individual supports, carried through the next step, need not be equal. Neither array is the upper S1 $\rho^{\rm up}$, a V4 real-lift upper policy, an ALL16 marked output, or an average of the two starts.

## Physical minorant to actual primes, using d095 sharp

Write $D_j(N)=\sum_d\rho_j(d)/\varphi(d)$ for $j=a,h$, with exactly its actual support and coefficients. The genuine cutoffs [P5OriginalStartsCommonBetaCount.lean L22–26](https://github.com/UyNewNas/goldbach-formalization/blob/3eb95ab77307524d718ac1028600e098b04ad84f/ImbalancedChen/P5OriginalStartsCommonBetaCount.lean#L22-L26), blob 1c0f43f97bf97c906b0235c05ebc7799a81dbda8, are $N^{417/5000}$ and $N^{19/125}$. On the original additive-prime carrier $p<N$, $(p,N)=1$, deleting sieve primes dividing $N$ is harmless because $(N-p,N)=1$. Hence the F075 pointwise minorant is bounded above by exactly the original $Y_1(N-p)$ or $Y_2(N-p)$. No mark, mask, physical cutoff or observed prime carrier changes.

Invoke [d0951dd §1, §3–4](https://github.com/UyNewNas/goldbach-formalization/commit/d0951dd21c522164c13952c8660e8b6f5bd245e2) separately on the same fixed arrays with the same physical witnesses above, on sharp singleton primes. It supplies the exact *signed* coprime-centred sum $O_A(N/(\log N)^A)$, not an unsigned count or a transfer from the two-prime positive upper ramp. The finite sum of omitted $p\mid N$ contributes $O(N^{o(1)})$ to the divisor side: at most $\omega(N)$ values, $\sum_{d\mid N-p}|\rho_j(d)|\le\tau(N-p)$ and $N-p\ne0$ since $p<N$. On the mean side one can use the direct identity with the complete prime set: for each active $d$, its coprime prime count equals $\pi(N^-)-\#\{p<N:p\mid d\}$. The difference of the weighted total from $\mathrm{li}(N)D_j(N)$ is bounded by

$
|\pi(N^-)-\mathrm{li}(N)|\sum_{d\ll N^{299/500}}\varphi(d)^{-1}
+\sum_{d\ll N^{299/500}}\omega(d)\varphi(d)^{-1}
= o(H_N).
$

Indeed the sums are $O(\log N)$ and $O(\log^2 N)$, respectively, by the totient mean and $\omega(d)\ll\log N$, and use PNT with arbitrary fixed log saving. Further removal of $p\mid N$ on this side costs $O(\log^2 N)$. No sign assumption on either individual $D_j$. The pointwise comparison plus the **same** signed discrepancy thus gives $\Upsilon_j\ge\mathrm{li}(N)D_j-o(H_N)$ for $j=1,2$. Sum with weights $3,1$, use the grouped physical density and $\mathrm{li}(N)\log N/N\to1$. Common tolerances and the maximum of all fixed large-target thresholds give the claimed every-large-even result.

## Exact grouped value, no new finite certificate

The original [P5OriginalLowerGainBaseline.lean L59–81](https://github.com/UyNewNas/goldbach-formalization/blob/5b7c4be930050e0b83852aa5cc0643682bf10d39/ImbalancedChen/P5OriginalLowerGainBaseline.lean#L59-L81) gives the mathematical, pre-quarter normalization

$
G_{\rm ord}
=3(4/a_{\rm s})\,\bar f(\nu/a_{\rm s})+(4/h_{\rm s})\,\bar f(\nu/h_{\rm s}),
\quad a_{\rm s}=417/5000,\quad h_{\rm s}=19/125,\quad \nu=249/448 .
$

This is the **grouped** replacement for $3savedL_1+savedL_2+B_{\rm ord}-H_{\rm rem}$, no new separate L1/L2 correction. The prior checked original_grouped_ordinary_factor_endpoint certifies this saved group is at most $G_{\rm ord}$, with the two exact directed Q112 queries 51875/7784 and 31125/8512 in [S1 C-line README L295–318](https://github.com/UyNewNas/goldbach-formalization/blob/784b1b791262033a9b0ad9a2805f11c5e54acea7/docs/dev/20261202-s1-c-budget/README.md#L295-L318). The exact saved ordinary changes are in S1 budget JSON Git blob 228e46731d50e389fd3045176c3e64e04f018149. The existing 3/32 theorem three_div_32_le_lowerGainFullThreeIntegral_second applies to every original $S_h$ with second-start role (same README L489–522, strict and independent kernel receipts, endpoint no replay). The sourceBank floor $5900940623085383187303/2^{80}$ uses its original factor 4, previous F073 final and at_rho common witness (F075 note §§2–3). This is $T_h$ in pre-quarter units, **not** already divided by 4. The other five original nonnegative gains can remain uncredited by P5OriginalLowerGainBaseline L160–174 without deleting any physical action. The single Chen quarter appears later in the true eleven-term sum; no additional reserve or table gain is contained here.

Thus the genuine start input of the live cheap C-line budget is now paid in its own arithmetic carrier. For $A_N=3\Upsilon_1+\Upsilon_2+\Upsilon_5-\Upsilon_3-\Upsilon_4-2\Upsilon_7-\Upsilon_8-\Upsilon_9$ this pays the first group only. It does not certify the full U3/U4, L5, or shifted upper costs, nor the separate enhanced L6 and same-mask U10+11 net. Those remain separate until individually or jointly supplied in their true directions.

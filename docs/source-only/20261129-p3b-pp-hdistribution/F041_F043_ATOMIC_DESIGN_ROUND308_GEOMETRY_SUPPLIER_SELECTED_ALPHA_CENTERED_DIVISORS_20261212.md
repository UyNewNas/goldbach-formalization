# R308 — actual geometry supplier and selected-alpha centered divisor payment
Baseline R307 f481bc935f239741e273a77a4a7619e1f57474dd. DESIGN ONLY. Frozen 1106, S1/S2, original eight ClassicalInputs, literal alpha/beta, signed Full87 W/rho/keep/tag, owners and physical cuts unchanged. No new external input, production edits or Lean/kernel acceptance.

## A01 Recover actual geometry normalization without missing imported file
Read P3BM001ActualSquareE2W4B15NegativeMarked blob c0d1e9c3be6727fb465480acb79046f36161ddf0. Exact existing theorem f041B15_modulusTerm_tsum_eq (Phi : R -> C) (z n : N) (h : Z):
 sum'_(d:N+) modulusTerm Phi z n h d =
 sum'_(d:N) if 0<d and z.Coprime d then
 (1/(d sqrt z)) Phi(spectralArgument 1 n |h| z d) cuspOneMatrixSum z d (n:Z) h
 else 0.
 Its proof unfolds modulusTerm, spectralArgument, zeroModulus; proves pointwise equality on positive subtype then exact support reindex. Despite file name NegativeMarked, THIS declaration quantifies every signed h and every Phi, no negative-h premise. Hence it is an actual supplier for geometry z l Y0 m n in sourceTrace fcd1b015e6ca2bfed6361dead6adca27e8a36ced, both signs, with Phi=spectralTest l Y0, h=m. No new proof of this finite/reindex step needed. Combine with R306 exact unit double cosets and physical phase theorem 84c54052412a8b1980203929c96a4acfd5776787 to express geometry literally as
 sum'_(c>=1,(c,z)=1) (1/(c sqrt z)) spectralTest(l,Y0)(spectralArgument 1 n |m| z c) e(m/z) S(n inverse(z),m;c).
 This identifies weight 1/(c sqrt z), exact coprime gate and signed phase; absolute value only in Bessel argument, not in Kloosterman mark or cusp phase. Use original phase adapter R307 to factor e(m/z) whenever actual classical transformed trace is stated in new frame; no separate diagonal term introduced (reuse registered trace audit). This repairs R306/R307's missing *geometry normalization supplier* lookup via an actual downstream theorem, not a fresh read of original imported file. The original Part3OriginalOppositeMarkedKuznetsov file still returned 404 on attempted historical/root/overlay lookups; no claim independent re-check of its definitions or of external Drappeau theorem itself. Same classical full spectral family and final equality to actual mixed trace still OPEN. Do not infer arbitrary singleton spectral identity from negative packet theorem: only the displayed geometry reindex is unrestricted in h and Phi. No reproof of existing accepted ancestors.

## B01 Center each physical divisor of the primitive kernel before Cauchy
Read actual medium prefix 99d02c652998614dc047e3a5cd9ba76e98c5f8c8, role SW 7ed544ce449607fed83609d72fb4d4084c4a11c2, low conductor amplitude 7474216902ba26730a5aaf2245478a55978ecb8f, original low pool a67a11b236d2c2180f34a6f52ebe821e0dea728a, B_EXTERNAL_INPUTS R03/R05. Use R307 exact post uv=N deletion amplitude F(v)=sum_(f in band) w_f sum_u alpha(u) K_f(uv)1_(uv!=N), T_D=sum_(v<=V)|F(v)|^2. Actual U,V prefixes, UV<=CN, U,V>=N^a, U<=N^.335, |alpha|<=1, beta energy <=V log^C N; original f>H* squarefree coprime N and |w_f|<=log^C N. For f>1 write f=h ell, squarefree disjoint factors. Exact identity
 K_f(uv)=1_((uv,f)=1) sum_(h|f) mu(ell)/phi(ell) [1_(uv=N mod h)-1/phi(h)].
 The extra center sums to (1/phi(f))sum_(ell|f)mu(ell)=0. h=1 term identically zero. Define F_lo(v) by keeping h<=J0 in this actual centered expression, and F_hi by h>J0; both retain signed w_f, unit masks and uv!=N. Choose J0=floor(min(U,V)/log^B N), B sufficiently large fixed before data (>=1 eventually). Goal pay V log^C N ||F_lo||_2^2 <= N^2/log^A N for arbitrary required A. This is a payment INSIDE the R306 Cauchy route, not the earlier R299 aggregate direct physical short discrepancy.

## B02 Remove only the alpha inducing unit mask in F_lo
On each h,ell retain 1_((v,f)=1) exactly, replace 1_((u,f)=1) by 1_((u,h)=1). For alpha nonzero, any difference has a prime p|u, p|ell, p>Y by original roughness. For fixed u,v with uv!=N, absolute kernel difference after summing over f,h is <=log^C N times
 sum_(p|u,p>Y) [sum_(h|uv-N) 1 + sum_(h<=J0)1/phi(h)] * sum_(ell<=Q,p|ell,squarefree)1/phi(ell)
 <= (log^C N)/Y * (tau(|uv-N|)+1).
 Here original disjoint squarefree conditions give 1/phi(ell) sum over multiples p <=log^2 N/(p-1); dropping all other restrictions only in positive majorant, sum over p at most log N/log 2. The center term uses sum reciprocal totient, no factor J0. Thus sum_v |error(v)|^2 <= U sum_(u,v)|per-u error|^2 <= C U N log^C N/Y^2 by R307 fixed divisor moments (tau(n) tau(|n-N|)^2); uv=N excluded. Restoring beta norm gives <=N^2 log^C/Y^2, arbitrary fixed log precision. No v mask deletion, no assumption that the enlarged v prefix is rough.

After mask deletion, put
 A_h(v)=sum_(ell:h ell in band) w_(h ell) mu(ell)/phi(ell) 1_((v,h ell)=1).
 Then |A_h(v)|<=log^C N, and A_h(v)=0 for nonunit v mod h. Restore uv=N ONLY for the lo term at paid cost: for each v|N at most one u, contribution <=J0 log^C N since centered indicator bounded by 1. L2 square cost <=tau(N) J0^2 log^C N; after beta energy V and J0<=U, <=C N U tau(N) log^C N, fixed power saving since U<=N^.335. The actual F_hi keeps uv!=N. Therefore F_lo may be estimated by
 sum_(h<=J0) A_h(v) Delta_h(N inverse(v) mod h),
 Delta_h(b)=sum_(u congruent b mod h) alpha(u) - (1/phi(h))sum_((u,h)=1)alpha(u), b unit.
 For v nonunit take the term zero. Original alpha is unchanged, no SW for a modified rough approximation.

## B03 Split selected-variable discrepancy by its OWN character conductor
 For squarefree h<=J0, Delta_h(b)=1/phi(h) sum_(chi mod h nonprincipal) chi(b) conjugate-convention amplitude A(chi), A(chi)=sum_u alpha(u) conj chi(u). Use actual auxiliary SW R05 on selected alpha, not on beta or on product sequence; source bdhAmplitude_lowConductor_le with auxiliary r=1 gives |A(chi)|<=R E tau(h) for cond chi<=R, E<=C U/log^L N for arbitrary fixed L when R=log^K N fixed K, by actual family UniformAuxiliarySW and scales. Character count <=R^2 as in existing low pool. Thus total of low-character part across h<=J0 pointwise in v is <=C R^3 E log^C N, using sum tau(h)/phi(h)<=log^C N by fixed divisor means. Choose L after K and owner precision; restored L2 square cost V^2 R^6 E^2 log^C <=N^2/log^A N. No need to assert each Delta_h small separately.

For high conductor d>R, dyadically split h in (J,2J] (intersect h<=J0) and d in (F,2F] (intersect d>R). Write h=d r squarefree, (d,r)=1. The primitive inducing character mod d is unique. Parseval on unit group of h gives
 sum_(b unit mod h)|Delta_h^high(b)|^2 = 1/phi(h) sum_(chi cond>R)|A(chi)|^2.
 For a fixed primitive chi* mod d, its amplitude with full h-unit mask is exactly
 A(chi)=sum_(s|r) mu(s) conj(chi*(s)) sum_(x<=U/s)alpha(sx) conj(chi*(x)).
 Cauchy costs tau(r), and |alpha|<=1. This identity is used BEFORE any large sieve, with actual integer divisibility subsequences. Apply original registered multiplicative large sieve R03 to sequence alpha(sx), length floor(U/s) (if zero length the sum zero), moduli d in (F,2F] and primitive characters, unweighted sum bounded by weighted d/phi(d) sum. Therefore for each d band,
 sum_(J<h<=2J) 1/phi(h) sum_(chi cond in (F,2F]) |A(chi)|^2
 <= C log^2 N/J * sum_(r<=2J/F) tau(r) sum_(s|r) (U/s+4F^2) U/s.
 Dropped constraints on d,r only in positive energy majorant. For j=1,2,
 sum_(r<=X) tau(r) sum_(s|r) s^-j
 <= sum_(s<=X) tau(s)s^-j sum_(t<=X/s)tau(t)
 <= C X log(2X) sum_(s>=1) tau(s)/s^(j+1)
 <= C' X log(2X),
 using tau(st)<=tau(s)tau(t) and elementary convergent divisor Dirichlet series. Thus energy bound <=log^C N (U^2/F+F U). Sum dyadic conductor bands, including first clipped one with F>=R/2, last F<=2J, to obtain
 sum_(h band) sum_(b unit)|Delta_h^high(b)|^2 <=C log^C N (U^2/R+J U).
 This is a new selected-alpha distribution energy bound, not R289's two-sided large-sieve shell, and uses only originally registered R03. No arbitrary subpower multiplicity.

## B04 Full short centered-divisor amplitude payment
For each h band J<h<=2J, h<=J0<=V, each unit b=N inverse(v) mod h appears at most V/h+1<=2V/h times in v<=V. Here gcd(N,h)=1 from original physical support, so map is unit permutation. Consequently
 sum_(v<=V) |sum_(h band) A_h(v)Delta_h^high(N inverse(v))|^2
 <= C J log^C N sum_(h band) (V/h+1) sum_(b unit)|Delta_h^high(b)|^2
 <= C V log^C N (U^2/R+J U).
 Cauchy on h band and bound on A_h, not a claim that A_h is independent of v. Sum dyadic bands by Minkowski or Cauchy, absorbing fixed log factors:
 ||sum_(h<=J0) A_h Delta_h^high||_2^2 <= C V log^C N (U^2/R+J0 U).
 After restoring beta energy this is <=C (UV)^2 log^C N (1/R+J0/U) <= C N^2 log^C N (1/R+J0/U).
 Choose R=log^K N and B large relative to desired precision A and fixed log losses; SW precision chosen last. Together B02/B03 yields boxed new payment
 betaEnergy * ||F_lo||_2^2 <= C_A N^2/log^A N.
 This applies to all actual roles including selected Mobius; no long free-slot or occupancy hypothesis. Original selected auxiliary SW essential to the low conductor part. All choices uniform before rows/owners, original 13 owners/36 log^2/log^14 restoration paid by stronger A. H*=original high physical conductor threshold unchanged, J0 is internal selected-variable scale, not a new physical q cutoff.

## B05 Remaining exact amplitude and relation to R306/R307
 By triangle in L2, sufficient to pay betaEnergy ||F_hi||_2^2 <=N^2/log^A N with adjusted constants. F_hi uses original weighted sums of centered divisors h>J0, including h=f. This is a NEW alternative pruning of the full amplitude; R306/R307 already paid sectors in the full original kernel's square, but their complete-period cancellation is NOT automatically inherited by the separately truncated hi kernel, because centering a proper subset of divisors and masks can change local means/correlations. Do not add these payments as if independent partitions of the same quadratic expansion without a proof of transfer. Direct signed sum alternative retained. The remaining high-selected-divisor correlations still need genuine cancellation and this is not completion of F043. No new external premise. No changes to signed W, actual roles or original cutoff.

## Terminal
F041 recovered exact actual geometry weight and signed argument supplier via existing B15 unrestricted geometry reindex, remaining actual classical same-family trace/sieve binding OPEN. F043 exact centered divisor split, rough alpha mask error paid, original auxiliary SW and multiplicative large sieve give entire h<=min(U,V)/log^B N amplitude payment in beta-Cauchy formulation. Remaining high h cancellation OPEN, no unjustified transfer of prior sector payments. No production edits, new assumptions, Lean compile/kernel or complete formula credit. construction_ready=false.
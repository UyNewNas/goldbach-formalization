# F086 V9 — actual signed ordinary PP supplier cut (rank one), shared F041/F043

Baseline c9e8f326df533f6f0a42ecffd5cbc4538425fe48. Design only. No new Lean declarations, compile jobs or numerical runs. F086 remains S1-scoped, original endpoint retained. Formula locks read at **short** branch docs/FORMULA_SUPPLIER_MAP.tsv (not a short/ directory in working branch): F023 real-Full87-unclosed; F037 source-only-actual-density-unclosed; F041 partial-E1-not-full-PP; F043 unproved-target-not-theorem; F086 conditional-requires-real-estimates. These labels are the lock's source annotations, not a fresh compiler audit. F041/F043 are shared suppliers, not new F086-owned spectral projects.

Sources pinned paper b09e5791235ea2249ebc100db9d728251b276efa:
- proof-library/source/prefix-sieve-interface.tex (actual ordinary modified weights at residual level, signed rough atom formula, factorial restoration, low/high rank, moving residue and tail).
- proof-library/source/own-chen-table-insertion-chain-20261009.tex §2–3 (same level real marked families and all descendants).
- proof-library/source/distribution-prime-product-completion-20261010.txt §§1–3 (exact PP conditional on actual finite coefficient compiler and restricted M).
Current Lean source checked: Part3DistributionTargets.lean 178e0fa5acc4f1c5b77b1ff0a3d6b933c9ef3fe6 (RestrictedMediumObligation, MediumAdmissible, UniformPrimeProductTarget; these are Props not proved conclusions), Part3E1CompletedAggregate.lean (partial E1), P5OriginalOrdinaryCommonBetaModel, P5OriginalOrdinaryPresievedSigma, P5OriginalOrdinaryPresievedQuotientUpper, P5OriginalJointPresievedCompiler, P5OriginalJointPresievedCentrePayment. Existing four-prefix presieved compiler is an actual UPPER majorant at its particular row levels, not a generic signed two-sided all-depth modified linear sieve atom expansion. No independent kernel receipts obtained this round.

## 1. Exact real leaf and rank-one reduction

Fix one original admitted chart C, total level Q=N^nu (do not use arbitrary tuple-dependent total level), fixed finite marked arity r, positive constant chart weights sigma, ordered prefix intervals I_i and original branch. Choose cutoff z=N^u below retained old ceiling, buffered residual R=N^(nu-Tplus-20delta), and actual modified lower OR upper weights rho_R^sign at R. Denote residual coefficient lambda_N^sign(d), supported only on d|P(z), (d,N)=1. Retain original sign, small-prime beta, factorial and any centre correction. Define the complete pushforward on q=b*d
 c_N(q)=sum_{(marked b,d): b*d=q} sigma(b)*lambda_N^sign(d).
This is a finite sum identity for ANY test F(q): sum_{b,d} sigma lambda F(bd)=sum_q c_N(q)F(q). It is the SAME coefficient in count, mean and discrepancy, not merely a support envelope. If distinct marked old slots have ordered disjoint intervals and cutoff<min old primes, the old slots are exactly the r largest primes of q (when squarefree); hence b,d reconstructed uniquely within fixed chart. If repeated interval labels or multiple original occurrences, retain multiplicities and use bounded rank/label count, not false injectivity. Never choose the branch separately for each q. For original chart boundary faces use V7 strip treatment; S1 unmasked does not require arbitrary E filter.

Define D_N(q)=pi(N;q,N)-pi(N)/phi(q), with pi count of primes <=N. At even N>=4 there is no prime N, so strict <N matches. For q>=1, (q,N)=1, if p≡N mod q then (p,q)=1. For any prime p, failure of (p,q)=1 iff p|q. Let W on the Part3 labelled rank-one tuple be 1 on p<=N (cap P=N). The bijection Fin1→Fin(N+1) ↔ Fin(N+1) maps labelledProduct to p. Hence the exact PP error for the SAME c_N is
 PP_1(N,c,W)=sum_q c_N(q)[pi(N;q,N)-(pi(N)-omega_N(q))/phi(q)]
             =sum_q c_N(q)D_N(q)+sum_q c_N(q)omega_N(q)/phi(q),
where omega_N(q)=#{prime p<=N:p|q}. q=1 gives zero and needs no special division exception. In Lean use finite sum bijection via index0 and product over singleton, then expand coprime indicator using primality. This supplies an exact adapter from rank-one F043 to the ordinary signed prime remainder; not a new spectral assertion. For centre exclusions use actual chenQuotientPrimeAPError / chenCentrePrimeAPCount definitions at the true carrier, with existing presieved centre payments only where their exact inputs match; for other descendant leaves reproduce source arithmetic bound at actual support. Do not discard small-centre term merely because it is not in PP.

## 2. Explicit uniform elementary payments for rank-one smooth transport

Let total support q<=N^theta, fixed theta<1, complete coefficient |c_N(q)|<=C0 for each fixed atom or finite chart (proof below; if using divisor-bounded variant, use fixed divisor moment estimates instead, not a silent constant bound). Then
 sum_{q<=X} 1/phi(q) <= e*(1+log X) (X>=1).
Proof q/phi(q)=sum_{d|q} mu(d)^2/phi(d) by Euler factor p/(p-1)=1+1/(p-1); sum q=dm, harmonic bound <=1+log X; sum mu(d)^2/(d phi(d)) bounded by product_{p<=X}(1+1/(p(p-1)))<=exp(sum_{k>=2}1/(k(k-1)))=e. This finite Euler product and telescoping need no analytic prime theorem. Also omega_N(q)<=log q/log 2, by product of distinct primes divides q, so sum |c_N| omega_N(q)/phi(q)=O(log^2 N). Convert from pi(N) to actual trueLi(N) using ordinary prime number theorem with arbitrary log power (a source input): |pi(N)-li(N)| sum |c_N|/phi <= O_A(N/log^A N) by using A+2 first. This conversion retains original full singular/local density and is not a substitution of coprime mean by total mass without payment.

The F043 source requires fixed positive prime cutoff and smooth geometric W. Rank one can use a direct loss bound, avoiding a sharp arbitrary signed coupled domain theorem. For lower omitted p<=Y=N^(1-kappa0)*O(1), each progression count <=Y/q+1 (also q=1); exact coprime mean <=Y/phi(q). Sum absolute errors over q<=N^theta:
 <=C0*[Y(1+log N)+N^theta+e Y(1+log N)].
With fixed kappa0>0 and theta<1 this is O_A(N/log^A N) for all A. This also pays any p<N^a_* omitted by a fixed positive floor, as long as a_*<1. Upper sharp cutoff p<=N: for target A choose B>A+3, smooth transition of width N/log^B N, bounded in [0,1], equal 1 below N and 0 above N+width (or inner smoothing). Its Euler derivatives up to any fixed order are O(log^{B*order} N); smooth trim near lower power boundary as in PP. The changed interval has length <=N/log^B N+1; integer progression count <=length/q+1, so same bound with Y replaced by interval length gives O_A(N/log^A N). Use actual cap P>=N+width if outer smoothing and sum over p>N included in PP; if cap=N use inner smoothing to avoid that. Fix smooth family after requested A, before N; F043 must allow these actual fixed polylog derivative exponents. If its uniformity is only for a fixed derivative class, choose source's interval-uniform variant instead, or show that class permits this exponent; do not use circular constants. Ordinary rank-one W has no additive-prime test or arbitrary arithmetic filter. Positive switched W rank>=1 retains original fixed monomial/order geometry, not this W. For weighted atoms after HB, collisions require divisor-weighted bound below; the easy raw cutoff smoothing uses bounded c_N prior to HB, not an unproved bound on HB transformed coefficient.

## 3. The actual ordinary signed atom, with both signs retained

Original prefix-sieve-interface.tex §prefix-atom: choose construction precision small after fixed strict chart margin and z. For each residual sign, actual lambda_N is finite scalar sum of rough prime tuple convolutions restricted to squarefree rough product, convolved with small beta supported on k|P(w), k<=R^O(eta), |beta(k)|<=1. Exact atom coefficient, original reciprocal factorial, finite total restoring scalar norm must come from actual residual modified linear-sieve expansion. This is a manuscript input/derived identity to formalize, not a consequence of ordinaryRetainOdd or pointwise upper majorant alone. Current P5OriginalOrdinaryCommonBetaModel proves specific upper common-beta decomposition and native/presieved difference. Need actual LOWER as well for W1/W2 negative ordinary terms and Buchstab. Do not construct a lower by negating an upper weight. For child at w<2 use lower count>=0 (no lower sieve) as V7. For anchor at 6 and other positive arguments use actual A,a source multipliers.

Append marked prime slots to each genuine residual atom; at actual fixed ordered box, Tplus upper bound of old prefix exponent, R=N^(nu-Tplus-20delta). For each new residual slot with local well support <=R^(1+c eta), concatenated square test <=N^Tplus * R^(1+c eta) <=N^(nu-19delta) after eta small relative to delta and nu-Tplus; original prefix full tests already <N^(nu-20delta). For selected branch old selected slots remain fixed; after them every later remaining-square test equals full square test (selected mass+all previous unselected = sum all earlier slots). For W keep future-third cap and original top slots: r>=4 at F086 roots; new primes below smallest old slot, third unchanged. For all descendants below original ceiling, largest slot<=d=59/250<e=57/224, and total level<=Lambda=153/256. Do not use the actual K-specific 19/96 bound for this family. Original fixed buffers cover mesh enlargement and small beta, with strict positive margin. For classical state complete support below half with margin; no enhanced factorization requirement.

Atom coefficient bound: refine finite common disjoint interval alphabet; for each product of m rough primes ordered tuple representations <=m! (including repetitions; unique multiset prime factorization). m is fixed by positive rough cutoff N^a_rough and complete support<=N^theta; beta's small/rough split unique. Hence |atom coefficient|<=m! before its fixed scalar; total scalar norm finite. Each atom's label multiplicity is counted; different chart old b labels with fixed arity and positive floor similarly bounded. The actual small beta is one-bounded, can be signed, its support not replaced. This proves C0 used in §2 for literal finite atom family after exact expansion, not any arbitrary modulus rho.

## 4. Low rank versus actual high rank

For rough rank 2 with ordered exponents x>=y, x+2y<=nu plus buffered loss. Then x+y<=(nu+x)/2 <=(Lambda+e)/2=1527/3584. Gap to 1/2 =265/3584. Rank 1 <=e, rank0 unit/small beta. Pick sum of actual mesh/scale/small-factor exponent losses <=265/(2*3584), gives complete support <=N^(1/2-265/7168). For actual F086 root and descendants rank >=4 since four original rough marked primes are retained, so this low-rank result is a shared table-family branch but NOT a way to bypass the actual high-rank F086 leaves. Classical branch can use absolute BV directly even for high rank if total level<half. Bounded |atom| times BV and trueLi correction suffices. At high enhanced rank require source L23 factorization and its selected extension on actual concatenated well vector, with full and selected gates. Merely support<=N^Lambda, squarefree, or |c|<=1 is insufficient.

For the actual fixed atom and each retained medium U in the original HB window, use original partition into groups J1,J2,J3 fixed over whole atom box and fixed U chart. With K_i=|J_i|!, define gamma_i=(* prime indicators in J_i)/K_i; empty group delta_1. For ANY product, <=K_i representations, so |gamma_i|<=1. Exact unrestricted identity T=(prod K_i)(gamma1*gamma2*gamma3). Original atom scalar a already includes its source reciprocal label factorial; multiply a by prod K_i ONCE. Put beta into gamma3 by unique small/rough split, preserving <=1 (use exact convention small primes <=w vs rough >w, or actual half-open cutoff consistently). The fixed scalar stays outside. q coprime N by deleting prime-divisor labels and small factors in actual weights, not by changing mean. Preserve original global rough squarefree restriction until separately paid; unrestricted gamma product may have repeated rough prime.

Collision payment: for any q divisible by p^2, p>w=N^a_rough, raw progression difference <=N/q+1+N/phi(q); for fixed divisor weight tau_C(q), sum over p>w and q<=N^theta with p^2|q, bounded by source (N+N^theta)N^{o(1)}/w. Elementary route: for fixed C, tau_C(q) <=N^eps and q/phi(q)<=N^eps for q<=N^theta eventually (choose eps<a_rough/4). Sum 1/q over p^2 multiples <=(1+log N) sum_{k>w}1/k², and number <=N^theta sum 1/k². Thus power saving. AFTER HB expansion use same divisor-moment bound with true complete product multiplicity and |log| factors (fixed order; source §3). In particular cannot use raw unweighted collision error in place of weighted one. Product=N exact atom in general PP treated separately by source; rank-one p=N impossible for sufficiently large even N. Keep the full original local presieve product, including deleted target primes, in density evaluation.

## 5. Exact F041/F043 handoff

F041 requires actual RestrictedMediumObligation family (not merely E1) from Part3DistributionTargets:
 fixed B,C0, sigma,kappa,c0; 0<sigma<1/100, 0<=kappa<=sigma/100, c0>0;
 each MediumAdmissible: scale x=U*V, c0*x<=N<=x^(1+kappa), all four M inequalities with residue N and theta=7/32, rough alpha one-bounded, complement divisor-bounded, each gamma_i one-bounded and coprime-residue support; UniformAuxiliarySW with fixed divisor order and uniform family constants.
 Output RestrictedMediumTarget: for all A>0 common C,x0, norm signedError<=C*x/log^A x. Existing E1CompletedAggregate is only E1 partial; F086 cannot claim this output.

For actual ordinary high-rank atom license F043:
 - source factorization on complete well support, including selected or W cap, not only cap bound; verify M inequalities at whole atom endpoints for each U chart after HB scale transport; retain x>=cN^(1-kappa0), x<=CN and use original precision order margin -> zeta -> sigma -> eta,kappa. Source prefix interface gives rank-one window padding and 9*zeta/16 minimum geometric surplus for largest-prime branch after replacing A0 by U; selected/W exact factorization extensions still need binding, do not assert that surplus for them without actual source proof.
 - fixed atom bank and exact restoring scalar norm from §3–4; retain coprime mean and weighted collision; auxiliary SW as original F043.
 - invoke actual PP rank-one using same c_N, then §1–2 converts to real signed ordinary error O_A(N/log^A N).
 - for switched positive family F043 uses actual labelled prime-product rank as in V3/V5, with genuine upper physical sieve coefficient from F023/F037; those are NOT the signed ordinary lower/upper modified weights. F041 shared, F043 shared; distinct actual coefficient callers and density limits. An upper count theorem U alone cannot give signed ordinary estimates.

This is the precise dependency cut: F086 owns leaf geometry/labels, actual coefficient receiver and count algebra, numeric integration, table induction; F041 owns the local medium estimate; F043 owns HB/Brun/medium insertion and uniform signed PP on each actually licensed family; shared ordinary modified linear-sieve main terms/weights need their own source-bound proof; F023/F037 own actual upper majorant/density for positive U. No new medium/spectral theorem in F086. Do not change locked F041/F043 target or assume their truth because the types exist.

## 6. Atomic route, explicit missing supplier vs local adapters

| ID | inputs | output |
|---|---|---|
| SP01 | actual fixed chart old marks and signed residual weights | complete marked coefficient definition |
| SP02 | finite pushforward | exact same coefficient count/mean/error |
| SP03 | Fin1 product and prime tuple bijection | exact rank-one PP expansion |
| SP04 | prime coprimality iff not dividing q, (q,N)=1 | exact signed discrepancy difference omega_N(q)/phi(q) |
| SP05 | finite Euler factor identity, harmonic sum | sum 1/phi<=e(1+log X) |
| SP06 | product of distinct prime divisors | omega_N(q)<=log q/log2 |
| SP07 | SP04–06, bounded coefficient | O(log² N) coprime mean correction |
| SP08 | actual PNT arbitrary log precision, SP05 | pi to trueLi correction |
| SP09 | fixed theta<1, raw bounded coefficient, interval progression | small prime-variable tail power saving |
| SP10 | fixed smooth transition and SP09 interval bound | sharp upper endpoint payment, derivative class check |
| SP11 | exact actual upper/lower modified residual expansion | source signed atom identity, open actual Lean supplier (upper partial; lower not found) |
| SP12 | old full tests, residual well support, Tplus and buffer | concatenated actual full tests |
| SP13 | old selected marks retained, later slots unselected | new selected tests equal full tests |
| SP14 | W top slots unchanged, retained ceiling | same W branch admissibility |
| SP15 | unique prime factor multiset, fixed arity, beta split | fixed complete coefficient bound |
| SP16 | x+2y<=nu, largest<=e, Lambda | explicit low rank BV support |
| SP17 | SP05–08,SP15–16, actual BV | actual low rank signed leaf |
| SP18 | actual whole atom factorization and all U charts | M gates; actual selected/W binding open, F043 geometry |
| SP19 | group factorials and small/rough unique split | exact normalized three-factor convolution |
| SP20 | fixed rough floor, weighted divisor estimate | squarefree collision power saving |
| SP21 | actual HB chart, SP18–20, SW, F041 RestrictedMediumTarget | actual F043 rank-one PP, shared supplier open |
| SP22 | SP02–10,SP17 or SP21, actual centre bound | actual signed ordinary remainder for both signs |
| SP23 | true same-residual main term A/a, actual majorant/minorant, SP22 | real ordinary averaged upper/lower estimate (source proof open) |
| SP24 | SP23 for all actual finite descendants, V7 BC14/15/29 | actual H248 licence, still conditional on unresolved suppliers |
| SP25 | SP24, V8 NT18/19 and genuine positive U | original F086 S1 terminal, not closed |

SP01–10,12–16,19–20 mathematical adapter derivations given; SP17 needs actual BV matching source; SP11,18,21,23 are genuine shared/source proof obligations not disguised as local algebra. SP22 needs exact centre binding for all descendants, SP24 needs actual certificate ABI, WS44 and seed. No complete proof design claim until those are supplied; F086 DESIGN_OPEN, construction LOCKED. No new axiom/sorry/admit/native_decide/unsafe. No claim of new compiled nodes or accepted formulas. No proof of spectral M or full PP in this commit.

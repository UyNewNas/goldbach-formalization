# R267 — cutoff Green orthogonality and actual primitive-character rectangle reduction

Baseline R266 89136c8eceeb24fe51d97145025f2a959b1e95f4; branch compared identical before writing. Design only. Preserve the frozen 1106 arithmetic family, same eight ClassicalInputs/four NumericGates, original raw hTail and Full87 boundary; no added external analytic input, production Lean edit or acceptance. R266 was itself a design-only commit, not evidence of a compile.

## A01 Cutoff Green argument for actual cross-eigenvalue orthogonality

Use R266 actual quotient Hilbert space H_z and its intended global smooth square-integrable Maass eigenrepresentatives. Use the nonnegative hyperbolic Laplacian. On Y_z=Gamma_0(z)\H, construct smooth compactly supported 0<=chi_R<=1 tending pointwise to 1, with |grad chi_R|<=C/R. Concrete construction: on the compact core set chi_R=1, on each disjoint cusp take eta((log(y/Y_0))/R), where eta=1 for x<=1 and eta=0 for x>=2, and |eta'|<=C. Since the hyperbolic gradient of log y has norm 1, the derivative bound follows; the support is in the core plus finite truncated cusps. The construction requires the actual finite cusp cover, compact truncated core, globally defined eigenrepresentatives and quotient compact-support integration by parts. These must be bound to existing quotient geometry/PDE (including orbifold charts); not inferred from positive-chart local derivatives alone. No assertion of a proved Lean library lemma here.

For Delta u=lambda u with real lambda and u in L2, compactly supported Green identity applied to chi_R^2 conjugate(u) gives
 A_R=integral chi_R^2 |grad u|^2
 =lambda integral chi_R^2 |u|^2 -2 Re integral chi_R conjugate(u) grad chi_R . grad u.
Using 2ab<=a^2/2+2b^2, A_R<=2|lambda| ||u||_2^2+4 ||grad chi_R||_infty^2 ||u||_2^2. Fatou yields grad u in L2. Repeat for v with Delta v=mu v. Compact support Green applied to chi_R u and chi_R conjugate(v) gives
 (lambda-mu) integral chi_R u conjugate(v)
 =integral (conjugate(v) grad u-u grad conjugate(v)) . grad chi_R.
Absolute RHS <= C/R (||v||_2 ||grad u||_2+||u||_2 ||grad v||_2) -> 0. Dominated convergence on the left uses |u v| in L1. Thus (lambda-mu)<v,u>=0 in conjugate-first convention. This proves cross-eigenvalue orthogonality on the actual common quotient without needing to prove a self-adjoint extension or compare abstract operator domains. It is conditional on the indicated geometric weak identity and literal globally defined PDE; no claim the local chart lemma alone supplies these.

## A02 Use existing projection transport; exact boundary

If two families are complete orthonormal bases of the SAME actual allFrameCuspSubspace, with the above global eigenfunction identities and same quotient measure, then each lambda closed span is identical: expand a vector from one basis in the other, all coefficients at mu!=lambda are zero by A01, and reverse. R266 common orthogonal projection of both packet Riesz vectors then gives identical block trace and row energies, R265 summability supplies the signed trace transport. No new spectral existence/completeness theorem or normalization result. Remaining obligations: actual quotient cutoff/Green/PDE bindings, existing nonzero probe candidate acceptance, actual completeness and normalization bindings for the source families, same holomorphic/continuous source, eight registered proof terms and genuine F041 return. Do not replace actual S01-S08 by a new axiom. No numerical gate change.

## B01 Exact primitive character projector on original high one-free carrier

Use the exact R265 normalized Q_n(j)=prod_(p|n)(1_(j=-N mod p)-1_(j unit p)/(p-1)), n squarefree rough unit N, Q~q in [const*N^.52,C*N^.6], K~N/Q, n~X<=C sqrt N. Retain R266 literal small/rough attachment q=s*b, rho_s(b) with original H, Mobius, keep/tag and |rho_s|<=1. Use R260 gap-first finite Brun projector only on the previously paid true carrier. No new extensions of the gap scope.

Let U_n=(Z/nZ)^*, counting measure. For p|n let E_p average the p-coordinate over U_p (not over all Z/pZ), keeping other coordinates fixed. These commuting orthogonal projections give Pi_n=prod_(p|n)(I-E_p). For any vector B on U_n, and t,s units n, direct CRT expansion gives
 sum_(r in U_n) B(r) Q_n(tsr) = (Pi_n B)((-N)(ts)^(-1) mod n).
If t or s nonunit the original kernel is zero. Identity also valid if p=2: then Pi_n=0. It retains exact sign and normalization; no L2 surrogate in the equality. For any t vector a(r), the map r -> (-N)s^(-1)r^(-1) permutes U_n. Thus any rectangular bilinear contribution with t and b weights and no remaining mixed condition is exactly a pairing of a with permuted Pi_n B, bounded by ||a||_2 ||Pi_n B||_2. Parseval gives
 ||Pi_n B||_2^2 = 1/phi(n) sum_(chi=prod chi_p, all chi_p nonprincipal) |sum_(r in U_n) B(r) conjugate(chi(r))|^2.
This is the full-conductor multiplicative character sector for squarefree n. In particular, all proper CRT-coordinate modes disappear exactly. The projector has operator norm 1 if nonzero, so an abstract contraction alone cannot buy a saving. This uses only finite character orthogonality, not an external analytic estimate.

## B02 Keep actual owner intervals and Brun congruences exactly when separating

Fix actual g,n,s,c from R266, with signed coefficient b_g lambda_c. Split t by sign and residue mod c. On each residue class gcd(ts,c)=a is fixed; if a does not divide N, there is no contribution. Otherwise c'=c/a and c|N+tsb is exactly the single residue b=-(N/a)*(ts/a)^(-1) mod c' (c'=1 unrestricted). c' coprime to n because c has small prime factors, n rough. This does not require gcd(t,c)=1. Retain independent t-only restrictions.

For each t the original physical/shell/owner interval for b is an integer interval or a bounded number of pieces. On a finite dyadic tree covering the containing b range, decompose each such interval into disjoint maximal dyadic subintervals; at each depth at most two per interval. For each dyadic interval I define T_I as those t in this same sign/residue class for which I was selected. Then actual (t,b) carrier with fixed c,s is a disjoint union of rectangles T_I times (I intersect b congruence class). This identity does not discard the moving owner wall. Retain rho_s zero-extension and masks. For each rectangle R define
 A_R(r)=sum_(t in T_I,t=r mod n) actual t-only weight (unit residues);
 B_R(r)=sum_(b in I,b in required congruence,b=r mod n) rho_s(b).
The exact original selected primitive contribution after the already paid Brun gap is sum_R b_g lambda_c sum_(r in U_n) A_R(r) (Pi_n B_R)((-N)s^(-1)r^(-1)).
No extra independent phase or shifted coefficient assumed; if an actual weight is not separable t-only/q-only on this carrier, this step does not apply to that row. R266 shift-boundary payment not needed again for this alternative exact representation.

## B03 Explicit separated variance budget (not a proved saving)

Define w_R=|b_g lambda_c|, E_T=sum_R w_R ||A_R||_2^2, E_B=sum_R w_R ||Pi_n B_R||_2^2, including all actual n,g,s,c and dyadic rectangles, with all original outer weights or their explicit bounds. Then by two Cauchy inequalities |selected E|<=sqrt(E_T E_B) plus the gap error already paid at the original scope. For |t-only weight|<=1, ||A_R||_2^2<=C(1+K/n)|T_I|, since each residue has at most C(1+K/n) representatives. Across intervals at one depth each t occurs at most a fixed number of times, and exactly one residue mod c/sign. Hence for fixed g,n,s,c, sum_R ||A_R||_2^2<=C(1+K/n) K log(2Q). No factor c from the t-residue partition on this side. No corresponding automatic c-free bound for E_B: repeated B intervals/progressions for distinct t classes and owner conditions must be charged, as must s,c restoration and actual multiplicities.

Concrete sufficient target for this selected carrier is E_T E_B <= C N^2/log^(2(17+L)) N, where L is the actual remaining fixed-log outer budget, not guessed. For one unsplit rectangle per g and fixed s=c=1, n~X~sqrt N, K<<X, bounded weights, fixed divisor moments on g give E_T<=C XK log^C N. Therefore a sufficient separate E_B estimate is <= C NQ/X log^(-34-2L-C) N (since K~N/Q). On X~sqrt N this is essentially XQ with the necessary extra log saving. This benchmark is NOT the full restored budget. Trivial residue aggregation gives ||Pi_n B_R||^2<=||B_R||^2<= C Q(1+Q/X) in that model; ignoring fixed logs the resulting |E| bound sqrt(NQX) has exponent 1.01--1.05 at X~sqrt N and Q=N^.52--.6. Thus projection alone is insufficient. Neither replacing rho_s by unrestricted Mobius nor assuming the mean-square random-sign scale is valid.

Remaining genuine analytic task: a quantitative full-conductor character mean square for the actual retained rough histories and keep/tag coefficients on the exact selected progressions/intervals, with all s,c and multiplicity costs, OR a signed estimate sharper than this positive-energy reduction. No log saving is claimed. R266 exact shift reduction remains an alternative. No closure of other quotient e>1, low shells, no-free/multi-short, or complete raw hTail consumer.

## Terminal

New internal mathematical adapters: cutoff Green orthogonality (with geometric binding obligations), exact finite primitive-character rectangle identity preserving Brun and owner conditions, and explicit separated energy budget. F041/F043 OPEN. Full87 last 27408/32768 not re-censused; construction_ready=false. No Lean edit, compilation, kernel replay, formula acceptance, external analytic axiom or changes to A/C/G19.

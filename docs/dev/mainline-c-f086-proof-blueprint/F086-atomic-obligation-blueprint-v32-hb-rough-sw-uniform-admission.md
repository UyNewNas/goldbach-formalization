# F086 V32 — HB exhaustion and actual rough auxiliary SW admission

Baseline V31 6c568c10afa08573a650c35e8b4d3eb10f7ac05e. DESIGN ONLY. No Lean edits/builds, no numerical replay, preserve original S1 E=false, Seed/H248/n48/K0/B48. Source frozen b09e5791235ea2249ebc100db9d728251b276efa, distribution-prime-product-completion-20261010.txt §§1–10; restricted medium estimate remains premise M of that source, not a proved input. This note gives a concrete derivation for its HB and auxiliary SW clauses, subject to original classical SW inputs and exact source bindings. It does not prove F041 or F043.

## 1. Exact HB and all branches

For a dyadic original prime group with smooth support n<=2R, define Z=(2R)^(1/3), mu_Z(n)=mu(n)1_(n<=Z), e=delta_1-1*mu_Z. For n<=Z, 1*mu_Z(n)=1*mu(n)=delta_1(n), so e(n)=0. If (Lambda*e*e*e)(n) is nonzero, three e slots exceed Z, hence n>Z^3=2R. Thus for n<=2R the expression vanishes. Expand the cube in the commutative convolution ring; Lambda*1=log, and Lambda*(1*mu_Z)^j=log*1^(j-1)*mu_Z^j. Obtain EXACT
 Lambda(n)=sum_(j=1..3)(-1)^(j-1)binom(3,j)(log*1^(j-1)*mu_Z^j)(n).
For n=1 log vanishes, and the identity holds. Smooth psi(n/R) enforces support; the rough projector on n factors as product of rough projectors on all slots by divisibility of a product by a prime. No residual hard group cutoff. Each group has <=6 slots. Any unit slot has rough projector 1, and the log unit term is 0. Original proper prime powers are paid by source V31-style power error (for fixed positive original prime floor; for rank-one ordinary prime source first apply smooth trim, which gives that floor on retained source).

For original group scales R_i and X=prod R_i, fixed k<=kstar, choose individual dyadic owner rectangles with length L_j=2^a and slots [L_j,2L_j), upper endpoint zero in inclusive carriers. If smooth product support intersects rectangle, product of group slot lengths >=R_i/2^(7), and <=2R_i. Retain only such rectangles. Consequently complete slot scale in [2^(-7k) X,2^k X]. The complementary grouped product may need its own dyadic owner, whose length differs from the product of its individual slot lengths by at most a fixed 2^(6k) factor. Thus x=U*V lies within fixed positive multiples of X, which after V31 trim and original support lies within [c*N^(1-kappa0),C*N]. Use exact existing RestrictedResidueScale.lean blob 094e32592f1c75224855adf9a2ff41dce86e5183, eventually_restrictedResidueScale; x is complete scale, not residual quotient. All finite constants absorbed by strict power reserve.

Fix zeta>0 with 18*zeta<a_star, where each retained original R_i>=c*N^a_star and X<=C*N. Test individual dyadic length in ORIGINAL scale X:
 X^(3*zeta)<=U<=X^(1/3+zeta/4).
If present, choose first such labelled slot in canonical order. For large X all constants from x~X absorbed; x^(2*zeta)<=U<=x^(1/3+zeta/2). A log slot is divided by log(2R_i) or a uniform fixed positive logarithmic upper bound and restored in external scalar, so selected alpha is one-bounded. If absent, every slot is either short (<X^(3*zeta)) or long (>X^(1/3+zeta/4)). A group with all short slots has length product <X^(18*zeta), contradicting R_i/128 for large N. Three long slots have product >X^(1+3*zeta/4), contradicting complete product <=2^k X; hence exactly one or two long slots. A truncated mu slot has L<=Z_HB=(2R_i)^(1/3)<=constant*X^(1/3), so cannot be long. All long slots have e=1, with optional smooth logarithm/twist. With one long there is one original group, hence <=5 short slots (product <X^(15*zeta)); two long implies <=2 groups, <=10 short slots (product <X^(30*zeta)); the source's looser bounds x^(20*zeta),x^(40*zeta) absorb dyadic grouping constants. This is a complete branch classification, not a proof of branch estimates.

## 2. Rough projector Bonferroni with explicit uniform gap

Let L=loglog x, h=2 floor(L^2), z=Zchart chosen before HB, z<=x^(2/L^3), z>=x^(1/L^3), U>=x^xi fixed xi>0. Put y=z^(h+1)=x^o(1); eventually y<=U^(1/4). Let P(z)=product primes <=z. For each n put s=#prime divisors of gcd(n,P(z)); define U_z,L_z using the first h and h+1 inclusion-exclusion terms. For s>0, sum_(j=0..h)(-1)^j binom(s,j)=(-1)^h binom(s-1,h), using Pascal/telescoping with zero outside range. At s=0 both sums=1. Thus L_z<=r_z<=U_z, U_z-r_z<=G_z=binom(s,h+1)>=0. Exact at units. The same finite Bernoulli argument for primes not dividing q gives gap sum g_q<=H(z)^(h+1)/(h+1)! uniformly in q. Elementary H(z)<=e log(1+log z): take t=1+1/log z, 1/p<=e/p^t for p<=z, finite log Euler product >=sum p^-t and <=log sum_(n>=1)n^-t<=log(1+1/(t-1)). Thus H(z)<=C L. Factorial bound m! >=(m/e)^m from integral log, so gap <=(e C L/(h+1))^(h+1)<=exp(-c L² log L) for large x. No growing divisor-moment exponent: only y occurs in power errors; gap defeats every log power.

## 3. Uniform auxiliary SW for actual e=1 or mu

This is a derivation from the ORIGINAL classical unrough Mobius SW input, not a proof of that external theorem. Require its uniform form for reduced classes, intervals within [0,V] with V large, q<=log^D V, any fixed D and saving exponent. Standard partial sums imply interval differences, exact coprime mean by averaging over reduced classes. Register the exact frozen external source and Lean declaration before acceptance; no new axiom. For large q use elementary bound below, not unrough SW. We work first without twist or auxiliary k.

Write Delta_q(f)=sum_(n in I,n=b mod q)f(n)-sum_(n in I,(n,q)=1)f(n)/phi(q), b primitive. I subset [U,2U]. Replace r_z by U_z for e=1 or mu. Since |e|<=1, error <= count(G_z)+mean(G_z). In the primitive residue and coprime mean, only ell|P(z) with gcd(ell,q)=1 contribute. For each ell with omega(ell)=h+1, congruence count <=2U/(ell q)+1 and coprime mean <=2U/(ell phi(q))+1/phi(q). Sum <=4U*gap+2y (use q,phi(q)>=1). By §2, O_A(U/log^A x) uniformly all q,b. No assumption L_z>=0.

Unweighted e=1: for each ell<=y, n=ell v, primitive residue v=b/ell mod q. Count differs from length(I/ell)/q by <=2; coprime count differs from length(I/ell)*phi(q)/q by <=2*tau(q) (finite Mobius inversion). So |Delta_q(1_I(ell v))|<=2+2*tau(q)/phi(q). Since tau(q)<=2 sqrt(q) and phi(q)>=sqrt(q/2), uniformly O(1). Last phi bound from prime powers: p^(a-1)(p-1)>=p^(a/2) except p=2,a=1, which loses sqrt2 once. Summing ell<=y gives O(y), hence every log saving.

Mobius e=mu: for squarefree ell, mu(ell v)=mu(ell)mu(v)1_(v,ell)=1. For E=ell,
 mu(v)1_(v,E)=1 = sum_(w|v, every p|w divides E) mu(v/w).
Check local prime powers: for p∤E only w=1 local term; for p|E sum_{j=0..a} mu(p^(a-j)) is 0 if a>=1 and 1 if a=0. Multiplicativity proves identity; w can be nonsquarefree. Let V=2U/ell>=U^(3/4) eventually. For w>V^(1/4), sum of absolute terms over v<=V bounded by V sum_{w>V^(1/4), E-smooth}1/w <= V^(7/8) prod_{p|E}(1-p^-1/2)^-1 <= V^(7/8) tau(E)^2. The last factor <=4 per distinct prime, since p>=2, and tau(E)>=2^omega(E). Same bound for each progression and exact mean by subset and phi>=1, so factor2. Sum ell<=U^(1/4) using tau(ell)^2<=C_eps ell^eps and sum ell^-7/8<=8 U^(1/32) yields O_eps(U^(29/32+eps/4)), power-saving with eps small. This avoids pretending unweighted pointwise tau^2 is a fixed log bound.

For w<=V^(1/4), terms with gcd(w,q)>1 vanish. Remaining inner mu sum is in interval I/(ell*w) within [0,V/w], scale V/w>=V^(3/4)>=U^(9/16). For q<=log^D x this is within log^(D+1)(V/w) eventually (fixed xi), so use classical unrough mu SW at stronger exponent B. Each exact discrepancy <=C_B V/(w log^B x), uniform b,ell,w. Sum all w<=V^(1/4) by harmonic <=1+log V; then ell<=y using harmonic <=1+log U. Thus <=C_B U/log^(B-2) x (no tau(E) loss needed for these small w). Set B>A+3 plus profile losses. Large w and Brun gap are already power/superlog errors. For q>log^D x, skip expansions entirely: original one-bounded alpha count <=2U/q+1 and mean <=2U/phi(q), hence <=C(U/sqrt(q)+1), which is O_A(U/log^A x) by D>2A+2 and U>=x^xi. This large q argument applies also when the interval is arbitrarily short. q=1 discrepancy is exactly zero.

Insert auxiliary k: original rough support implies excluded primes p|k with p>z only. Number of deleted n in I <=omega(k)*(2U/z+1); both count and mean change by at most this (mean divided by phi(q)>=1), hence total <=2 omega(k)*(2U/z+1). Since omega(k)<=tau(k) and z>=x^(1/L³) beats any log power, this is <=C_A U*tau(k)/log^A x eventually. For k=1 no change. Constants independent of k,q,b. For actual complex smooth profile g(n)=h(n)n^(it), with sup|g|<=1 and total variation <=C log^P x (fixed P), apply summation by parts to interval partial sums, each with same SW bound; multiply by sup+variation. Request stronger exponent A+P+2 in untwisted estimate. This proves precisely UniformAuxiliarySW with C0=1 for the actual selected individual HB slot, conditional only on original classical unrough mu SW and actual smooth profile norm binding. No arbitrary rough sequence or modulus-dependent alpha.

## 4. Medium family and parameter order

Fix actual admitted geometric family, original positive floor, graph, max rank/divisor moment orders, physical cap and auxiliary covering reserve FIRST. Choose zeta small enough for strict V12 gates, HB short bounds and long branch power gaps; sigma=zeta/2000<1/100. Choose kappa>0 <=min(sigma/100,1/(2 K_mom), source prior cap), then kappa0<kappa/[4(1+kappa)] and other reserves. If coefficient mesh and beta precision must precede moment orders as in V11/V12, choose them before kappa; no later choice changes rho or physical cap. Choose log accuracies/Fourier cutoff/profile normalization after fixed moment orders; all exponents fixed before N. Explicit dependency issue: if kappa affects the chosen charts, use source uniform closed-box margin for whole permitted small kappa range, not a circular choice. MediumAdmissible needs all five lengths>=1 and x>exp(exp1), residue bounds, four M inequalities, selected alpha one-bound and roughness, fixed B divisor bound on complement, one-bounded gamma_i and active coprimality to target. V12/V31 prove size/ownership algebra on admitted endpoint vectors; V32 proves residue-scale and SW structure, but actual complete geometry/whole-box admission for every sharp switched source still needs proof. Filter family indices to actual admissible large-scale atoms; do NOT use arbitrary small invalid atoms in forall i MediumAdmissible. Use exact uniform theorem over the resulting type, not separate constants for each N or Fourier frequency.

## 5. Stop boundary / next remaining local issue

Frozen source has explicit one-long/two-long exact-mean Brun route §§6–9 and low-rank BV §10. This round derives the Brun projector/gap and SW, not the entire Poisson/Weil two-long proof or Fourier smoothing tail. Exact source family is SMOOTH with fixed polylog derivative norms. A discontinuous coupled switched W is not automatically admissible. V28 positive strip payment can justify a new positive-count cover (with real switched density/PP on its smooth covers), not removal of a sharp wall inside a signed PP estimate for free. Need construct smooth positive majorants/minorants before N and pay actual omitted count + main via strip bounds; for exact signed coefficients use V11 rounded wall treatment, no density-to-PP transfer. Original whole-box licences for the actual positive compact upper coefficient still open; no replacing K0 with coarse strip constant. Original F041 non-diagonal spectral theorem remains OPEN. Original external classical mu SW and reciprocal PNT must be bound to registered source declarations, not assumed via a new axiom.

| ID | Inputs | Exact output |
|---|---|---|
| HS01 | finite Mobius convolution | e support >Z |
| HS02 | support, convolution cube | exact HB identity |
| HS03 | actual rough projector | multiplicative HB slot restriction |
| HS04 | dyadic owner, group smooth support | complete scale comparison |
| HS05 | existing RestrictedResidueScale | residue range |
| HS06 | positive floor, 18zeta<a_star | each group has medium/long |
| HS07 | complete product and mu truncation | exhaustive 1/2 long or medium |
| HS08 | slot counts | short product exponents |
| HS09 | Pascal identity | Brun pointwise gap |
| HS10 | finite Bernoulli/product | uniform g_q bound |
| HS11 | harmonic Euler bound and factorial | superlog gap and y=x^o(1) |
| HS12 | HS09–11, primitive count | rough replacement error |
| HS13 | CRT/Mobius count, phi bound | e=1 SW |
| HS14 | local mu identity | e=mu with ell coprimality |
| HS15 | E-smooth reciprocal tail | large-w power error |
| HS16 | original classical mu SW, fixed power inner scale | small-w SW |
| HS17 | two harmonic sums | restore arbitrary log saving |
| HS18 | elementary phi bound | all large q uniform |
| HS19 | actual roughness and omega(k) | auxiliary tau(k) loss |
| HS20 | profile sup/variation | actual complex SW C0=1 |
| HS21 | actual coefficient/scale and size gates | MediumAdmissible (actual full family binding OPEN) |
| HS22 | actual shared uniform M and all admitted branches | F043 real PP (OPEN) |

HS01–20 mathematical derivations specified; HS16 needs exact original external input and source binding, HS20 actual profile binding, not kernel acceptance. HS21/22 are not proved. No new Lean source, no numeric replay, no new axiom/sorry/admit/native_decide/unsafe. F086 DESIGN_OPEN / construction LOCKED.
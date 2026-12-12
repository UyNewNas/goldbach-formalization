# R225 — original W3 multiplicative inner decomposition and square-divisor restricted primitive sieve

Baseline c762a901e6e6443e88df152a4102909f84696133 (R224), branch compared identical. DESIGN ONLY. Preserve frozen 1106, S1/S2, literal keep/tag/rho, raw hTail, four NumericGates/eight ClassicalInputs. Reuse frozen ana:W3-definition, original scale substitution and E2 return, R217 exact switched rectangle and additive spacing, R222/R223 original local estimates, R224 primitive sieve (elementary proof). No new external theorem/axiom, production Lean edit, compile, kernel replay or formula acceptance. No all-row census.

## A01 Exact multiplicative decomposition on the original inner vector

Use x=UV, original Wstar=U^2 R^2 S^3, original W3 before dropping n1=n2 mod d*f, actual f!=0 on a dyadic block F, original b=n2*r1, c=n1*r2*s2, (b,c)=1 and actual inner s~S unit mod a*c. Original a is nonzero polynomial-size integer, omega_h is fixed signed-interval indicator (bounded by 1), lambda'_s bounded. Keep all original outer masks. The following argument also works on any further original s-only selection for each fixed outer tuple, e.g. the far-residue and small gcd(s,b*f) complement from R222/R223. Do not apply to a selection coupling h and s arbitrarily. Lowercase d is the original small-factor integer, not a character conductor.

R222 pays c|a*f, and R224 pays the nonexceptional g_c=gcd(abs(a*f),c)>=x^(4sigma) outer sector via the original W3 congruence and full Dirichlet inner absolute envelope. Hence restrict the following actual outer set to g_c<x^(4sigma), c not dividing a*f. Let m0=c/g_c>=2, A=a*f/g_c, a unit mod m0. For each original signed nonzero h, set j=gcd(abs(h),m0), m=m0/j and t=h/j. Then (t,m)=1 and
 e_c(a*f*h*inv(b*s))=e_m(A*t*inv(b*s)).
This follows by exact cancellation in the rational additive phase and reduction of inverses. All original s and b remain units mod c, not just mod m. For m>1, finite multiplicative orthogonality on the unit group gives
 e_m(v)=1/phi(m) sum_(chi mod m) tau_m(overline chi) chi(v),
 tau_m(chi)=sum_(u mod m unit) chi(u)e_m(u).
For m=1 use the single trivial term e=1, phi=1, tau=1. Define for each fixed original outer tuple and j:
 S_chi=sum_(actual s selected) lambda'_s overline(chi(s)),
 T_chi=sum_(0<abs(t)<=H/j,(t,m)=1) omega_(j*t) chi(t).
The full inner sum on the stated outer set is EXACTLY
 I=sum_(j|m0) 1/phi(m) sum_(chi mod m) tau_m(overline chi)*chi(A*inv(b))*S_chi*T_chi.
For a signed interval the t sum includes its literal fixed weights, not a new averaging assumption. All t and s masks are preserved. Terms with j>H empty because h!=0. This is an additive split of the actual complex inner vector before the original positive outer square, not a decomposition of beta-pair energies or the locked Kuznetsov provider.

## A02 Principal component uniformly paid on the original small-outer-gcd sector

For each j with nonempty h block, abs(T_principal)<=O(H/j) by counting nonzero signed multiples (no additive floor), abs(S_principal)<=O(S), abs(tau_m(principal))=abs(mu(m))<=1, including m=1. Elementary phi(m)^(-1)<=x^eps/m, uniformly on polynomial scales. Therefore summing over actual j|m0 costs selectable divisor loss and gives
 |I_principal| <= x^eps S H/m0,
since m*j=m0. The original c=n1*r2*s2~URS satisfies c>=constant*S on nonempty original positive integer scales; g_c<x^(4sigma); and frozen scale substitution gives H/S<=x^(-9sigma+eps). Thus H/m0=H*g_c/c<=x^(-5sigma+eps) and |I_principal|<=x^eps S*x^(-5sigma). This also holds for any further s-only selection (actual weights retained).

R222/R224 count at most O(U^2 R^2 S/d)=O(Wstar/(d S^2)) original outer tuples on a dyadic f block, retaining exact n1=n2 mod d*f and abs(f)<=2U/(d*q0). Consequently the weighted positive square of this exact inner principal component satisfies
 W3_principal <= x^eps Wstar/d*x^(-10sigma).
It fits the original E2 square-root return and the fixed 5kappa phase and normalization losses; no claim that the full inner vector equals its principal component. No reopening of previously paid exceptional outer set.

## A03 Low effective multiplicative conductor on the same original inner vector

For m>1 and a nonprincipal character modulo m of actual conductor l|m, use R223 B02's elementary induced Gauss bound abs(tau_m(chi))<=sqrt(l), valid with exact original extra unit masks (vanishes unless m/l squarefree and coprime to l). Fix j,l at the actual outer tuple. By finite orthogonality over characters modulo l, enlarging only positive moments from its primitive subset, and keeping all original s and t masks as bounded coefficients, obtain
 sum_(chi of conductor l)|S_chi|^2 <= x^eps S(S+l),
 sum_(chi of conductor l)|T_chi|^2 <= x^eps H_j(H_j+l), H_j=H/j.
Indeed each residue in the actual s interval has O(1+S/l) possible s, similarly for signed t; on nonempty j carrier H_j>=1. Original nonunit masks at m,c are retained. The moments do not require smoothness, prime support or periodicity of lambda'_s. Apply Cauchy at fixed j,l, with abs(chi(A*inv(b)))=1, to get actual signed component upper bound
 x^eps sqrt(l)/m * sqrt(S(S+l) H_j(H_j+l)).
In particular H_j<=H<=S up to harmless fixed constants or selectable subpower, so this is <=x^eps S sqrt(l)(S+l)/m. Select all nonprincipal conductor components satisfying the actual inequality sqrt(l)(S+l)<=m*x^(-2sigma). A sufficient explicit cutoff is l<=min((m*x^(-2sigma)/2)^(2/3),(m*x^(-2sigma)/(2S))^2). If the cutoff is below 1 that subfamily is empty. Sum j|m0 and l|m at divisor-subpower cost; resulting exact selected inner component has norm <=x^eps S*x^(-2sigma). Original congruence-preserving outer count then gives
 W3_low_character <= x^eps Wstar/d*x^(-4sigma).
A potentially larger gate uses the actual H_j in the previous displayed bound instead of H_j<=S. No assertion of occupancy or of all conductors satisfying the gate. The large effective-character conductor component retains actual phases chi(A*inv(b)), complex Gauss sums and actual S_chi,T_chi; no absolute moment argument here pays it. Restore exact principal/low/high inner split by Minkowski in the original positive W3 outer norm, and disjoint outer exceptional/g_c partition by addition of positive squares. Do not multiply local savings from R222/R223/R224 or impose arbitrary h-s-dependent masks in A01. This is a local original E2/W3 alternative, not closure of F041's locked spectral polynomial, actual S01-S08 or same-family provider.

## B01 Improved elementary primitive character sieve with a common divisor in the actual moduli

R224 B01 proves the elementary finite Gauss/character inequality and additive spacing duality, with no new external theorem. Strengthen the latter as follows. Let the primitive character moduli l~L all satisfy J|l for a FIXED positive integer J (J<=O(L) if nonempty), and let z_n be any finitely supported sequence on a consecutive interval of length O(Z). Distinct reduced fractions b/l, b'/l' (include circular wrap) have distance >=gcd(l,l')/(l*l')>=c J/L^2: the numerator b*l'-b'*l, including any integer wrap multiple of l*l', is a nonzero multiple of J unless the fractions are identical. Reduced fractions are counted only once. As in R217, the absolute row sum of the finite geometric kernel is bounded by O(Z+(L^2/J) log(2L)), using this stronger spacing. By the same finite matrix duality and elementary primitive Gauss/orthogonality inequality of R224 B01,
 sum_(l~L,J|l) sum_(chi primitive mod l)|sum_n z_n chi(n)|^2
 <= N^eps (Z+L^2/J) sum_n |z_n|^2
on the actual polynomial scales. The length here is the interval length, not the number of its nonzero coefficients. Arbitrary positive subsets of the (l,chi) carrier retain this estimate. All masks independent of l can be incorporated in z_n. No signed enlargement and no added external multiplicative sieve statement. The J=1 case is R224. This does NOT imply a similar improvement for a union over arbitrary J without paying the union.

## B02 Exact high-dual coprime character return for ARBITRARY original bounded physical weights

Use the literal R217 original one-free rectangle (positive n~X<=O(N^.5), v positive with actual upper free scale B, X B<=O(N), fixed positive Brun c=N^o(1), original actual q~Q and rho, |rho|<=1, original gcd(N,q)=1 and own-unit masks), original R62 owner/rough-gap/profile/Abel prerequisites. No assumption of R221 cluster convolution in this section. Work on actual high physical shell N^.5977<=Q<=O(N^.6) and high additive conductor N^.49<=R<=N^(.5+o(1)), up to harmless dyadic constants. Fix d0=gcd(cn,N), m'=cn/d0, N'=N/d0, M0=cX/d0, K<=N^(1+o(1))/(d0 Q), nonempty switched t' nonzero. Keep R217 exact moving cutoff log Fourier separation, including d0, signed t' and original unit mean correction. On the exact coprime Fourier sector (q,r)=1, r~R and r|m', use R223 B01 full additive numerator sum, then exact nonprincipal multiplicative character expansion. Do not impose a numerator-dependent large-A filter. On arbitrary original support the shared small-prime Fourier sector has not been paid by R222; the present argument is confined to the exact coprime sector.

R223 already pays small effective character conductor l<=R*N^(-.04). On remaining actual characters write r=a*l, m'=e*r, positive integers a<=O(N^.04), e<=O(M0/R); use letter a for this integer quotient only in section B (not F041 phase). Fix a,e,d0, sign and one exact separated cutoff twist. Then l~L=R/a, L>=constant*N^.45. Character chi modulo r is induced by a primitive chi0 mod l. Represent its q argument by chi0(q) extended by zero on nonunits and fixed mask (q,a)=1, and t' argument by chi0(t') with fixed mask (t',a*e)=1. This is exact because gcd(q,r)=1 and gcd(t',m')=1. In particular no q-dependent coefficient enlargement. Keep rho_twist(q) original actual physical support and bounded, with the q-only twist from R217. The t-only twist is bounded, and signed t' can be replaced by positive t and unit norm sign factor. Define
 Q_chi=sum_(q actual,(q,a)=1) rho_twist(q) chi0(q),
 T_chi=sum_(1<=t<=K,(t,a*e)=1) w_t chi0(t).
No product decomposition of Q_chi is needed. The original m'-only coefficient, actual Gauss factor, and overline chi(-N') phase stay as outer weights depending on l,chi. R223's induced bound abs(tau_r(chi))^2<=l implies the full magnitude of this outer coefficient is <=N^eps/(a M0), since 1/m'<=O(1/M0), phi(r)^(-1)<=N^eps/R and l~R/a. Actual restriction of m',r,l (including exact conductor existence) remains a subset before positive Cauchy. The map m' from n at fixed d0 is injective. All fixed d0, signs, dyadic shells and exact cutoff twists cost selectable subpower as in R217. No new physical mean.

For any fixed divisor J imposed on l, B01 gives
 sum_(l~L,J|l,chi0 primitive)|Q_chi|^2 <= N^eps (Q+L^2/J) Q,
 sum_(l~L,J|l,chi0 primitive)|T_chi|^2 <= N^eps (K+L^2/J) K.
These are on the exact original weight arrays after their fixed masks; the outer l,chi weights are bounded separately. Thus for fixed a,e,J the absolute bound for any actual selected part of the signed character expansion supported on J|l is
 N^eps/(a M0) * sqrt(Q K (Q+L^2/J)(K+L^2/J)).
This works for arbitrary positive subsets including a deterministic assignment of a divisor to each actual l. No assumption of independent character phases, weight sparsity or auxiliary repeated-product comparison.

## B03 Pay all nontrivially imprimitive quotients a>=N^eta on high-dual coprime sector

For J=1, Q<=N^.6 and K<=N^(.4023+o(1)) are both smaller than L^2 (L>=N^.45 up to constants). B02 bound simplifies to N^eps L^2 sqrt(Q K)/(a M0). Sum actual e<=O(M0/R), then a>=N^eta and a<=O(N^.04), for any fixed 0<eta<=.04. Using sum_(a>=N^eta) a^(-3)<=O(N^(-2eta)), obtain
 |F_(a>=N^eta)| <= N^eps R sqrt(Q K)*N^(-2eta)
 <= N^(1-2eta+eps).
Together with R223 l<=R*N^(-.04), this pays the entire high-dual coprime character sector where the actual quotient r/l>=N^eta (including all smaller conductors from R223). The combined bound is <=N^eps (N^.99+N^(1-2eta)), not the stronger near-primitive bound alone if eta>.005. No convolution assumption, and no anomalous-magnitude cutoff as in R224. For eta=.005 the full stated sector is O(N^(.99+eps)). This is an alternative actual signed decomposition of the coprime high dual block; no assertion that all original characters imprimitive.

## B04 Pay all effective conductors having a sufficiently large square divisor

On the B02 near-primitive sector, fix 0<eta<=.1. Select actual l for which there exists an integer j>=N^eta with j^2|l. Partition this selected set by the least such j (or any fixed deterministic actual divisor assignment). This makes disjoint signed selections in l. Apply B02 with J=j^2, preserving only that selected subset in the moment majorant. Nonempty J|l implies j^2<=O(L), hence L^2/j^2>=constant*L. Here K<=N^(.4023+o(1)) and L>=constant*N^.45, so K<=O(L^2/j^2). Consequently
 sqrt(Q K (Q+L^2/j^2)(K+L^2/j^2))
 <= O(sqrt(Q K) [L^2/j^2 + L sqrt(Q)/j]).
This is the genuine improvement from the common square divisor in rational-frequency spacing, not a claim that character values themselves become small. Sum over all possible j>=N^eta (empty choices zero), j<=O(sqrt L). Elementary integral comparison gives sum j^-2=O(N^-eta) and sum j^-1=O(log N). Thus at fixed a,e, after all selected j, the bound is
 N^eps/(a M0) * sqrt(Q K) [L^2*N^(-eta)+ L sqrt(Q)].
Sum actual e<=O(M0/R), then a<=O(N^.04), using L=R/a, sum a^-3=O(1), sum a^-2=O(1). Obtain the complete signed near-primitive square-divisor sector estimate
 |F_square_divisor| <= N^eps sqrt(Q K) [R*N^(-eta)+sqrt(Q)]
 <= N^eps [N^(1-eta)+N^.8].
All literal d0, signs, dyadic shells and exact cutoff separation restored at selectable subpower as above. This is a new true high-dual character sector payment for arbitrary original bounded physical weights (on coprime sector), even if every selected character is primitive modulo r. In particular eta=.01 gives N^(.99+eps) on the stated sector. It covers l with a prime square p^2|l, p>=N^eta, and more generally any large square divisor even if composed of multiple smaller primes. No assertion that every actual conductor has such a divisor, or that the selected set has any specified occupancy. Squarefree high conductor l has no such j and is untouched. One may restrict this bound to a<N^eta0 complement of B03's quotient sector, since positive subset selection preserves the proof. R223 low-conductor and R222 shared-rough estimates remain valid on their respective exact sectors; B04 does not magically pay the shared small-prime sector of general q. On R221's true cluster, the full nonunit high dual block is already paid by R222; the present argument can use literal squarefree cluster weights directly without allowing repeated primes. No complete cluster endpoint, generic squarefree near-primitive character correlation, no-free/multi-short consumers or full raw hTail established.

## Terminal

A01-A03 give an exact original inner multiplicative decomposition, uniform principal payment and a strict low-effective-character-conductor sufficient gate on small outer gcd W3. B01 proves an elementary divisor-sensitive primitive sieve, B02 removes the cluster convolution prerequisite on the coprime high-dual character path, B03 pays near-primitive quotient deviations and B04 pays large square-divisor effective conductors. Generic F041 high-character-conductor inner cancellation, locked S01-S08, F043 squarefree/almost-squarefree near-primitive dense endpoint and other actual consumers remain OPEN. Full87 paid ranks unchanged 27408/32768 (not re-censused); construction_ready=false. No new external theorem/axiom, production Lean edit, compile, kernel replay or acceptance. A/C/G19 untouched.

# R126 — exact Kloosterman row correlation and short-length obstruction

Baseline f9857cfaa31fe92b193dd02048056d35d327e9dd (R125), 55e3ec7cdf211ab7dc7e279d45e1117b72f7079d (R124), bd3b3ec6d84e182c1d52c454d2613b2ddc39f109 (R123), dc57e40ae8898fd505fa4052fa919fb3353aa3da (R122), 33fee47596b375c2ac8224e83cd9bf93fc71f98a (R104). DESIGN ONLY. Frozen 1106, literal rho, S1/S2, hTail, eight F041 ClassicalInputs and four NumericGates unchanged. Direct joint-kernel attempt on squarefree fully unit-index subfamily of R121 residual: exact complete row-correlation transform, interval Gram estimate, quantified reason it fails at actual lengths. No new external theorem (only registered ordinary Kloosterman Weil); no claim core solved, no Lean edits/compile/acceptance.

## A01 exact normalized row transform
For integer modulus q>=2 and a unit a modulo q, define K(k,n;q)=sum_{z mod q,unit} e((kz+n inv(z))/q), L_k(y)=K(k,a*y;q)/sqrt(q). For every r modulo q the UNNORMALIZED additive Fourier transform of the row correlation is exactly
 C_q(k,k';r)=sum_{y mod q} L_k(y) conj(L_k'(y)) e(r*y/q)
 =sum_{z,z' mod q,units: inv(z')=inv(z)+r*inv(a)} e((k*z-k'*z')/q).
This follows by expansion and additive orthogonality: the y sum equals q precisely when a*(inv(z)-inv(z'))+r=0, canceling normalization q. In particular C_q(k,k';0)=c_q(k-k'), the Ramanujan sum. No restriction on k,k' for identity, no assumption of independence of Fourier coefficients.

## A02 unit shift and explicit ordinary Kloosterman reduction
Let c=r*inv(a) be a unit modulo q. Put w=1+c*z, so z=(w-1)*inv(c) and z'=z*inv(w)=(1-inv(w))*inv(c). Both z,z' units exactly when w and w-1 are units. Thus
 C_q=e(-(k+k')*inv(c)/q) sum_{w mod q, gcd(w*(w-1),q)=1} e((k*inv(c)*w+k'*inv(c)*inv(w))/q).
For q=p prime and r!=0 this is exactly an ordinary Kloosterman sum minus the single w=1 term:
 C_p=e(-(k+k')*inv(c)/p) K(k*inv(c),k'*inv(c);p)-1.
This formula holds for p=2 (empty inner set) as well. When k,k' units mod p, original Weil gives |C_p|<=2 sqrt(p)+1. For arbitrary composite q, the mask w-1 unit must not be replaced by merely w!=1.

## A03 squarefree CRT correlation including nonunit shifts
Restrict q squarefree and k,k' both units mod q (a unit already). Factor the exact sum in A01 by CRT; the k,k' in each local phase acquire the same unit multiplier, and c is reduced locally. At p|q with r not divisible by p, A02 gives <=3 sqrt p. At p|r, local constraint z'=z yields c_p(unit_multiplier*(k-k')), which is p-1 when p|k-k' and -1 otherwise. Consequently
 |C_q(k,k';r)|<=3^omega(q)*sqrt(q)*sqrt(gcd(r,k-k',q)).
For r=0 retain exact C_q=c_q(k-k'). This is a genuine Fourier estimate for the row-product, derived using only ordinary Weil. No extension to arbitrary prime powers or nonunit k,k' claimed. In particular it applies to the squarefree primitive subfamily only, not every original tuple.

## B01 actual interval Gram bound
Fix a half-open integer y interval I of length Y<=q, N_I=#I<=Y+1. Its normalized finite Fourier coefficients gamma(r)=q^-1 sum_{y in I}e(-r*y/q) satisfy gamma(0)=N_I/q and |gamma(r)|<=const min(N_I/q,1/abs(r)) for nonzero centered r. Define Gram G_{k,k'}=sum_{y in I} L_k(y) conj(L_k'(y)). By A01 exact completion,
 G_{k,k'}=(N_I/q)c_q(k-k') + sum_{r!=0} gamma(r) C_q(k,k';r).
For nonzero r, use A03 and sqrt(gcd(r,k-k',q))<=sum_{d|q,d|r} sqrt(d). The weighted harmonic sum over nonzero r multiples of d is O(log(2q)/d). Thus remainder <=x^eps sqrt(q), uniformly for squarefree q and k,k' units. Diagonal main <=N_I; offdiagonal main <=(N_I/q)*gcd(k-k',q). This is a bound on exact row correlation for actual incomplete y support, not a claim of pairwise cancellation of the original signed kernel. Fixed bounded-total-variation weights in y can be handled by partial summation; arbitrary y-dependent masks cannot.

## B02 operator estimate and diagnostic
Let rows be distinct centered nonzero integer k with |k|<=K0<=q/4 and gcd(k,q)=1. Use Schur/triangle on Gram remainder: O(K0) rows, row-sum <=x^eps K0 sqrt(q). For the zero mode, diagonal <=N_I; for fixed k, sum_{k'!=k, |k'|<=K0} gcd(k-k',q)<=sum_{d|q,d<=2K0} d*O(K0/d)<=x^eps K0 (nonzero differences essential). Thus zero-mode row sum <=N_I*(1+x^eps K0/q). Schur bound on Hermitian Gram (or Cauchy with max absolute row sum) implies
 ||L||_(ell2(I)->ell2(rows))² <=x^eps [N_I+K0 sqrt(q)].
Trivial Weil-Frobenius on the same unit subfamily gives ||L||²<=x^eps K0*N_I, so take minimum of the two. For arbitrary vectors alpha(k),beta(y) on these rectangular supports, |sum alpha(k) beta(y) L_k(y)|<=||alpha||2||beta||2 sqrt(min(K0*N_I,N_I+K0 sqrt(q)))*x^eps. No additional independence or sign condition needed for the vectors. This result is valid but the first expression requires N_I appreciably larger than sqrt(q) to improve the Frobenius estimate by a power when K0 grows.

## C01 actual R121 application test
At fixed b,f,G,e,s,s', primitive a=-a0*inv(e) unit modulo M=b*l, take q=M and squarefree q and unit k. After Poisson alias removal R124, at fixed t the reciprocal phase separates in y and k. For a fixed rectangular y range, the actual signed coefficient beta(y)=sum_{h*v-h'*u=y} c_h conj(c_h') times e(Nf*y/(M*C*t)) satisfies ||beta||1<=x^eps and ||beta||infty<=x^eps H^-2*(1+H*g/S) by R122. Hence ||beta||2<=x^eps H^-1 sqrt(1+H*g/S). Actual alpha(k)=(X/M)e(-kXt/M), with K0 nonzero k, has ||alpha||2<=const (X/M)*sqrt(K0). Recover unnormalized K by multiplying by sqrt(M) and integrate bounded psi(t). This is an admissible rectangular application for the specified primitive subfamily BEFORE arbitrary nonrectangular R122-R125 cuts; if cutting them out, subtract already paid sums on matching domain or retain the actual mask, do not apply rectangular norm to a general entrywise mask. It does not improve the generic core: y range length at most O(K*S/g) with K=H*x^.007 rounded, and dominant dyadic h,h' range O(H) gives N_I~H*S/g. For g=1, M~D*S² and sqrt(M)~sqrt(D)*S. Thus N_I/sqrt(M)~H/sqrt(D) <=x^(-.001593375+o(1)) using R104 D/S²>=const x^.00318675 and H<=S. On the nominal R114 witness S exponent .196084005, H .19604, D .401955995, ratio exponent -.0049379975. Therefore the completed Gram estimate cannot give a power improvement over Frobenius in this dominant range. Even on the extreme cutoff H*x^.007 the ratio can gain at most .007 in exponent (not enough to pay R124 ~.191 upper-envelope gap), and those larger frequencies have smaller coefficients. No lower bound on actual signed sum or assertion of impossibility of other correlation methods.

## C02 why completing only b is insufficient as currently stated
For gcd(b,l)=1, the CRT factor K(k,n;M)=K(k*inv(l),n*inv(l);b)*K(k*inv(b),n*inv(b);l) is exact. The latter depends jointly on k,y. Applying B02 to just q=b while treating this as a separated alpha(k)beta(y) is invalid. One may formulate an exact row-Gram for the entrywise product, but then the y Fourier transform factors across b and l on the full period M, restoring the sqrt(M) cost in the available absolute estimate. A genuinely new bound is required for the shorter correlated product or for its average over actual outer b,s,s',f. No claim any such stronger bound follows from A02. This gives a precise stop condition: reopen this route only with a provable improvement over absolute completed row correlation at actual lengths, or a separation of the l factor that retains its joint dependence and yields a quantified budget.

## D01 status
R126 proves A01-A03 and B01-B02 for specified domains; C01-C02 rigorously delimit why straightforward Gram completion does not close fully primitive residual. R125 arithmetic savings and earlier disjoint payments remain unchanged. No full joint signed bound, no original F041 eight source bindings/global W4/G3, no F043 actual endpoint census/P57/P01/P62 closure. No new external theorem or axiom, no Lean edit/compile/accepted formula. construction_ready=false.

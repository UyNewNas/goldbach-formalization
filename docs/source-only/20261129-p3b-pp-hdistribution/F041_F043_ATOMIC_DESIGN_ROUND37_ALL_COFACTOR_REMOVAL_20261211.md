# F041/F043 round 37 — full induction-cofactor removal and canonical auxiliary-SW mask transfer

Baseline b797f5738621e07377ab19f13d62d7c4e902536a; branch head rechecked identical. DESIGN ONLY. Original rho, Full87, manuscript, parameters, owner/mode, external input boundary, S1/S2 and F041 spectral contract unchanged. No Lean edits or compilation. Round36 paid all t not coprime to N on the actual rough medium family. Round34 only removed rough part b of induction cofactor k=ab. This round removes the entire induction-cofactor coprimality with arbitrary logarithmic accuracy, using the actual common rough support and original mixed moment, and verifies the exact Lean auxiliary SW type.

## D37-S01--S04 canonical SW mask transfer

Pinned root ImbalancedChen/Part3DistributionTargets.lean blob 178e0fa5acc4f1c5b77b1ff0a3d6b933c9ef3fe6. Exact definitions:
 d.auxSWError k q b =
 (sum n in alphaCarrier, if Nat.ModEq q n b and Nat.Coprime n k then d.alpha n else 0)
 - (sum n in alphaCarrier, if Nat.Coprime n (k*q) then d.alpha n else 0)/totient q.
 UniformAuxiliarySW F C0 =
 forall A:real, 0<A -> exists C>0, exists x0>1,
 forall i, x0<= (F i).scale -> forall k q b:nat,
 1<=k -> 1<=q -> Nat.Coprime b q ->
 norm((F i).auxSWError k q b)<=C*(F i).U*(k.divisors.card:real)^C0/(log (F i).scale)^A.
No q<=log^B hypothesis in this Lean definition; do not weaken it to the manuscript's small-modulus SW statement. Actual original supplier P3BActualMediumFamily.lean blob 37fffe6781cf1340b3cc64312ffa935a0fcc8afa exists_actual_medium_family_nonmodulus_licences, exponent C0=1. Actual attachment P3BActualMediumAuxiliarySW.lean 7ed544ce449607fed83609d72fb4d4084c4a11c2. Root Part3RoughAuxiliarySW.lean 40f6c79970ff344ac1876bd0e0c2099843827a92 contains auxiliarySWError, MediumAtom.auxSWError_eq_auxiliarySWError and auxiliarySWError_sub_one_norm_le_bad_mass. Root Part3RoughAuxiliarySWNormalization.lean 5dfe890fe4ea4774f3843a3fcc0f9fb820a3e5b1 already supplies superlogarithmic scalar decay; Part3RoughAuxiliarySWChartBudget.lean b5ccf10630fbe8550bbd8303e524e53b2a9afd78 is original chart-budget supplier.

S01 for each actual row/owner index i, residue N_i>=2, x=U*V with x<=C_width N_i and N_i<=x^(1+kap), define Fmask i by structure update of exactly alpha and beta, multiplying each by indicator gcd(argument,N_i)=1. Since no scale/interval fields are changed, alphaCarrier, betaCarrier, U,V,scale,residue and all three modulus fields and gammas are definitionally identical. For every positive k,q, masked auxSWError k q b equals original auxSWError (k*N_i) q b by the two coprime multiplication identities and associativity. This is exact, but directly applying original SW at k*N_i risks tau(N_i); do NOT do that.
S02 compare masked vs original at SAME k,q,b. In both sums, difference is supported on removed alpha with gcd(n,N_i)>1; use triangle and norm of reciprocal totient <=1 (q>=1). Bound difference by 2*sum_removed norm(alpha n), using the same finite filter argument as auxiliarySWError_sub_one_norm_le_bad_mass (that theorem directly treats changing auxiliary k to 1, not automatically the present pair with extra k; adapt its termwise proof). This holds for ALL q, k>=1 and b, no short modulus assumption.
S03 round36 R04/Z01 implies nonzero removed n has a prime divisor p|N_i, p>Z_Ni, Z_N=exp(log N/(16*(log log N)^3)). Count each p's positive multiples <=floor(2U/p), at most log N/log2 such primes, alpha norm<=1. Difference <=C U log N/Z_N. For each requested A>0 choose N0 with log N/Z_N <= (log x)^(-A) uniformly (log x comparable to log N). Convert N0 to one x threshold using x<=C_width N, not the reverse inequality. Since k>=1 implies tau(k)>=1, add to original SW bound at k,q,b, keeping C0=1 and choosing C', max threshold before i,k,q,b. Empty alpha carrier trivial. S04 exact original MediumAdmissible also read in same blob: all inequalities and gamma conditions unchanged under mask; norm alpha/beta nonincrease and nonzero-alpha roughness inherited. Therefore existing MediumAdmissible transfers IF originally supplied; no new modulus geometry follows. This resolves round36 canonical SW type uncertainty at design level. No proof term compiled and no F041 spectral field supplied.

## D37-I01--I05 pay all induction-cofactor coprimality

Use original masked W(t)=sum alpha^N(n)beta^N(m) over nm=t from round36, W(t)=0 unless 1<=t<=Xmax<=C_width N, gcd(t,N)=1, every prime p|t is >Z_N. In particular W(N)=0 for N>1. |W(t)|<=tau(t)^12. H any original high residual owner subset with q squarefree, gcd(q,N)=1, |rho(q)|<=1, q<=Q=N^.599. r|q, r>R*=sqrt(x)/(log x)^D, k=q/r. Original primitive projector P_r(t;N)=sum_{chi primitive mod r} conj(chi(N))*chi(t). Round34 P01 exact formula and bound
 |P_r(t;N)|<=sum_{d|r,d|t-N} phi(d)
 hold for t positive and signed t-N; if nonunit then P=0. Original high sum still has 1_{gcd(t,k)=1}. Remove only this indicator to form Ebare, retaining the primitive character projector itself. Need prove difference negligible without taking absolute value of the surviving signed sum.

I01 pointwise, 1-1_{(t,k)=1}<=sum_{p prime,p|t,p|k}1. For each d|r in the projector bound put q=d h, r=d s, s|h, k=h/s. Because q squarefree, gcd(d,h)=1 and phi(d)/phi(q)=1/phi(h). Thus p|k implies p|h and p not dividing d. For t!=N, use nonnegative sum exchange, bound |rho|<=1, drop original H and r cutoff only inside the error majorant:
 M(t):=sum_{q in H}1/phi(q) sum_{r|q,r>R*}|P_r(t;N)|(1-1_{(t,q/r)=1})
 <= sum_{d|abs(t-N)} sum_{h<=Q,squarefree} (tau(h)/phi(h)) sum_{p|t,p|h,prime}1.
 Indeed at most tau(h) choices s|h; retain the p-divisibility restriction on h until I02. d positive; abs(t-N)>0. No count of individual primes in H needed.
I02 for fixed prime p, h squarefree divisible by p uniquely h=p h0 with gcd(p,h0)=1. tau(h)=2 tau(h0), phi(h)=(p-1)phi(h0). Consequently
 sum_{h<=Q,squarefree,p|h}tau(h)/phi(h)
 <= 2/(p-1) sum_{h0<=Q}tau(h0)/phi(h0)
 <= 2/(p-1)*(1+log Q)^4.
Last step h0/phi(h0)<=tau(h0), tau(h0)^2<=d_4(h0), expand ordered quadruples and bound harmonic sums. All constants independent of p. Include h0=1. If p>Q left side empty, bound still valid.
I03 for W(t)!=0, p|t implies p>Z_N; for sufficiently large N, Z_N>=2 and 1/(p-1)<=2/Z_N. Number distinct p|t <=log(C_width N)/log2. Hence
 M(t)<= C tau(abs(t-N)) (1+log N)^5 / Z_N.
 For t=1 prime sum empty. t=N already identically zero in masked W. This avoids using fixed N^epsilon loss to pay a superlogarithmic cutoff.
I04 sum |W(t)| M(t). Frozen coefficient appendix blob 10f3e2efb2074a9b97148a5151956e1d450be13f coef:mixed-moment at auxiliary scale N, kappa_mom=0, R=12,S=1 gives
 sum_{1<=t<=Xmax,t!=N}tau(t)^12 tau(abs(t-N)) <= C N (1+log N)^(2^24-1).
No change to original scale or kappa; only this moment application uses N. Thus
 |E_high-Ebare|<= C N (1+log N)^(2^24+4) / Z_N
 = O_A(N/(log N)^A) for every fixed A. Constants uniform for original rows, owners, modes and cuts. All triangle inequalities applied to removed terms, not core.
I05 exact finite sum exchange in Ebare and squarefree phi multiplicativity give
 E_high = sum_{r>R*} Gamma_H(r)/phi(r) sum_{chi primitive mod r} conj(chi(N)) A_N(chi) B_N(chi)
 + O_A(N/(log N)^A),
 Gamma_H(r) = sum_{k>=1:rk in H} rho(rk)/phi(k).
 A_N and B_N are unmodified masked character sums on original scales U,V. No k-dependent coprimality, no k-dependent alpha/beta, no additional small/rough factorization. The condition gcd(r,k)=1 automatic from rk in squarefree H; retain it if H is represented by larger ambient set. Gamma exact, with original rho sign, all k including 1, all r and conductor cutoff. In particular |Gamma_H(r)|<=sum_{k<=Q/r}1/phi(k)<= (1+log Q)^2 using tau(k)/k, or original harmonic totient bound O(log Q). This is NOT a claimed cancellation estimate for Gamma. If H nonempty and r=max H with r>R*, then Gamma_H(r)=rho(r) exactly. No generic reduction of maximum support follows from the cofactor sum. Round34 rough-only removal now subsumed for actual rough HB family, not for arbitrary sequences.

## D37-M01 principal mean optional simplification and exact boundary
If working with full (not just high conductor) masked discrepancy, can separately remove t-coprimality with q from the principal mean at all-log cost. For each W(t)!=0 and t!=N,
 sum_{q in H} 1/phi(q) (1-1_{(t,q)=1})
 <= sum_{p|t} sum_{q<=Q,squarefree,p|q}1/phi(q)
 <= sum_{p|t} 1/(p-1) sum_{h<=Q}1/phi(h)
 <= C (1+log N)^3/Z_N.
Use ordinary divisor moment (or I04 since tau(abs(t-N))>=1) to pay sum_t|W(t)|. Thus full masked error = sum_{q in H}rho(q) sum_{0<|j|<=C N/D} W(N+jq) on each dyadic q block (D,2D], minus (sum_H rho(q)/phi(q))*(sum_t W(t)), plus all-log error. If using multiple blocks, allocate one extra log or do the mean payment globally. This is a separate valid representation; do not insert this full-mean formula in only the high primitive conductor term. No independent replacement of primitive P_r by unrestricted exponential or Ramanujan sum. Any attempt to discard the primitive unit condition must preserve its sign and original correction; not needed here. The surviving short-switch beta((N+jq)/n) dependence is unchanged.

## Remaining obligation and stopping rule
D37-S01--S04 (exact type, finite perturbation, uniform threshold, admissibility inheritance), D37-I01--I05 (divisor reindex, reciprocal sum, pointwise cofactor penalty, original mixed moment, exact Gamma), D37-M01 (principal mean optional): 10 mathematical design steps. Exact Lean names for elementary divisor reindex and moment consumer not all bound; no claim of construction-ready overall. No new independent analytic hypothesis. For full original F043, still need signed high-conductor correlation with exact Gamma_H, or a proof in the frozen original scope returning the same signed aggregate, plus low-support geometry. The k=1 part already contains original hard correlation; Gamma is not licensed as legal three-factor weights. F041 common actual classical family, trace/test/regularSieve/regularPacket/gap/exceptionalPacket/exceptionalFixed/exceptionalAverage remain open. No external body expansion, rho or Full87 revision, S1/S2 change, Lean code, compile or kernel acceptance. construction_ready=false.

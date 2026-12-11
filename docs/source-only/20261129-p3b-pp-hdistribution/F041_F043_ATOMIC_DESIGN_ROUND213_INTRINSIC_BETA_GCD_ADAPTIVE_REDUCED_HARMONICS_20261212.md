# R213 — intrinsic reduced beta gcd and adaptive reduced-modulus dense harmonic gate

Baseline cdaa9d30d9b01583bca946e7a775a94eaa4f8494 (R212), branch compared identical before design. DESIGN ONLY. Preserve frozen 1106, literal rho, S1/S2, hTail, four NumericGates/eight ClassicalInputs. Use R210 joint rational-fibre return, R211 fixed-harmonic reciprocal moment and R212 actual tuple/harmonic reductions. No new external theorem, axiom, Lean edits or acceptance.

## A. Intrinsic reduced gcd and joint fibre energy

Retain the literal original bounded beta tuple, z=s1*s2, y=f*(h1*s1-h2*s2)!=0, s_i~S, nonzero signed f~F, 0<|h_i|<=H<=S. Put g=gcd(s1,s2), s1=g*u,s2=g*v, (u,v)=1, k0=y/(f*g)=h1*u-h2*v!=0. Define d*=gcd(abs(k0),u*v), rather than R212's residual divisor. R212's dres divides d*; equality need not hold. Split d*=d1*d2 with d1|u,d2|v and (d1,d2)=1. Then d1|h2, d2|h1 by reduction of k0. Select actual tuples before the signed kernel, preserving the original coefficient weights. At fixed y,z,f,g the selection depends only on k0 and uv, not on the h-pair.

For fixed nonzero y, choices f|y, g|y/f, d*|abs(k0), d1|d* have selectable divisor cost x^eps. Fix these choices. Choose nonzero h1 divisible by d2 and positive u divisible by d1 in O(HS/(g*d*)) ways, and factor h2*v=h1*u-k0, which is nonzero on the true carrier; at most x^eps signed factorizations. For fixed s1,s2,k0 the second h-pair differs by (j*v,j*u), giving O(1+Hg/S) possibilities. As in R212, finite Cauchy on the divisor-bounded s1,s2,f decompositions at fixed y,z and summation over O(Y) nonzero y give E_T=sum |beta_T|^2 <= x^eps HSY/T for the actual d*~T tuple-selected array (and d*>=T). This remains true after further restrictions on f,g. No divisor estimate at zero.

Fix a block of actual tuples with d*~T, |f|<=C0 F and g<=C0 G, and let beta_T be the resulting coefficient array. The actual position gcd d0=gcd(abs(y),z) obeys
 d0=g*gcd(abs(f*k0),g*u*v) <= abs(f)*g^2*d*.
This uses gcd(ab,c)<=abs(a)*gcd(b,c) twice. Thus every nonzero array position has d0<=C1 F G^2 T even when contributions at one position have different decompositions. On each rational fibre y/z=a/b in lowest terms, each position has y=j*a,z=j*b with j=d0, so the number of possible positions is O(F G^2 T). Cauchy within fibres gives R_beta<=O(F G^2 T)*E_T <= x^eps F G^2 H S Y. The estimate uses the absolute fibre mass of the actual selected array, not a cancellation assumption between distinct fibres.

Apply R210's original signed joint completion (its proof works for any b,c-independent coefficient array on the original carrier, in particular this tuple selection), with L<=O(YZ):
 |K_T| <= x^eps C sqrt(D(1+D/C) H S Y (C F G^2+ Y Z/T)).
Partition d* into O(log x) dyadic intervals, T>=1, and return by triangle inequality; alternatively use the displayed T-dependent bound per interval. This is a genuine local payment of all d* including those where dres=1 but d* is large. It is not a full bound on unconstrained f,g or a proof of cancellation in the generic large-Y region.

At nominal D=x^.401955995, S=x^.196084005, C=x^.59804, Z=x^.392168010, W*=x^1.392164005, choose Y<=x^.18, F G^2<=x^.01, H<=S. Then C F G^2<=x^.60804, Y Z/T<=x^.572168010. The envelope exponent is .59804+.401955995/2+.196084005+.18/2+.60804/2=1.3891220025, strict W4 reserve .0030420025, square-root reserve .00152100125 before original tiny-sigma losses. All d* dyadic blocks of this restricted f,g region are paid. No extra H/S<=x^(-.0025) gate from R211 is required. No claim that F G^2<=x^.01 covers all original tuples. On the maximal Y~x^.392, even F G^2=1 leaves the YZ term too large. No new S01-S08 supplier.

## B. Denser reduced-modulus harmonic payment at X<=N^.48

Use only the exact R61/R62 actual one-free rectangle, original c=N^o(1), dyadic n~X (lower endpoint comparable to X), original bounded a_n (N^o(1) pointwise), E_a<=N^eps X, L<=C X, original interval J with X*Jlen<=C N, Q<=C N^.6, original rho and all own-unit, rough-gap, Abel and owner gates. Original primitive mean is unchanged. For each actual nonzero centred harmonic k, use R212's exact g=gcd(abs(k),q), m=q/g, h=k/g, primitive h mod m, dJ_q(k)=dJ_m(h)/g, a_n^(g)=a_n*1_((cn,g)=1), rho_g(m)=rho(g*m). All coefficients preserve the actual original tuple weights. For fixed g the reduced shell M=Q/g has W_g<=O(M) and at most O(M) actual moduli. No assertion of sparse original weight.

Apply R211 B01 to primitive harmonics h, using fixed-h Cauchy and enlarging only its positive moment; this permits deletion of nonprimitive harmonics before enlargement. The mask a_n^(g) remains independent of m,h and has the original bounds. On H<=|h|<2H, excluding the factor 1/g, the low bound is
 N^eps sqrt(M) [sqrt(M X)+X (X^2+M)^(1/4)(1+NH/(X M))^(1/4)].
The high bound from R209/R210, excluding the same factor, is
 N^eps [M sqrt(X)+X M/sqrt(H)].
The zero-frequency/primitive correction is NOT reintroduced at m. Empty subsets are harmless.

Assume X<=C N^.48 and g>=N^.055. Then M<=C N^.545. If M<=N^.51, the whole nonzero shell R210 bound (with literal Jlen) is <=N^eps [M sqrt(X)+sqrt(M X * L min(M,Jlen))] <= N^(.995+eps), since L Jlen<=C N. If N^.51<M<=C N^.545, set H0=M*N^(-37/75) with 37/75=.493333..., rounded to a dyadic scale (fixed factors harmless). On H<=H0, the first low term exponent <=.545+.48/2=.785. The second exponent is <= .545/2+.48+.96/4+(1-.48-37/75)/4=.9991666666667. This follows by monotonicity in alpha=log_N X (the last max(0,1-alpha-37/75)/4 decreases at slope at most 1/4), and in theta=log_N M. On H>H0 the high second exponent <= .48+.545/2+37/150=.9991666666667. The exact fraction is 1199/1200. Sum O(log N) frequency blocks, restore 1/g, and sum over all genuine g>=N^.055 up to O(Q), using sum 1/g=O(log N), to prove
 |E_(gcd(abs(k),q)>=N^.055)| <= N^(1199/1200+eps).
Strict reserve 1/1200 before selectable losses. This improves R212's full elementary nonzero harmonic bound on the X<=N^.48 subregion: at Q=N^.6, Jlen=N^.52 and threshold N^.055 its second term exponent is .48+min(.6-.055,(.6+.52-.055)/2)=1.0125, not power-small. The stronger gate uses the already licensed reciprocal completion, not a new external theorem. On X~N^.5 this new gate is NOT claimed, retain R212's prior bound there. No inference that generic primitive/small-g harmonics are negligible. Actual exhaustive consumer coverage, primitive mean and full raw hTail are distinct obligations; no new original zero harmonic term occurs in this selected harmonic estimate.

## Terminal

New intrinsic gcd energy and joint fibre estimate; a restricted all-d* intermediate-Y W4 payment with FG^2 gate. New adaptive reduced-modulus dense harmonic sector on X<=N^.48 and g>=N^.055. Generic maximal-scale signed W4 and generic dense primitive/small-gcd low/middle physical harmonics remain OPEN, as do actual same-family provider bindings, raw hTail and exhaustive consumers. Full87 paid ranks unchanged 27408/32768. construction_ready=false. No new axiom, external input, production Lean edit, compilation, kernel replay or formula acceptance. A/C/G19 untouched.

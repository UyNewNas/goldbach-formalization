# R259 — simultaneous pair-product/lcm selection and actual attachment-weighted physical product energy

Baseline 3b2d8383c2d8db233c5194a09dd9be2efde4b6d4 (R258), branch compared identical. DESIGN ONLY. Reuse R257 repeated maximum prime-power lemma, R258 two-free-numerator count, R256 joint original W3, R246 joint W4 and exact physical product character return, R249 coarse owner tree and primitive aggregation, R254 actual small/rough attachment and finite joint upper count, R253 direct scalar bound. Preserve frozen 1106, actual rho/keep/tag, S1/S2, raw hTail, four NumericGates/eight ClassicalInputs. No new external theorem/axiom, production Lean edit, compilation, kernel replay, formula acceptance or occupied census.

## A01 A pair with both large product and large lcm

Use exactly R257/R258 original h_i/s_j rational collision, nonzero signed numerators |h_i|<=H, original s_j~S, reduce four fractions independently to a_i/b_i, b_i>0, a_i nonzero, gcd(a_i,b_i)=1. For a fixed reduced fraction |a_i|<=C H b_i/S and original representation multiplicity <=C S/b_i. Let D=lcm(b1,b2,b3,b4). By R257 every maximal prime-power valuation of D attained at least twice, D²|prod b_i and D<=C S². Order the four denominators b1>=b2>=b3>=b4 (only for counting, retain original sign of each fraction; at most 24 orders). Then both b1*b2 and b1*b3 are >=D, because each is at least the product of its complementary pair and total product>=D². Also b1>=sqrt(D), since total product<=b1^4. Let L12=lcm(b1,b2), L13=lcm(b1,b3). Every maximal prime valuation is attained among the first three denominators (at least two indices attain it). Thus for every prime p, writing v_i=v_p(b_i), v=max v_i,
 max(v1,v2)+max(v1,v3)>=v1+v.
Hence D*b1 divides L12*L13. In particular max(L12,L13)>=sqrt(D*b1)>=D^(3/4). Choose pair (1,2) or (1,3) attaining this maximum, fixed tie rule. The selected pair simultaneously satisfies
 b_i*b_j>=D, lcm(b_i,b_j)>=D^(3/4).
This is not the maximum-lcm pair of R258, which only guaranteed b_i*b_j>=D^(5/6). Both constraints are used jointly, no exchange of incompatible pair selections.

## A02 Return the two-numerator Diophantine count

For fixed reduced denominators and selected pair i,j, choose the other two nonzero numerators in <=C H² b_k b_l/S² ways (no artificial +1: empty support if range too small). Remaining two numerators satisfy one linear equation with primitive coefficients b_j/g,b_i/g up to signs, g=gcd(b_i,b_j); possible solutions differ by integer multiples of (b_i/g,+/-b_j/g). Therefore <=C(1+H*g/S) solutions, ignoring extra numerator unit masks only positively. Restore original four representation multiplicities <=C S^4/(prod b_i) as in R258. Count per denominator quadruple <=C[H²S²/(b_i*b_j)+H³S/lcm(b_i,b_j)] <= C[H²S²/D+H³S/D^(3/4)]. For each D<=C S² at most tau(D)^4 choices, selectable x^eps. Sum D^-1 <=C log(2S), D^-3/4 <=C S^(1/2). Thus unrestricted exact nonzero rational collision energy (zero common difference may be counted only positively)
 E_rat<=x^eps[H²S²+H³S^(3/2)].
All original polynomial bounds and weights respected. Combine with prior best:
 J=min(H S³,H³ S²,H² S^(7/3)+H³ S^(4/3),H² S²+H³ S^(3/2)).
For H=S^h, fixed 0<h<1/2, the new bound has exponent 2+2h (up to selectable loss), which improves previous best for all such h. For 1/2<=h<3/4, exponent 1.5+3h is strictly below previous best in the fixed open interval, including h=.5. At h>=.75 retain prior min; no uniform strict improvement. No claim of cancellation of signed weights within exact rational fibres.

## A03 Existing joint W3/W4 return

On precisely R256 original W3 coprime sector gcd(n1,r2*s_*)=1, actual f~F, L=U/(dF), Wstar=U²R²S³:
 W3_coprime<=x^eps Wstar/d * [H/S+sqrt((1+U/(LR))*(1+RS/F))*sqrt(H⁴/(URS)+J/S⁴)].
Original distinct-rational modulus collision unchanged, true k=0 diagonal separately counted on original interval; no positive completion inflation. Noncoprime outer sector not treated here. On R246 original W4 double-unit complete joint operator:
 |W4_unit-unit|<=x^eps C sqrt(F(D_b+F)) sqrt(H⁴S⁴+C J).
At maximal Bstar=UR,Cstar=URS, D_b~Bstar,C~Cstar,F<=O(Bstar), relative to Bstar*Cstar*S² new equality term is sqrt(F*(H²/S+H³/S^(3/2))) by J/S³, take min with previous alternatives. Distinct-rational term H²sqrt(F/Bstar) unchanged. No uniform maximum-scale strict gate, no proof of same-family eight-field provider, E2/E3 or original nonunit W4 return. No new occupied rank.

## B01 Actual physical product energy with unique attachment

Use R246–R249 exact physical product coefficient Z(j)=1_(j!=0,0<N+j<=C0 N) B_z(N+j) sum_(q actual,q|j) rho(q), original high q~Q with Q>=const*N^.52 and Q<=C N^.6, |rho|<=1, target-unit actual q. For literal small/rough attachment verified R254: q=s*b, s<N^epsilon, fixed 0<epsilon<=1/384, s supported on primes <W=N^(epsilon²), b supported on primes>=W, original actual retention/keep and sign-sensitive weight. Require actual bridge for tagged coefficient; no assumption all rows satisfy. Fixed epsilon, eventually W>z where log z comparable log N/(loglog N)^3. May select a true subset of s independent of j, actual rho unchanged on that selected carrier; any additional q-only mask allowed as positive upper restriction. Z itself remains signed. Only its positive energy use triangle after expansion:
 Z2=sum_j |Z(j)|² <= sum_(q,q' actual) sum_(j!=0,0<N+j<=C0N,lcm(q,q')|j) B_z(N+j).
For q=s*b,q'=s'*b', unique factorization (small and rough prime support disjoint), let l0=lcm(s,s'), d=gcd(b,b'), b=d*u,b'=d*v,(u,v)=1. Then lcm(q,q')=l0*d*u*v exactly, and j=l0*d*u*v*t, t signed nonzero. No factorization of zero. For fixed s,s', put B=Q/s,B'=Q/s'; in dyadic d~D, u~A=B/D, v~A'=B'/D, |t|<=C T, T=N D/(l0 B B')=N D*gcd(s,s')/Q². Nonempty block implies T>=c>0, D>=c Q²/(N gcd(s,s'))>=c N^(.04-epsilon). This is fixed positive power uniformly on the original high shell. d,u,v rough at threshold W; each of u,v if >1 has size>=W, hence its containing scale has fixed polynomial lower length, though the original actual interval may be shorter. Split the cases u=v=1, exactly one unit, both nonunit. Unit coordinate fixed equal to 1, its containing scale comparable to 1. Keep actual d interval and physical endpoint; drop gcd(u,v)=1 and retained masks only in positive upper bound. All scales polynomial.

## B02 Joint roughness in d and physical value, plus other rough coordinates

At fixed u,v,t, the positive integer d interval (including w=N+l0*d*u*v*t positive <=C0 N) has containing length O(D). Require both d and w rough at z, valid necessary condition since actual d has primes>=W>z. For p<=z not dividing N*l0*u*v*t, the two linear expressions d and w have two distinct forbidden residues. At exceptional primes at most two, with impossible all-residue conditions treated as empty. R254 finite Bonferroni upper proof applies exactly: endpoint errors N^o(1) absorbed by fixed positive power D; missing local density at primes dividing polynomial-sized nonzero N*l0*u*v*t costs at most fixed power of loglog N via totient bound. Hence #d <=C D(loglog N)^C/log² N. This uses rough w and d in SAME count, not an independence assumption. Constants fixed before N.

For each nonunit u and v, count rough integers in its own containing dyadic scale by original R247 one-polynomial upper bound (or R229 rough count); since u,v>=W whenever nonunit, fixed epsilon² gives polynomial length. Thus count <=C A(loglog N)^C/log N and corresponding A' for each nonunit; unit coordinate contributes one. Count signed nonzero t by O(T), no added 1. Consequently one D-block with i nonunit coordinates among u,v has count <=C D A A' T (loglog N)^C/log^(2+i) N = C N/l0*(loglog N)^C/log^(2+i) N. If either u=1 or v=1, D is pinned within a constant dyadic factor of B or B', so only O(1) D-blocks for each fixed s,s'. If both nonunit, at most O(log N) D-blocks, paid from their two rough density factors. Therefore:
 - b=b' (u=v=1) contributes <=C N/l0*(loglog N)^C/log² N, and requires s,s' comparable by fixed q-shell endpoint ratio;
 - b!=b' contributes <=C N/l0*(loglog N)^C/log³ N.
This is a rigorous positive bound for actual physical product energy. No arbitrary Brun expansion in the signed character sum; finite upper sieve used only where its endpoint cost is absorbed before restoring pairs.

## B03 Return explicit actual attachment lcm masses

For selected actual small attachment set S define positive pair masses
 L_diag = sum_(s,s' in S, s/s' bounded between fixed reciprocal shell constants) 1/lcm(s,s'),
 L_all = sum_(s,s' in S) 1/lcm(s,s').
Uniform absolute bound from B02:
 Z2 <= C N (loglog N)^C [ L_diag/log² N + L_all/log³ N ].
The actual pair support may make these smaller; no assumptions of signed cancellation in either. For whole s<N^epsilon, write s=g*u,s'=g*v with gcd(u,v)=1. Then 1/lcm=1/(g*u*v). Dropping gcd restriction positively, harmonic sums give L_all<=C log³ N. For comparable s,s', u,v comparable, at fixed g each dyadic pair of u,v has total reciprocal uv mass O(1), O(log(2N/g)) such blocks. Sum 1/g gives L_diag<=C log² N. Thus whole attachment recovers R247 Z2<=N(loglog N)^C, not new general gain.

If select ONE true dyadic s band s~S0 (within original active level) then for each g, u,v in fixed comparable dyadic intervals of scale S0/g, reciprocal mass O(1) including bounded scale. Summing g<=C S0 gives L_all,L_diag<=C log(2S0). Therefore on that band
 Z2<=C N(loglog N)^C log(2S0)/log² N,
 in particular <=C N(loglog N)^C/log N for polynomial-size S0. If all s<=log^D0 N with fixed D0, both masses <=C_D0 (loglog N)^3, yielding Z2<=C N(loglog N)^C/log² N. This does not require complete attachment or partial Rosser sandwich, and applies to the dense short-harmonic region because d, and any nonunit u/v, have the fixed-power lengths. But this is only an improved positive energy, no proof of signed end-point cancellation. Restore R249 coarse-owner primitive return |E_direct|<=C (loglog N)^C sqrt(N Z2 A_tau/X)+O_A(N/log^A N) on the same original selected carrier with charged reductions valid; A_tau<=X log^-k N(loglog N)^C as R229. Gives local B< (k+1)/2 for single general dyadic s band, B<k/2+1 for polylog s, vs R249 B<k/2. Neither improves R253/R254 scalar precision on same high-shell carrier. The point is a new energy bound for actual signed product sequence, potentially usable in a future genuinely signed estimate, not a new best scalar exponent. Summing dyadic s bands by triangle loses gain; no claim uniform improvement for complete coefficient.

## B04 Remaining dense endpoint

R258 exact linear centered CRT cancellation still leaves endpoint term Q A0 B_J(N) when a~X~sqrt N and Q>=N^.52. B01-B03 do NOT prove cancellation of those endpoint terms. Nor do they permit arbitrary enlargement of actual rho support, replacement of actual small weights, or application of R255 complete-attachment sandwich on a truncated band. To close dense F043 need an estimate of true signed correlation between product coefficient and primitive complement array (or equivalent compatible original spectral route) beyond both positive energy and positive first moment. R253 general local high-shell B<k+1, R254 selected B<k+2, R255–256 compatible complete attachment B<k+3 unchanged as best scalar bounds; raw log-17, outer aggregation, no-free/multi-short and exhaustive actual consumer return remain open.

## Terminal

A01–A03 prove improved unrestricted exact rational energy via simultaneous large pair-product and lcm, returned to existing joint W3/W4 without new external theorem. B01–B03 prove actual attachment-weighted physical product energy, including one fixed attachment band and polylog attachment, with distinct and equal rough-history contributions separated and no critical Brun-term loss. No new best scalar F043 precision, no dense signed endpoint closure; generic F041 eight-field same-family provider and raw F043 log-17 open. Full87 previous 27408/32768 not re-censused; construction_ready=false. No production Lean edit, compilation, kernel replay or formula acceptance. A/C/G19 untouched.

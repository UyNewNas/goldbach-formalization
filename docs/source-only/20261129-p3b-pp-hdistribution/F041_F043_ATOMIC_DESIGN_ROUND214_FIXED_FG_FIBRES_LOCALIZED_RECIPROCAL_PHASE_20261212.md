# R214 — fixed original f,g rational fibres and short-interval reciprocal phase localization

Baseline 99ebdee68fc526e2acbc08fa150817cc691cf3f6 (R213), branch comparison identical. DESIGN ONLY. Frozen 1106, literal rho, S1/S2, hTail, four NumericGates/eight ClassicalInputs unchanged. Read R209–R213; use the existing R60 reciprocal completion exactly as returned in R211 B01. No new external theorem, axiom, Lean edit, compilation or formula acceptance.

## A01 Fixed original f,g intrinsic gcd beta energy and actual support

Retain original beta tuple: z=s1*s2, y=f*(h1*s1-h2*s2)!=0, positive s_i~S, nonzero signed f~F with fixed sign, 0<|h_i|<=H<=S, original bounded weights and all masks. Set g=gcd(s1,s2), s1=g*u,s2=g*v,(u,v)=1, k0=y/(fg)=h1*u-h2*v, d*=gcd(abs(k0),u*v). Partition actual tuples by exact f,g and dyadic T<=d*<2T, not by newly chosen coefficients. For fixed y,f,g, d* divides abs(k0) and split d*=d1*d2 with d1|u,d2|v. As in R213, d1|h2,d2|h1. Count h1,u in O(HS/(g*d*)) ways, then factor the nonzero h2*v=h1*u-k0; divisor subpower cost. The repeated h pair has O(1+Hg/S) possibilities at fixed s1,s2,k0. Cauchy on the divisor-bounded s1,s2 decomposition at fixed y,z and sum over selectable d* and d1 choices gives the fixed-y energy bound x^eps HS/T*(1/g+H/S). The genuine nonzero y are multiples of fg, so there are O(Y/(abs(f)*g)) such y with abs(y)<=C0Y, without an additive unit floor. Hence
 E_f,g,T <= x^eps HSY/(T*abs(f)*g)*(1/g+H/S).
For the same selected coefficient array, z is a positive multiple of g^2 with z<=C0Z and y is a nonzero multiple of fg. Counting coefficient positions, not tuples, gives
 L_f,g,T <= O(YZ/(abs(f)*g^3)).
Both statements include empty blocks. No use of a divisor count at zero.

## A02 Exact fixed-f,g fibre length; return to signed W4

For fixed original f,g, y/z=(f/g)*(k0/(uv)). A fixed rational fibre determines the reduced signed numerator a and positive denominator b of k0/(uv). Then k0=d* a, uv=d* b, and (y,z)=(f*g*d* a,g^2*d* b). Thus there are O(T) coefficient positions on this fibre for d*~T, regardless of h-pair and s-factor multiplicities. R_beta<=O(T) E_f,g,T by Cauchy, on the same array. This removes R213's factor FG^2 at the fixed-f,g step, not by ignoring collisions between different f,g. The latter are handled by summing the original signed kernels using triangle inequality.

Apply R210 joint completion to each b,c-independent selected coefficient:
 |K_f,g,T| <= x^eps C sqrt(D(1+D/C)) sqrt(C R_beta+L_f,g,T E_f,g,T).
Insert A01 and split the two square-root terms by triangle:
 |K_f,g,T| <= x^eps C sqrt(D(1+D/C) HSY) [
 sqrt(C/abs(f))*sqrt(g^(-2)+(H/S)/g)
 + sqrt(YZ/T)/abs(f)*sqrt(g^(-5)+(H/S)*g^(-4))].
Now sum the actual f~F and g~G (dyadic G>=1), by positive upper bounds on the full dyadic intervals. Sum_f abs(f)^(-1/2)=O(sqrt F), sum_f abs(f)^(-1)=O(1), sum_g g^(-1)=O(1), sum_g g^(-1/2)=O(sqrt G), sum_g g^(-5/2)=O(G^(-3/2)), sum_g g^(-2)=O(G^(-1)). Therefore
 |K_F,G,T| <= x^eps C sqrt(D(1+D/C) HSY) [
 sqrt(C F (1+H G/S))
 + sqrt(YZ/T)*(G^(-3/2)+sqrt(H/S)*G^(-1))].
Fixed factors such as sqrt 2 are absorbed. This is a bound on the entire actual signed tuple subblock, including all original weights. It strictly improves the two R213 envelope factors on many large-g sectors; there is no claim of a strict improvement for every possible block. Sum disjoint T blocks, costing logs, or retain their T-dependence. No multiplication of two estimates for the same signed sum.

At nominal D=x^.401955995, S=x^.196084005, C=x^.59804, Z=x^.392168010, W*=x^1.392164005, take Y<=x^.18, H<=S, F=x^.002, G=x^.008. The previous R213 FG^2 exponent .018 fails its illustrative .01 gate, but F(1+HG/S) exponent <=.01. The rational term gives total exponent <=1.3891220025; the cross term inside the square root has exponent <=.18+.392168010-.016=.556168010 (T>=1), which is smaller than .60804. Strict reserve .0030420025, before square-root return and original fixed tiny-sigma costs. No claim that this nominal example is occupied or exhausts the f,g blocks. At maximal Y and g=1 the generic cross term remains too large. Original S01–S08 same-family bindings remain open.

## B01 Localize the true short index before the reciprocal completion

Use exactly the R61/R62 true one-free rectangle, original c=N^o(1), dyadic n~X with lower endpoint comparable to X, original bounded q-independent a_n, E_a<=N^eps X, L<=C X, J actual positive integer interval with X*Jlen<=C N, original q~Q<=C N^.6 and rho, own-unit, rough-gap, owner and Abel prerequisites. Original primitive correction unchanged. The same argument applies at R212 reduced modulus m=q/g with the exact mask a_n^(g), rho_g(m), and the outer factor 1/g, only to the actual primitive nonzero harmonics. In this section write M for a modulus scale (Q or Q/g), W for its actual squared weight mass <=O(M), and h for its signed centered harmonic. No new sparse-weight premise.

R211 B01 derives a fixed-h reciprocal bound via the original R60 pair completion. For distinct n,n' in the short dyadic interval write n=d*u,n'=d*v,(u,v)=1. The reciprocal pair phase has modulus Lpair=lcm(cn,cn')=c*d*u*v and Cpair=N*h*(v-u), and smooth phase parameter abs(Cpair)/Lpair=N*abs(h)*abs(1/(cn)-1/(cn')). R60 gives the absolute zero term Q*gcd(Lpair,abs(Cpair))/Lpair (with Q replaced by M here) and nonzero envelope bounded by
 N^eps sqrt((Lpair+M)*(1+abs(Cpair)/(Lpair*M))).
The total absolute zero-term contribution over the original entire dyadic short interval is <=N^eps M X by the R60/R211 gcd summation (before signed cancellation), and the original diagonal <=M E_a. These bounds also apply to the sum over all disjoint within-block pairs. Use the same enlargement to the full modulus interval as R211 after the positive fixed-h Cauchy square, retaining (cn,m)=1. Do not impose gcd(N,m)=1 inside that enlarged reciprocal square. The original physical modulus support retains it.

Choose B>=1 an integer, partition the dyadic short carrier into at most O(B) consecutive intervals of width O(X/B) if B<=X; otherwise use singleton intervals, at most O(B) of them. This is an exact partition of the original a_n, no modification of weights. Denote the actual coefficient on block i by a_i, support L_i, and positive absolute diagonal/zero budget Z_i. Then sum_i Z_i<=N^eps M X. For every distinct within-block pair when B<=X,
 abs(Cpair)/Lpair <= C N abs(h)/(c X B).
If singleton blocks there are no such pairs. Also Lpair<=C c X^2; c absorbed at selectable subpower loss. For each i, the original fixed-h short square over the enlarged modulus interval is thus <= Z_i + N^eps L_i^2 sqrt((X^2+M)*(1+N abs(h)/(X B M))). The pointwise divisor-bounded short coefficients are included in the N^eps factor. Now apply actual weighted Cauchy per block and triangle on the original signed sum. Summing sqrt(Z_i) <= sqrt(O(B)*sum Z_i) and sum L_i=L<=C X gives the new low/middle-frequency return on H<=abs(h)<2H:
 |E_low(M,H)| <= N^eps sqrt(W) [
 sqrt(B M X)
 + X (X^2+M)^(1/4)*(1+NH/(X B M))^(1/4)].
For fixed h use |dJ_m(h)|<=O(1/H), then sum O(H) harmonics as in R211. The exact primitive subset is allowed by the same positive enlargement. The optional min(1,H Jlen/M) factor can be retained but is not needed below. For reduced modulus the above is multiplied by 1/g; no extra primitive correction at m. The improved phase parameter is paid for by the sqrt(B) increase in the diagonal/zero-term return. This is not an improvement of the generic square-root Weil term independent of phase.

## B02 Full dense shell gate M<=N^.558 at X<=N^.48

For the same original or reduced-modulus signed nonzero harmonic sum, retain the R209/R210 high-frequency estimate (before 1/g if reduced):
 |E_high(M,H)| <= N^eps [M sqrt X + X M/sqrt H],
 since W<=O(M). For M<=N^.51 use R210's full sharp interval bound with L*Jlen<=C N; exponents <=.75 and .995 at X<=N^.48. For N^.51<M<=C N^.558 choose B=ceil(N^.06) (singleton option above) and H0=M*N^(-.48), rounded to dyadic, with H0>=N^.03 up to constants. In lower blocks H<=H0, B01 first term exponent <=.558+.48/2+.06/2=.828. For the second, write alpha=log_N X<=.48, theta=log_N M<=.558; its exponent is at most
 theta/2+alpha+max(2alpha,theta)/4+max(0,.46-alpha)/4.
It is nondecreasing in alpha and theta (last max has slope >=-1/4 in alpha), so <=.279+.48+.24=.999. On H>H0 the high-frequency second exponent <=alpha+theta/2+.24<=.999; the first <=.798. Fixed constants and log blocks absorbed in selectable eps. Thus every original dense modulus shell M<=C N^.558 at X<=C N^.48 has nonzero-frequency bound O(N^(.999+eps)), including genuine primitive and small-gcd harmonics when M=Q. The primitive zero correction and original one-free return are as in R210. This is a sufficient local gate, not a verified census of remaining consumers.

For larger original Q<=C N^.6 use R212 exact reduction for all g>=N^.042. Then M=Q/g<=C N^.558 and the same bound applies to each actual reduced shell with its own-unit short mask, genuine rho(gm), primitive harmonics, literal J and factor 1/g. Summing over g using sum 1/g=O(log N) proves
 |E_(gcd(abs(k),q)>=N^.042)| <= N^(.999+eps)
on X<=N^.48. This improves R213 threshold .055 under the SAME short-scale hypothesis. For generic dense Q~N^.6 and primitive g=1, the phase-localized low second term retains base exponent .3+.48+.24=1.02 even before phase loss. Thus neither the full nominal dense primitive low/middle block nor X~N^.5 generic dense rows are established. No proof of full raw hTail or exhaustive rank/consumer coverage.

## Terminal

A01–A02 prove the actual fixed-f,g fibre estimate and stronger g-decaying nonzero determinant envelope; B01–B02 reduce reciprocal phase loss via exact short partition with paid diagonal loss, obtaining a full dense local shell gate and extending the large harmonic gcd sector to exponent .042 on X<=N^.48. Both generic maximal-scale W4 and generic maximal dense primitive low-middle physical harmonics remain OPEN, as do actual same-family suppliers and exhaustive consumers. Full87 paid ranks unchanged 27408/32768. construction_ready=false. No new external input, axiom, production Lean edit, compilation, kernel replay or formula acceptance. A/C/G19 untouched.

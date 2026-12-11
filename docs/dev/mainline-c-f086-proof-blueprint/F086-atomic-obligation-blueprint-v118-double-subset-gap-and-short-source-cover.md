# F086 V118 — double subset-gap allocation and a universal .0042 short-source cover
DESIGN ONLY. Baseline V117 6b8a903fa3a698110bb5a44cb69ab63713f6eac5. Preserve V114 actual compact witness e=1/1024,m=10,h=39/400, common p<1/100000, frozen n48, ALL16, H248, E=false, K*,K0,B48. No Lean edit/build or new external hypothesis. This round proves a uniform direct geometry result stronger than V116, using two successive applications of the exact subset-gap theorem. It does not prove full shallow-source coverage or actual PP.

## R118-01 First group chosen from whole word
For the padded rough endpoints t_i, write R=sum t_i, T=R+p, M=29803/50000=.59606, g=M-T>=0. As V116, full squares+p<=M, and the total rough endpoint inflation and small attachment upper bound are already paid. Work on high atoms T>.48, hence R>.47999. Let a literal individual prime source endpoint u satisfy 0<c0<=u<=21/5000=.0042. Here c0 is the fixed positive exponent floor of the finite source family, not a new hypothesis on its arithmetic. Set d=min(10^-6,c0/4), fixed before N, positive. All actual local source-scale and dyadic constants must be charged from the reserves below. By V116 subset-gap lemma there is a whole-slot first group with sum a such that
 max(0,u-d-g)<=a<=u-d.
 Indeed u-d lies in [0,R]; take the greatest subset sum no larger than u-d, whose distance is at most g by the consecutive-gap bound. Empty group legal. The first gate a-u<=-d has strict margin. This improves on V116's a=0 choice and does not need a selected-complement-square condition.

## R118-02 Residual gap and second group
Remove the first group occurrences, keep remaining order. Every omitted-prefix square (with no selected mass added) is no greater than the original full square <=M-p. Residual rough mass R-a; V117 exact gap formula implies residual largest subset gap g_res<=M-p-(R-a)=g+a. The same bound follows directly by subtracting selected tail mass from the full square; no presumption residual squares include selected mass. Let
 L=max(0,2u+2T-2a-1+d).
 If L=0 take b=0. Otherwise L<=R-a because
 (R-a)-L=1-2u-T-p+a-d>=1-2*(.0042)-M-.00001-.000001=.395529.
 Choose remaining subset b in [L,min(R-a,L+g+a)] using residual gap theorem. Put c=T-a-b (group3 includes p, never attach it twice). Then G2=2u+b+2c<=1-d. All group sizes nonnegative, all actual prime slots allocated once. This chooses a fixed whole endpoint word assignment before discrepancy. If endpoint word/source chart ranges straddle decisions, refine first and choose one assignment with positive slack; do not choose on arithmetic tuple or signed AP.

## R118-03 Exact gate budget
Base-N preliminary gates are original G1=a-u, G2=2u+b+2c, G3=7/32+u+a+5b+2c, G4=(23u+16a+73b+39c)/16. If L=0, b=0 gives G3<=7/32+u+2M<=1.41507, G4<1.46 (using a>=0). If L>0 substitute b<=2u+2T-2a-1+d+g+a:
 G3<=7/32+7u+8M-3-5g+3d-4a;
 16G4<=91u+107M-34-73g+34d-57a.
 In case g<=u-d, substitute a>=u-d-g to get
 G3<=7/32+3u+8M-3-g+7d,
 16G4<=34u+107M-34-16g+91d.
 In case g>=u-d, use a>=0 to obtain
 G3<=7/32+2u+8M-3+8d <=7/32+3u+8M-3+7d,
 16G4<=18u+107M-34+107d <=34u+107M-34+91d.
 Last comparisons use u>=d. Thus uniformly
 G3<=1999837/1000000=1.999837,
 G4<=29921311/16000000=1.8700819375.
 Exact Fraction arithmetic executed in container confirms positive gaps 163/1000000 and 2078689/16000000 respectively; first two strict gaps d>0. Choose the original sigma,zeta and local scale kappa, kappa0 sufficiently small to fit these fixed gaps (for example allocate at most d/4 to local rescale and fixed dyadic multipliers; original sigma=zeta/2000 and all geometric/source-floor reserves obey original parameter order). For the actual signed coefficient p is chosen once subject also to prior geometric reserves; the theorem works with any p already paid in M. U,V power-large from actual source floor and x near N. The actual individual prime alpha has original SW by V94/V108, its complement a fixed-rank divisor-bounded convolution; source gates and modulation must be bound as V107/V108, not inferred from geometry alone. This is not a new Medium analytic estimate. The original Medium provider accepts unit factors when a or b=0; all groups are whole-slot prime convolutions with the exact same physical coefficient after restoring masks.

General refined sufficient test for a larger u with u-d<=R and L<=R-a: retain the piecewise bounds above BEFORE dropping g. In particular in g<=u-d case, require 7/32+3u+8M-3-g+7d<2 and (34u+107M-34-16g+91d)/16<2. In g>=u-d case one can retain 7/32+7u+8M-3-5g+3d and (91u+107M-34-73g+34d)/16. Require fixed strict reserves, not mere non-strict endpoint. This covers additional lower-total-mass atoms without a near-cap selected band; not sufficient to prove all shallow words.

## R118-04 Twenty-mark reduction, not a change to table depth
Use actual four root marks >=417/5000, common physical level<=3/5, Lroot<=333/1250. The V111/V117 ordinary appended-prime bound (relative append in [1/6,1/2], with pairs read descending as two additions) gives u_n<=333/2500*(5/6)^(n-1). At n=20, exact bound 1129150390625/270826551115776=.004169275080205478<.0042, with positive exponent gap .00003072491979 for fixed endpoint enlargement. At n=19 this bound is .005003130096... and insufficient. Therefore every switched source literally including >=20 such inherited ordinary appended marks has an admissible short individual source slot for R118-01..03. Conditional on actual source ABI and original prime SW, all modulus-word geometry for those leaves is covered, even inactive cells. Count appended prime occurrences, not generations or zero-addition anchors. Remains at most 19 appended marks for any still-uncovered history. All shallow paths must still be handled; full 248-generation semantics unchanged. No assumption of new source prime not present in actual product.

## R118-05 Executed exploratory coverage search (NOT proof)
Executed /tmp/f118.py in analysis container (NumPy, seed118, 1800 random Dirichlet draws per rank, total .48.. .596, concentration uniform .5..8, descending, first stop<.19385, third<.09769, odd cubes<b0). For each admitted sampled word enumerated 3^j allocations and merged weak zero-attachment preliminary u-intervals. Tested equal-root limiting u in [.111,.151] step .00025 and source subset sums including possible cofactor 1-4u. Ranks4..9 completed without a new obstruction; rank10 timed out. This is a relaxed illustrative source geometry, not a census of actual admissible unequal roots, and float decisions are not certificates. No universal conclusion or percentage. The mathematically proved results are R118-01..04 only. Need actual shallow joint geometry proof or a rigorous alternative. Do not repeat generic exploratory search as evidence of completion.

## Status
Short-source threshold .0015 -> .0042, deep-source cutoff 26 ->20 actual appended marks. V114 density witness unchanged; active and other covered regions retained. Remaining shallow inactive high PP geometry, literal source and modulus tensor bindings, actual H248 per-action licences and original n48 receiver still OPEN. No Lean acceptance or changed frozen formula. design_complete=false; construction_ready=false; kernel_accepted=false.

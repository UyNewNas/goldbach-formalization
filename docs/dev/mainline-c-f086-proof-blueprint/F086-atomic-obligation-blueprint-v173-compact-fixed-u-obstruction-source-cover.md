# F086 V173 — exact inactive compact partition obstruction at one U, and alternate original-root source cover

DESIGN ONLY. Continue V172 86332e0fc133409ee856c6388e2ee43d6a9f4b7a. Preserve V114 actual compact witness e=1/1024,m=10,h=39/400, common precision p<1/100000, 1106 n48/H248/ALL16/E=false/K*/K0/B48 and 106 actions. No Lean edits/build/new external premise or replacement coefficient. This is a genuine whole-slot partition obstruction for ONE fixed U, not a counterexample to signed PP or F086.

## R173-01 Actual source and scope
Fresh compare C branch against V172 identical. Read V114 blob 1d15f68a950e0d0bb44d91ae67fd1e5aec832632, V148 e8ad77874060f8cf5d32ef637d1850830e78213b, V150 92db43b58bc5298510933b7a42e0f86257f780ba, V152 f7edd2fa6fe07197628231e9940c6476a74b5ec8, V115--119 and ActualExtendedThirdPhysicalCell.lean 4fb8d6377b001b5a93132dc56a489bf16cde3dba. V148's high TOTAL obstruction requires a much smaller e than V114; cannot apply that result directly to V114. This new obstruction uses actual V114 old-policy rank10 word below total cap and all four gates. Fine candidate avoids compact inactive cutoff but requires separate density and atom proof; no substitution made.

## R173-02 Exact word admitted by old compact policy
In units 1/100000 take t=(17127,17092,6466,5116,4475,4373,1292,1092,620,603). Total 58256. All positive strictly decreasing, t1+19/98304 <19/96-4/1024; t3=.06466<h=.0975. Actual odd prefix cubes Sprev+3*t_i in same units at i=1,3,5,7,9: 51381,53617,59226,58525,58893. All strictly below b0=38147/64000=.596046875. Do not test even prefix cubes as if original policy did. Fixed precision p<1/100000 gives rough lower exponent p² below t10. As V148 literal selection proof, for N=2^D sufficiently large use distinct odd primes in small fixed power bands around each t_i preserving order, strict first-stop and odd tests, inactive third label. Actual compact policy inactive restores initial predicate; retain all selected primes in this history, even rank coefficient +1. Attachment factor1 with weight1 and unique small/rough split gives actual rho(q)=1. This realizes the word as nonzero moduli cofinally, conditional on source definitions and ordinary prime existence in fixed power bands (original PNT). Not a proof of any large discrepancy; no assertion every outer rounded atom uses exactly these rational endpoints.

## R173-03 Exhaustive exact fixed-U partition obstruction
Enumerate every 3^10 allocation of labelled rough slots, A,B,C the sums. Work first without small attachment and with sigma=0, x=N, residue=N; these are weaker gates than actual positive-margin original constraints. Set u=4000/100000=.04. Define four violations in common units 1/(32*100000), integer masses a,b,c and v=4000,d=100000:
 v1=32*(a-v);
 v2=32*(2*v+b+2*c-d);
 v3=32*(v+a+5*b+2*c)-57*d;
 v4=2*(23*v+16*a+73*b+39*c-32*d).
All four must be negative. Executed exhaustive JS DFS, exactly 59049 leaves; min over allocations max(v1,v2,v3,v4)=2240. Witness attaining minimum: a=3607,b=20430,c=34219; vector [-12576,-100224,2240,-448714]. Hence every partition violates at least one weak gate by >=2240/(32*100000)=.0007. Zero satisfying partitions. This is exact integer enumeration, no floating comparisons. Robustness: each normalized violation affine in the ten t_i and u; coefficients bounded by5 on t_i, <=2 on u. Perturb all t_i by at most 1/1000000 and u by at most 1/100000, total perturbation <=.00007 <.0007. Also local x/N log rescaling tends to1 on fixed-factor comparable x (or choose original kappa0 sufficiently small), fixed dyadic constants tend to0 on exponent scale, and actual nonnegative small attachment can only worsen gates. For any partition, actual group support endpoints cannot be below the actual constituent product exponents except fixed dyadic constant paid by reserve. Thus this is not a failure of one heuristic allocator; whole-slot factorization at this fixed U genuinely fails in an open neighborhood of this actual support word, even before strict sigma. It does not rule out other analytic decompositions, signed cancellations, non-slot factors with different licensed representation, or selection of a different actual source U. This does NOT prove the original source compiler necessarily chooses U=.04, or that a given HB chart lacks alternate eligible slots.

For every partition exact weak u interval has l=A and h=min((1-B-2C)/2, 2-7/32-A-5B-2C, (32-16A-73B-39C)/23). In common denominator 73600000, actual 6592 nonempty open intervals union:
 (0,2892480), (3218528,27291616), (27383616,30562032), (30602144,30714384), all endpoints divided by 73600000.
 First gap [.0393,.04373] is relevant; later intervals beyond original Medium range are diagnostic only. Strict endpoints not covered unless another open interval contains them. Reproducible DFS:
 for every word w in {1,2,3}^10 compute a,b,c as sums of integer t with those labels;
 accumulate min max(v1,v2,v3,v4);
 l=736*a; h=min(368*(d-b-2*c),23*(57*d-32*a-160*b-64*c),32*(32*d-16*a-73*b-39*c));
 keep h>l, sort l ascending/h descending; merge only strictly overlapping intervals.
This finite computation is an actual current-turn execution, not a Lean verifier or exhaustive census of all compact words.

## R173-04 Positive alternative source cover for this SAME word
Important: a fixed-U obstruction does not require abandoning V114. Use the actual four root prime slots of the F086 source where literally present, each exponent in [a0,d0]=[417/5000,59/250]=[.0834,.236], with positive-power complement. V119 original-prime/grouped-prime SW adapter allows selecting an actual original prime before HB instead of insisting on one arbitrary selected HB slot. This alternative must be licensed by actual source weights/geometry, not applied to arbitrary source. For the same word above, independently execute exact open-interval coverage with p_max=1/100000 attached to group3 and s=1/100000 in all four gates. Units d=100000, v variable, a,b,c rough group integer masses with c increased by1. Endpoints in denominator 73600000:
 l=736*(a+1);
 h=min(368*(d-8-b-2*c),23*(57*d-32*(a+5*b+2*c+15)),32*(32*d-240-16*a-73*b-39*c)).
Executed all59049 allocations, 6592 nonempty intervals. The following 14 intervals give strict overlapping cover of entire closed source range [6138240,17369600]/73600000. Each word lists labelled group assignments 1/2/3 in original descending slot order; group3 includes attachment once. Values below are exact endpoint numerators:
 word        l        h
 2313332112 6019744 6939008
 2333112322 6512864 7660288
 2331132213 7516032 8615248
 2311332322 8525088 9672512
 2311331222 9476000 10549824
 2331112322 10278240 11425664
 2313112322 11271840 12419264
 2311132213 12275008 13374224
 1233332213 13062528 14148864
 1233331212 14013440 14846224
 1233331112 14817152 15248080
 2311112322 15037216 16184640
 2311111222 15988128 17061952
 2133312112 17059008 17978272
All comparisons exact integers, e.g. minimum consecutive overlap 2944>0. Source endpoints strictly interior; s>0 paid already. Fixed sufficiently small endpoint/rescale perturbation preserves cover and original gates, e.g. use half s for final margin and refine on compact word/source neighborhood. This is a concrete verified alternative geometric receiver for this one word and nearby actual atoms where an original four-root prime is indeed available in product. Source choice fixed by original label, never chosen from discrepancy. Exact tensor and smooth source profile still required; direct use of original prime avoids forcing HB for this branch. No claim that all remaining words or all switched source leaves have such a cover.

## R173-05 Consequence and remaining work
Universal fixed-U compact coverage is genuinely false even under V114, so do not set its status complete using total cap or generic HB Medium. V171 analytic theorem for licensed atoms unaffected. New numerical certificate shows this obstruction can be routed to a different ORIGINAL source slot for this word, not a different physical rho. General next task is source-aware joint cover (for each actual compact word, at least one available original source slot or eligible grouped subset with strict gates; use actual source charts and V119 SW). If actual source lacks alternative, need licensed new decomposition within manuscript or separate original Fine candidate and same-rho All22 density; no silent substitution. Preserve V114 and V150 separately. Actual exhaustive global cover, n48 witness, actual H248 count suppliers and F031/F041/F043 kernel acceptance remain open. No Lean edit/build. design_complete=false; construction_ready=false; kernel_accepted=false.

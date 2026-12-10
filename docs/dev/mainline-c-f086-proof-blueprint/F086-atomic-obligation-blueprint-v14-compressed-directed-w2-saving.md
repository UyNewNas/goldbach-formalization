# F086 V14 — independent compressed directed W2 saving, actual36 Gamma16 certificate

Baseline a787602bcd8527e2e80001e284cf9ae15ded4117. DESIGN ONLY. Preserve actual H248 final array and B48. No Lean source changes, build, or bulk numeric replay. This round proves a nonzero independently directed saving for every actual W2 action, gives a finite compressed route for the remaining directed checks, and does NOT assert that the small savings suffice for the frozen H248.

## 1. Archive recovery boundary

The frozen paper manifest verification/full-numerical-source-manifest.json (paper ref b09e5791235ea2249ebc100db9d728251b276efa) identifies these key small records:
- certify_finite_step_table.json 319109 bytes SHA256 21a4b241c1eb50381a543d3f9c582f6d3281cce959e950a6f9e957d66d46069b.
- certify_lower_k_finite_table.json 77260 bytes SHA256 3b0bade588ef3248568442e69b683da3b9deedaa5513fd0fe8be06256e0070ac.
- certify_variable_kernel_finite_table.json 37403 bytes SHA256 87f0d0a7a5ee1552462449e669cf13d46ff78de88c258d094f697dc08a6ff951.
- expanded-w2-midpoint-table248-v1.json 137623 bytes SHA256 a91c371b8c69398619ebee8b17598c163fbf8b6267fa0470ed6930e2097a98ed.
- certify_w2_variable_kernel_savings.json 11656 bytes SHA256 ebeb242aaa1be7974baf819668c92041d6de213241e5a4389f225b5b6e09f89e.
- expanded-w2-midpoint-bank33-v1.json 1631068 bytes SHA256 4c6a282f32278cc7b62cf3b2a30c18de6b0bac69d5b769776c376f03969f171f.
- w2-variable-kernel-finite-table-independent-audit.json 37890 bytes SHA256 0e59ab84e9481d3d21cb81d597b313627c1fccfdfebded854dffa366d272789d.
- expanded33-w2-geometry-recurrence-review.json 10866 bytes SHA256 e7580a2a08975951789f7497b0916705bb3b63e65b2bb042f6b4647d02d1180e.
Actual release archive HEAD attempt from local container failed DNS resolution; GitHub connector has no release asset download action; library semantic search returned only paper text citing these records, not the archive. Source TeX files w2-variable-kernel-independent-review.tex, finite-step-table-certified-operators.tex, expanded-w2-midpoint-bank-and-table.tex returned 404 at proof-library/source/ despite manifest entries. No bytes or checksum validation claimed for these records. The small records alone do not prove integral bounds; recover actual witness or independent bounds.

## 2. Exact new mathematical saving for Gamma16 (all 36 actions)

Use actual W2 bank in ImbalancedChen/P5OriginalActionMassBound.lean originalRepairedW2Bank, 36 tuples in original order; exact rational extraction, no new action or altered K. Set a2=1/phi2, a3=1/phi3, b=1/s; 0<a2<a3<b<1/2. Gamma16 nonunit has four ordered distinct prime exponents a2<u1<u2<u3<u4<a3, rough cutoff at penultimate u3. From V5, original coarse cost mass is phi2*log(a3/a2)^4/24, equivalent to integrating constant 1/a2 against ordered reciprocal measure. On this domain original positive nonunit count mass density is bounded by
 G(u)=g((2-sum_i u_i)/u3)/u3,
 g(t)=max(comega,1/max(1,t)), comega=70893/125000,
 using alpha>=2, monotonicity of g (not monotonicity of Buchstab omega). This holds also if alpha=2 gives argument <=0, because g=1 there and any actual nonunit rough quotient has count envelope <=1 at actual argument; if no nonunit quotient its contribution zero. Thus G<=1/u3<=1/a2. Unit contribution remains as original (Gamma16 unit negligible by V5; no savings on units inferred). Actual count normalization K/4 times mass, W2 division by5 -> K/20. Let K=67619/10000.

Choose midpoint m=(a2+a3)/2, actual ordered subregion all four u_i<m. Since sum<=4m and u3<=m, and 2-4m>0 (m<1/2), t=(2-sum)/u3 >= 2/m-4=:t0. So g(t)<=g(t0). Difference between original coarse integrand and improved cost obeys pointwise
 1/a2-G >= (1-g(t0))/u3 >= (1-g(t0))/m >=0
 on this subregion (first inequality uses 1/a2>=1/u3); on entire remaining region difference nonnegative. Reciprocal mass of strictly ordered four in (a2,m) is log(m/a2)^4/4!, by product measure symmetry and null equality walls; no extra mark factorial, original ordered residual slots. Exact elementary lower log(m/a2)>= (m-a2)/m by int_a2^m 1/x dx>=length/m. Consequently the actual W2 base improvement from this single term is at least the exact rational
 d16 = (K/20) * (1-g(t0))/m * ((m-a2)/m)^4 / 24.
All parameters are original rationals; no approximate log, box replay or quadrature needed. This is a lower bound on saving relative to the V5 coarse Gamma16 mass. It is not a lower bound on an independently saved gain unless compared to that exact target. Gamma16 may already be included in archived variable kernel gain; use this as replacement directed lower proof or disjoint certified increment only, NEVER add it on top of an unknown existing gain. Original 3 actions at Kold=6.81 use their original coarse recost as in V5: gain calculated at K=6.7619. Expanded33 use K directly.

## 3. Executed exact rational check (not kernel acceptance)

I parsed the 36 literal tuples from current originalRepairedW2Bank and used BigInt rational arithmetic to compute d16 and floor(2^80*d16). All 36 are positive. For audit use index1..36 in exact list order. No Python or Lean proof receipts, no original witness read. Check algorithm:
 a2=1/phi2; a3=1/phi3; m=(a2+a3)/2;
 t0=2/m-4; g=max(70893/125000,1/max(1,t0));
 d16=(67619/200000)*(1-g)/m*((m-a2)/m)^4/24;
 floor_Q = numerator(d16)*2^80 // denominator(d16).
Exact result vector:
[574069763264409163,859259409968729552,878353218543408830,1225347035659033004,709192721909791503,1191697976890800948,783338154865894793,791484699600827869,1125621263774056008,803954272373568288,1039253362507977185,862602213776116257,936108157741194718,1080674945439460061,888777820977110831,1001931797713626949,878578457361101423,906692033590661181,855938374698054309,953658887903892170,830465712743632525,783336143930330331,686097778486843919,642610660222791606,528527558314688074,432299291273167998,376343278738689289,322345545871184771,257485097690127079,170453193365053259,103287979730529381,98889295035682689,66276676664934099,36723839669702768,16352027837751297,7214319029076103].
Smallest index36 approx 5.967544833624134e-9; largest index4 approx 1.0135833115464756e-6; index1 approx 4.7485937842522555e-7. Decimal values only reporting; exact integers authoritative. Actual action index, rational formula and exact integer inequality are implementable with norm_num or small generic rational verifier. Only 36 calculations, no millions of boxes. Does NOT demonstrate archived total gain sufficiency.

## 4. Compressed extension, finite directed endpoint test instead of witness identity

For each high-order nonunit term 16–21, use V5 exact ordered bands and penultimate cutoff. Coarse density integrand bound 1/l where l is the coarse penultimate floor (a2 for 16/17; a3 for 18–21), and g((2-S)/v)/v<=1/v<=1/l. For each ordered colour group, partition its original interval (l_g,h_g) by m_g0=l_g<...<m_gk=h_g. Partition by group MAXIMUM lying in (m_g,j-1,m_g,j], not by every coordinate. Ordered group r_g reciprocal mass of this maximum shell exactly [log(m_gj/l_g)^r_g-log(m_g,j-1/l_g)^r_g]/r_g!, by symmetry and subtraction of nested regions. Different disjoint colour groups independent product; original group order automatic, equality walls null. On a combination of maximum shells, let Smax=sum_g r_g*m_gj, Vmax=upper endpoint of group containing penultimate slot. For 2-Smax>=0, t_lower=(2-Smax)/Vmax and saving >=(1-g(t_lower))/Vmax by original v>=l, v<=Vmax. If 2-Smax<0 use saving lower ZERO; dividing negative numerator by upper v would give wrong lower bound. Could also use tighter 1/l-g(t_lower)/l if nonnegative, but no need. Multiply by shell mass. Exact directed log bounds using rational atanh (or original interval method): lower shell=max(0,lower log_upper^r-upper log_lower^r)/r!, not lower-minus-lower. Multiply nonnegative lower endpoints and floor Q once at specified certificate boundary. Sum over disjoint combinations. This is a product of k per colour group, often one or two groups, not k^rank boxes. It gives rigorous lower saving, though using only group maxima may be too coarse to recover full original gain. If insufficient, split each group by its sorted order-statistic ranks or count histogram across k bins; exact measure prod_i(log(b_i/a_i)^n_i/n_i!) on a count vector, with sum upper and penultimate label computed from cumulative counts. Refine adaptively only where upper/lower gap affects actual required total. Stop if directed total >= saved target, or no meaningful refinement gain / missing target; report gap, do not expand automatically to millions of boxes. For triple terms 9–15, coarse integrand C_i/v (V5), g(t)<=C_i from exact t_min; same shell/histogram rule with lower (C_i-g(t_lower))/Vmax>=0 if bound t_lower valid, otherwise zero; ordered source colour multiplicities and exact group intervals must match, especially overlapping intervals: split into disjoint alphabet first and preserve each original allowed word once. Gamma5 bad region has distinct triangular geometry and source 1/u cost; use actual bad region exact integral and no assumption this method captures original saved component. Unit20/21 remain unchanged. No double counting between coarse recost and savings.

For certificate acceptance one may prove any directed lower total >= exact archived required gain for EACH action, even if independent cover differs. If archived per-action required gains inaccessible, do not pretend d16 proves H248. Once archived arrays and coefficients available, use target-driven integer certificate check (not full generation recomputation):
 - Each needed cell bound at finite generation chooses one actual action or old value, requiring a directed lower base and nonnegative old feedback weights.
 - For old endpoint knot use minimum of both neighboring old lower integers, so BOTH dependencies retained. For zero/outside support exact 0.
 - Each chosen action inequality is finite rational integer comparison using verified lower mass, e.g. sum floor products if original ABI uses per-product floors; a lower floor convention may be used if proven adequate, do not assume identical output.
 - Traverse dependencies only to earlier generation; never prove target by an unsupported positive fixed point / cyclic subsolution. Finite old-only DAG, initial actual seed proved independently. Unused candidate comparisons are unnecessary when proving final LOWER bound, rather than asserting exact replay of producer's maximal choice. If all final H248 cells obtained >= frozen numbers, actual required H248 licence proved even if stronger table values differ. A proof of exact producer lineage still requires its ABI if claimed. Keep final serialized H248 unchanged, no numeric coefficient substitution at n48.
This is a reduced-check strategy, not proof that the required archived thresholds are met.

## 5. Atomic new nodes

VK01 actual36 exact parameters -> a2,a3,m.
VK02 positive residual and penultimate bound -> t>=2/m-4 on Gamma16 subdomain.
VK03 actual g monotonic and coarse constant -> nonnegative difference everywhere, explicit lower on subdomain.
VK04 ordered product measure symmetry -> log^4/24.
VK05 integral of 1/x -> rational log lower.
VK06 normalization K/20 -> exact rational d16.
VK07 literal36 rational evaluations -> listed positive Q80 floors (executed, not Lean).
VK08 exact per-colour maximum shell mass -> directed finite shell lower bound.
VK09 combined shells, positive residual guard -> directed high-order and triple saving (source binding).
VK10 exact archived gain per action -> compare independently certified gain >= required (OPEN missing actual gain).
VK11 old-array finite causal DAG and verified masses -> chosen-action lower certificates (OPEN actual records).
VK12 actual seed + VK10/11 + real counts -> frozen H248 licence (OPEN).
Remaining F086 n48 numeric semantic binding, genuine F041/F043/F023/F037 and real count graph. No construction unlocked, no new axiom/sorry/admit/native_decide/unsafe. No claim of full F086 design completion. 

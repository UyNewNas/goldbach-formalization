# F086 V117 — exact residual-gap DP, one-dimensional sufficient Medium interval union, and 26-mark reduction
DESIGN ONLY. Baseline V116 04f4949b1ecba5025f02a44aedafeb27fcf3e4ce. Preserve V114 actual witness e=1/1024,m=10,h=39/400 and common attachment precision p, original n48 two-band parents, E=false, ALL16, H248, K*, K0, B48. No new coefficient, external assumption, Lean edit/build or numerical integral replay. This round derives an exact residual subset-gap identity and uses it to compress a sufficient direct three-factor feasibility certificate to one-dimensional DP states. It gives a sharper deep-source reduction, not a complete global PP proof.

## R117-01 Exact largest gap identity
Let t1>=...>=tj>0 be any fixed ordered rational endpoint word (equal endpoints allowed, labels retained), R=sum t_i. For a finite real subset-sum set E including 0 and R, define largest consecutive gap Delta(E), with Delta({0})=0. Then
 Delta(E)=max(0,max_i[t_i-sum_{k>i}t_k]).
Upper bound: apply the interval covering induction of V116 with g equal to the displayed RHS. Lower bound: whenever t_i>sum_{k>i}t_k, a subset using only later slots has sum<=sum_{k>i}t_k, whereas any subset using any slot k<=i has sum>=t_i by ordering. Both endpoints are attainable (all later slots, singleton i), so this is a genuine consecutive gap. If no positive term, empty word is trivial; nonempty positive word has last slot positive. This proves equality, not just a bound based on the old physical level. No number of primes or selected-band assumption.

For any proposed first modulus group I with a=sum_I t, omit those slots from the ordered word. Remaining mass R-a, and by R117-01 its exact largest subset gap is
 Delta_I=max(0, max_{k notin I}[sum_{i<k,i notin I} t_i + 2t_k] -(R-a)).
Empty remaining word interpreted with max=0. The expression in max is exactly the omitted-word square quantity optimized by V115 minimax DP. Therefore that same DP, now allowed all a in [0,R] or only a<=the maximum licensed source u, computes
 Delta_min(a)=max(0,G_j(a)-(R-a))
 as the exact minimum achievable largest residual gap over every first group of given mass a. Keep one actual predecessor witness minimizing G. This is a stronger output interpretation than a yes/no test for the fixed selected band. It does NOT compute the exact nearest residual subset sum at an arbitrary target, so the resulting direct-group interval cover below is sufficient, not necessary. Never claim minimizing largest gap optimizes every target individually.

## R117-02 Sufficient direct three-factor intervals using only a and Delta_min(a)
Include the actual upper small attachment exponent p_max (use p_max=1/100000 in illustrative checks), put T=R+p_max. Keep the attachment in group3 only. For fixed first group mass a, residual rough mass R-a and residual gap g=Delta_min(a), choose group2 rough mass b from the remaining slots; group3 mass c=T-a-b. This differs from the variable b in old selected completion, no selected-square claim needed when directly checking four gates.

Let u denote an actual licensed source prime/medium endpoint exponent in base N and choose a positive fixed reserve s. Sufficient preliminary gates are
 a+2s<=u;
 2u+b+2c<=1-9s;
 7/32+u+a+5b+2c<=2-16s;
 (23/16)u+a+(73/16)b+(39/16)c<=2-16s.
These are stronger than the strict original gates with sigma=s, before local rescale. Fix s and all reserves small enough in actual application to match the original parameter order (sigma=zeta/2000). Do not set s=1e-6 globally without checking source floor. The examples below use s=1e-6 only as a diagnostic rational reserve on their finite words.

Substituting c=T-a-b gives the interval
 b>=L_raw=2u+2T-2a-1+9s,
 b<=H3=(2-16s-7/32-u-2T+a)/3,
 b<=H4=(32-256s-23u-39T+23a)/34,
 and 0<=b<=R-a.
Case L_raw<=0: choose b=0, require H3,H4>=0 and first gate. This gives interval
 a+2s<=u<=min((1-9s-2T+2a)/2, 2-16s-7/32-2T+a, (32-256s-39T+23a)/23).
Case L_raw>=0: require L_raw<=R-a and L_raw+g<=min(H3,H4). Then exact residual gap theorem chooses an actual b in [L_raw,min(R-a,L_raw+g)], hence all gates hold. This yields a second interval with lower endpoint
 max(a+2s,(1-9s-2T+2a)/2)
 and upper endpoint the minimum of
 (R-a-2T+2a+1-9s)/2,
 (5-43s-7/32-8T+7a-3g)/7,
 (66-562s-107T+91a-34g)/91,
 2-16s-7/32-2T+a,
 (32-256s-39T+23a)/23.
Last two are redundant when L_raw>=0 and first three valid, but useful safe checks. Empty intervals discarded. Optional b=R-a endpoint can certify additional intervals without gap constraint, not needed in this round. No divisibility of p by endpoint grid is required; keep it external. Using a safe larger p only decreases the available gate slack, so the actual smaller attachment inherits the same fixed group partition.

Thus for each rational endpoint word, V115 one-dimensional minimax DP returns a union of at most twice its number of reachable selected sums of closed sufficient u-intervals. Construct a certificate by storing a witness first group and, for a chosen u, recovering a residual subset b by V116 constructive interval induction (or exact subset sums). No 3^j labelled assignments or O(jW^2) two-group DP needed for this sufficient test. On rational grid Delta0 with R/Delta0 integer W, O(j(W+1)) state updates, O(W+1) value memory; sorting O(W log W), with witness storage or recomputation as V115. This is pseudo-polynomial in scaled mass, not bit-length. True direct feasible set can be larger than returned union; a failing sufficient test does not prove infeasibility. Fixed endpoint atom decisions chosen before discrepancies, not based on actual integer tuple; all later local rescale and fixed dyadic constants must fit strict preliminary margins. The actual source and modulus factor tensor, collision payment, prime SW, local Medium supplier and sharp support masks remain unchanged.

## R117-03 Executed exact examples with attachment paid
Python Fraction checker archived as F086-v117-residual-gap-medium-check.py, commit a8fb00ee1e95f2b478811083711da412471633b5. Equivalent code executed in analysis container, with all arithmetic exact. For every DP witness independently enumerated the residual subset-sum set and compared its maximum consecutive gap to formula R117-01. Both V115 admitted inactive illustrative words tested with p_max=1/100000 (unlike zero-attachment V115 examples), s=1/1000000, without additional endpoint inflation; strict margins cover sufficiently small later inflation on these particular words.

Word A=(.15,.14,.09,.08,.04,.03,.02), no near-cap selected sum: 54 reachable mass states (including all masses, not just <=H of V115). Sufficient interval union exactly [1/500000,879971/2000000] union [220001/500000,889971/2000000]. First interval covers [.001,1/3]. At u=.12 one witness first group is singleton .09, gap .02; R117-02 gives a residual second-group subset, with all four gates paid including attachment. Word B=(1139,1031,863,766,678,448,215,203,190,186)/10000: 978 reachable mass states and exact sufficient union [1/500000,855771/2000000], again covers [.001,1/3]. This validates the new sufficient verifier on examples; no universal arithmetic-word census or positive mass fraction established. Earlier V112 obstruction (not in the new inactive class) remains a warning against universal whole-slot grouping without physical repair.

Exploratory deterministic numpy search used 1800 draws per rank 5..10 and near-equal source-root choices .112.. .150, allowing all source subset sums <=.5, zero attachment and weak gates. It found no new counterexample in those processed ranks; rank11 timed out. This search was neither exact universal proof nor actual zero-tag census; it relaxed source admission and used a grid/random samples. Do not infer any percentage, universal coverage or actual absence of obstructions from it.

## R117-04 Sharper depth reduction using actual root marks
The original F086 root has four marked prime exponents each >=a0=417/5000, not an empty marked prefix. Every ordinary path of V111 preserves physical Q and starts with residual level Lroot<=3/5-4a0=333/1250=.2664, since physical levels below .6. Each actual admitted ordinary appended mark has relative size >=1/6 and <=1/2 (including two-prime ordinary edge read descending as two successive insertions, as V116, conditional on actual ABI). Then n-th appended mark has exponent
 u_n <= (333/2500)(5/6)^(n-1).
At n=26 the exact upper is 17642974853515625/12635683568857645056=.00139628178858... <.0015. Thus V116's short-source cover applies to all switched source leaves literally containing at least 26 such appended marks, not merely 31. The margin .0001037 permits sufficiently fine endpoint mesh. At n=25 bound .001675538... is insufficient; no claim 25 works by this bound. Count actual added prime marks, not iterations or retained zero-mark transitions. This theorem specifically uses the F086 four-root path and does not apply to unrelated empty or smaller marked source. Actual switched source must carry the chosen inherited prime in its product; check original family ABI, do not invent new source factors. Source SW and power-large lower bound use V111 fixed finite depth and actual source gates. Remaining shallow histories have <=25 appended marks unless independently covered by a short source or other existing tests. This is a geometric reduction, not a new lower bound on PP or a reduction in H248 recurrence depth.

## R117-05 Status and exact restart
New exact residual-gap identity and minimax state interpretation; new sufficient direct interval union with paid attachment; two actual exact illustrative checks; 31->26 deep-source threshold. The mathematical coverage problem for shallow inactive words remains open. Next use exact residual-gap union to construct a verified joint source/modulus cover or identify genuine uncovered source charts (failure of this sufficient test alone is not obstruction). Must audit literal source families, not assume every permitted source exponent is freely available. Also remaining: actual PP source and modulus tensor/HB bindings, full H248 oriented action licence, authentic n48 witness and corrected receiver. No new Lean acceptance or changed density witness. design_complete=false; construction_ready=false; kernel_accepted=false.

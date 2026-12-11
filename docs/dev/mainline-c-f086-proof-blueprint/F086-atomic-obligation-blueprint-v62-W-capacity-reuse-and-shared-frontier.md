# F086 V62 — reuse actual W capacity receipts, rank-independent suffix and shared B frontier

Baseline C V61 f5a883dd6476e63ec9bb02a061bb84fb8a7e64b5. DESIGN ONLY. E=false, ALL16, H248, n48, B48, original physical coefficients and constants unchanged. No Lean edits, build, branch merge, new axiom, numerical replay or new research obligation.

## 1. Actual latest head and receipt scope

This turn fetched:
- mainline-c-20261130 b1416824c70a98aeb0eb0f0f41e9da7c4cac73ed, ImbalancedChen/P2OriginalLowerWCapacity.lean. Commit reports P2 job a76c754048e343be86a1b93f341f2fe5 exit0, strict compile 10.410s and leanchecker 3.323s, axiom audit only propext/Classical.choice/Quot.sound, source SHA256 c9d3b7e0c39a17050f7ae8c536c814c60ec69105b33a8a09b37c41966107ed7d. Read actual full Lean file. Receipt is historical commit report, not re-executed or independently fetched job output. Do not claim compiled on V61 branch; no merge performed.
- B codex/line-b-m001-actual-s1-20261201 f31c21b3b5a13c8208cb0e50c289eca2d47497df, F041/F043 Round79 conditional CRT Gram mean. Read full doc. Shared incomplete product sample gap remains; no F041/F043 acceptance.
- A codex/p1a-line-a-20261130 8d39675aba1e8d5a3e8ce94f2ecbe62a6fc17822 unchanged V31 F031 historical Q80 reuse design. No F037 completion inferred.
- short 3d34cbc3cd9982c6664e3666f6edf6299f45a458 unchanged.
- V61 original witness search task ab4fadd5b79b4e79b09c5c1e8b7e2a3c still queued, stdout 0. No raw original certificate retrieved. No duplicate task submitted.

## 2. Exact W supplier reuse, not lower-policy substitution

P2OriginalLowerWCapacity namespace declarations:
rescaled_W_reserves takes e,kappa,zeta,q0,ell,t1,t2,t3 with 0<e<=1/384, 0<=kappa<=e/4, 0<=zeta<=e/32, 1<=q0<=1+kappa, 0<=t3<=19/125, ell+e<=153/256-3t3/8, 9e/20<=ell-(1+t1)/2, 3/256<=1-ell-2t2, (235/96)e<=min((32-39ell)/34,(2-2ell-7(1+3kappa)/32)/3)-(2ell-1)-t3. Output theta=q0 ell+2zeta, v=2theta-1, u=min((32-39theta)/34,(2-2theta-7(1+3kappa)/32)/3):
 q0 t1<v, 2q0 t2<1-theta-2zeta, q0 t3<u-v.
W_initialize: t1<=2theta-1 and 2t2<=1-theta-2zeta imply t1<=2theta-1 and (t2<=a or t2<=theta-2zeta-a-(2theta-1)).
W_first_failure: l<=a, b<=2theta-1, c<=u-(2theta-1), a<l+c, 2theta-1<b+c, l+b+r+2c<=theta-2zeta. Outputs 2theta-1<b+c<=u, 0<=a-l, 0<theta-2zeta-a-(b+c)-r and exact remaining capacities sum theta-2zeta-(l+b+r+c).

These are rank-independent real exponent lemmas, so directly reusable for upper/lower residual words if actual hypotheses match. In particular rescaled_W_reserves is NOT automatically available for every W root in F086: requires t3<=h=19/125 (third original slot indeed in small band for U10 and U11; padded endpoint may exceed h, need trim or alternative margin proof), and all numerical margins. Existing V61 branch P5OriginalWRealEndpointCapacities.lean actual_W_real_capacity_inputs is source-only N-scale root theorem with rational box policy and actual selectedSubproductUpper moving-alpha; it does not by itself prove stronger e-based assumptions. Need exact conversion of nu/delta/physical cap to ell,e and local x scale, not identify these variables. Do not combine N-scale rightCapacity with x-scale a. Reuse W_initialize and W_first_failure independently even if stronger rescaling hypotheses fail.

## 3. Atomic suffix assembly for actual whole word (new exact typed consumer)

Use original local scale x>1, A=x^a, D=x^d with d=theta-2zeta, V=x^v. Let t_j denote LOG upper endpoints in base x, fixed nonincreasing, t_j>=0, labelled slots. Full square prerequisite for every occupied next slot j: sum_{i<j} t_i +2 t_j<=d. Let a>=0, v>=0 and d-a-v>=0 (original capacity positivity). Actual W first slot t1<=v, second 2t2<=d-v=1-theta-2zeta, later t_j<=u-v (j>=3). Need u>=v. Keep original order from root and appended residual word, actual whole-box padded endpoint constraints; no tuple-dependent repartition.

W62-01 initialize middle load b=t1 and remaining loads l=r=0, second slot t2 fits a or d-a-v by W_initialize, place in one of these groups via fixed first-fit. For length 0 or1 use literal empty/one-slot assignment; actual F086 old marks >=4 so not needed. Maintain l<=a,b<=v,r<=d-a-v and l+b+r=sum used t. First two always fit by prerequisite, so any first failing slot j>=3.
W62-02 fixed first-fit for later slots in three capacities. If next t fits no remaining space, then a<l+t, v<b+t, d-a-v<r+t. Full square l+b+r+2t<=d; late bound t<=u-v; instantiate accepted W_first_failure. Promote exactly middle load b'=b+t, freeze this group forever, use new right total capacity d-a-b'. Outputs b' in (v,u], left residual a-l>=0, right residual d-a-b'-r>0. Equality of residual sum to d-(l+b'+r). No need third failure hypothesis for this algebra; it is supplied by actual first-fit. All assignment choices from whole-box endpoints, not arithmetic p/residue/sieve sign.
W62-03 suffix one-step: for any later t>=0, current loads l,r and fixed b', full square gives l+b'+r+2t<=d, hence 2t<=Arem+Crem where Arem=a-l>=0, Crem=d-a-b'-r>=0. If t>Arem and t>Crem then 2t>Arem+Crem, contradiction. Put t in first available side. New residual nonnegative, their sum decreases exactly t, used load identity preserved; b' never changes. Induct over finite suffix (list induction generalizing loads). This uses no extra arithmetic hypothesis beyond original full squares. Output fixed three labelled groups with middle exponent b' and upper capacities a,b',d-a-b'. 
W62-04 no failure case: use capacity exponents (a,v,d-a-v), even if actual middle load smaller than v. Promoted case: (a,b',d-a-b'). In either case define bcap in [v,u]. Real product endpoints B1<=x^a,B2<=x^bcap,B3<=x^(d-a-bcap). Insert V46 three monomial inequalities with BOTH upper lines and actual moving residue. Apply V51 U/A replacement, beta attachment, dyadic constants, original margins, not a new exponent. Outputs ordinary NumericGates conditional on actual root/descendant chart reserve. Exact full-word factorial and signed coefficient identity V46 applies. 
W62-05 accepted lemma reuse plan: copy/import exact three declarations at recorded source SHA after user construction gate opens, verify exact dependency pin and compile receipt; write suffix induction once for arbitrary length. No per-H248-state proof duplication. The mathematical suffix induction above is fully explicit. Actual W-cover inequalities on EVERY descendant and rounded residual whole-box word still require source binding; no acceptance for OW13/OW14 whole.

## 4. Shared B Round79 exact scope and minimal C return

Round79 proves full conditional CRT mean on fixed c=c1*c2, gcd(c1,c2)=1, fixed v2 unit, varying v1 unit:
 sum_v1 |A_c|² <= x^eps c1 H S (1+H S gcd(Nf,c1)/c1).
Actual sample m_b counts q,r1 with b=(n1-d f q)r1, m_b<=tau(b). Actual weighted mean =sum_b m_b |A_c(b)|². Alias-free condition on R71 restricted endpoints proved in Round79, but sample m_b NOT uniform. The C side cannot replace incomplete sample by uniform conditional expectation; the missing factor sum_v2 max_v1 m_b is unbounded by needed saving from mere divisor estimate. The sufficient operator gate ||G||<=RQ S x^-2sigma and CRT max-fibre gate are stronger sufficient pointwise conditions, not F086-local new mandatory conjectures. Exact original aggregate estimate on actual signed coefficients suffices if proved with the required margin. No derivation from the complete CRT average alone. B still open P57, original whole partition coverage, P01/P62 exact consumer and P43 receipt/eight fields; C consumes original F041/F043 with arbitrary fixed rank original charts, not two-original-prime hTail theorem. 
C already has V51 exact HB and tensor reduction and V53 cap distinction; no expansion to unrelated spectral target. Do not keep splitting C-local consumer of missing B theorem. Original shared F023/F037 same-rho density bound K1 remains required. 

## 5. Status

Three W capacity arithmetic declarations have historical receipt on separate branch; suffix induction is explicit and generic, exact root/descendant W reserve adapter remains conditional. No F086 formula acceptance. V61 certificate raw byte search still queued; no witness verification. Remaining original analytic inputs and primitive certificate proof checks unresolved. design_complete=false, construction_ready=false, kernel_accepted=false. No new numerical work or Lean implementation.

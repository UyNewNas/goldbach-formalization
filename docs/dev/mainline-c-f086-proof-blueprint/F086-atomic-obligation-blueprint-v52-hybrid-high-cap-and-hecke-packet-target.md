# F086 V52 — hybrid high-cap D1 extension and exact growing-Hecke packet target

Baseline C V51 fe7bc3a142cbdf798c855cc4bce3bb41526386a3. New shared B evidence Round66 53e6691bfe98d5e65f323c6bd84c96438ebd5893. A branch remains 8d39675aba1e8d5a3e8ce94f2ecbe62a6fc17822. Frozen paper b09e5791235ea2249ebc100db9d728251b276efa, analytic appendix ana:ratio-table, ana:J-reduced, ana:returned-polynomial; coefficient appendix coef:three-monomials, coef:tensor-identity, coef:parameter-order; original F086 E=false, ALL16, H248, n48/B48, K1=3380883/500000, K0/K*/Kseed unchanged. DESIGN ONLY. No Lean edit/build, new axiom, source branch merge, numerical row census, or formula acceptance.

New result: the actual B Round66 exponent normal form implies a uniform D1 saving threshold <181/1000 on every actual discrete partition in the high-support strip, provided its unchanged D0/D2-side gates hold. This replaces the vague D1 strengthening request by an exact Maass packet moment target and a candidate Hecke-inserted Kuznetsov proof route. The required uniform growing-index off-diagonal estimate is not proved; a finite actual partition certificate is also not yet generated. Therefore F086 remains DESIGN_OPEN / construction LOCKED.

## 1. Hybrid support split, same physical coefficient

Let
  Lambda=153/256=0.59765625 (original high-rank level cap),
  Theta=299/500=0.598 (original complete carrier),
  thetaStar=599/1000=0.599 (conservative carrier after the fixed beta/endpoint reserve).
Split the actual same physical upper coefficient rho_N^up, after its exact support factorization, by the literal support exponent T_g:
- low region T_g<=Lambda: retain original four canonical F041 numerical gates and all eight frozen fields;
- overflow region Lambda<T_g<=thetaStar: retain the original D0, second support gate, D2, zero-frequency and E1 conditions, but replace only the D1 numerical gate by the D1-cap lemma below.
No coefficient is changed, no term is dropped, and no new density coefficient is introduced. The split is a literal indicator on the existing finite modulus cells; V38 exact modulus Fourier/separation and its boundary payment must be used on this same rho. The two signed estimates then sum to original F043 with the exact same coprime mean.

The B Round66 source states complete carrier Theta and high-rank Lambda separately and identifies actual fallback mass above Lambda. The relaxed real-variable witness alone is NOT a discrete partition proof. Do not infer that an actual three-group partition exists merely from continuous feasibility.

## 2. Exact D1 deficit bound on overflow partitions

Use B Round66 notation with no collision of symbols:
  u=log_x U, a=log_x Q1, b=log_x Q2, c=log_x Q3,
  T_g=a+b+c, d=u-a,
  e=b-(2T_g-1+2d+8sigma), vartheta=7/32,
  r=log_x |𝔞|.
For any actual partition satisfying the unchanged gates
  d>sigma, e>0,
  107 T_g -66 +91d +512sigma +34e <0,                         (G4)
and Lambda<=T_g<=thetaStar, B Round66 gives the exact D1 improvement threshold
  Delta_req = r*vartheta +8T_g -5 +7d +39sigma +3e.
Since 7d+3e <= (3/34)(91d+34e) for d,e>=0, (G4) implies
  Delta_req
   < r*vartheta +(28-49T_g)/34 -(105/17)sigma.
The coefficient of T_g is negative. Also r<=1+sigma/100 from the frozen complete-scale margin. Hence
  Delta_req
   < 7/32 +(28-49Lambda)/34
        +(7/3200-105/17)sigma
   < 1575/8704
   < 181/1000.
Exact margin:
  181/1000 - 1575/8704 = 53/1088000 > 0.
No decimal approximation is used in the certificate.

Thus it is sufficient to replace the original D1 contribution by a uniform factor |𝔞|^(-181/1000) relative to its original (|𝔞| nu)^vartheta packet cost, uniformly in the original divisor nu|𝔞^infty. The frozen analytic appendix gives c0*x<=|𝔞|<=x^(1+kappa), so r=log_x |𝔞|=1+O(kappa+1/log x); therefore |𝔞|^(-181/1000)=x^(-r*181/1000), which eventually exceeds the required x-saving with the above fixed positive gap. Here 𝔞 is the local moving residue, not the global even target N. Choose the total accumulated subpower loss, after converting every (z A L H)^epsilon and every fixed Fourier/divisor factor to an x-power, below (53/1088000)/4; fix these epsilon parameters only after the finite divisor and Fourier orders are known. Keep the original kappa, Mellin-variation, and beta reserves. Do not replace this conversion by silently identifying x and |𝔞|.

### Other terms are not strengthened

The same G4 pays D2:
  16 log_x D2 =107T_g-66+91d+272sigma+34e < -240sigma,
so log_x D2 < -15sigma.

The D0 exponent is exactly -8sigma-e < -8sigma.

The zero-frequency term is NOT compared with an improved D1. Instead, from (G4) and e,d>=0,
  5d+e <= (5/91)(91d+34e),
so its exponent satisfies
  6T_g-4+5d+8sigma+e
   < (11T_g-34)/91 -(1832/91)sigma
   <= (11thetaStar-34)/91 < -0.30.
This is an independent fixed power saving.

For the three E1 exponents recorded in B Round66 A03, use the actual F086 medium range u<=0.34, T_g<=0.599 and (G4), which gives
  d < (66-107Lambda)/91 =525/23296 <0.023.
Then
  2u-d-1 < -0.32,
  u/2+d/2+3T_g-2 < -0.021,
  2u+T_g-2 < -0.721.
All are much stronger than the original O(sigma) requirements; the frozen Round66 range has sigma<=1/2000000. Thus D1 is the only analytic monomial requiring a new saving on this overflow branch. These bounds do not prove existence of an actual partition.

## 3. Required finite discrete partition certificate

For each actual source atom / compact policy box, the source supplies:
- the complete labelled HB slot list and its exact rational endpoint intervals;
- the actual selected medium slot U and the three original whole-slot group endpoint products;
- the same original beta attachment, full/selected square constraints, W constraints, moving-residue and physical-to-auxiliary padding;
- exact upper endpoint exponents for the fixed box.

A certificate is a map c_i in {1,2,3} for every labelled slot, with the original order and multiplicity retained. A small independent checker recomputes a,b,c,T_g,d,e as exact rationals and verifies:
(i) all original full/selected/W square and physical support constraints;
(ii) d>sigma and e>0;
(iii) G4;
(iv) the original E1 and zero-frequency margins above;
(v) T_g in the intended support cell and every endpoint/beta reserve.
The D1 check is replaced by Delta_req<181/1000. Search may use branch-and-bound or dynamic programming; search output has no proof credit until the small exact checker verifies every assignment and every box. The finite rank bound from V45 makes the search finite, but not automatically small. A box must use one uniform assignment on its full endpoint range; if necessary refine the already licensed rational compact partition before freezing it. No atom-by-atom assignment may depend on q, residue, spectral height, or the summation variable.


### Existing source reuse found; do not count it as acceptance

- ImbalancedChen/P5OriginalOrdinaryWholeAtomMediumGates.lean, blob 770a0c3cd09d908fc0eff8033145a7db928d6e90, defines betaEndpointFactors from the actual selected ordinary whole-box groups and proves actual_whole_beta_reserves; exists_actual_ordinary_whole_box_medium_threshold returns the four original NumericGates for its selected ordinary boxes including the full beta endpoint. Its file header explicitly says SOURCE ONLY / UNCOMPILED / ZERO FORMAL CREDIT. This is a candidate low-region geometry supplier and should be reused rather than redesigned, but it is not an accepted compile receipt and does not certify the positive switched overflow words.
- ImbalancedChen/P5OriginalAllSixteenPresievedMediumNumericGates.lean, blob 32b72d70ea63d27e357bcf83dead34a6b4410736, gives actual tuplewise natural factors and the four numerical inequalities for active physical ALL16 moduli. Its header explicitly excludes atomwise fixed groups, coefficient SW and signed Medium/PP. It therefore cannot close CAP_PARTITION_CERT for the high-cap hybrid cells.
- ImbalancedChen/Part3PrimeProductChartTransfer.lean, blob e145515a31738ffac7aa2f50aa27fd36c54af287, supplies exact finite-product fibre identities and two-long/one-long chart-transfer interfaces. It is reusable for exact product-kernel bookkeeping, but it is not a Hecke packet moment or a signed F041 acceptance.

The next source audit must identify whether each actual F086 overflow atom is already represented by one of the ordinary whole-box suppliers. If yes, reuse its literal endpoint assignment and check only the changed D1-cap inequality; if not, generate the explicit CAP_PARTITION_CERT described above. Never promote these source-only files to accepted proofs.

This is the remaining geometry obligation CAP_PARTITION_CERT. The coefficient appendix's continuous capacity construction and the B Round66 relaxed witness do not, by themselves, certify this discrete assignment. If an atom has no verified assignment, leave it DISCRETE_GEOMETRY_OPEN; do not force it into the hybrid branch.

## 4. New shared analytic input: Maass packet moment with Delta=181/1000

Let A=|𝔞| nu, nu|𝔞^infty, (A,z)=1, and let b_n be the exact packet coefficients produced by the original appendix after cusp conversion, supported on n in [L,2L] and (n,𝔞)=1. Let
  P_j(b)=sum_n b_n R_{j,1}(n)
be the original normalized packet at the original cusp (retain its exact scaling, phase e(-n/z), and normalization). On each original level dyadic block z~Z, put X0=1+Z/L (equivalently 1+z/L up to an absolute factor) and let tau_j=2 sqrt(1/4-lambda_j)<=vartheta for exceptional Maass forms.

The sufficient new input is the following uniform pair of estimates, with the original direct-sum spectral normalization and for every epsilon>0, all original z,L,nu,packet b and spectral height H>=1:

Regular Maass:
  sum_{j regular, |t_j|<=H}
      |lambda_j(A) P_j(b)|^2 / cosh(pi t_j)
   <= C_epsilon (z A L H)^epsilon
       A^vartheta |𝔞|^(-181/1000)
       (H^2+L/z) sum_n |b_n|^2.

Exceptional Maass:
  sum_{j exceptional}
      X0^(tau_j) |lambda_j(A) P_j(b)|^2
   <= C_epsilon (z A L)^epsilon
       A^vartheta |𝔞|^(-181/1000)
       (1+L/z) sum_n |b_n|^2.

The estimates must be uniform in every local residue 𝔞 with c0*x<=|𝔞|<=x^(1+kappa), (𝔞,z)=1, in the original divisor nu|𝔞^infty, and must tolerate every Fourier mode generated by the fixed compact-box expansion. If a weaker theorem is proved only for the exact original b-family, state that restriction and verify that it is stable under all fixed Fourier modes and dyadic subdivisions. The factor |𝔞|^(-181/1000) is in addition to the original Kim–Sarnak packet budget A^vartheta; it is not a replacement for the original pointwise bound. Holomorphic and continuous components retain the original vartheta=0 estimates. The original nu-sum, exceptional X0 weight, and later 5kappa variation are still paid exactly once.

Call this missing lemma MAASS_PACKET_181. It is a derived theorem target, NOT a new axiom and NOT an existing result.

## 5. Candidate proof route: Hecke-inserted Kuznetsov, with exact stopping point

For a normalized Hecke eigenform at level z and (A,z)=1, the Hecke relation gives
  lambda_j(A)^2 = sum_{d|A} lambda_j((A/d)^2).
This identity is exact for arbitrary prime powers and follows multiplicatively from the local Hecke recurrence.

For each d|A, put k=A/d and expand
  sum_j w_j lambda_j(k^2) |P_j(b)|^2
  = sum_{m,n~L} b_m conjugate(b_n)
       sum_j w_j lambda_j(k^2)
            R_{j,1}(m) conjugate(R_{j,1}(n)).
Use the generalized Kuznetsov formula with one Hecke eigenvalue and two Fourier coefficients, at the exact cusp-1 scaling. Its diagonal condition in the standard normalization is
  mn = h^2 k^2 for some h|gcd(m,n).
Writing m=h r, n=h s gives rs=k^2. For fixed m, each r|k^2 determines at most one n; hence the diagonal matrix has row and column degree at most tau(k^2), and its quadratic form is
  O(tau(k^2) ||b||_2^2).
Summing over d|A costs only A^epsilon ||b||_2^2, which is safely below A^(vartheta) |𝔞|^(-181/1000)||b||_2^2 because vartheta-181/1000=151/4000>0.

The off-diagonal has the following schematic bilinear form (the exact level-index, cusp, character and numerical normalizations from the trace formula must be restored)
  O_{k,z,H}(b) =
    sum_{m,n~L} b_m conjugate(b_n)
      sum_{c in z Z_{>0}}
        S(m,n;k^2;c)/c *
        J_H(4 pi k sqrt(mn)/c),
where J_H denotes the Bessel transform; the display suppresses the exact level-index, cusp, nebentypus and numerical factors, all of which must be restored from the original trace formula. The needed uniform estimate is
  sum_{d|A} |O_{A/d,z,H}(b)|
    <= (z A L H)^epsilon A^vartheta |𝔞|^(-181/1000)
       (H^2+L/z) ||b||_2^2,
together with the matching exceptional weighted estimate. This is the true new arithmetic core. Pointwise Weil on each generalized Kloosterman sum is only a starting bound; no claim that taking absolute values in c proves the required saving.

The Knightly–Li generalized Kuznetsov formula includes a Hecke eigenvalue on the spectral side, and its generalized Kloosterman sums satisfy a Weil-type bound. However their Proposition 7.12 is stated with implied constant depending on the Hecke index and Fourier indices; it is not uniform when k=A/d grows with N. The exact formula and fixed-index bound therefore supply a proof framework, not MAASS_PACKET_181. A cusp-1 version with the original scaling must also be bound; do not silently substitute the cusp-infinity normalization.

A second candidate is Nigel Watt's level-averaged large-sieve treatment of dilated Fourier coefficients rho_j(Dn). Its stated range is strongest when every prime factor of D is a small power of D. Here D=A=|𝔞|nu may have a large prime factor, and the original packet b_n depends on the level z. A q-dependent-coefficient extension and the rough-A case must be proved before it can be used. The fact z=x^(1/(loglog x)^3)=x^o(1) makes fixed polynomial losses in z affordable, but does not itself solve the level-averaging or large-prime obstruction.

## 6. F086 hybrid signed-PP consumer

Once and only once CAP_PARTITION_CERT and MAASS_PACKET_181 are proved:
1. Use original F041 on the actual low-support cells T_g<=Lambda.
2. Use derived F041-D1cap on overflow cells Lambda<T_g<=thetaStar, with the same alpha,beta,gamma_1,gamma_2,gamma_3, exact coprime mean, and identical physical rho_N^up.
3. Sum the two finite disjoint cell families, pay original modulus Fourier truncation, collision, smooth tail and beta reserves once, and obtain the original F043 signed PP for rho_N^up.
4. Feed that exact F043 output to the unchanged F023/F037 same-rho S1 positive-product branch and the unchanged H248/n48/B48 causal ledger.

No new arithmetic coefficient, no change to K1, no change to E=false, no new external assumption. The marked ordinary raw-density branch remains separate and continues to require the original marked physical coefficient and raw sieve supplier; do not replace it by rho_N^up.

## 7. Status and next finite work

New completed design results:
- exact overflow D1 threshold 1575/8704 < 181/1000;
- independent D0, D2, zero-frequency and E1 payments on the overflow gate;
- exact sparse diagonal reduction for the Hecke-inserted trace formula;
- exact definition of the missing growing-Hecke-index off-diagonal inequality;
- a hybrid F041/F043 consumer that preserves the same physical coefficient.

Still OPEN:
- CAP_PARTITION_CERT: actual finite ALL16/recursive word assignment and endpoint-box checker;
- MAASS_PACKET_181: uniform growing-Hecke-index Maass packet moment, including cusp-1 normalization and exceptional spectrum;
- actual F041/F043 producer binding and F023/F037 same-rho proof receipts;
- registered raw ordinary sieve inputs and original n48 certificate consumption.

This is a genuine new route, but not a completed proof. The fixed-index Knightly–Li formula, Watt's level-average result, the continuous relaxed witness, and the diagonal calculation are not substitutes for the missing uniform off-diagonal theorem or actual discrete partition certificates. No Lean construction should start until these two new gates are closed.

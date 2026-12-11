# R128 — audit correction of R127 differencing; exact k-moment and frontier reset

Baseline 37de22412d66f4133ac09f767e4b4b4953bb214b (R127), a3eece3c6d8d9898b869712ec1cb2acf3121d89a (R126), f9857cfaa31fe92b193dd02048056d35d327e9dd (R125), 61c0655226f535ff4782e4c3b1dc4af35bb8963e (R121), original design blueprint F041_F043_ATOMIC_PROOF_BLUEPRINT_20261210.json at the branch baseline. DESIGN/AUDIT ONLY. Frozen 1106, F041/F043 exact roots, S1/S2, original source and input boundary unchanged. Corrects an invalid implication in R127 B01; proves a full-k-period second moment for the three-pole local correlation; quantifies why this moment does not control the actual incomplete k-window. Resets the next work to the original unresolved F041/F043 frontiers. No new external theorem/axiom, Lean edit, compile or acceptance.

## A01 exact error in R127 B01
For the shifted sum T=sum_y F(y) U(y) B(y), with F periodic mod s and U(y)=1_I(y)e(theta*y), differencing gives
 |T|² <= (Y+Rs) sum_y |R^-1 sum_{j=1}^R U(y+js)B(y+js)|².
Expanding the square creates, for each j!=j', a sum over the intersection I-js intersect I-j's of
 B(y+(j-j')s) conj(B(y)) times the constant phase e(theta*(j-j')s).
This is an INCOMPLETE correlation over an interval intersection. Completing its interval indicator introduces every additive Fourier mode r, not just r=0. The exact complete correlation at r=0 is c_q'(a'd), but the r-th mode is
 C_q'(d;r)=sum_{y mod q'} B(y+d)conj(B(y))e(r*y/q').
Therefore the R127 B01 step "expand U in Fourier and use the untwisted complete correlation for each mode" is invalid: for r!=0 it silently replaces C_q'(d;r) by C_q'(d;0). The error is not a missing logarithm or endpoint constant. Withdraw the unconditional B01 estimate |T|²<=x^eps(Y+Rs)(q'/R+1). The exact unweighted complete identity remains valid, as do the periodic coefficient injection A02 and its stated restricted-domain Fourier-norm calculation A03, subject to their own domain restrictions. R127 B02's explicit twisted correlation formula is the correct object and itself demonstrates the missing dependence.

## A02 exact local three-pole formula
Let p be odd prime, a' a unit, k any residue, d,r nonzero mod p, c=r*(a')^-1 and B=a'dc. Define B_p(y)=p^-1/2 K(k,a'y;p), K(u,v;p)=sum_{z!=0}e_p(uz+v/z). Expand C_p(d;r)=sum_y B_p(y+d)conj(B_p(y))e_p(ry). Orthogonality imposes z'^-1=z^-1+c. With w=1+cz, z=(w-1)/c and z'=(w-1)/(cw), so w!=0,1 and
 C_p(d;r)=e_p(-2k/c) sum_{w!=0,1} e_p((k/c)(w+w^-1)+B/(w-1)).
This is exact. At r=0, C_p(d;0)=c_p(a'd); at d=0,r!=0, it reduces to an ordinary Kloosterman sum minus one, covered by R126. For d,r both nonzero the phase has poles at 0,1,infinity; the registered ordinary Kloosterman Weil input does not directly apply. No pointwise square-root bound is assumed.

## A03 exact complete-k second moment (new valid local lemma)
For c!=0 put phi(w)=c^-1(w+w^-1-2). Then the phase above is k*phi(w)+B/(w-1). For every t in F_p, phi(w)=t is equivalent to
 w²-(2+ct)w+1=0,
so it has at most two roots. Additive orthogonality in k gives
 sum_{k mod p}|C_p(d;r)|²
 =p sum_{t mod p}|sum_{w!=0,1:phi(w)=t} e_p(B/(w-1))|²
 <=2p(p-2).
Thus the RMS over a COMPLETE k-period is at most sqrt(2p). This is an unconditional elementary consequence of the exact formula, not a pointwise Weil estimate. It is uniform in nonzero d,r and also holds with any unit scaling of k. It does not bound an arbitrary incomplete interval of k shorter than p by O(Kp): the leftover subset may contain up to p residues and the trivial bound for it is p^3 for the second moment. No claim that a partial period inherits the complete-period mean square.

## B01 exact scale obstruction to using A03 on the b-component
In R127 the residual centered frequency range is |k|<=K0~(S/g)x^.0201. On the primitive g=1 scale, b~D and the R104 box gives log_x S<=.1981565+o(1), log_x D>=.39949975+o(1). Hence
 K0/D <= x^(.1981565+.0201-.39949975+o(1))=x^(-.18124325+o(1)).
For a prime b~D (an allowed modulus stratum unless separately removed with an actual density payment), the k-window is a strict power-short interval modulo b. A03 therefore cannot be applied to the b-local factor. Although K0 exceeds s'~S by x^.0201 and can cover full periods modulo the small slot factor, the CRT correlation is a product of b- and s'-local factors; averaging only the s' factor leaves the b factor uncontrolled. Multiplying a complete-period RMS for s' by a pointwise trivial b bound loses a factor sqrt(b), so it does not reproduce sqrt(b*s'). Averaging over b itself would require a new estimate with the actual b-dependent coefficients and masks; it is not supplied by A03.

## B02 conditional short-k correlation and budget (not a theorem)
If one independently proved |C_p(d;r)|<=C sqrt(p) for all p and d,r nonzero, then CRT plus the known d=0 or r=0 local cases would yield |C_q'(d;r)|<=x^eps sqrt(q')sqrt(gcd(d,r,q')) for squarefree q'. Fourier completion of the actual interval intersection would then give O(x^eps[sqrt(q')+(Y/q')gcd(d,q')]). In the R114 witness, q'=b*s' has exponent .59804 and Y~H*S has exponent .392124005, so a single shift step yields at most the conditional amplitude gain .0465520025. This remains far below the previously computed absolute-completion upper-envelope loss about .191143 in the same witness. Thus even proving this pointwise three-pole bound alone would not close the double-nonzero kernel. Need a genuinely joint average over b,k and the actual slot coefficients, or a different route to the signed aggregate. Do not promote this conditional chain to an input.

## C01 F041 original proof-design frontier reset
The checked branch blueprint records roots A35 (F041 RestrictedMediumObligation) and P65 (F043 UniformPrimeProductTarget), with 104 design nodes and 253 dependency edges. The eight unclosed FRONTIER nodes are exactly:
- F041: A10 same-quotient complete Maass cusp family existence/binding; A14 same-family oldspace and its actual basis/representatives/Hecke rows; A19 holomorphic space/oldspace basis and normalization; A21 continuous/Eisenstein/scattering/residual trace with the same measure.
- F043: P01 complete actual consumer-family census; P13 exhaustive row×modulus×owner×rank×frequency coverage and overlap; P57 remaining row/modulus/owner complements, nonclustered fallback and unpaid raw parity/sparse/dense strata; P62 actual lower/marked/descendant/switched/unpaired U10/U11 consumers with moving cutoff and matching Q/rho.
All eight have atomic_review_status=REVIEW_REQUIRED, input_completeness_status=NOT_CERTIFIED, construction_ready=false. A35 depends on A34/B02; P65 depends on P64/A35/B02/P01. R121–R127 do not close these original spectral/source/coverage frontiers and do not supply the eight ClassicalInputs or the global W4/G3 return. F043 upper-family evidence cannot be reused for lower/marked/switched families without exact same-consumer identity.

## C02 restart order
1. Freeze the R127 B01 correction as a permanent audit; do not use its claimed complete-correlation differencing bound.
2. Stop the elementary single-shift route unless a short-k estimate on the b-component or a true b-average is supplied.
3. Return F041 to A10/A14/A19/A21 source binding and application of the already registered S01–S08 contracts; no new spectral axiom and no synthetic family.
4. In parallel, split P01 into explicit actual consumer IDs from the pinned source/type/value DAG, then build P13/P57/P62 as disjoint coverage ledgers with exact support union and multiplicity. Unknown rows remain FRONTIER, not silently omitted.
5. Only after those ledgers are complete may A35/P65 be considered for construction review. No change to frozen arithmetic targets or restart conditions.

## D01 status
This round proves A03 and identifies a fatal gap in R127 B01. It does not close F041/F043, does not prove the three-pole pointwise estimate, and does not establish a full signed high-frequency bound. No new external theorem or axiom; no Lean source changes, compilation, kernel replay, or accepted formula. construction_ready=false.

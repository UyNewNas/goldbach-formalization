# F086 V5 — derive all 13 W2 coarse switched mass bounds, retaining the unit

Baseline 6f65035cc90708d491c06ff2980bcccaade5f792. Design only, S1 and original statement kept distinct. This extends V4 W2F15, W2F20–24. No Lean writes or new numerical runs. Source: frozen paper b09e5791235ea2249ebc100db9d728251b276efa, proof-library/source/second-seed-finite-feedback.tex, second-seed-omega-certified.tex, own-chen-table-insertion-chain-20261009.tex §3. Current Lean P2EnhancedTwentyOneManuscriptWords.manuscriptBox, P2SeedOmegaLiteralFunctional.switchedMass (literal fixed seed), P2SeedOmegaGlobalEnvelope.actual_buchstab_original_global_envelope, P5U6ManuscriptCornerMass.eventually_corner_parent_scale_le_theta (already generic in B,Q), P5U6ManuscriptSwitchedProduct (fixed seed at three-mark parent) and generic manuscript_marked_word_rank_product_sum. Inspect their exact types before implementation; none here is claimed to have a verified compiler receipt. P5U6ManuscriptCornerMass.lean blob 0762e2cc1da68d32857660eab319d28dba22b5fc.

## 1. Exact receiver, positive majorant and normalization

Fix one admitted marked parent B (old labels with nonnegative bounded constant-box weights), total level Q, R=Q/B=N^L>1, X=N/B=R^alpha, alpha>=2; L has a fixed positive floor. Set A=a0=1/s0, a_i=1/phi_i, b=1/s, where 0<a0<a1<a2<a3<b<1/2. In this document lowercase a_i and b are EXPONENTS in R, not physical cutoffs. For each original occurrence i=9..21, new primes q1<...<qr in the closed manuscript bands, z=q_{r-1} (next-to-last). Product P=prod q_j. Clean count equals sum over admissible c>=1 with BPc<N, all prime factors of c>=z, (N-BPc) prime, original squarefree/coprime gates (see manuscriptCleanCount_eq_prime_complements). For D5- use r=2 and z=R^a0 instead. Retain endpoints/strictness via V4 trim payment. Since counts are positive, dropping new squarefree/coprime gates can only enlarge; keep all marked occurrences separately and do not divide actual weights by a factorial. To apply original U, enlarge only these positive receivers, not any negative term.

For a fixed finite parent chart, concatenate old marked slots, new ordered slots and canonical nondecreasing primeFactorsList(c). For c=1 the suffix is empty. Literal cutoff requires each suffix prime >=z, a monomial/order constraint. For every q in the full word a fixed N^eta floor holds (old floor and L*a0); full product <N, rank <=floor(1/eta). At fixed occurrence and rank the word decodes old marks (fixed arity), new marks (fixed arity), suffix product; use the existing rank-product-sum lemma and proof of injectivity by List.append_inj. Preserve weight and label multiplicity across overlapping occurrences. This supplies a finite fixed family for manuscript U, once the old box/level is checked to be fixed monomial/order data. If Q changes across old boxes, freeze each level in its original chart, not arbitrary N-dependent Q. The bound below is per-parent in mass, not a use of U for each single B (which would lack a fixed-family hypothesis).

Let M_i(B) be unsifted mass of that enlarged positive receiver. Show uniformly on the fixed admitted chart, for each tau>0, eventually
 M_i(B) <= (m_i+tau) X/log R.
Then multiply by old nonnegative weights and sum. With C_N the source singular series, existing eventually_corner_parent_scale_le_theta proves
 (C_N/log N) * X/log R <= (1+eps)/4 * Theta_Q({B})
by C_N<=C(BN), phi(B)<=B and li(N)>=(N-2)/log N. Its bound is generic; no new theta framework. Therefore the total positive count via U at the actual K is <= (K*m_i/4+o(1))*Theta_Q on each fixed positive-mass chart, with absolute o(H_N) on boundary/zero-mass pieces as in V4. All thresholds chosen after fixed chart, eta, K and action, before N. No pointwise signed PP on B is asserted.

## 2. Nonunit rough envelope, including argument 1

For fixed new prime tuple with z>=N^eta, Y=X/P, let t=log Y/log z. Nonunit c>=2 cannot exist when Y<z, even if c=1 exists. At Y>=z and 1<=t<2, every nonunit rough c is prime: two prime factors including repetition imply c>=z^2>Y. Use PNT upper pi(Y)<=(1+tau)Y/log Y uniformly for Y>=N^eta eventually. Thus the nonunit count <=(1+tau)*(1/t)*Y/log z. At t>=2, roughCount_uniform_buchstab (u0=2) with t<=1/eta and the original global envelope gives <=(omegaCap+tau)Y/log z for the full rough count, hence for nonunits. The current eventual_corner_roughCount_le implements this t>=2 proof for a fixed eta; adapt its eta and upper parameter from the actual chart, not its fixed 100 by default. At t=2 use this second branch. This avoids assuming uniform Buchstab asymptotics through t=1, or counting the unit twice. For all t>=1 the upper kernel is max(c_omega,1/t)+o(1); for t<1 nonunits vanish, and the coarse upper envelope 1 is conservative. c_omega=70893/125000. No monotonicity of omega is used.

For r marked primes, u_j=log q_j/log R, t=(alpha-sum u_j)/u_(r-1). Whenever a constant C_i bounds the envelope on the nonunit portion, multiply by 1/log z=1/(u_(r-1)*log R) and sum reciprocals. Uniform reciprocal-prime limits on intervals follow from PNT/partial summation (R>=N^Lmin, all u_j>=a0>0). For ordered subdomains with affine boundaries, fixed fine box majorants and positive measure convergence give integral against prod du_j/u_j; collision and equality faces cost o(1) by same bounded mesh/PNT (or the explicit V4 trim). For fixed integrable bounded kernels 1/u_(r-1), take fixed positive epsilon partition before N, then reduce epsilon. In particular no mesh size grows with N.

## 3. Exact seven triple constants and their integrals

Define l01=log(a1/a0)=log(s0/phi1), l12=log(a2/a1), l23=log(a3/a2), l3b=log(b/a3). For three new slots u<v<w the cutoff is v, so t=(alpha-u-v-w)/v. From alpha>=2, upper endpoints for u,w and v<=vmax, derive lower bound t>=m (for the listed positive numerators). Set C_i=max(c_omega,1/max(1,m)); valid if nonunit, t>=1. If numerator estimate is nonpositive, the trivial t>=1 suffices (check positivity or split; do not reverse sign in a division). The seven tuples' exact coarse bounds are:

| i | bands (u,v,w) | m lower | J_i = integral of 1/v against reciprocal prime measure |
|---|---|---|---|
| 9 | a1<u<v<w<a3 | 2/a3-3 | (phi1+phi3)log(phi1/phi3)-2(phi1-phi3) |
| 10 | a1<u<v<a2; a2<w<b | (2-b)/a2-2 | (phi1-phi2(1+l12))*log(phi2/s) |
| 11 | a1<u<a2; a2<v<w<a3 | (2-a2)/a3-2 | l12*(phi2(l23-1)+phi3) |
| 12 | a0<u<v<a1; a3<w<b | (2-b)/a1-2 | (s0-phi1(1+l01))*l3b |
| 13 | a0<u<a1; a1<v<a2; a2<w<b | (2-a1-b)/a2-1 | l01*(phi1-phi2)*log(phi2/s) |
| 14 | a0<u<a1; a2<v<w<b | (2-a1)/b-2 | l01*(phi2(log(phi2/s)-1)+s) |
| 15 | a1<u<a2; a2<v<a3; a3<w<b | (2-a2-b)/a3-1 | l12*(phi2-phi3)*l3b |

All match original switchedMass seed formulas after C_i specializes to omegaCap; for other actions do NOT hardcode omegaCap. Detailed atomic evaluations:
 I0(l,h)=int_l^h dv/v^2=1/l-1/h.
 I1(l,h)=int_l^h log(v/l)dv/v^2=1/l-(1+log(h/l))/h (integrate by parts).
 I2(l,h)=int_l^h log(h/v)dv/v^2=(log(h/l)-1)/l+1/h (integrate by parts).
 I3(l,h)=int_l^h log(v/l)log(h/v)dv/v^2=(1/l+1/h)log(h/l)-2(1/l-1/h): integration by parts gives int_l^h [log(h/v)-log(v/l)]/v^2 dv=I2-I1 since product vanishes at endpoints.
 Row9 I3(a1,a3). Row10 I1(a1,a2)*log(b/a2). Row11 l12*I2(a2,a3). Row12 I1(a0,a1)*l3b. Row13 l01*I0(a1,a2)*log(b/a2). Row14 l01*I2(a2,b). Row15 l12*I0(a2,a3)*l3b. The two outside integrals are log ratios by Fubini and 1/u primitive. Each m_i=C_i*J_i. These derivations license the coarse mass expressions, not their variable-kernel gains.

## 4. Six higher-slot constants; unit contributions are separate

For nonunits t>=1 use omega<=1. Next-to-last slot has exponent at least a2 in rows16,17 and at least a3 in rows18..21. Reciprocal mass of r distinct ordered primes in the same band is <=(sum_band 1/p)^r/r!, since r! distinct permutations have the same product; all diagonal terms in the full product sum are nonnegative. Pass to log ratio limit. This gives:

| i | actual slot bands | nonunit m_i | unit m_i |
|---|---|---|---|
| 16 | 4 in (a2,a3) | phi2*l23^4/24 | o(1) |
| 17 | 3 in (a2,a3), 1 in (a3,b) | phi2*l23^3*l3b/6 | o(1) |
| 18 | 2 in (a2,a3), 2 in (a3,b) | phi3*l23^2*l3b^2/4 | o(1) |
| 19 | 1 in (a1,a2), 3 in (a3,b) | phi3*l12*l3b^3/6 | o(1) |
| 20 | 1 in (a2,a3), 4 in (a3,b) | phi3*l23*l3b^4/24 | phi2*l3b^4/24 |
| 21 | 6 in (a3,b) | phi3*l3b^6/720 | phi3*l3b^5/120 |

**Crucial correction to literal wording in source:** for rows9..19 unit cofactors can exist. The inequality r/s<=4/s<2<=alpha proves only that their TOTAL UNIT MASS is negligible at X/log R, not that the unit set is empty. Indeed each tuple P<=R^(r/s) and by unique factorization at most one ordered tuple per product for this occurrence, so #unit tuples<=R^(r/s). Relative to X/log R this is <=log R*R^(-(2-4/s)) ->0 uniformly as R>=N^Lmin. The same argument works for D5- with r=2. Existing finite exact unit split in P5U6ManuscriptSwitchedProduct confirms why setting unit to zero as an exact finite identity would be wrong.

For row20 fix its four ordered high primes, product P4. The lower band's first prime q satisfies R^a2<=q<=X/P4. If X/P4<R^a2 there is no choice. Otherwise PNT gives <=(1+eps)*(X/P4)/(a2 log R); dropping the upper band restriction and other positive gates only enlarges. Sum over ordered four primes, bounded by (sum_high 1/p)^4/24. The unit mass <=(phi2*l3b^4/24+o(1))X/log R. Row21 fix first five ordered primes and count the largest in [R^a3,X/P5], discarding its additional lower order restriction only for an upper bound. The same argument gives (phi3*l3b^5/120+o(1))X/log R. No factor 6, no sum over which prime is eliminated. This accounts for both unit surfaces for all alpha>=2 without replacing alpha by 2. The termwise PNT is uniform because nonempty ranges have X/P_j>=R^a_i>=N^(Lmin*a_i). No rough estimate is applied to c=1.

## 5. D5- and variable-kernel saving

In D5- (a0<u<v<a2, v+2u>=1), actual z=R^a0 and t=(alpha-u-v)/a0>=s0(2-2a2)>2, as recorded in the original action gates. Hence roughCount uniform at t>=2 gives the coarse mass omegaCap*s0*int_D5- du dv/(uv) *X/log R (plus arbitrary positive reserve). Its domain integral is split exactly at u=1/3: lower v=max(u,1-2u), upper a2, u from (1-a2)/2 to a2; integrate v via log. Reuse the fixed-seed badMassLog reduction after adapting actual a0,a2. The recorded gate a0<(1-a2)/2 ensures the stated lower bound. No ordinary feedback on D5-.

Source numerical-w2-affine-series-mathematical-review-20261010.txt confirms the actual H248 action bank uses saved variable-kernel gains IN ADDITION to coarse bases (first three have an earlier K=6.81 recost, expanded 33 already K=6.7619). It is not sufficient to prove only the coarse expressions and then apply improved saved bases. To license a variable saving for a triple i, at actual t>=1 and alpha>=2, bound by c_i(u)=max(c_omega,1/max(1,(2-sum u_j)/u_(r-1))). This is an upper envelope using the monotone reciprocal majorant, not monotonicity of omega. It is <= C_i pointwise on original domain by the lower bound in section3. On a disjoint certified subcover, replace C_i by c_i(u) in the same nonunit integral; subtract at most the proven lower enclosure of int(C_i-c_i(u))*prod du_j/u_j / u_(r-1), multiplied by K/20 in the action DEFECT (K/4 normalization, then divide by 5). For higher rows keep unit costs unchanged; any proposed variable nonunit saving uses the actual original certified domain, not a new estimate. No claim that all saved variable gains are on triples; inspect exact saved witness domains, coefficient and sign, disjointness, lower enclosure and actual same-action consumer. H248 original saved gain bytes not obtained in this round; source reviews alone do not identify the exact cover or prove its endpoints. The current review's later 312/430 recost is not needed for H248 and not incorporated. If a saved gain cannot be bound, may not claim the improved base; a coarse alternative would require a separate end-to-end n48 budget proof (not performed).

## 6. Atomic implementation order, no new generic framework

| ID | Direct inputs | Output |
|---|---|---|
| WS01 | manuscriptBox literal definitions and W2F01/02 | each actual new prime band, arity and cutoff |
| WS02 | manuscriptCleanCount_eq_prime_complements and finite erase-1 sum | exact unit/nonunit split for actual receiver |
| WS03 | word arities, primeFactorsList uniqueness, actual floor | fixed marked family, exact rank-product transport (V3 positive U eligibility) |
| WS04 | L>=Lmin>0, old floor, a0>0 | all new and suffix primes >=N^eta, bounded rank |
| WS05 | Y<z | nonunit count zero |
| WS06 | z<=Y<z^2, all factors>=z, PNT | nonunit upper (1+eps)*Y/log Y |
| WS07 | t>=2, roughCount_uniform_buchstab, omega cap, t<=1/eta | nonunit upper (c_omega+eps)*Y/log z |
| WS08 | WS05–07, t>=1 when nonunit | full reciprocal rough envelope (unit excluded) |
| WS09–15 | row9..15 exact bands, alpha>=2, positive denominators | respective m lower by the displayed inequalities |
| WS16 | log primitive | I0 formula |
| WS17 | integration by parts | I1 formula |
| WS18 | integration by parts | I2 formula |
| WS19 | endpoint zero product and WS17–18 | I3 formula |
| WS20–26 | WS16–19, original exact fibres for row9..15 | each J_i and C_i*J_i formula |
| WS27 | PNT reciprocal sum uniform in R and fixed-box approximation | weighted reciprocal domain bound; actual reusable theorem binding pending |
| WS28 | distinct primes and r! permutations | ordered-band upper <=power/r! |
| WS29–34 | WS08,WS27,WS28, penultimate slot bound | each row16..21 nonunit expression |
| WS35 | ordered product injective, r<=4, s>2, alpha>=2 | actual unit mass o(X/log R) for 9..19 (not identically zero) |
| WS36 | row20 eliminate unique low slot, PNT | row20 unit mass bound |
| WS37 | row21 eliminate largest slot, PNT | row21 unit mass bound |
| WS38 | D5- actual cutoff and recorded gate | t>=2, correct rough mass |
| WS39 | D5- two affine fibres, log primitive | original badMassLog |
| WS40 | WS02,WS20–39 and positive reserve | all 13 coarse bounds plus D5- |
| WS41 | generic eventually_corner_parent_scale_le_theta and nonnegative old weights | exact K/4 normalized mass upper scale |
| WS42 | V3 actual shared positive theorem U, fixed label proof WS03–04, WS40–41 | actual coarse switched count estimates; shared U still open |
| WS43 | argument lower bound and reciprocal monotone envelope | pointwise C_i-c_i>=0 (triple) |
| WS44 | exact archived actual variable-gain cover/endpoint, WS43, K/20 | directed saved gain licences; not closed without source binding |
| WS45 | WS42,WS44, original action base, W2F22–24 | actual improved W2 action insertion, pending ordinary signed and feedback suppliers |

WS09–15,20–26,29–34 are separate single output nodes with exact individual row formulas given above. This is a source mathematical derivation, not a claim of checked Lean declarations. No current verified objects were inspected. The proposed local proof avoids a large numerical replay or a duplicate rank/Theta framework. Before: unknown coarse actual mass, unit handling, variable gain, real positive U and ordinary count licence. After: explicit coarse mass derivation and correct unit bounds; remaining exact Lean/analytic supplier binding WS27/42, witness WS44, W2F20/22/24, W1, Buchstab, seed, generation induction, n48 and real jointAP. Design still OPEN, construction LOCKED; original and S1 F086 both open, no accepted new Lean node or formula.

# F086 v1 — actual fallback compact compiler: necessary medium cap and inactive-ancestor obstruction

Baseline 3e7c0d62cb248e5da7c65035955ffa0b6b739456. DESIGN ONLY. This is a STOP signal for the proposed general compact whole-box licence, not a counterexample to F086 itself. Preserve all original coefficients, numerical endpoints, source parameters and theorem target. No Lean edits, no builds. Do not assume a new analytical estimate or delete the failing modulus range. The root E09 H248 physical-count and certificate obligations remain open; this round prioritizes the earlier necessary PP supplier.

## 1. Actual supplier identity (source read, not receipt)

- P5ZU1011OriginalFallbackPositive.lean a555dac2cb58eec86ad28cda870ae371141caae5: eventually_count_le_compact_upper uses policy=actualExtendedThirdCompactUpperPolicy e h m N false, Q=attachedUpperModuli 1 thirdPrefixRho precision policy id, rho=attachedUpperCoefficient 1 thirdPrefixRho precision policy id. signedAP exactly sum over k<12 of Part3.primeProductSignedError with actual rankWeight. P5U6ManuscriptSwitchedPositive.lean 85c44c224e9100c4141e9c8a30a876e87d21ebd9 uses the same coefficient for other marked products.
- ActualUpperCountingInputs.lean c6d7cc0dbf52817c9e949cd50aaf71caaf1fdc98: for this exact coefficient w=N^(precision^2), z=N^thirdPrefixRho, L=N^precision, cap=N. No hidden second level. ActualThirdPrefixTailIntegralCore.lean 7b983040b68bff3c41f240b5ef5395ac8bb435e8: thirdPrefixRho=19/96, thirdPrefixTheta=299/500, thirdPrefixBufferedCap e gamma=min(299/500-2e,gamma-2e).
- P5U6ManuscriptCornerPositive.lean 48497719735d39d0610e85e1b04b7a2501acc0fe: manuscript_compactUpper_active_scope assumes e<=1/384, 0<precision<=2e, N>=4. Provides active Q subset Icc1N, unit norm, pointwise majorant. This does NOT prove medium licence.
- P4ACompactCoefficientSupportExponent.lean 95550b1ce360f6265042cec0a7efef94a25a8861: fixedRoughSupport_lt_root, actualCompactRho_ne_zero_lt_root_add_epsilon, attachedUpperCoefficient_ne_zero_lt_theta: q<N^(299/500-2e+precision)<=N^(299/500). It is a genuine upper support bound, not a statement of factorability.
- ActualExtendedThirdCompactUpperRho.lean f163c5ad9aa686b47df814d292699c5aedf6f7dd: actualExtendedThirdCompactInitialPolicy uses ordinary upper Rosser at N^(299/500-2e), plus first stop for rank1; even steps always true; through_two unchanged; inactive policy equals initial; on_cell uses frozen physical level; third ancestor stays fixed. ActualExtendedThirdCompactCellCutoff.lean f2fc2316025f891ca0270ff1c667dc67e0588959: compactCells = retainedCells filtered by h<=dyadicLo j 2; level outside compact cell equals root, NOT zero or the baseline v(t0).
- ActualExtendedThirdPhysicalCell.lean 4fb8d6377b001b5a93132dc56a489bf16cde3dba and ActualExtendedThirdDyadicCoverage.lean 33f6214cb28057cae3916481ff89155ec33294fa: real dyadic step=19/(96*2^m), exact owned half-open cells and upper corner bounds.
- Part3ActualCompactInitialSupport.lean 0c8a0debdac7bf1c623b4e15493aac6fcd09282d and Part3ActualCompactAllRankSupport.lean 30a8668f447abe119d8010404437463ab9b7b19e: actual retained third/fourth/all-rank dwell support on ACTIVE compact ancestor. These declarations do not cover inactive root with the same cell-specific action parameters.
- ActualExtendedThirdWholeCellActions.lean d118ba5964b082e6211e9c27ead7216cf586fc07: selected rescue/pair wholeCell, physical level+e<=action parameter, branch-specific gates. ActualSelectedPairFactorization.lean 609f3007f927794bf717d2e52031dc40581ab2c0: explicit selected pair natural factors with reserve, but input actualSelectedPrimeCoordinates x p in physical cell and support x^physicalLevel; if original cell uses N and local x differs, this input is NOT immediate. ActualRoughVectorEndpointBudget.lean 62775dbc066976070a446d13f11d754c6307fe47: selected pair upper support with width budget. ActualFrozenCapacitySlots.lean 73f0939f2b3c37347010df365533e1a9dd674ffb: finite assignment at upper endpoints given actualDwellSupport (A*B).
- Original PP insertion source distribution-prime-product-completion-20261010.txt, manuscript b09e5791235ea2249ebc100db9d728251b276efa, blob 5e59d2881181b29446e5786584d6442e7a96fe04, section 1(i)-(iv), M, section 4 and section 10: every high-rank medium block must admit all four M gates; low rank complete fixed gap below 1/2; local x between c*N^(1-kappa0) and C*N. No separate high-cap root theorem stated here.

## 2. Necessary cap from three original M gates — exact algebra

Let x>1,U,Q1,Q2,Q3,T>0, sigma>0, theta=7/32. Put P=Q1 Q2 Q3. Three M inequalities imply

(Q1/U)^7 * (U^2 Q2 Q3^2)^3 * (T^theta U Q1 Q2^5 Q3^2) = T^theta P^8
  < x^(-7sigma +3(1-8sigma)+(2-15sigma)) = x^(5-46sigma).

Using T>=c0*x, derive P < c0^(-7/256) x^(153/256-23sigma/4). If factorCarrier uses Q_i<=q_i<=2Q_i, any actual convolution modulus q=q1*q2*q3 satisfies q<=8P (same bound with half-open). Hence q<=C' N^(153/256-23sigma/4) if x<=C*N. If exponent negative, the gates themselves cannot hold for large x,Q_i>=1; one can use the weaker positive exponent 153/256 to transfer without case split. Even the weaker q<C'' N^(153/256) suffices for the obstruction. Constants fixed before N. This argument needs neither the fourth M gate nor any factor grouping algorithm. It applies to every term of any such finite/polylog signed scalar combination: a term supported below the cap cannot generate a coefficient above it by cancellation.

| ID | Direct inputs | Single output / derivation |
|---|---|---|
| P08.FC01 | positive U,Q1,x, M gate1 | Q1/U < x^(-sigma) |
| P08.FC02 | FC01, strictly positive sides | (Q1/U)^7 < x^(-7sigma) |
| P08.FC03 | M gate2, strictly positive sides | (U^2 Q2 Q3^2)^3 < x^(3-24sigma) |
| P08.FC04 | FC02,FC03,M gate3 | product < x^(5-46sigma), by multiply positive strict bounds |
| P08.FC05 | positivity and P=Q1 Q2 Q3 | product on left=T^(7/32)*P^8, cancel U powers, collect Q powers by ring |
| P08.FC06 | T>=c0*x,c0>0 | P^8 < c0^(-7/32) x^(153/32-46sigma), divide positive lower bound |
| P08.FC07 | FC06, P>0, positive eighth root | P < c0^(-7/256) x^(153/256-23sigma/4) |
| P08.FC08 | FC07, supported factor values<=2Q_i, sigma>0, x>1, x<=C*N | every actual convolution term q <8*c0^(-7/256)*C^(153/256)*N^(153/256), with stronger margin recorded separately |
| P08.FC09 | FC08, same uniform scale/constant, exact finite signed scalar sum | all coefficients beyond this cap zero termwise; no bound on number of atoms needed |
| P08.FC10 | literal root 299/500, necessary exponent 153/256 | gap =11/32000>0; cap theorem q<N^(299/500) is insufficient |
| P08.FC11 | actual root support exponent 299/500-2e+precision, desired strict local margin | necessary parameter-based sufficient support test is 299/500-2e+precision<153/256 before local scale inflation and sigma reserve; does not by itself prove factorability |

FC11 describes a sufficient *cap test*, not a necessary restriction on all possible analytic routes. To derive the cap from that bound require 2e-precision>11/32000 plus slack. No shrinking e to zero can satisfy this. Choosing e>11/64000 and much smaller precision is a possible finite-parameter repair only if the original saved K and all other density estimates actually permit it. Do not select it silently.

## 3. Exact counterexample FAMILY to the unrestricted compact licence, at allowed parameters

This is an arithmetic mathematical design argument on literal source definitions, not a computed Lean receipt or a claim about the finally selected parameters of F086. Choose fixed e=precision=1/100000, h=1/1000, m=20, N=2^j tending to infinity. All explicit compact majorant parameter bounds hold, and mesh step=19/(96*2^20)<e/32. Let r=10000, a=5978/10^8, b=5979/10^8. For all large N choose r distinct odd primes in [N^a,N^b], descending p0>...>p_(r-1). Existence follows from the original classical PNT (or r successive fixed Bertrand intervals) since a<b are fixed and N grows. Then w=N^precision^2<N^a and z=N^(19/96)>N^b, all p_i coprime N, p_i<N. They form a selected sublist of the actual ordered roughPrimeUniverse. First stop holds because the first coordinate's dyadic upper endpoint <=b+step <19/96-4e. Third ancestor is outside every compact cell: its third coordinate <=b<h but each compact cell has lo2>=h. This stays true for every prefix of length>=3, by ancestor freezing.

For every selected prefix of length s<=r, total exponent <=s*b<=r*b=0.5979. Each original odd-prefix Rosser cube test (zero-index even i) has exponent <=(i+3)*b <=(r+1)*b=0.59795979, strictly less than root=0.59798. All odd steps therefore pass the root ordinary upper condition and first stop; even steps pass unconditionally. The full selection is retained by the actual compact policy (outside cells it equals initial policy). d=prod p_i is squarefree of even rank, so actual rough coefficient is mu(d)=+1. The small factor 1 is in actualSmallRosserSupport, upper Rosser weight at 1 is 1 since L=N^precision>1. Unique small/rough split implies rho(d)=1, not cancelled by another decomposition. Also d>=N^(r*a)=N^0.5978. Since 0.5978>153/256, for all sufficiently large N this active coefficient lies above FC08 for ANY fixed C,c0. It cannot be represented by any high-rank medium atom satisfying all M gates, nor by original classical low-rank support below x^(1/2-epsilon_L). This refutes a blanket whole-box licence on the current compact coefficient for all its explicitly allowed parameters. It does not refute the signed PP estimate by some other valid argument, or the final F086 inequality.

Source dependencies for exact finite membership:
RoughPrimeUniverse.lean 83eed818d7e7330ddcf6bcff790a93c884a1263c mem_roughPrimeUniverse, pairwise_gt/nodup.
FirstExitValidSelection.lean 0febd423c4bb6cfb2f5a32091f6be2f9505e6414 FirstExitValidSelection (each chosen prefix passes), mem_firstExitRetainedModuli_iff_validSelection.
ActualUpperPolicyFiniteBridge.lean fb2a942c0059ae00f967696409aa37c6780b6d98 fixedRoughSupport_eq_firstExitRetainedModuli_of_even_retained, fixedRoughCoefficient_eq_firstExitRetainedCoefficient_of_even_retained.
FirstExitGenericModuli.lean 82ba6ca19f6099b61f6edee88626a168eac0fac9 firstExitRetainedCoefficient, mem_firstExitRootLeaves_moebius_selectedProd.
ActualSmallRosser.lean 7694cfab8b78a5df4a927ed14878935d2b4855f1 actualSmallRosserSupport, actualSmallPrimeProduct_ne_zero, actualSmallRosserPlus (literal upperWeight); unfold pinned SmallRosser.upperWeight at 1, empty prime set, 1<L. SmallRoughAttachment.lean 8eadffec1c24e742bd12906d02be91d2bb5209c4 smallRoughRho_mul; ActualSmallRoughAttachment.lean e240dc345863d3341fb32264ecd57e05a0094603 actual physical coefficient.
All type/receipt audit remains; no Lean counterexample constructed here.

| ID | Direct inputs | Single output / derivation |
|---|---|---|
| P08.FX01 | exact rationals e,precision,h,m,a,b,r as above | 0<precision<=2e,e<=1/384, step<=e/32, precision^2<a<b<h<19/96 |
| P08.FX02 | FX01, original PNT on fixed positive exponent intervals, N=2^j | >=r distinct primes in [N^a,N^b] for all sufficiently large j; sort descending |
| P08.FX03 | FX02, N power of 2, N^a>2, mem_roughPrimeUniverse | each p_i in actual rough carrier; sorted distinct list is sublist of sorted carrier |
| P08.FX04 | FX01–02, actual dyadic ownership/upper endpoint | first stop true, b+step<19/96-4e |
| P08.FX05 | FX01–02, compactCells filter, actual ancestor coordinates | third ancestor inactive since v2<=b<h<=lo2, incompatible with owned cell |
| P08.FX06 | FX05, actualExtendedThirdCompactFrozenLevel_append, through_two, inactive | each later prefix uses same original root ordinary policy; no different physical level can be chosen |
| P08.FX07 | FX02, fixed exponent upper b | all prefix products <=N^(r*b), all odd cube products <=N^((r+1)*b), both <N^(299/500-2e) |
| P08.FX08 | FX04,FX06,FX07, original_upper_iff_indexed, actual initial policy | every odd step retained, every even step retained by even theorem |
| P08.FX09 | FX03,FX08, FirstExitValidSelection induction | d in firstExitRetainedModuli for actual compact policy |
| P08.FX10 | FX09, finite bridge, squarefree distinct prime product even rank | d in fixedRoughSupport, fixedRoughCoefficient(d)=1 |
| P08.FX11 | actual small support divisors of nonzero product, L>1 | 1 in actual small support, actualSmallRosserPlus(1)=1 via literal upperWeight; no arbitrary beta choice |
| P08.FX12 | FX10–11, smallRoughRho_mul with disjoint support, attachedUpperCoefficient definition | rho(d)=1 and d belongs to displayed Q; exact actual coefficient, not merely support envelope |
| P08.FX13 | FX02, exponent lower a | d>=N^(r*a)=N^(2989/5000), and 2989/5000>153/256 by exact rational arithmetic |
| P08.FX14 | FX12–13, FC08–09, fixed uniform constants | eventually no sum of M-licensed atoms equals actual rho, even allowing signed scalars and moving mesh |
| P08.FX15 | FX13, original low rank support<=x^(1/2-epsilon_L), x<=C*N | cannot place d in original classical portion either |
| P08.FX16 | FX14–15, original PP premise(i)-(iii) | unrestricted compact licence invalid for this parameter family; F086 actual chosen parameters and independent PP conclusion remain unproved, not disproved |

## 4. Remaining viable original-scope design choices and stop conditions

The low-rank part (0,1,2 rough slots) is straightforward: each slot p<N^(19/96), beta<N^precision<=N^(1/192), so q<N^(77/192) for rank<=2. This is strictly <1/2; use genuine original bilinear/classical BV on retained complete scales, absorb fixed comparability loss. The inactive part has arbitrary fixed rank, not a low-rank part. Active compact actions require actual fixed whole-cell and local x transport, not mere cap. Do not spend time on constructing whole-box group assignments for a family failing necessary support.

| ID | Direct inputs | Single output / derivation |
|---|---|---|
| P08.FL01 | actual smallRoughRho_ne_zero_factors, actual attached parameter bounds | q=eSmall*d, eSmall<N^precision, retained rough d |
| P08.FL02 | FL01, roughPrimeUniverse bounds, rough rank<=2 | d<=N^(2*19/96), q<N^(77/192) |
| P08.FL03 | FL02, choose original kappa0 sufficiently small, x>=c*N^(1-kappa0) | eventually q<=x^(1/2-epsilon_L) for a fixed positive epsilon_L (e.g. 1/20 with kappa0<1/100) |
| P08.FL04 | FL01, actual root cap, w=N^precision^2>1 | rough rank bounded by floor((299/500)/precision^2), fixed before N |
| P08.FL05 | FL04, rank>=3, actual retained list and unique first-three ancestor owner | disjoint active compact / inactive root partition, preserving every term and exact coefficient via unique beta split |
| P08.FL06 | FL05 active, actual compact frontier all-rank dwell theorem | physical support at N^physicalLevel; original action proof requires exact N-to-local-x transport of upper box and parameter margin |
| P08.FL07 | FL05 inactive, actualCompactRho_ne_zero_lt_root_add_epsilon, FC11 | test whether chosen original e,precision,h,m already exclude obstruction by strict physical support; a cap pass alone not a licence |
| P08.FL08 | original K=67619/10000 and ALL actual density consumers, original parameter quantifiers | audit whether one fixed e>11/64000 with sufficiently small precision and existing density tolerance is admitted. OPEN: needs actual saved numerical slack and original proof, cannot use e->0 limit to justify fixed lower bound |
| P08.FL09 | FL08 if successful, original action gates and full retained root factorization | still need all inactive and active M licences under common chosen parameters; use anchor only after valid actual witness |
| P08.FL10 | FL08 fails or actual parameters require e arbitrarily small | STOP current compact M insertion route. Preserve original target; look only for already manuscript-licensed alternative treatment of the high-support residue. Do not assert it small from harmonic support or signed density alone |

No automatic adoption of parameter repair. It may affect W1/W2 costs and H248, and any change of K, density cap, saved endpoint or original coefficient would require separate review and is not done here. Existing ordinary ALL16 cap 153/256 is distinct; its actual anchor-reserve proof must pay strict necessary margin, not infer it from a coarse bound alone. P15.M14 also remains a genuine shared spectral proof root. H248 E09/E10 and n48 terminal not advanced in this round. No external axiom or compilation. DESIGN_BLOCKED (specific unrestricted compact licence), F086 DESIGN_OPEN / NOT READY. Construction remains locked.

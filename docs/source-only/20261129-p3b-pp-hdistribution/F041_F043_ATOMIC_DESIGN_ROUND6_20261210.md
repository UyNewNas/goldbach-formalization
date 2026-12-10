# F041/F043 atomic design round 6 — critical frequency isolation and length-resolved payment (DESIGN ONLY)

Baseline 4b9d130ee7ab9d8afaf85ea8ae67b31c998132b7. Frozen 1106 formulas, active S1 b=3/4, S2 and A/C/G19 unchanged. User requires BOTH complete proof designs before any formal implementation. No Lean edits, compiler submissions or new external hypothesis.

## 1. Exact original scope

Reuse round 5 and its exact three-slot setting: selected Mobius m, complementary two free one/log n,v and unit; actual owner mask expanded to q-independent fixed rectangles and original Brun/Abel constituents, positive c=N^o(1), original target-coprime signed physical rho, |rho|<=1. Fixed box s_-<=log_N M<=s_+, x_-<=log_N X<=x_+, m,n have actual lower endpoint bounds; positive right-closed interval J for v, original |J|<=N^(1-s_--x_-+o(1)), actual endpoint product O(N). Uniform subpower costs, exact primitive mean and previously paid owner strips/Brun gap unchanged. All estimates below are conditional on the same actual bindings, not a claim of all-row coverage.

## 2. Multi-convolution design (new arithmetic reduction)

D6-M01: input integer H>=1; define B_H(v)=1/H on 0..H-1, zero otherwise. Fix integer r>=1 before all N. Its r-fold convolution is nonnegative, mass 1, support in 0..r(H-1), by finite sum distributivity and induction.

D6-M02: input M01, J=(l,u] integer interval, W_r=1_J*B_H^{*r}; write W_r(v)=sum_t B_H^{*r}(t) 1_J(v-t). Termwise bound [0,1], total mass |J|. If v<=l or v>u+r(H-1), both W_r and 1_J vanish. If l+r(H-1)<v<=u, all indicators 1, hence W_r=1_J=1. Thus difference supported inside (l,l+r(H-1)] union (u,u+r(H-1)], cardinality <=2r(H-1); valid also J empty or shorter than r(H-1). No independent boundary proof required per r.

D6-M03: input M02 and round 5 F02, h=1-s_+-x_+-eps>0, H=floor N^h. Boundary signed error estimated exactly as before, with constant 2r; noncollision divisor count, collision d3(N/c), mean harmonic sum. Exponent max(1-eps,Theta)+o(1). No reimposition of owner mask on artificial points, which would break convolution.

D6-M04: input M01, periodization modulo q, normalized Fourier dJ; convolution identity dW_r=dJ*(Hhat)^r (pointwise multiplication on frequency). For signed k nonzero, bound |dW_r| <= C_r/|k| min(1,|J| |k|/q) min(1,q/(H|k|))^r. Zero mean correction still <=tau(q) because W_r is a convex average of translated J intervals; proof of coprime count uses inclusion-exclusion before averaging. No new mean.

D6-M05: input actual dyadic q block theta, k block u, round 5 pair second moment, v0=theta-1+s_-+x_-, D=(s_+-s_-)+(x_+-x_-)+eps. Define E(theta)=s_++(theta+max(theta+x_+,s_+/2+3*x_+))/2. With t=u-v0, total exponent <=E(theta)+psi_r(t)+o(1),
psi_r(t) = (1/2) max(0,t) - max(0,-t) - r max(0,t-D).
This is the literal combination of the retained Fourier factors, Cauchy in q and existing pair completion; no new spectral estimate.

D6-M06: input D>=0 and r>=1. For t<=0, psi=t. For 0<=t<=D, psi=t/2. For t>=D, psi=rD-(r-1/2)t. Therefore max psi=D/2. Increasing r cannot improve the peak; it only narrows the upper tail. Let Delta=E(theta)-1, margin eta>0. If Delta+D/2<=-eta, all frequencies have exponent <=1-eta. Otherwise sufficient paid tails are t<=-Delta-eta on the branch t<=0 and t>=(Delta+eta+rD)/(r-1/2) on t>=D. In the concrete high-band calculations Delta+eta>0, so both endpoints are automatically in their respective branches. In general the branch conditions must be retained. Exact dyadic block lower-endpoint convention, both signs and Nyquist clip unchanged. Remaining interval is a sufficient-estimate gap, not proof of nonzero signed error.

## 3. Actual arithmetic boxes and length-resolved budgets

Take s_-=.12999,s_+=.13001,x_-=.35999,x_+=.36001,eps=.0002,h=25489/50000=.50978,D=3/12500=.00024,r=4,eta=.0001. At .594, E+D/2=.9996475; all frequencies paid by this conditional design. At theta=.5977, .5978, .6, respectively:
- v0=.08768,.08778,.08998;
- E=1.0013775,1.0014275,1.0025275;
- remaining u intervals (.0862025,.088376428571...), (.0862525,.088490714285...), (.0873525,.091005);
- widths 6087/2800000,6267/2800000,1461/400000.
Here .6 is the actual original upper physical cap. A fixed box and strictly positive slack absorb uniform o(1); no parameter chosen after N. The original scalar bound in the critical interval still fails.

D6-L01: input a genuine shorter interval |J|<=N^(1-s_--x_--lambda+o(1)), lambda>=0, with the same endpoint scale, same q-independent constituent. Then the low Fourier factor improves to -max(0,lambda-t) in psi. All other factors unchanged.
D6-L02: input L01,r>=2. For lambda<=D, max psi=D/2 (at t=D). For lambda>=D, split t<=0, 0<=t<=D, D<=t<=lambda, t>=lambda. Slopes respectively 1, 3/2, 3/2-r<=-1/2, 1/2-r<0, hence max at D, value 3D/2-lambda. Thus max psi=D/2-max(0,lambda-D). At lambda=.004, |J|<=N^(.50602+o(1)), full cap .6 error exponent E+3D/2-.004=79911/80000=.9988875. Boundary exponent .9998 dominates, but strict positive gap survives. This pays all frequencies for such actual shorter constituents, not their arbitrary union.
D6-L03: input genuine shorter n interval cardinality <=N^(x_+-mu+o(1)), mu>=0; retain lower and upper endpoint scales, no replacement by length in L bound. In round 5 pair sum, number of offdiagonal pairs reduces to N^(2x_+-2mu+o(1)); diagonal reduces but existing zero-GCD upper still uses original U=N^(x_++o(1)). Thus E2 base becomes max(theta+x_+,s_+/2+3x_+-2mu), variation unchanged. At mu=.003, full cap E_new+D/2=399859/400000=.9996475. Boundary remains <=1-eps. This pays actual short n prefixes at full cap. No false claim that all original long intervals are short.
D6-L04: input L02/L03. Do not partition a full long interval into N^lambda or N^mu short ones and call the original error paid: triangle would multiply by number of pieces, destroying the gained exponent (for mu .003, gain is precisely mu before other costs). Retain the long-long complement and exploit actual joint cancellation instead. These sufficient tests are not new eligibility hypotheses in the root.

## 4. Exact critical joint moment target

For fixed q dyadic band and signed k block with |k|~K, m in actual short interval, T_q(m,k)=sum_{n in I,(q,cmn)=1} f(n)e_q(Nk inv(cmn)).
D6-J01: original signed coefficient rho(q), a(m), and dW_r(q,k) remain in original Fourier constituent. After taking norm only, Cauchy simultaneously in (m,k,q) bounds it by
C N^o(1) sqrt(M Q/K) * sqrt(J2) * min(1,|J|K/Q)*min(1,Q/(HK))^r,
where J2=sum_{m,k,q}|T_q(m,k)|², all integer q in band used as nonnegative majorant. q,k clipping can be extended in the nonnegative sum. No invented independence, no change of signed mean.
D6-J02: at the limiting point s=.13,x=.36,y=.51, critical u=theta-y, dyadic coefficient suppression at worst constant; require J2<=N^(2-s-theta+u-eta')=N^(1+x-eta')=N^(1.36-eta'), eta'>0, with uniform box margin. This is sufficient, not necessary, and is an alternative to the previous uniform per-m,k bound.
D6-J03: exact expansion J2 diagonal + sum_{n!=n'} f(n)conj f(n') sum_{q,m,k; gcd(q,cmnn')=1} e_q(Nk(n'-n) inv(c m n n')). Diagonal <=N^(s+u+theta+x+o(1)). Preserve signed inner sum over m,k and pair terms. Old ordinary completion upper exponent at the critical point is s+u+s/2+3x. At theta=.5978, old 3407/2500=1.3628; at theta=.6, old 273/200=1.365. Need strict improvements >.0028/.005 respectively. The critical frequency interval in section 3 can be handled by the same J01 with local dyadic parameters. Do not bound every q,m,k pair by its absolute sum before exploring joint cancellation.
D6-J04: still MATH_GAP. No proof found for critical joint moment or sufficient original signed estimate. Individual pair gcd refinement not established for generic coprime separated n,n'. No extra classical input approved.
D6-J05: stop previous one-step q-vdC route as a complete payment of this difficult row even hypothetically granting the unapproved twisted rational Weil bound. For factor q1=N^t and q2=N^(theta-t), original one-step bound of REMAINING_DENSE_RAW_QVDC_REDUCTION_20261210.md is N^(x/2+max(t/2,(theta-t)/4)+o(1)) (after gcd frequency factors). Optimal t=theta/3, cost x/2+theta/6. Total with outer q,m triangle is s+theta+x/2+theta/6. At theta=.5978 gives 30223/30000=1.007433..., at .6 gives 1.01. This fails even in optimistic continuous factor-size budget; no need to add new external theorem for that specific route. It does not rule out more advanced correlations or different methods.

## 5. Actual local exact regression

Executed Python Fraction and finite convolution in current analysis runtime (not compiled Lean).
- 72,072 piecewise inequality samples for r in {1,2,4,8}, D in {.00024,.01,.1}, lambda in {0,.0001,.004,.02,.1,.2}, t from -.5 to .5 step .001. r>=2 bound D/2-max(0,lambda-D); r=1 bound D/2-max(0,lambda-D)/2. All pass.
- 200 seeded finite convolution examples (seed 20261210, H=1..8,r=1..6,l=1..14,u=l+0..19). Exact Fraction mass, [0,1], support difference count <=2r(H-1) and endpoint inclusion pass.
- Exact rational budget outputs: theta=.6 h=25489/50000,D=3/12500,E=401011/400000,low=34941/400000,high=18201/200000,width=1461/400000,short J=79911/80000,short n=399859/400000. Joint critical target 34/25, old 273/200. All numerical checks are arithmetic regression, not asymptotic distribution proof or Lean acceptance.

## 6. F041 same-family supplier retrieval boundary

Read-only attempt to locate exact eight canonical modules listed in evidence/f041_offdiagonal_binding_20261209/README.md: Part3ActualFullCuspEigenbasis, Part3ActualFullCuspResolvent, Part3ActualCuspEigenbasisNativeLabels, Part3ActualCuspSmoothEigenprofileFamily, Part3ActualCuspSmoothFiniteKernelDescent, Part3ActualEigenOriginalFourierClassicalModes, Part3ActualCuspBasisWhittakerCoefficients, Part3OriginalCuspidalPoincareTrace. All eight root paths at historical fa22a56829ee880404516a36d498ce27dcb32f92 and eight source-only overlay paths at baseline returned GitHub 404. Further exact root path Part3ActualFullCuspEigenbasis.lean at dev, short, chatgpt/chen-p3-distribution, codex/p3-formalization-20261123, integrate/p3-closed-nodes, work/p3-6-classical-20261125, audit/p3b-pp-to-distribution-20261129, codex/p34-kernel-20261125 also returned 404. 24 exact path attempts, not exhaustive tree or proof of source absence. Workspace Compile system_info returned HTTP 429, so no current workspace census. No compile job submitted.
F041 prior S01–S08 mathematical source applications remain; no proof term or actual same-family existence recovered this round. A registered theorem citation is not a kernel proof; if exact approved theorem isn't already formalized, no unconditional Lean closure can be promised while both no-new-axioms and no-external-body-formalization constraints remain. Record this as a real formal boundary, not as an atomic implementation task. Existing proof-side inputs and accepted components unchanged.

## 7. Design gate

F041 actual suppliers, F043 critical joint arithmetic and full lower/marked/ordinary/switched consumer census remain OPEN. No exhaustive atom count, no design freeze, no construction permission. Multi-smoothing and length-resolved analysis are source-level partial mathematical design, not a completed theorem; no accepted new declarations, no compilation or altered hypotheses. Do not repeat already accepted arithmetic or diagonal work.

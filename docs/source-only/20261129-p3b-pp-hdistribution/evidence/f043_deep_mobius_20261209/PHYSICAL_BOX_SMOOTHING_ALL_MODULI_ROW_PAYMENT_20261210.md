# F043 — pay the locked .12/.32/.56 occupied row across the original physical modulus cap by finite box smoothing

Baseline 7916780bb1c58a21e9e562cb30991df982f97aae. Active S1 b=3/4; frozen F041/F043 and S2 unchanged. Source-level mathematical derivation, NOT Lean acceptance. Same actual selected short Mobius slot and two free one/log slots, one unit slot, same occupied-row scale family as REMAINING_DENSE_RAW_QVDC_REDUCTION_20261210.md. Only replace the method for estimating this already outstanding row; no new row assumptions in the root, no change in original masks or eligibility policies, no new classical input. Unlike the previous local witness payment this estimate does not require any factorability of the physical q; covers original q<=N^.6 for this row. Not all other rows.

## 1. Exact consumer and uniformity audit

DIRECT_FULL_PROJECTION_20261210.md uses P=17,C=max(R,D), Q=floor(N^(3/5)), original owner-specific physical rho(q) of norm <=1 and target-coprime q. OWNER_TWO_LONG_BAND_PAYMENT_20261210.md already gives q<=N^theta for s+3theta/2<1, using literal two-long Brun supplier. For theta=.58 and s=.12+o(1) the budget is .99. The strict margin allows the o(1); this estimate also applies to the exact original cut C<q and all masks. No new low-modulus proof.

In the fixed original slot pattern selected m, complementary n*v (unit slot 1), the owner rectangles are COMMON to m and q, and only the physical rho(q) depends on q. Source binding in prior note: P3BActualMediumAtomSum.Row.selected_gate, Row.ownerAtom_beta_eq, Row.mediumMass_eq_divisorSum, Row.full_product_eq_selected_complement; P3BActualMediumComplement.attachMediumOwner_beta_eq_mixed_sum. Reuse the original thin owner strip payment and direct full Brun gap payment: their physical support bounds hold for any q subset up to N^.6 (the proof of DIRECT_FULL_BRUN_GAP_PAYMENT explicitly uses this cap). No need fixed dense rank or squarefree moduli. For remaining retained upper polynomial expand ORIGINAL Brun divisor pairs then Abel prefixes; the coefficients are independent of q, their absolute total cost is N^o(1), and the n/v quotient intervals depend on the fixed divisor pair, not q. This is essential. Fix a constituent, c=d1*d2=N^o(1), a(m), f(n) actual profiles norm<=1, m in (M,2M], M=N^(.12+o(1)), n in a subinterval of (X0/d1,2X0/d1], X0=N^(.32+o(1)); cardinality <=X=N^(.32+o(1)), positive n>=N^(.32-o(1)). J is a fixed right-closed positive quotient interval with endpoints O(N^(.56+o(1))) and cardinality <=Y=N^(.56+o(1)). The exact constituent is sum rho(q)a(m)f(n)1_J(v) [1_(cmnv=N mod q)-1_(gcd(cmnv,q)=1)/phi(q)]. All original masks preserved. Empty J gives zero. Do not sum estimates over arbitrary q-dependent interval choices. Any extra product constraint must already be absorbed by the original owner rectangle/slot carrier proof; no new unlicensed rows are inferred.

## 2. Smooth the last interval on integers, not by changing original target

Take H=floor(N^.54)>=1. Let B_H(h)=1/H for h=0,...,H-1, zero otherwise. Set W=1_J * B_H on integers. 0<=W<=1, sum W=|J|, support positive and within endpoints of J shifted by at most H-1. Difference W-1_J is supported on the two endpoint strips, total at most 2(H-1) integers, also if |J|<H or J empty. This is an exact decomposition of the original constituent into the smoothed one PLUS an explicit signed correction, not a changed owner condition: the artificial out-of-owner points are included in the correction. Do not enforce owner mask again on W, which would destroy convolution.

For fixed c and retained constituent at most O(M X H)=N^(.98+o(1)) altered triples. Products x=cmnv remain positive <=N^(1+o(1)). For x!=N, the number of q dividing x-N is <=tau(|x-N|)=N^o(1), uniformly by original divisor subpower. For x=N there are at most d3(N/c)<=tau(N)^2 triples if c|N, otherwise zero; pay separately N^(.6+o(1)). The mean uses sum_{q<=N^.6}1/phi(q)=N^o(1). Therefore the full correction for any original q mask of norm<=1 is N^(.98+o(1)), with all signs retained before absolute majorization. This bound uses the strict power saving in support size, not an unproved rough divisor moment on the artificial points. Sum original subpower constituent costs. All constants may be chosen uniformly over original retained rectangles and prefixes.

## 3. Exact periodic Fourier coefficient and primitive mean

For any q periodize W by summing over integer lifts (do NOT assume the shifted support is a single residue interval). Its normalized Fourier coefficient is dW_q(k)=dJ_q(k)*Hhat_q(k), where dJ_q(k)=q^-1 sum_{v in J}e_q(-kv), Hhat_q(k)=H^-1 sum_{h=0}^{H-1}e_q(-kh). Geometric summation using original sharp interval bound gives for signed representatives k!=0, t=min(k mod q,q-(k mod q)):
 |dW_q(k)| <= min(|J|/q,1/t) min(1,q/(H*t)).
For fixed m,n with cmn a q-unit, exact congruence sum in v equals sum_{k mod q}dW_q(k)e_q(Nk inverse(cmn)); for nonunit cmn both original congruence and primitive mean vanish since gcd(N,q)=1. The k=0 correction is precisely |J|/q-C_W/phi(q), C_W=sum_{v:gcd(v,q)=1}W(v). By averaging H translated J intervals, inclusion-exclusion gives |C_W-|J|phi(q)/q|<=tau(q). Therefore after summing m,n,q it costs <= MX sum_{q<=N^.6}tau(q)/phi(q)=N^(.44+o(1)). No principal contribution or changed mean.

## 4. q>N^.58: low and middle frequencies by existing modulus reciprocity

On dyadic q band [Q,2Q) intersect original masks, Q>=N^(.58-o(1)), q<=N^.6, Q<=N^.6. For signed frequency blocks K<=|k|<2K with K<N^.12, eventually 2K<q/2 so k list independent of q (clip the last block at |k|<N^.12). |dW|<=1/K. For fixed m,k, retain f(n) inside T_q=sum_{n:(q,cmn)=1} f(n)e_q(Nk inverse(cmn)). Bound sum of |T_q| by Cauchy over all q in dyadic band; actual q mask is dropped ONLY in nonnegative majorant. This is the precise previously audited MIDDLE_FREQUENCY_MODULUS_RECIPROCITY_PAYMENT identity:
 for n!=n', g=gcd(n,n'), a=n/g,b=n'/g,L=cmgab,C=Nk(b-a),
 pair phase e_L(-C inverse q)e(C/(Lq)) on gcd(q,L)=1.
 Elementary additive reciprocity works all positive coprime moduli, including nonsquarefree L. Same ordinary Weil supplier ImbalancedChen/Part3CompletedReciprocalWeil.lean blob 43c2ce0883694f1c5230de154be551c4a8d64589 and completeKloosterman_zero_left_norm_le_gcd. Uniform prefix estimate N^o(1)sqrt(L)+(Q/L)gcd(L,C). All q-dependent Fourier coefficients have already been bounded outside second moment; no unjustified coefficient transfer. L<=N^(.76+o(1)). Variation of e(C/(Lq)) <=N^(max(0,1+.12-.58-.12-.32)+o(1))=N^(.10+o(1)). The zero completion sum retains gcd(L,C)/L<=gcd(a,Nk)gcd(b,Nk)/(ab); summing over reduced a,b and g<=O(X0) costs N^(.32+o(1)) by divisor harmonic bound on |Nk|. Valid even for nonunit frequencies, shared factors, or n containing prime factors of N. The diagonal is separate QX. Thus second moment <=N^(max(.60+.32,2*.32+.76/2)+.10+o(1))=N^(1.12+o(1)). Cauchy and sum over m and at most O(K) k with weight <=1/K give
 N^(.12+(.60+1.12)/2+o(1))=N^(.98+o(1)).
No need former low-tail CRT or fixed factor selection. Includes K=1 and both signs.

## 5. q>N^.58: high frequencies paid trivially AFTER smoothing

For |k|>=N^.12 up to q/2, geometric bound |dW|<=q/(H |k|^2). Sum absolute dW over high frequencies <=O(q/(H N^.12)). Trivial m,n bound MX=N^(.44+o(1)); sum over at most N^.6 moduli with q<=N^.6. Cost
 N^(.44+.60+.60-.54-.12+o(1))=N^(.98+o(1)).
This is not a claim of small raw high-frequency error: the difference from smoothing was paid separately on the physical product in section 2. No factorability or q-rank assumptions. Low q uses old .99 budget. For fixed owner, all original rectangles, divisor/Abel costs and dyadic bands are N^o(1); owner strip and Brun gap retain arbitrary fixed log accuracy. Hence the original signed owner error on this exact scale row is O_A(N/log^A N) for every fixed A, across original physical cap .6 and arbitrary original rho(q) masks. Multiply at most 13 owners and original modeScalar O(log² N) at appropriately chosen precision; same direct full projection consumer. No claim about the entire F043 residual or formal proof status. The previously paid fixed-family local slice is subsumed, not a second independent coverage credit. All q can be handled without any new spectral estimates beyond the already registered ordinary Weil bound. Proof still needs independent review and Lean integration.

## 6. Executed local regression (Python3, /tmp/b_smooth_check.py)

Exact signed rational physical correction, boundary counts, group-ring cyclic convolution identity; numerical Fourier amplitude sanity checks separately (floating point, NOT exact Fourier certification). Seed4361. Actual exit0:
PASS 180 signed exact kernel tests; 1094 boundary values; 4940 Fourier amplitude checks (floating point)
low modulus 99/100 variation 1/10 second moment 28/25 low/middle frequency 49/50 high frequency 49/50 boundary 49/50

Reproduction:
```python
from fractions import Fraction as F
from random import Random
from math import gcd, pi
from cmath import exp
from collections import defaultdict
r=Random(4361); cases=boundaries=checks=0
for _ in range(180):
 N=2*r.randrange(30,300); c=r.randrange(1,5); M=r.randrange(2,7); X=r.randrange(2,8); l=r.randrange(2,14); u=l+r.randrange(0,14); H=r.randrange(1,9)
 J=range(l+1,u+1); W=defaultdict(F)
 for v in J:
  for h in range(H): W[v+h]+=F(1,H)
 B={v for v in set(J)|set(W) if W[v]!=int(v in J)}
 assert len(B)<=2*(H-1) and all(0<=w<=1 for w in W.values())
 assert sum(W.values())==len(J)
 boundaries+=len(B)
 a={m:F(r.randrange(-3,4),3) for m in range(M+1,2*M+1)}; f={n:F(r.randrange(-3,4),3) for n in range(X+1,2*X+1)}
 Q=[q for q in range(3,30) if gcd(q,N)==1]; rho={q:r.choice([-1,0,1]) for q in Q}; phi={q:sum(gcd(q,i)==1 for i in range(1,q+1)) for q in Q}
 D=defaultdict(F)
 for m,am in a.items():
  for n,fn in f.items():
   for v in B:D[c*m*n*v]+=am*fn*(W[v]-int(v in J))
 def err(weights):
  return sum(rho[q]*am*fn*w*(int((c*m*n*v-N)%q==0)-F(int(gcd(c*m*n*v,q)==1),phi[q])) for m,am in a.items() for n,fn in f.items() for v,w in weights.items() for q in Q)
 diff=err(W)-err(dict.fromkeys(J,1)); assert diff==sum(rho[q]*w*(int((x-N)%q==0)-F(int(gcd(x,q)==1),phi[q])) for x,w in D.items() for q in Q)
 assert len(D)<=2*M*X*(H-1)
 for q in Q[:4]:
  wv=[F(0)]*q; jv=[0]*q; hv=[F(0)]*q
  for v,w in W.items(): wv[v%q]+=w
  for v in J:jv[v%q]+=1
  for h in range(H):hv[h%q]+=F(1,H)
  assert wv==[sum(jv[i]*hv[(z-i)%q] for i in range(q)) for z in range(q)]
  for k in range(1,q):
   e=lambda j:exp(-2j*pi*j*k/q)
   dh=sum(float(wv[j])*e(j) for j in range(q))/q
   dist=min(k,q-k)
   assert abs(dh)<=min(len(J)/q,1/dist)*min(1,q/(H*dist))+1e-12
   checks+=1
 cases+=1
s,x,y,tlo,thi,h,k=map(F,['.12','.32','.56','.58','.60','.54','.12'])
var=max(F(0),1+k-tlo-s-x); second=max(thi+x,2*x+(s+2*x)/2)+var
lo=s+3*tlo/2; mid=s+(thi+second)/2; hi=s+x+2*thi-h-k; boundary=s+x+h
assert max(lo,mid,hi,boundary)<1
print('PASS',cases,'signed exact kernel tests;',boundaries,'boundary values;',checks,'Fourier amplitude checks (floating point)')
print('low modulus',lo,'variation',var,'second moment',second,'low/middle frequency',mid,'high frequency',hi,'boundary',boundary)
```
Synthetic regression, not actual Full87 execution/certificate or Lean acceptance.

Terminal delta: S1 hUpper | F043 existing .12/.32/.56 occupied row | actual full projection/active algebraic remainder consumer | before fixed dense subfamily paid on paper, other q open | reuse original owner/Brun gap/low modulus and modulus reciprocity/ordinary Weil | after source-level full physical cap .6 for same exact scale/slot row and original owner masks, not all rows | new accepted Lean declarations 0, certified finite coverage 0, S1/frozen formula closures 0 | F041/F043 OPEN. No new compile task, F041 I/O blocker unchanged; no cache migration achieved. No new external inputs, A/C/G19 untouched. Next: check exact actual consumer predicates for uniform row scale range and isolate minimal formal implementation, do not expand to unrelated rows or redo fixed subfamily. 

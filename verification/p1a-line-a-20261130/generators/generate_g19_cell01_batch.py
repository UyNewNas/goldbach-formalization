"""Produce exact original row certificates. Lean verifies every identity."""
import pathlib,json,math,re,sys
from fractions import Fraction as Q
P=pathlib.Path(__file__).resolve().parent
R=pathlib.Path('/workspace/goldbach-research')
G=json.loads((R/'eighth-third-minorant-extension-20261009-a23-s23_low-01-cell.witness.json').read_text())
M=json.loads((R/'eighth-third-moment-refinement-20261009-a23-low-01.witness.json').read_text())
first,last=map(int,sys.argv[1:]); assert 0<=first<=last<144
ids=list(range(first,last+1)); N=len(ids); tag=f'Rows{first:02}To{last:02}'
gs=[]; ps=[]; ls=[]; us=[]; qs80=[]; qs96=[]; ws=[]; aa=[]; zs=[]; ds=[]
q=lambda x:f'({Q(x).numerator} / {Q(x).denominator} : ℚ)'
vec=lambda xs:'!['+', '.join(xs)+']'
arr=lambda xs:'#['+', '.join(xs)+']'
mat=lambda xs:'!!['+';\n  '.join(', '.join(map(q,row)) for row in xs)+']'
def scaled(xs):
 d=math.lcm(*(x.denominator for x in xs)); ns=[int(x*d) for x in xs]
 assert all(n>=0 for n in ns) and all(Q(n,d)==x for n,x in zip(ns,xs))
 return vec(list(map(str,ns))),str(d)
for idx in ids:
 r=G['simplices'][idx]; m=M['records'][idx]; assert r['simplex_id']==m['simplex_id']==idx
 v=[[Q(x) for x in G['vertices'][i]] for i in r['vertex_ids']]
 A=[[v[j+1][i]-v[0][i] for j in range(8)] for i in range(8)]
 U=[a[:] for a in A]; L=[[Q(i==j) for j in range(8)] for i in range(8)]; p=list(range(8))
 for j in range(8):
  k=next(i for i in range(j,8) if U[i][j]); U[j],U[k]=U[k],U[j];p[j],p[k]=p[k],p[j];L[j][:j],L[k][:j]=L[k][:j],L[j][:j]
  for i in range(j+1,8):
   a=U[i][j]/U[j][j]; L[i][j]=a; U[i]=[x-a*y for x,y in zip(U[i],U[j])]
 assert all(A[p[i]][j]==sum(L[i][k]*U[k][j] for k in range(8)) for i in range(8) for j in range(8))
 assert abs(math.prod(U[i][i] for i in range(8)))/math.factorial(8)==Q(r['physical_volume'])
 gs.append('{\n  simplexId := '+str(idx)+'\n  vertexIds := '+arr(list(map(str,r['vertex_ids'])))+'\n  physicalVolume := '+q(r['physical_volume'])+'\n  meanGap := '+q(r['mean_gap'])+'\n  factorMaxima := '+arr(list(map(q,r['factor_maxima'])))+'\n  gapWeightedMeans := '+arr(list(map(q,r['gap_weighted_means'])))+'\n  jensenBound := '+q(r['jensen_bound'])+'\n  jensenFloorQ96 := '+r['jensen_floor_Q96']+'\n}')
 ps.append(vec(list(map(str,p))));ls.append(mat(L));us.append(mat(U));qs80.append(vec(m['log_gap_factor_floors_Q80']));qs96.append(m['new_floor_Q96'])
 cmp=[(1+t[0]+t[3])/2 for t in v];new=[(1+t[1]+t[3]+t[7])/2-Q(1,1000000) for t in v]
 gap=[n-c for n,c in zip(new,cmp)]; factors=[[c-sum(t),n-sum(t)]+t for t,c,n in zip(v,cmp,new)]
 w,a=scaled(gap);ws.append(w);aa.append(a);zz=[];dd=[]
 for j in range(10):
  z,d=scaled([1-f[j]/Q(r['factor_maxima'][j]) for f in factors]);zz.append(z);dd.append(d)
 zs.append(vec(zz));ds.append(vec(dd))
old=(P/'ImbalancedChen/P2OriginalSaving19Direct00Rows03To06.lean').read_text()
a=old.index('def v :');b=old.index('private theorem perm_inj')
head=old[:a].replace('Four original cell-01 simplex records 3 through 6.',f'Original cell-01 simplex records {first} through {last}.')
head=head.replace('import ImbalancedChen.P2OriginalSaving19DirectRowIntegral\n','import ImbalancedChen.P2OriginalSaving19Direct01VertexBank\n')
head=head.replace('open P2OriginalSaving19DirectRowIntegral P2OriginalLogMomentQ96CheckerSourceOnly','open P2OriginalSaving19DirectRowIntegral P2OriginalLogMomentQ96CheckerSourceOnly\nopen P2OriginalSaving19Direct01VertexBank')
def decl(n,ty,values):return f'def {n} : {ty} := '+vec(values)+'\n\n'
s=head+f'def rowIndex (r : Fin {N}) : Fin 144 := ⟨{first} + r.val, by omega⟩\n\ndef v (r : Fin {N}) : Fin 9 → QPoint := rowVertices (rowIndex r)\n\n'
for i,g in enumerate(gs):s+=f'def g{i} : GeometryRow := '+g+'\n\n'
s+=decl('g',f'Fin {N} → GeometryRow',[f'g{i}' for i in range(N)])+decl('perm',f'Fin {N} → Fin 8 → Fin 8',ps)+decl('lower',f'Fin {N} → Matrix (Fin 8) (Fin 8) ℚ',ls)+decl('upper',f'Fin {N} → Matrix (Fin 8) (Fin 8) ℚ',us)+decl('savedQ80',f'Fin {N} → Fin 10 → ℤ',qs80)+decl('savedQ96',f'Fin {N} → ℤ',qs96)
tail=re.sub(r'\bFin 4\b',f'Fin {N}',old[b:])
oldguard='(g r).jensenFloorQ96 = oldFloorQ96 (massOf (g r)) (meansOf (g r)) := by\n  fin_cases r <;> decide +kernel'
assert oldguard in tail
tail=tail.replace(oldguard,'(g r).jensenFloorQ96 = oldFloorQ96 (massOf (g r)) (meansOf (g r)) := by\n  refine ⟨fun i => all_physical (rowIds (rowIndex r) i), ?_⟩\n  fin_cases r <;> decide +kernel')
s+=tail
s=s.replace('Rows03To06',tag).replace('Direct00','Direct01')
s=s.replace('#print axioms row_data_checks',f'''/-- Exact original row identifiers and vertex order. -/
theorem row_index_binding (r : Fin {N}) :
    (g r).simplexId = (rowIndex r).val ∧
    ∀ i : Fin 9, (g r).vertexIds[i.val]! = (rowIds (rowIndex r) i).val := by
  fin_cases r <;> decide +kernel

#print axioms row_data_checks
#print axioms row_index_binding''')
n='P2OriginalSaving19Direct01'+tag
(P/'ImbalancedChen'/f'{n}.lean').write_text(s)
m=(P/'ImbalancedChen/P2OriginalSaving19Direct00Rows03To06Moments.lean').read_text().replace('Rows03To06',tag).replace('Direct00','Direct01')
m=re.sub(r'\bFin 4\b',f'Fin {N}',m)
a=m.index('def weights :');b=m.index('private theorem weightDen_ne')
m=m[:a]+decl('weights',f'Fin {N} → Fin 9 → ℕ',ws)+decl('weightDen',f'Fin {N} → ℕ',aa)+decl('deviations',f'Fin {N} → Fin 10 → Fin 9 → ℕ',zs)+decl('deviationDen',f'Fin {N} → Fin 10 → ℕ',ds)+m[b:]
(P/'ImbalancedChen'/f'{n}Moments.lean').write_text(m)
print('SOURCE_ROWS',ids,'Q96',qs96)

import numpy as np,itertools,collections,sys,io,json,zipfile,hashlib
z=zipfile.ZipFile(sys.argv[1])
def load(n,h):
 name=next(k for k in z.namelist() if k.endswith('/'+n)); b=z.read(name)
 assert hashlib.sha256(b).hexdigest()==h
 return b
d=load('sixth-prefix-expanded-cover-400.npz','6ff19eba0509943fe56b269cbf867681fdff34b150818267bcf8ab52227d134d')
with np.load(io.BytesIO(d),allow_pickle=False) as a:X=a['cells']
assert X.shape==(632104,11) and X.dtype==np.int64 and (X[:,0]==400).all()
assert (X[:,6]>=8).all() and (128*(X[:,1]+1)<=25*400).all()
pre=X[:,1:4]; pre,inverse=np.unique(pre,axis=0,return_inverse=True)
P=len(pre); assert P==11372,P
# H5(x,y,z,u,v,r) = x+y+z+u+3v. Worst u+3v per prefix uses upper endpoints.
worst=np.zeros(P,np.int64)
np.maximum.at(worst,inverse,X[:,4]+1+3*(X[:,5]+1))
v=pre[:,None,:]+np.array(list(itertools.product((0,1),repeat=3)),np.int64)[None,:,:]
C3=256*(v[:,:,0]+v[:,:,1]+3*v[:,:,2]); C5=256*(v.sum(axis=2)+worst[:,None])
masks=[0,1,3,5,6,7]; waves=[]
for b in masks:
 if b==0: waves.append(153*400-96*v[:,:,2])
 else:
  s=sum(v[:,:,i] for i in range(3) if b>>i&1)
  waves.append(np.minimum(128*400+128*s,228*400-384*s))
T=np.stack(waves,axis=1); m3=(T-C3[:,None,:]).min(axis=2)
chosen=np.argmax(m3,axis=1)
selected=T[np.arange(P),chosen]; cases=collections.Counter(masks[m] for m in chosen)
assert set(cases)<=set([1,3,5,6]),cases
A=128*400+128*v[:,:,0]
# Use A whenever A's whole-prefix H3/H5 margin dominates; no adaptive per-tuples choice.
# Stronger optional proof: if selected candidate is not pointwise above A,
# use Gamma>=A where appropriate. The stored chosen branch itself has both positive history margins.
assert (m3[np.arange(P),chosen]>0).all() and ((selected-C5).min(axis=1)>0).all()
print(f'G4 source rows={len(X)} distinct_prefixes={P} choices={dict(sorted(cases.items()))}')
print('G4 common prefix C3 minimum /102400', int(m3[np.arange(P),chosen].min()))
print('G4 common prefix C5 minimum /102400', int((selected-C5).min()))
print('G4 no W/7; coarse-prefix anchor same for every possible 4th and 5th continuation; no price calculations')

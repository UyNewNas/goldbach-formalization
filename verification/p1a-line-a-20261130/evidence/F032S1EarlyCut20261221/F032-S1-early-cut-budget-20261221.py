import hashlib,json,zipfile
from fractions import Fraction as F
import sys
z=zipfile.ZipFile(sys.argv[1])
def pinned(z,name,sha):
 b=z.read(name)
 assert hashlib.sha256(b).hexdigest()==sha,(name,hashlib.sha256(b).hexdigest())
 return json.loads(b)
j=pinned(z,'finite-data/finite-construction-data.json','c40e4fa7cac0560229b6bebff7ade3a0a8cf3d2d8f2cf706d53b6cb6b0d3841b')
g={r['index']:F(r['rational_lower']) for r in j['upper_saving_bounds']}
assert len(g)==22
U0plus=F(680932614173843,10**14)
K1=F(3380883,500000)
u=F(145007961227048312210593427530128000784681,11807308407697609823574244952794825721118720000)
credit=(1,2,3,4,5,6,7,9,11,12,15,16)
assert g[15]+g[16]==F(1297555928017000219960802,2**96)
left=K1-U0plus+sum(g[k] for k in credit)-2*u
assert left==F(88192878338596009027743974842241866356483470623,57652873084460985466671117933568484966400000000000000)>0
safe2=F(10051,1000000)
left2=left-(g[2]-safe2)
assert left2>F(8,10**7)
print('source_sha256=c40e4fa7cac0560229b6bebff7ade3a0a8cf3d2d8f2cf706d53b6cb6b0d3841b')
print('retained_ids=',','.join(map(str,credit)),sep='')
print('omitted_early_ids=8,10,13,14')
print('required_same_policy_early_gain_strictly_above=',U0plus+2*u-K1-g[15]-g[16],sep='')
print('exact_margin_after_two_reserves=',left,sep='')
print('exact_margin_if_same_policy_G2_only_10051_over_1e6=',left2,sep='')
print('positive_buffer_for_remaining_actual_limit_losses=yes')
print('gains_credited_needed_same_policy_not_gains_proved=yes')

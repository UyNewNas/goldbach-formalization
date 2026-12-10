# F086 V15 — penultimate order-statistic shell certificate for all Γ9–Γ21
Baseline 29085eae896d4b3bbe2a5e6aabf552a6df87d74e. Design only, no Lean compilation, no large box replay. Same 36 original actions, K=67619/10000, original Q80 target unchanged. Source literal band words P2EnhancedTwentyOneManuscriptWords.manuscriptBox, V5 original coarse mass, V13 actual reciprocal measure; actual tuple list P5OriginalActionMassBound.originalRepairedW2Bank (read this round). This is an independent directed saving against original V5 coarse masses, not validation of unavailable archived gains.

## 1. Exact one-dimensional reduction
For each occurrence 9..21, group adjacent identical bands in its original ordered word. Distinct groups have nonoverlapping interiors, automatic cross-group order; equal endpoints are null for harmonic limit. Let penultimate slot v be j-th (1-based) in a group of k slots in (l,h). All other groups have exact mass log(h_g/l_g)^r_g/r_g!. For this group the mass of v<=t, t in [l,h], is
 F(t)=sum_{i=j}^k log(t/l)^i log(h/t)^(k-i)/(i!(k-i)!).
Proof: exactly i ordered slots lie below t, k-i above; independent ordered reciprocal measure via symmetry, equality wall null. No extra factorial for marked counts; this is integration of original ordered slots. Partition only v into 32 equal rational intervals [t0,t1]. Exact shell mass F(t1)-F(t0), multiplied by other-group masses. This covers entire domain up to null walls, no excluded same-panel tuples.
Let Smax be sum of upper endpoints of all slots before restricting v. On shell v<=t1, the first j slots in its group are <=t1, hence S<=Smax-j*(h-t1)=S1. If 2-S1>=0, t_actual >= (2-S1)/t1 by alpha>=2; otherwise use envelope 1. g(s)=max(70893/125000,1/max(1,s)) nonincreasing. Triple coarse C=g((2-Smax)/h) (all actual triple numerator positive, else g=1 is still safe), also a valid bound. Use G=min(C,g((2-S1)/t1)) if nonnegative numerator, else C. For high-order coarse C=1. Then exact nonunit kernel upper g((alpha-S)/v)/v <= G/v. For triples coarse C/v, gain >=(C-G)/t1. For higher terms coarse 1/l, gain >=1/l-G/t0 >=0. The higher estimate includes possible saving from penultimate denominator, which is legitimate against V5 coarse bound; it is not asserted equal to the historical variable-kernel gain. For r=5,6 retain full unit estimates from V5 unchanged; no saving from unit count. Bad Gamma5 excluded. Multiply by exact shell mass and K/20. On all other terms no change. The 13 occurrences retain their actual multiplicities; no overlap issue across distinct original summands.
## 2. Directed arithmetic
Q=2^112 internal. log(hi/lo)=2 sum_{j=0}^{31} z^(2j+1)/(2j+1)+tail, z=(hi-lo)/(hi+lo) in [0,1). Lower sums floor each term, upper ceil each plus ceil(2 z^65/[65(1-z²)]). Integer intervals for nonnegative multiplication, powers and division by factorial, floor lower and ceil upper. Shell lower=max(0,F_lower(t1)-F_upper(t0)); never subtract two lower endpoints. Multiply lower mass and lower gain, floor each panel, sum; scale by exact K/20 and floor Q80 once per occurrence. Sum 13 Q80 floors for conservative action total. No floating point in arithmetic or branch selection. This is a concrete finite verification algorithm; correctness relies on elementary real log series and measure identity above. No external code trusted as theorem, eventual Lean verifier checks directed rational bounds.
## 3. Executed results
36 actual actions, 14976 one-dimensional panels (not high-dimensional boxes). All 36 action totals strictly positive. Minimum 1.0379544498369028e-7, maximum 0.002613295800468448, first action 0.000023734854602774242; decimals report only.
Per-occurrence Q80 floors (columns Γ9..Γ21), rows literal actual36 order:
```json
[["0","0","0","0","0","0","0","9279146399297109642","15044975746210593363","2556314443392499332","1764849844925795882","48273183503579441","118936763327549"],["277161760294126207631","0","0","0","0","0","0","16792855565969283072","18849372072412539910","952559967874503105","282986333589038482","6010439704123396","4942564342121"],["379715924028447923032","0","0","0","0","938860614100003821305","6714945701514920347","17953954492190115859","32171368656738281299","4314093526926393292","2016634483033102561","71607856714793827","155099479784276"],["481831406017222344470","0","0","0","0","2478082393492783438938","101507838271759980779","25044306953952813734","54850354178812096617","11453980497778553080","6193081178624592180","316266144997571184","1140740855287233"],["0","0","0","0","0","1386214606483769544173","0","12471524229005893018","30690768000888378490","10391568429594616087","10190672174354483827","389979391040238813","1912385066397485"],["410673167567309339021","0","0","0","0","1584527872061733263674","34100049367555396512","23785562312483009882","46331760363077905719","7699989179272326983","3786611982908613304","167960540022125556","478350577560205"],["0","0","0","0","0","927061947473984776442","0","13757966229014191900","29337714534069416882","7239538347977369107","5642088670072310084","204679214555042064","755725706162872"],["2921954758308080030","0","0","0","0","686054665998363433005","0","13921162039179891496","27727282176745195810","5820811326590469737","4180570061117502339","141297325458139784","447802833014973"],["429354988188817049820","0","0","0","0","926119283545221349504","154480387297575633","22710933393502109813","38329863171718344913","4579016865912686710","1949448936702312990","71633882962628369","146228411348900"],["92962717702068161","0","0","0","0","524445574310965028144","0","14127856094166029381","26138737791223839062","4648862507812697995","2992335176182221468","96518528340554594","261551743063497"],["523210557614506826230","0","0","0","0","397659260513469653878","0","21771048816881461166","30415068944915039807","2334172142758383872","834285322452979168","23430180123148426","30669589772980"],["89020461078335708","0","0","0","0","190448824237584155252","0","15151317039794630890","23582753800666151256","2831477692629328554","1437588907544631360","40956922157846118","77283067635554"],["911173264646366036","0","0","0","0","0","0","16440638325468440754","20814153197976895588","1566352844070892055","601513585194456018","14729088903024500","18057904132943"],["528520521339815267205","0","0","0","0","0","0","22796471285958352687","21513788000945605388","709672572171133088","160601350674684764","3141820244802476","1812268560718"],["85158163907500950","0","0","0","0","0","0","15608709289535610312","15766551659361000999","714002186222282413","218181685326337772","4056942600135962","3003790275381"],["456263482348003711991","0","0","0","0","0","0","20495800542375209549","14731582587378999019","278740805004482748","51154770062347885","698227784518450","227781754855"],["89020461078335708","0","0","0","0","0","0","15430441606355995574","11359501763877976740","256999733864786025","57809710870286513","741122300016072","278347294965"],["1816663216577175724","0","0","0","0","0","0","15929685421055155647","9398025006455649720","132295782160679073","23346802843897133","241521270521145","57410173325"],["92982778968035827","0","0","0","0","0","0","15034932529469257797","6843628867115125498","55543800098313630","7823770751145297","58208239340868","7940438384"],["678763181345203278609","0","0","0","0","0","0","21068635776204824365","611987511936224920","16516137107807","120819535553","60646863","28"],["92982778968035827","0","0","0","0","0","0","14590272995029899999","2378415573034590759","2319561361704450","115465972273153","295753122518","4906116"],["0","0","0","0","0","0","0","13102994792502433805","758930318205772106","93245560271461","1769093193131","1538114035","3300"],["0","0","0","0","0","0","0","11175516436894270553","204136336536779058","2397559605163","1499808341882","3980528","0"],["0","0","0","0","0","0","0","10435493048190207460","568894635890747769","59786296958681","40184660425618","882700364","1695"],["0","0","0","0","0","0","0","8649181218802472122","463787147203844365","39633204312450","67539984877437","530288103","922"],["0","0","0","0","0","0","0","7111412008126972575","391470594995721369","339940013883762","69931638968227","383229797","635"],["0","0","0","0","0","0","0","6231627608644291195","349313432560644090","1431226671153358","68587414367438","277601078","430"],["0","0","0","0","0","0","0","5393901683619057679","104622141527081445","293443833796401","2661940358776","781940","0"],["0","0","0","0","0","0","0","4288847005969240997","249039261199794001","2214409928963149","58823130719843","137294831","187"],["0","0","0","0","0","0","0","2844590318966642489","168059296527051133","2044839233918458","44923275096381","63458498","74"],["0","0","0","0","0","0","0","1721073558868682418","103085046043678808","1508916817937054","30226248417687","26607957","26"],["0","0","0","0","0","0","0","1654404642568702219","34099836215745334","184794113477389","1239789102422","99977","0"],["0","0","0","0","0","0","0","1102642174553250041","66118679077334124","1075466184845935","20367170737901","11707965","10"],["0","0","0","0","0","0","0","608566438132453454","36991294909397437","660130727838598","12053224902068","4545239","3"],["0","0","0","0","0","0","0","269394244634846123","16400103780351229","312813771612174","6081932323800","1226581","0"],["0","0","0","0","0","0","0","118165522195569670","7169880193585893","142724377622737","2866632074020","320614","0"]]
```
Totals Q80:
```json
["28693678554092905209","314045549616240037717","1381819297945049135798","3159280767476786678215","1450351031093719551893","2111073451724939540856","983244690195379269351","740768191488595727174","1423269794600545406652","572543108678135502302","976247854204697265527","233582016344522714692","40348578364164207894","573704198182078406326","32396662930743143789","491821459508391024497","27194514676694691597","27300257807773251767","22034969962581657301","700443821270361618145","17064106670124532822","13862020126899787838","11379656670802977184","11004487655921041587","9113075539725795399","7503292475158776365","6582440855568057589","5498819930921076241","4540159500366013008","3014739378066167033","1825697748005323950","1688690512687127341","1169856686997875976","646229916999136799","286113244120359907","125480993399172934"]
```
## 4. Reproducible exact checker (JS BigInt; design reference only)
Input rows = original action rational strings [s,s0,phi1,phi2,phi3]; no external numeric files.
```javascript

function gcd(a,b){while(b){[a,b]=[b,a%b]}return a<0n?-a:a}
function R(n,d=1n){if(d<0n){n=-n;d=-d}let g=gcd(n,d);return[n/g,d/g]}
const add=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>add(a,[-b[0],b[1]]),mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]),div=(a,b)=>R(a[0]*b[1],a[1]*b[0]),cmp=(a,b)=>a[0]*b[1]-b[0]*a[1],max=(a,b)=>cmp(a,b)>=0n?a:b;
const parse=s=>{let [a,b]=s.split("/").map(BigInt);return R(a,b||1n)};
const Q=2n**112n, Q80=2n**80n, one=R(1n), two=R(2n), cap=R(70893n,125000n), K20=R(67619n,200000n);
const ceil=(a,b)=>(a+b-1n)/b, floorR=(r,q)=>r[0]*q/r[1], ceilR=(r,q)=>ceil(r[0]*q,r[1]);
const fact=k=>{let f=1n;for(let i=2;i<=k;i++)f*=BigInt(i);return f};
const times=(a,b)=>[a[0]*b[0]/Q,ceil(a[1]*b[1],Q)];
const plus=(a,b)=>[a[0]+b[0],a[1]+b[1]];
function power(a,n){let v=[Q,Q];for(let k=0;k<n;k++)v=times(v,a);return v}
function divide(a,n){return[a[0]/n,ceil(a[1],n)]}
const g=t=>max(cap,div(one,max(one,t)));
const words=[[[1,3,3]],[[1,2,2],[2,4,1]],[[1,2,1],[2,3,2]],[[0,1,2],[3,4,1]],[[0,1,1],[1,2,1],[2,4,1]],[[0,1,1],[2,4,2]],[[1,2,1],[2,3,1],[3,4,1]],[[2,3,4]],[[2,3,3],[3,4,1]],[[2,3,2],[3,4,2]],[[1,2,1],[3,4,3]],[[2,3,1],[3,4,4]],[[3,4,6]]];
function run(rows,panels=32){
const records=[];
for(const params of rows){
 const edges=[...params.slice(1).map(s=>div(one,parse(s))),div(one,parse(params[0]))];
 const cache=new Map();
 function log(lo,hi){const q=div(hi,lo);if(cmp(q,one)<0n)throw Error("negative log");
 const key=q.join("/");if(cache.has(key))return cache.get(key);
 if(cmp(q,one)===0n)return[0n,0n];
 const z=div(sub(q,one),add(q,one));let [n,d]=z;let pl=n,pd=d,L=0n,H=0n;
 for(let j=0;j<32;j++){let den=pd*BigInt(2*j+1),num=2n*pl*Q;L+=num/den;H+=ceil(num,den);pl*=n*n;pd*=d*d}
 // 2 z^65/[65(1-z^2)]
 H+=ceil(2n*pl*Q*d*d,pd*65n*(d*d-n*n));
 const v=[L,H];cache.set(key,v);return v;
 }
 const results=[];
 for(let row=0;row<words.length;row++){
  const groups=words[row];let r=groups.reduce((n,g)=>n+g[2],0),pos=r-2,gi=0,offset=0;
  while(pos>=offset+groups[gi][2]){offset+=groups[gi][2];gi++}
  const [ai,bi,k]=groups[gi],j=pos-offset+1,l=edges[ai],h=edges[bi];
  let sumMax=R(0n);for(const [a,b,k] of groups)sumMax=add(sumMax,mul(R(BigInt(k)),edges[b]));
  const C=row<7?g(div(sub(two,sumMax),h)):one;
  let other=[Q,Q];
  for(let gidx=0;gidx<groups.length;gidx++)if(gidx!==gi){let[a,b,k]=groups[gidx];other=times(other,divide(power(log(edges[a],edges[b]),k),fact(k)))}
  function cdf(t){const L=log(l,t),H=log(t,h);let res=[0n,0n];for(let z=j;z<=k;z++)res=plus(res,divide(times(power(L,z),power(H,k-z)),fact(z)*fact(k-z)));return res}
  let accum=0n,prev=cdf(l),prevT=l;
  for(let n=1;n<=panels;n++){
   const t=add(l,mul(sub(h,l),R(BigInt(n),BigInt(panels))));const now=cdf(t);
   // shell mass lower, all earlier slots in penultimate group <=t
   const shell=now[0]>prev[1]?now[0]-prev[1]:0n;
   const S=sub(sumMax,mul(R(BigInt(j)),sub(h,t)));
   const numerator=sub(two,S);
   const upper=cmp(numerator,R(0n))>=0n?g(div(numerator,t)):one;
   const G=cmp(upper,C)<=0n?upper:C; // coarse bound also always valid
   const saving=row<7?div(sub(C,G),t):sub(div(one,l),div(G,prevT));
   if(saving[0]<0n)throw Error("negative saving");
   const mass=times([shell,shell],other)[0];
   accum+=mass*floorR(saving,Q)/Q;
   prev=now;prevT=t;
  }
  results.push((accum*K20[0]*Q80/(K20[1]*Q)).toString());
 }
 records.push(results);
}
return records;
}

const rows=[["11/5","227/50","353/100","29/10","61/25"],["11/5","24/5","353/100","29/10","47/20"],["21/10","24/5","353/100","29/10","117/50"],["101/50","9707/2000","89/25","14663/5000","11667/5000"],["51/25","46871/10000","18297/5000","28913/10000","11909/5000"],["103/50","24/5","7119/2000","2931/1000","4679/2000"],["52/25","1863/400","181/50","7253/2500","23819/10000"],["21/10","46399/10000","18099/5000","1451/500","23813/10000"],["21/10","47873/10000","89/25","14623/5000","23379/10000"],["53/25","46681/10000","35999/10000","29037/10000","2977/1250"],["107/50","119/25","17897/5000","1822/625","23317/10000"],["54/25","46397/10000","179/50","29109/10000","2977/1250"],["11/5","23199/5000","89/25","14597/5000","4763/2000"],["11/5","47323/10000","17799/5000","7297/2500","4659/2000"],["56/25","45799/10000","89/25","1457/500","2977/1250"],["56/25","2911/625","17899/5000","233/80","5843/2500"],["57/25","45393/10000","179/50","3641/1250","2977/1250"],["23/10","5599/1250","179/50","729/250","11907/5000"],["58/25","5573/1250","18/5","29101/10000","2977/1250"],["58/25","45569/10000","18099/5000","29057/10000","11619/5000"],["59/25","2209/500","18/5","2907/1000","2977/1250"],["12/5","42999/10000","18/5","29131/10000","24077/10000"],["61/25","20797/5000","181/50","29193/10000","3053/1250"],["61/25","8319/2000","18/5","7289/2500","24471/10000"],["62/25","4079/1000","179/50","29231/10000","12433/5000"],["5/2","203/50","7119/2000","5837/2000","25063/10000"],["63/25","40587/10000","177/50","2921/1000","1263/500"],["64/25","191/50","17699/5000","5873/2000","25619/10000"],["64/25","20297/5000","34999/10000","14601/5000","12827/5000"],["13/5","81/20","17293/5000","5843/2000","1628/625"],["66/25","40501/10000","33999/10000","29213/10000","13221/5000"],["67/25","179/50","86/25","29529/10000","13407/5000"],["67/25","10127/2500","84/25","14649/5000","26837/10000"],["68/25","81/20","33/10","29343/10000","1702/625"],["69/25","81/20","163/50","29343/10000","13813/5000"],["14/5","81/20","161/50","5883/2000","28021/10000"]];
const records=run(rows,32);
```
## 5. Remaining atomic tasks
OS01 actual original word -> unique group/rank/penultimate dictionary; OS02 ordered measure -> F(t) formula; OS03 exact difference and other-group product -> shell mass; OS04 order and upper endpoint -> S1; OS05 positive numerator guard -> g upper; OS06 coarse triple and high-order difference -> directed saving lower; OS07 log series and tail -> exact intervals; OS08 signed shell subtraction and monotone nonnegative products -> integer certificate; OS09 actual36 execution -> listed lower integers; OS10 compare to actual required saved per-action gains or prove same final H248 by target-driven causal DAG (OPEN); OS11 use actual positive U and real ordinary count to license action base (OPEN); OS12 integrate frozen n48 (OPEN).
No original archive gain values read, so no sufficiency claim. Do not add this independent estimate to previous unknown or V14 overlapping savings. No alteration of H248 or B48. No new Lean declarations or acceptance receipts. F086 DESIGN_OPEN / construction LOCKED. Shared real F041/F043/F023/F037 still open.
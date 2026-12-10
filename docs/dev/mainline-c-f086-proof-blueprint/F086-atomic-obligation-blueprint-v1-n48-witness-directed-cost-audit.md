# F086 v1 · D13–D16 原始 n48 witness 定位与有向数值证明叶（设计）
基线 19bd3c28d7b4eccb3e0f409f74954c21fbd1caa8；接续已有编号，不替换 L/G/D/F/P/E/A/R 主表。只做设计，不提交 Lean，不编译，不改变 F086 目标。以下 D13.Wxx/D14.Wxx/D16.Wxx 为展开候选，非新增公式或已冻结原子数量。

## 1. 原始输入定位（不是 witness 验收）
冻结稿 b09e5791235ea2249ebc100db9d728251b276efa:
- verification/data/sharp-248-four-min-48.json blob 4df82c2505be54b6d198c0608eecb678a186eb14：n48，Q=2^80，K=67619/10000，omega mesh 4096，U10=249900，U11=940800，cost=408427750921032759710349/604462909807314587353088。
- verification/data/independent-sharp-248-four-min48-replay-20261008.json blob ec504df4ee1557ecc89df5ee68308aa70ecb800c：历史独立逐行 floor 回放，1190700 行，112-bit，omega mesh 8192，非 Lean 验收。
- proof-library/source/sharp-248-four-min48-independent-review-20261008.tex blob 222f3f6beb76446a880496db43cb1258fa3ace53：同格 simplex 与 1/z moment、16 顶点、saving 方向。
- Release v2026.10.10 实际资产 https://github.com/UyNewNas/chen-imbalanced-semiprimes/releases/download/v2026.10.10/chen-numerical-evidence-20261010.zip，323605374 bytes；GitHub API digest sha256:8f1bdf63e1aa972256b2422f824f3d177617b31bf41b6a2b8cf29b0562647ad1。历史 manifest 记载 witness 43434341 bytes、generator 10726 bytes；本轮未下载/解压/核验。
- witness SHA256 4a7e02a9179da1016a69472ee1f439dc3caf9d06bd45f9e4d1a7e22162c0900d；stream SHA256 16e119b67306906b7b0d033c7df5c6e739238c22aa2742a21c196d98870ebf17；generator SHA256 83c5922badeafa1b3ddf5a35f95be07f4969a0db01e49d85bc0fdc663deb900a。
- H248 expected file expanded-w2-midpoint-table248-v1.json SHA256 a91c371b8c69398619ebee8b17598c163fbf8b6267fa0470ed6930e2097a98ed。原数值表字节相同也不证明 actual E09/E10 soundness。
状态从 source location unknown 修正为 RELEASE_LOCATED / BYTES_UNVERIFIED；D13.2 尚 BLOCKED，不能 READY。

## 2. 原 witness 验收链
每行一个预期输出；输入为完整定义/声明仍待绑定，不能伪造 Lean type。工程检查与数学定理分离。
| ID | 输入 | 单一输出/操作 | 成功停止条件 |
|---|---|---|---|
| D13.W01 | API asset URL,size,digest | 取得 archive bytes | 长度匹配 |
| D13.W02 | W01,expected archive digest | SHA256(bytes)=expected | 实际字节散列回执 |
| D13.W03 | W02,ZIP directory | 唯一 witness member path | 无重复 basename 或歧义 |
| D13.W04 | W03,expected witness size | member length=43434341 | 实测 |
| D13.W05 | W03,expected witness digest | member SHA256=expected | 实测 |
| D13.W06 | W02,manifest,expected generator digest | generator identity | actual bytes/hash |
| D13.W07 | W02,manifest,H248 digest | table identity | actual bytes/hash |
| D13.W08 | W05,W06,actual parser schema | lossless decode row stream | exact row-field types; schema not yet read |
| D13.W09 | W08,actual canonical encoding | canonical stream hash | expected digest; no inferred encoding |
| D13.W10 | W08,source policy | method IDs to actual branch mapping | generator and Lean selector checked, not guessed |
| D13.W11 | W08 | all rows parse with nonnegative saved floor and exact rational quantities | independent parser checks; no float conversion |
| D13.W12 | W08,grid endpoints from W06 | witness index bijection to canonical weak tuples | membership and uniqueness + cardinal equality, expand below |
| D13.W13 | W07,E09 | actual H lookup bound | exact semantic theorem, not hash |
| D13.W14 | W06,omega data,actual omega definition | omega enclosure provider | mathematical proof, not generator execution |

## 3. Geometry & cost candidate leaf families
a=417/5000,h=19/125,d=59/250,n=48,K=67619/10000,C=70893/125000, Q=2^80. C must be bound to the original uniform omega upper (verify actual supplier; cannot assume). Define low/high subdivisions from generator after W06; do not equate original n48 with Lean Grid 48 or n1023.
| ID | Direct inputs | Single mathematical output / derivation |
|---|---|---|
| D14.W01 | a<h<d,n>0, actual low grid | each low cell lower<upper |
| D14.W02 | W01, low grid formula | adjacent endpoints equal |
| D14.W03 | W02, first/last endpoints | every t in (a,h) assigned unique half-open low cell |
| D14.W04 | h<d,n>0, actual high grid | each high cell lower<upper |
| D14.W05 | W04, high grid formula | adjacent endpoints equal |
| D14.W06 | W05, first/last endpoints | every t in (h,d) assigned unique half-open high cell |
| D14.W07 | W03, x>y>z>w | low indices weakly decreasing (monotonic index map) |
| D14.W08 | W06,W03, D11 coordinates | high x index and weakly decreasing low triple |
| D14.W09 | weak tuple i1<=...<=ik in Fin n | strict tuple j_r=i_r+r in Fin(n+k-1); 0-index r |
| D14.W10 | strict j, bound, rank r | i_r=j_r-r is nonnegative and weakly increasing |
| D14.W11 | W09,W10 | inverse bijection, substitution |
| D14.W12 | W11,k=4,n=48 | U10 tuple count=choose 51 4=249900 |
| D14.W13 | W11,k=3,n=48 | U11 tuple count=48*choose 50 3=940800 |
| D14.W14 | D13.W08 parser indices,W12/W13 | each witness tuple belongs to correct family |
| D14.W15 | D13.W08,canonical rank function from generator | witness indices injective (strictly increasing rank or explicit uniqueness) |
| D14.W16 | W14,W15, equal cardinalities | witness rows exhaust family (finite injection onto) |
| D14.W17 | positive endpoints, log change of variable | dt/t=du on [log l,log u]; need exact measure substitution theorem |
| D14.W18 | W17,m equal-coordinate block | product log measure invariant under permutations |
| D14.W19 | W18,diagonal null, permutation chamber partition | log(u/l)^m/m! ordinary block mass; expand exact measure premises |
| D14.W20 | W17,z=l exp(t) | 1/z=exp(-t)/l |
| D14.W21 | W19, fixed z coordinate, r slots above | slice volume (A-t)^r/r! (A=log(u/l)) |
| D14.W22 | W19, fixed z coordinate, s slots below | slice volume t^s/s! |
| D14.W23 | W20–22, Fubini/Tonelli, positive domain | z block moment = integral exp(-t)(A-t)^r t^s /(l*r!*s!) over [0,A] |
| D14.W24 | W19,W23, disjoint ordered blocks | full row log mass and moment via product factorization (separate assertions per product) |
| D14.W25 | W01/W04, a>0 | xyzw>0 on closed row |
| D14.W26 | S<=d+3h, exact constants | 1-S>0 since d+3h=173/250<1 |
| D14.W27 | S<=d+3h, z<=h, z>0 | (1-S)/z >= (1-d-3h)/h=77/38>2 |
| D14.W28 | actual whole-box residual L>0 certificate | reciprocal sign valid; do not infer from W26 for arbitrary lambda |
| D14.W29 | W28, affine support gate per actual branch | gate at all 16 corners implies all cell points (convex-combination lemma per gate; nonaffine gates need own proof) |
| D14.W30 | W28,actual L/w endpoint enclosure | H lookup range enclosed; derive ratio monotonicity or directed interval, not assume |
| D14.W31 | W30,D13.W13, actual closed table interval | m_H <= H248(max(2,L/w)) on whole cell |
| D14.W32 | W31,W28 | ordinary kernel <=4(1-m_H)/L by denominator positivity |
| D14.W33 | W32,strict rectangle, nonnegative 1-m_H | separate convexity in each coordinate: second derivative 2/L^3 for 1/L; successive chords |
| D14.W34 | W33,actual log-weighted coordinate moments | integrate multilinear chord upper; weights nonnegative, endpoints, each moment separately bound |
| D14.W35 | W32,tied cell,L>=Lmin>0,1-m_H>=0 | ordinary tied constant majorant 4(1-m_H)/Lmin times W19 mass |
| D14.W36 | W27,D13.W14,argument interval | omega<=omegaUpper on row |
| D14.W37 | W36,K>=0,z>0 | switched kernel<=K*omegaUpper/z |
| D14.W38 | W37,W23/W24 | switched row integral<=K*omegaUpper*momentUpper, all factors nonnegative |
| D14.W39 | W29,W34/W35 or W38, actual method ID | chosen bound T_B^+ >= integral of admissible min (min<=chosen) |
| D14.W40 | W23/W24,K,C>=0 | reference lower R_B^- <= integral KC/z |
| D14.W41 | actual uniform upper omega<=C, admissible switch | integral of min <= reference R_B |
| D14.W42 | W39,W40 | R_B - integral min >= R_B^- - T_B^+ by subtraction |
| D14.W43 | W41,W42 | R_B - integral min >= max(0,R_B^- - T_B^+) |
| D14.W44 | W43, actual saved q_B/Q <= max(...) | integral min <= R_B - q_B/Q |
| D14.W45 | W16, measure partition, boundary null, integrability | finite additivity of integral min across rows; continuous boundary only, not arithmetic boundary payment |
| D14.W46 | W44,W45 | integral min <= sum reference - sum q_B/Q |
| D14.W47 | D13.W08,D13.W11, actual integer total | sum q_B/Q = 5008990161747276788863/75557863725914323419136 (check, not trust JSON) |
| D14.W48 | actual original uniform baseline certificate | sum reference <= C0upper (must use exact original endpoint) |
| D14.W49 | W46–48 | bound <= C0upper - saved total |
| D14.W50 | W49,exact rational baseline identity | <= original B10,11; source endpoint plus ring/linarith |
No factorial division of an asymmetric nonconstant kernel. No sum of overlapping savings. W29 gates, W17–24 measure primitives, W33–34 integration and W36 interval proof remain expansion containers until theorem inputs located. Others only Q1-stop after exact type and all premises pinned. D14.W50 not yet proved.

## 4. D16 connection, no circularity
D16.W01: exact actual Lean grid parameters and policy from G/D actual consumer; source SHA and type, no arbitrary mapping.
D16.W02: common refinement partitions original witness cell and current actual grid cell; each coordinate intersection interval, tied order retained. Need exhaustive disjointness and arithmetic cutoff treatment separately.
D16.W03: for each intersection, original chosen branch valid only if real selected/full support survives; if it fails, cannot assert old bound. Need same policy or directed proof of current min <= original chosen bound.
D16.W04: use D14.W50 to bound actual integrated min only after D16.W03, integrability, same K/H and domains. Exact direction required.
D16.W05: R01.1–5 consumes actual count->integral inequality, D16.W04, nonnegative H_N and independently paid ordinary/Fallback AP errors. H248 numerical validity never implies actual count soundness E10.
D16.W06: original mask-specific priority/ownership and two independent errors are separate from S1 empty-mask; no promotion to full F086 from base n48 bound alone.

## 5. Status
Q1/Q2: these are finer candidate assertions, not claimed final atomic count. Missing: original archive bytes, actual generator and stream parser, exact Lean types/proof DAG, numeric baseline identity, actual H248 physical action soundness, signed PP and Fallback AP, common parameter and mask transfers. No change to earlier F/P/E/A unresolved nodes. NOT FROZEN / NOT READY. No compilation or Lean code modifications. Next design focus exact witness schema and W29/W34/W36 suppliers, without rerunning accepted modules.

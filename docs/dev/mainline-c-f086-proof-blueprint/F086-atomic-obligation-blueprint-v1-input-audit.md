# F086 blueprint v1 · 第二层原子候选与输入身份审计

基线 b2331b116855725c793ee9629915610f014ef544，主表 F086-atomic-obligation-blueprint-v1.md。本文只补设计，不提交 Lean 或编译。以下每行是单个接口/断言/验收测试候选；复杂算法递归、多个误差项或未定位声明仍需继续展开。所有行 Q2 均须用 exact declaration type 和实际 proof-value DAG 核查；本轮不宣称全部通过。已有证明不因本表拆解而重新实现。

## 1. 实际数值证书身份（D13–D16）

根记录：冻结论文 verification/data/sharp-248-four-min-48.json，blob 4df82c2505be54b6d198c0608eecb678a186eb14。n=48, K=67619/10000, omega_mesh=4096, rounding Q=2^80；U10 249900 行（ordinary 105655），U11full 940800 行（ordinary 67796）。合计1190700。精确 savedU1011=408427750921032759710349/604462909807314587353088。独立记录 independent-sharp-248-four-min48-replay-20261008.json blob ec504df4ee1557ecc89df5ee68308aa70ecb800c。历史 PASS 不是本轮重验。
原 witness 名 sharp-248-four-min-48.witness.json，SHA256 4a7e02a9179da1016a69472ee1f439dc3caf9d06bd45f9e4d1a7e22162c0900d，stream SHA256 16e119b67306906b7b0d033c7df5c6e739238c22aa2742a21c196d98870ebf17。冻结 Git tree 未找到完整 witness 文件；脚本及完整 witness 的可访问归档仍需定位。
H248 表 expanded-w2-midpoint-table248-v1.json 的原记录 SHA256 a91c371b8c69398619ebee8b17598c163fbf8b6267fa0470ed6930e2097a98ed。原 Python 脚本 certify_sharp_248_four_min.py SHA256 83c5922badeafa1b3ddf5a35f95be07f4969a0db01e49d85bc0fdc663deb900a。原 record 的其他 binding hashes 一并保留。
关键不匹配：现 Lean uniform Grid n=Fin4→Fin(n+1)，原证书按两个域分别分 bins 并覆盖 tied simplices。chosenTag 以 enhanced H248 corner kernel 选择，已验收 native density 是 ordinary F/Suzuki。n 数字和 tag 相同不足以证明证书绑定。

|ID|唯一输出/验收断言|已定位直接输入；待核部分|
|---|---|---|
|D13.1|根有理端点与 savedU1011 精确相等|上述 root JSON、CoefficientArithmetic；已核记录值|
|D13.2|实际 witness 字节哈希等于记录|witness 路径、原 stream；文件未定位|
|D13.3|独立复核输入与原 witness 一致|独立 JSON、实际脚本/数据哈希；后两者待查|
|D13.4|原证书两域与 G03 域一致|原 n48 bins、端点、tied mass、Lean domain10/originalDomain；逐 endpoint 核|
|D13.5|原证书与实际 fixed grid 的覆盖有向比较|G04 owner、qLogPrimeMeshLo/Hi、D13.4；尚无该比较|
|D13.6|实际 H248 table 值相等|table hash、Lean H248 lookup；实际内容待查|
|D13.7|每个 method 对应的 branch 合法|witness method dictionary、wholeBoxEligibleTest、W branch、selected subset；不得猜 method ID|
|D13.8|实际物理核不超过每行证书核|G09、eta、D13.5–7、ordinary vs enhanced；关键缺口|
|D14.1|普通核全域上界|D11,F09,D13.5；新数值筛查需要实际同参数积分；尚未计算|
|D14.2|普通核上界满足 saved endpoint 或已证 S1 可用余量|D14.1,L03；严格有向比较，不能从诊断浮点推出|
|D16.1|每 row 互斥归属|D13.2,D13.4；完整 row family|
|D16.2|每 row 的有向 log mass|D16.1；tied simplex/ordered measure；单 enclosure|
|D16.3|每 row 的有向 switched 核|K0,ω, actual (1−S)/z≥2, D16.1；单 enclosure|
|D16.4|每 row 的有向 ordinary 核|D13.6–8, D16.1；单 enclosure|
|D16.5|每 row 选定合法上界|D16.3 或 D16.4；不是二者相加|
|D16.6|全行有限求和端点|D16.2,D16.5, 原 rounding Q；保留 negative cost 方向|
|D16.7|真实 checker soundness|确切输入格式、enclosure theorem、覆盖证明；未绑定|
|D16.8|真实 certificate PASS proof|D16.7、D13.2、实际评价/证书证据；Python-only 仍为 Lean 显式条件|
|D16.9|priority 增量只用一次|four-min-priority40000-independent-20261009.json blob 555cf36633aa52a34cd75a08d0ae9c1b86eadfd1；40000 parents,516779 children；global-selected... blob 34c8bb0facc3e24597c09d6b2e410e63c344ef5e；S1 可否省略由 L03 判定|

## 2. 系数编译与边界（P03–P09）

来源 paper/source/modules/distribution-coefficient-completion-20261010.txt blob 7f5b9685455440149976c28afef10c102305589f，§3–7；distribution-prime-product-completion-20261010.txt blob 5e59d2881181b29446e5786584d6442e7a96fe04，§2–4。每一实际 atom 的数学语义与原 signed coefficient 必须固定，不能为了分解修改物理 rho。

|ID|唯一输出/验收断言|已定位直接输入；待核部分|
|---|---|---|
|P03.1|q=b*e*d 的唯一分解|P02；jointSigma；small/rough disjoint；正性和 squarefree|
|P03.2|原 rho 的实际 signed weight 等式|P03.1；commonSmallWeight、signedSlotCoefficient、retained support、parity|
|P04.1|canonical rough word product=d|P03.1；primeFactorsList；unit word empty|
|P04.2|strict order 与 rough 槽区间|P04.1；primeFactors/retained_rough_iff_divisor_upper；w≤p<Z|
|P04.3|固定 rankBound|P04.2；omega>0、d≤N^cap；floor bound；rank0 保留|
|P05.1|每槽唯一 half-open label|P04.2；共同字母表、不跨指定槽/residual|
|P05.2|实际 total gate iff|P05.1；总指数和 gate；原 physical/aux cap|
|P05.3|实际 cube gate iff|P05.1；每槽 cube wall|
|P05.4|实际 order gate iff|P05.1；严格 order wall；tie ownership|
|P06.1|inner≤indicator≤outer|P05.2–4；rough cover；已有候选超时|
|P06.2|非零差只在真实 face/wall|P06.1；faceReserve/wallReserve；已有候选超时|
|P06.3|实际 smooth atom 乘积身份|P05.1,P06.1；native_atom_separated；非零支撑|
|P07.1|墙/面主项质量有界且趋小|P06.2；实际 prime box 质量、非平凡 affine walls、正下端|
|P07.2|墙 progression 项实际误差界|P06.2,P07.1；合法 positive majorant 或 exact gluing，原 rho；未闭合，禁止循环调用所求 PP|
|P07.3|墙 primitive-coprime mean 实际误差界|P06.2,P07.1；同一 |rho|/φ、实际 coprime mass；未闭合|
|P07.4|墙两项误差可付款|P07.2–3,L05；若目标 O(log^-A) 则 shrinking width 与 derivative/频率预算必须有证；固定宽度只能证明可调小 reserve|
|P08.1|局部 tent 下界 v0≤selected sum|G07,G08；qscale、alpha_src、theta、ell_aux、ζ|
|P08.2|局部 tent 第一上界|P08.1；原三线 cap，alpha_src 依赖|
|P08.3|局部 tent 第二上界|P08.1；中间线不可因 alpha=1 特例删除|
|P08.4|C≥1 selected greedy 初始容量|P08.1–3；A=Ux^-ζ,D,B=x^b,C=D/(AB)≥1|
|P08.5|C≥1 每槽递归容量不变量|P08.4；selected complement squares；slot≤remaining capacities product 的平方条件|
|P08.6|C<1 two-factor greedy|P08.1–3；full squares；1<D/A<B；third=1|
|P08.7|W 初始化合法|G08,P08.1–3；first two slots、three capacities|
|P08.8|W first failure 转组合法|P08.7；p≤p3≤x^(u0−v0)，full square；remaining greedy|
|P08.9|全 atom 固定 partition|P08.5–8；ordered upper endpoints；实际 slot≤endpoint|
|P08.10|第一端点 monomial|P08.9；A²B2B3² bound|
|P08.11|第二端点 monomial|P08.9；N^θAB1B2⁵B3² bound|
|P08.12|第三端点 monomial|P08.9；A^(1+2θ)B1B2^(5−2θ)B3^(2+2θ) bound|
|P08.13|beta attach 后第一损失|P08.10；e≤N^ell_beta；factor e²|
|P08.14|beta attach 后第二损失|P08.11；factor e²|
|P08.15|beta attach 后第三损失|P08.12；factor e^(2+2θ)|
|P08.16|actual U 下 Q1<Ux^-σ|P08.9；A=Ux^-ζ、mesh/endpoints/local scale|
|P08.17|actual U 下第一 strict monomial|P08.13；U 替换损失及 dyadic support|
|P08.18|actual U 下第二 strict monomial|P08.14；N/x scale 及余量|
|P08.19|actual U 下第三 strict monomial|P08.15；positive exponents、scale/mesh |
|P09.1|raw label convolution 组合恒等式|P05.1；m_I、ν_p(n)；factorial formula|
|P09.2|每 group γ_j 一有界|P09.1；M_j；非平方自由整数也需成立|
|P09.3|原 signed tensor 恒等式|P09.1–2；M_res 或 M_all、原标记重数、scalar；空 group δ_1|
|P09.4|beta attach 仍一有界|P03.1,P09.2；beta≤1；small/rough unique split|
|P09.5|global collision 的 N/q 项|P09.3–4；q≤N^Θ,p≥N^ω；square-divisible sum|
|P09.6|global collision 的 +1 项|P09.5；支持数；包含 m=N，不用 τ(0)|
|P09.7|global collision 的 N/φ(q) 项|P09.5；totient/divisor mean|
|P09.8|固定 restoring scalar ℓ1|P09.3；固定 finite atoms/labels/rank；不能把 log chart count 混入 constant|

## 3. 实际 PP 编译（P10–P16）

来源 distribution-prime-product-completion-20261010.txt §1–10。两个真实消费者必须分别输出，不把普通 rank1 HB 证明当成 fallback rank≤11 估计。

|ID|唯一输出/验收断言|已定位直接输入；待核部分|
|---|---|---|
|P10.1|ordinary actual weight 身份|P01,P03；primePrefix/trim、same w,B,E；原 jointAP 对应有限 signedError，HBCount 是计数不等式而非该估计|
|P10.2|fallback actual rankWeight 身份|F01–F04；零标签、rough cofactor、marked positions、k≤11；每 rank 实际几何域|
|P10.3|真实 sharp coupled domain 接入|P10.1–2,P07；smooth W 或合法 exact splitting；算术 filters 单列；未闭合|
|P11.1|smooth trim progression 付款|P10.3；C∞ trim，small products <2N^(1−κ0)，divisor bound|
|P11.2|smooth trim coprime mean 付款|P11.1；同 rho、totient mean|
|P11.3|proper power reciprocal mass bound|P10.3；original slot ≥cN^a*、Λ/log|
|P11.4|proper power progression 付款|P11.3；非零 product−N divisor bound|
|P11.5|proper power isolated product=N 付款|P11.3；modulus support cap<1；不使用 τ(0)|
|P11.6|proper power primitive mean 付款|P11.3；Σ|rho|/φ(q)|
|P12.1|一维 smooth dyadic identity|χ、ψ=χ(t)−χ(2t)，half-open owner|
|P12.2|finite product chart identity|P12.1；每 original slot 的 support、finite index|
|P12.3|chart rough window lower bound|P12.2；X=∏R_i、Xplus=2^kX、Zchart=f(2^(6k*+2)Xplus)|
|P12.4|chart rough window upper bound|P12.3；actual scale x；Zchart≤x^(2/loglog³x)|
|P12.5|original primes>Zchart|P12.3；p≥cN^a*|
|P12.6|order-three HB identity|Z_HB=(2R)^(1/3)，μ_Z；Λ*(δ−1*μ_Z)^3=0 below2R；3 terms，最多6变量|
|P12.7|rough projector factorization|P12.5–6；P^-(product)>Z iff factors；unit|
|P12.8|group lower endpoint product≥R_i/128|P12.2,P12.6；retained smooth support|
|P12.9|complete x lower bound|P12.8；complete trim；cN^(1−κ0)|
|P12.10|complete x upper bound|P12.8；product O(N)，fixed max rank|
|P12.11|moving residue lower gate|P12.10；c0x≤N|
|P12.12|moving residue upper gate|P12.9；κ0<κ/[4(1+κ)]，N≤x^(1+κ)|
|P13.1|actual mixed Euler derivative budget|P10.3,P12.2；profile width、smooth cutoffs；固定 order|
|P13.2|separable Mellin/Fourier identity|P13.1；transform inversion；单 α 获得 twist|
|P13.3|integrable transform norm|P13.1–2；实际 polylog norm|
|P13.4|frequency tail progression 付款|P13.3；divisor moments，Cauchy，非零 product−N|
|P13.5|frequency tail isolated term 付款|P13.3；m=N 独立|
|P13.6|frequency tail coprime mean 付款|P13.3；totient means|
|P14.1|存在 medium individual slot 的角色选择|P12.8；x^(2ζ)≤U≤x^(1/3+ζ/2)|
|P14.2|medium complement divisor bound|P14.1；固定 HB order、rank、log factors|
|P14.3|no-medium μ 小|P12.6；own cube-root upper；无 medium|
|P14.4|no-medium 每 original group 至少一 long|P12.8,P14.3；ζ<a*/100|
|P14.5|no-medium 全局至多二 long|P12.10；complete product|
|P14.6|one-long short product≤x^(20ζ)|P14.4–5；rank1；实际支持|
|P14.7|two-long short product≤x^(40ζ)|P14.4–5；rank1/2；实际支持|
|P14.8|实际 low-rank support<half|P02/F05；适用 branch 的原 cap，beta/scale 余量；四指定槽不能直接当低秩|
|P15.1|actual medium 应用|P08.16–19,P09.4,P13.2,P14.1–2,A06,A14；完整 MediumAdmissible|
|P15.2|actual BV 应用|P14.8,A07；实际系数、exact coprime mean|
|P15.3|actual one-long 应用|P14.6,A15,A18；roughness/weights/size|
|P15.4|actual two-long 应用|P14.7,A16,A18；两个 zero axes|
|P16.1|固定 scalar 的 signed 重组|P09.8,P15.1–4；原 signed coefficient identity|
|P16.2|finite chart log loss 付款|P16.1,P13.3–6,P11.1–6；先固定损失再选 A|
|P16.3|ordinary actual jointAP/HB sum bound|P16.2,P07.4,P10.1,D01；same epsilon,w,B|
|P16.4|fallback actual signedAP bound|P16.2,P07.4,P10.2,F05；same Q,rho，各 rank|
 
## 4. 共享解析输入及精确版本（A，非新增 C 施工）

冻结文献源：final-classical-input-correspondence-20261010.txt blob df2070a5114dc1d8727a9c5853947a2e03659ccc；distribution-medium-completion-20261010.txt blob 19f9672bc9b6d455045213c5e23e10433a9569d2，§10；direct-brun-long-branches-root-20261010.txt blob 4f8417a4121d9b72679d2aa9ba699595dec090f0。以下是外部 theorem identity，不是已验证 Lean 供应。A/B 共享核验必须提供真实 declaration type、所有假设和编译/内核回执。

- X01 classical unrough Möbius SW（Maynard I arXiv:2006.06572v2 Definition 1, (6.1) 后 examples），小模、primitive class、任意短区间；rough/aux/twist 是稿内推导。
- X02 primitive multiplicative large sieve；X03 ordinary divisor means；X04 primitive Shiu 固定 polynomial interval/modulus range。稿内 shifted/nonprimitive extension、mixed shifted moment 不属黑盒。
- X05 Fourier/Poisson；X06 complete Kloosterman Weil；X07 Maynard I Lemma 13.2 rough cross-coprime partition。
- X08 normalized Kuznetsov，level z, cusps infinity/1, trivial character, arithmetic s=1；X09 Drappeau Lemma 4.3 cusp conversion，Prop.4.7 regular cumulative bounds，T≥1,length≥1/2，sqrt(n)rho normalization；X10 Pascadi arXiv:2404.04239v3 Lemma D transforms, Lemma H regular formulation。
- X11 ABL arXiv:2005.13915v1 Lemma 3.1 normalized oldform identity，仅 (a,z)=1；X12 Lemma 3.2 oldform quadratic forms，continuous theta=0；X13 Young arXiv:1710.03624v2 Prop.8.2 formal Plancherel；X14 Kim–Sarnak θ=7/32；X15 Pascadi A fixed-level arbitrary complex n sequence；X16 Pascadi J one common interval/phase, X≪max(M,Z²/M)，partial interval extension 是稿内 finite Fourier argument。
- X17 below-half BV 的精确源版本及实际 low-rank weighted interface 待核；不能用通用 BV 代替 >half。
- X18 统一 roughCount/Buchstab theorem（历史 F08 调用 roughCount_uniform_buchstab, u0=2）；需要真实 Lean 供应与参数匹配。
- X19 PNT / reciprocal prime-box / actual Rosser–Suzuki limit / dimension-one presieve：已存在部分验证对象，分别追真实声明及公理。原增强 H248 不是 X19 黑盒。

共享内部 medium proof 最小下钻索引（原 §3–8）：
M01 preliminary lengths (7)；M02 smooth-part Rankin tail (8)；M03 Lambda_d(w) exact definition；M04 uniform divisor bound；M05 Y≤N x^-δ；M06 YRcal≤x^(1−δ)；M07 beta truncation nonzero shifts；M08 beta mean truncation；M09 exact v=a term；M10 nonprimitive shifted progression (10)；M11 mixed shifted moment；M12 exact-product deletion before Cauchy；M13 S2 common rough factor payment；M14 S2 restore single zero；M15 S3 large coefficients；M16 (r,s)>1；M17 (n1,n2)>1；M18 (s,ell)>1；M19 close pairs；M20 restore S3 single zero only；M21 Gram identity (11)；M22 S1 error；M23 S2 zero mode ratio；M24 S3 CRT identity (12)；M25 positive Gram variance (13)；M26 imprimitive character conductor decomposition；M27 large conductor variance；M28 small conductor SW variance；M29 divisor-weighted variance (14)；M30 Gram bound (15)；M31 Cauchy (16)；M32 E1 inverse phases (17)；M33 j=0 count；M34 nonzero gcd sums；M35 E1 square bound (18)；M36 each three bracket margins (19)；M37 E1 fixed-d then harmonic sum (20)；M38 exact reciprocity (21)；M39 retained five-coordinate loss (22)；M40 cross-coprime classes；M41 independent Lambda expansion/polarization；M42 positive Cauchy reciprocal kernel；M43 zero difference cost；M44 actual B_nu diagonal collisions；M45 actual unequal collisions and gcd divisor sum (23)；M46 zero Poisson mode；M47 global nonzero m cutoff；M48 common interval and phase separation；M49 ABL transformed coefficient independent of height；M50 regular norm/transform shell sums；M51 exceptional A/J with common partial interval；M52 continuous quadratic form；M53 spectral return (24)；M54 polynomial (25)；M55 scale substitution and actual B_nu sum (26)；M56 nu divisor power sum；M57 each D0/D1/D2 power saving；M58 retained phase budget (27)；M59 E2 sum (28)；M60 local signed theorem assembly.
M01–60 仍需按原等式、真实 Lean 声明及直接依赖补齐 Q2；M36/M41/M50 等显然还可拆。此处不虚称已经穷尽所有共享内部数学叶。每个 M 输出后复核 manuscript proposition 的全部量词。C 只消费接口 A14，不重复建谱理论。

共享 direct Brun 的必要细项：B01 upper/lower pointwise polynomials；B02 support y=x^o(1)；B03 Bernoulli deleted-prime density gap；B04 log^-A tail；B05 smooth progression mean；B06 exact coprime mean；B07 one-long divisor expansion；B08 one-long gap majorant；B09 one-long power bound；B10 two-long double periodization；B11 first zero axis；B12 second zero axis；B13 Weil nonzero frequencies；B14 Ramanujan nonzero frequencies；B15 divisor frequency sums；B16 two-long divisor expansion；B17 two-rough sandwich without lower positivity；B18 gap exact mean cross terms；B19 congruence gap comparison；B20 two-long final power/log budget；B21 sharp individual strip majorants；B22 strip derivative vs width main-term budget。B01–22 同样按原 §1–6 继续补 exact input，不误用于 arbitrary sharp coupled domain。

## 5. 修正参数顺序与停止线
原 coefficient appendix §7 的确切顺序：finite query graph、proper-wall/tail tolerance、cap policy 与 reserve；固定 ζ（小于 reserve,a*/100），σ=ζ/2000；common beta support ell_beta=nu0*eta、omega=nu0*eta²（实际历史接口把第二参数称 epsilon，勿混淆）；fixed rank J>theta*/omega+2、fine tau、divisor/moment orders；κ≤min(σ/200,1/(2Kmom))、κ0<κ/[4(1+κ)] 并满足 support reserve；selectable analytic epsilons 与 log accuracy；最终 N。蓝图 v1 的 L04/L05 是参数冻结与预算检查，不授权反转实际量词。
若保留历史终端 δ/4，每个预算必须证明正确。如果使用已验收 HBCount 代替 NativeReduction，需单独确立实际 jointAP/HB 表达式及 scale comparator；不能把存在的不同 beta 见证相拼。原稿使用增强 H248；若普通 S1 数值预算不足，优先恢复 E 支真实 21 项/有限 H248 递归，而不是继续制造普通核包装。
目前原子化完成条件尚未满足：缺完整 witness、n48 与实际 Grid 的绑定、真实 A/B 同系数输入、共享谱内部逐声明闭包、P07/P10 真实边界/算术 filter 许可，以及 canonical provider 审计。先补这些输入清单、再开始依赖它们的施工。未新增 proof 或 compiler task。

# F086 v1 — E09 真实 H248 原始动作与因果递推设计
基线 f68d23e11c5a6f637c33f3ac3b7916787c386097。接续 E09.1–9，保留旧编号。只设计；在全部剩余节点的数学推导、输入和验收路径冻结之前，不施工、不编译。本文件的子编号是设计断言候选，不是完成节点数。

## 0. 锁定输入
原稿 proof-library/source/own-chen-table-insertion-chain-20261009.tex (blob 560d2a05d752f0b03e09a18c2028e6bb1c0c18db), §2–3，第二 seed 证明 second-seed-certified-finite-feedback.tex (31cc22e9f70458b9ed6cc646e4c8ffcfd2a44b44)，冻结论文仓库 b09e5791235ea2249ebc100db9d728251b276efa。
表 verification/data/expanded-w2-midpoint-table248-v1.json (b5df1fe8c616b26204892f6f646f33cf79603d1b) 实读：initial_generations=184, additional_generations=64, total=248, K_W2=67619/10000, K_W1_retained=67633/10000, Q80=2^80, grid=201 knots, H/h=各200 entries, history=64 entries, new_W2_action_count=33。不是从 expanded bank 从零运行248次。历史 lineage 24→56→120→184→248；各阶段原 bank 和 K、初始数组必须分别绑定。
供应者源码（同基线）：
- P2TableActionSoundness (1a3fa5327aea1fb5336b80c00a8ed62eac4c5c97), 普通 rounded_log_cell_sound、rounded_buchstab_upper/lower_sound、rounded_w1_feedback_cell_sound；实际函数为 wuImprovementLimit，非稿内 enhanced family。
- P2SimultaneousTableIteration (163fd1d888b628dcacfbcb73e2e08adce688aa2b), Sound、read_sound、evaluate_sound、simultaneousStep_sound、iterateFrom_sound；Action 只有普通上下和 upperTransport。zero seed 永远零。
- P2OriginalW1CandidateIntegerABI、P2OriginalW2CandidateIntegerABI 有整数 ABI，无真实动作许可。
- P5OriginalActualTableFeedback (878a5e64f4a25e4074584ed8292503b666c61f44)，actualW1Feedback_eq_atom_sum、actualW2Feedback_eq、W2_pair_integral_finite_fubini，针对最终 H248 数据，不自动适用于所有旧代表。
- P2EnhancedSeedActualFeedbackAssembly (d142915b0d16e2de2fae7677ebdfad4a95bef0dd)，actualFeedback_eq_mul_lambda，实际七项模型。
- P2OriginalPositiveSeedLicense：原 Wu seed 1/5000 不是稿内 2327/100000。
- 历史内核记录 batch15/P2SimultaneousTableIteration-AFTER_KERNEL.json: source 15109 B，olean SHA256 c927578fe678afb347503edadf1bf1431ab4c700453d5ff28a8f403950ba3c47；当前 blob 长度同为15109，但仍需 hash/closure match 才可复用。
- batch3/P2TableActionSoundness-AFTER_KERNEL.json: source 18801 B；当前 19086 B，不能直接认定当前对象匹配。只追溯匹配对象，不重复已验收版本。

## 1. S：实际状态及比较（原稿 §2、§3）
记 Qlevel=N^nu，T=旧标记 exponent 之和，L=nu-T>0，alpha=(1-T)/L≥2；chi 为真实 stable ceiling；P 为原始加权标记 prime boxes。Theta=4 li(N) sum sigma(b) C(bN)/(phi(b) log(Qlevel/b))。H 的语义是平均 upper count≤(A(s)-H+o(1))Theta，h 的语义是平均 lower count≥(a(s)+h-o(1))Theta。不是 fixed b 的点态结果。以下数学类型用稿内对象表示，Lean exact type 尚待绑定。
| ID | 直接输入 | 输出、逐步推导 |
|---|---|---|
| E09.S01 | P,原 cap margin,nu,T,chi | 真实状态包含 L>0、alpha≥2、全/selected square、cutoff≤chi；列出真实 selector 字段并绑定 G/E02 |
| E09.S02 | 旧状态、追加 exponent t=L u | T'=T+Lu，L'=L(1-u)，展开定义 |
| E09.S03 | S02,L>0,0<u<1 | L'>0 |
| E09.S04 | S02,alpha≥2 | alpha'=(alpha-u)/(1-u)≥2，因为 alpha-u-2(1-u)=alpha-2+u≥0 |
| E09.S05 | u≤1/s, L/s≤chi | Lu≤chi，乘 L≥0 |
| E09.S06 | u<1/2,L>0 | 2Lu<L；加 T 得新 full square T+2Lu<nu |
| E09.S07 | S05,S06,旧 selected tests | 追加未选 prime 的新 selected-remaining square；须展开原 slot index，不用 selected product size 替代 |
| E09.S08 | 新 cutoff≤Lu, Lu≤chi | cutoff≤旧 ceiling 且≤新 ceiling Lu；future-third ceiling 保留 |
| E09.S09 | S01–08,prime marks,原 sigma | child family 仍为同 Qlevel 的合法标记族，证明具体 selector inclusion；不得改 beta |
| E09.S10 | 原归一化、PNT、phi/local factor、fixed margin | Θ_child/Θ_parent 的单素数极限权重 du/[u(1-u)]；实际等式/统一误差从 P、A、G 调用，非直接假定 |
| E09.S11 | S10,两素数标记、residual L(1-u-v) | 双素数权重 du dv/[uv(1-u-v)]，必须保留真实 marked multiplicity |
| E09.S12 | 1≤s≤v≤3,实际 v cutoff 可用 | positive count at s ≤ count at v，因 L/v≤L/s，rough cutoff 单调；A(s)=A(v)=1 |
| E09.S13 | s≤v 且 A(s),A(v)一般值 | transport defect H(v)+A(s)-A(v)，方向由 A(s)-newH=A(v)-H(v)；不得只移 H(v) |
| E09.S14 | 逐动作有限集合、原 strict inequalities | 存在统一 positive margin；对每个固定有限树先固定参数再选 precision/beta,N |
| E09.S15 | P07–P16,同 beta,低 rank/高 rank 对应 atom | actual signed ordinary residual error=o(Theta)；这是解析缺口容器，不能作为新增公理或 READY |
| E09.S16 | 原 positive product theorem,F05/F12,A 实际 K | actual switched upper count；与 S15 独立，不把 switched 当 ordinary feedback |

## 2. B：普通 Buchstab 双侧实际许可
| ID | 输入 | 单一输出与推导 |
|---|---|---|
| E09.B01 | s∈[2,5],w∈[s-1,5] | w≥1；u=1/(w+1)>0且≤1/s |
| E09.B02 | B01 | 2u≤1，w>1 时严格；w=1 的 equality 需要 buffered limit，非任意删除 |
| E09.B03 | B01,S02 | L'=Lw/(w+1)，由 1-u=w/(w+1) |
| E09.B04 | B03,cutoff=Lu | L'/cutoff=w |
| E09.B05 | B01,S04 | alpha'=alpha+(alpha-1)/w≥2 |
| E09.B06 | u=1/(w+1),du=-dw/(w+1)^2 | du/[u(1-u)]=-dw/w |
| E09.B07 | B01–06,S07–11,S15 | 实际 lower parent 使用 upper child 的积分 ∫_(s-1)^5 H(w)/w；保留 w∈[1,2) |
| E09.B08 | 同上、旧 h 只在[2,5]许可 | 实际 upper parent 使用 lower child 积分 ∫_max(2,s-1)^5 h(w)/w |
| E09.B09 | 原 argument-six ordinary baseline、非负 defect | 丢弃正 baseline tail 合法；核对真实 signed count 展开、而非 Wu 变量代换 |
| E09.B10 | B07–09,同一实际 family | 普通两侧动作输出物理 defect；各侧分开验收 |
| E09.B11 | tableGrid i=1+i/50,i≥50 | s=grid(i+1)；grid(i-49)=s-1 |
| E09.B12 | B11,grid50=2,grid 单调 | grid(max(50,i-49))=max(2,s-1) |
| E09.B13 | B10–12,旧闭格下界,log mass lower | suffix 每项 floor≤旧 defect 积分，通过 N 子族 |
B07/B08/B09/B10 尚需按原 Buchstab count identity、每个误差项拆，不能以已有 Wu cross 定理直接完成实际家族许可。

## 3. W1：70 个动作 (i:Fin7,j:Fin10)
原稿 §3：12/5≤s≤3,16/5≤s0≤5；child u∈[1/s0,1/s]；K_W1=67633/10000，不用最终 K_W2。
| ID | 输入 | 单一输出与推导 |
|---|---|---|
| E09.W1.01 | 原 W1Domain/W1Anchor、原 action tuples | s,s0 及 70 行一一身份；不推断整数 index 与 s 等价 |
| E09.W1.02 | s≥12/5,u≤1/s | 2u≤5/6<1 |
| E09.W1.03 | u≥1/s0 | child cutoff L/s0≤Lu |
| E09.W1.04 | S02,cutoff L/s0 | child argument s0(1-u)，不 clamp 成2 |
| E09.W1.05 | S04–09,W1.02–04 | 真实 same-Q singleton child；每个 gate 独立验收 |
| E09.W1.06 | child argument<2 | lower defect=0，非负选项，不调用下侧域外定理 |
| E09.W1.07 | W1.04,change variable t=s0(1-u) | 正核 du/[u(1-u)] 与 s0/(t(s0-t))dt（反向区间）；检查旧 feedback weights 已含 1/2 |
| E09.W1.08 | S10,S15,真实原 signed decomposition | lower singleton contribution 正 feedback 的实际 count inequality |
| E09.W1.09 | S16,原 switched triple、K_W1 | switched cost upper，原 K/8 归一化；逐 rank/单位/误差需下钻 |
| E09.W1.10 | 原 base 数据、W1.09、ordinary baseline | 保存 base/Q≤真实 signed ordinary-minus-switch base；原 6.81→6.7633 的 log recalibration floor 另证 |
| E09.W1.11 | W1.08,W1.10,旧 upper anchor H(s0) | actual W1 candidate = base+H(s0)+1/2∫h(s0(1-u))du/[u(1-u)] 作为物理下界 |
| E09.W1.12 | W1.11,目标 cell 右端≤s≤3 | S12 正计数比较，动作可写入该 cell |
W1.08–11 仍是实际算术缺口容器。已有 ABI candidate_error 只证舍入，非 W1.11。

## 4. W2：36 个动作，3旧+33新增
a0=1/s0, a1=1/phi1,a2=1/phi2,a3=1/phi3,b=1/s；2<s<3，s<phi3<phi2<phi1<s0≤5；原银行 P5OriginalActionMassBound.originalRepairedW2Bank（必须逐记录核对原 JSON）。
| ID | 输入 | 单一输出与推导 |
|---|---|---|
| E09.W2.01 | 原36参数表 | 0<a0<a1<a2<a3<b<1/2，取倒数 |
| E09.W2.02 | 原参数 a3+2a1<1 | D6 上 v+2u<a3+2a1<1 |
| E09.W2.03 | 原参数 3a1<1 | D7 上 v+2u<3a1<1 |
| E09.W2.04 | 原参数 a2+2a1<1 | D8 上 v+2u<a2+2a1<1 |
| E09.W2.05 | D5+ 定义 | v+2u<1；D5- 不调用普通 H |
| E09.W2.06 | W2.01、四域 v<a3 或 v<a2/a1 | 2v<1 |
| E09.W2.07 | W2.02–06,L>0 | new full squares T+2Lv<nu, T+Lv+2Lu<nu；分别用两个不等式 |
| E09.W2.08 | u<v, v+2u<1 | 1-u-v>u>0 |
| E09.W2.09 | L'=L(1-u-v) | L'>0，乘 L |
| E09.W2.10 | alpha≥2,W2.08 | alpha'=(alpha-u-v)/(1-u-v)≥2，因为差分子 alpha-2+u+v≥0 |
| E09.W2.11 | D5+/D6 cutoff La0, u≥a0 | cutoff≤Lu≤Lv≤L/s≤chi |
| E09.W2.12 | D7/D8 cutoff Lu | cutoff 等于新最小 prime；后续 child 用严格小于的素数，结构相等不得丢 |
| E09.W2.13 | W2.11,定义 L' | rho5,6=s0(1-u-v) |
| E09.W2.14 | W2.12,定义 L' | rho7,8=(1-u-v)/u |
| E09.W2.15 | W2.08,a0≤u,v | 1<rho5,6≤s0-2 |
| E09.W2.16 | W2.08,a0≤u≤v | 1<rho7,8≤1/a0-2=s0-2 |
| E09.W2.17 | W2.07–16,旧 selected slots | 追加两 prime 后实际 selected tests 逐项保持，依序先 v 后 u；调用 S07 需证明非交换标记身份 |
| E09.W2.18 | singleton u∈(a0,b)/(a0,a2)/(a0,a3) | u<b<1/2, cutoff La0≤Lu；same-Q 用 S02–09 |
| E09.W2.19 | s0(1-b)>2,s0-1≤4,W2.18 | singleton rho=s0(1-u)∈(2,4] |
| E09.W2.20 | 真实 gamma1 same-Q unchanged | 4H(s0)+H(phi1) 的实际乘数；原重复标记不能合并错 |
| E09.W2.21 | W2.18–19,S10,S15 | gamma2–4 三个实际 lower child 付款，每个窗口实例、signed PP |
| E09.W2.22 | W2.07–17,S11,S15 | gamma5+,6,7,8 四个实际 upper child 付款，每个窗口实例 |
| E09.W2.23 | D5=D5+ ⊔ D5-,真实 count | D5- ordinary cost removed exactly once；不在 feedback 中出现 |
| E09.W2.24 | D5-,S16 | positive replacement cost upper；实际 variable kernel 与原单位付款 |
| E09.W2.25 | gamma9–21, F07/F08/S16 | nonunit upper cost；保持实际 alpha，不将其置为2；需要逐 gamma/rank 拆 |
| E09.W2.26 | gamma20/21,真实 unit carriers | unit cost upper；不可用连续零测墙替代算术付款 |
| E09.W2.27 | W2.23–26,原 ordinary baseline | exact real base lower；K=67619/10000，variable kernel saving 是 cost replacement 非新增 feedback |
| E09.W2.28 | W2.20–22,27 | candidate = base+[4H(s0)+H(phi1)+3 singleton integrals+4 pair integrals]/5；实际原21项符号恒等式与误差各自证明 |
| E09.W2.29 | W2.28,target right endpoint≤s<3 | S12，合法写入目标 H cell |
W2.20–29 中实际 signed/cost 付款与 F/P/E03–08 共用；不从 E09 数值 Sound 反向证明它们，不把 fixed seed 参数的 theorem 全称化成36动作。

## 5. J：原正 seed
原稿 second-seed-certified-finite-feedback：S=11/5，K=681/100，J0=1/50；不是 W1 K 或 W2 K。
| ID | 输入 | 单一输出 |
|---|---|---|
| E09.J01 | 原初始 1/50 实际许可 | admitted short-support H_J；源 theorem exact-type/closure 未核 |
| E09.J02 | J≥0,1≤w≤S, cutoff comparison | H_J(w)=J，域外为0 |
| E09.J03 | w∈[2,1+S],B07,J02 | h_J(w)=J log(S/(w-1)) 下界 |
| E09.J04 | v∈[w-1,S],B03 | child seed cutoff Lv/[S(v+1)]≤L/(v+1)，由 v≤S |
| E09.J05 | J02–04,s0=227/50 | 两 unchanged upper anchors s0,phi1>S，因此该模型点值为0 |
| E09.J06 | 实际 singleton profile s0(1-u)≤1+S | u≥67/227；原三窗口交集 |
| E09.J07 | pair fixed profile≤S | u+v≥117/227；D5+,D6 |
| E09.J08 | pair moving profile≤S | v≥1-(16/5)u；D7,D8 |
| E09.J09 | J05–08,七项 kernel identity | actualFeedback(J)=J lambda；已有 P2EnhancedSeedActualFeedbackAssembly.actualFeedback_eq_mul_lambda |
| E09.J10 | 原 4096 Darboux、Q80 log 证书 | lambda/50≥3152244426576931077198/2^80；每段实际 lower weight 尚待 exact supplier |
| E09.J11 | J10 | lambda>13/100（整数交叉乘） |
| E09.J12 | 原 omega seed 证书及实际 base | J2^omega≥24479824718463837928127/2^80>20249/10^6；数值和算术许可分开 |
| E09.J13 | J≥0,J09,J11,J12,原 actual W2 | J_next=20249/10^6+(13/100)J 是新 uniform seed；先导出 h_J 后再写入 |
| E09.J14 | J0,J13 | J1=22849/10^6 |
| E09.J15 | J1,J13 | J2=2321937/10^8 |
| E09.J16 | J2,J13 | J3=232675181/10^10 |
| E09.J17 | J3,J13 | J4=23273777353/10^12 |
| E09.J18 | J17 | J4>2327/100000，差 3777353/10^12 |
| E09.J19 | J18,S12,旧 comparison cutoff condition | seed on first60 upper cells, zero elsewhere; floor(Q80*2327/100000)≤真实 defect；lower zero only on admitted range |
J01/J10/J12/J13 未闭合，不能用 1/5000 Wu seed 或原 seed 数字直接替换。

## 6. N/T：整数证书与有限归纳
| ID | 输入 | 单一输出 |
|---|---|---|
| E09.N01 | 原 bank bytes/hash、解析器 | 每阶段原始 action identity；W1 70、W2 3+33，不混入不同 K |
| E09.N02 | 原 grid、lookup 规则 | each point read maps to exact cell or adjacent min at knots；不得用最终 H248 回读旧代表 |
| E09.N03 | 旧 cell sound,非负数值 v,w | floor(v*w/Q)/Q≤(v/Q)(w/Q)；roundedProduct_le，已有通用源码 |
| E09.N04 | actual kernel positive、旧 profile atom | coefficient floor/Q≤真实 atom mass；singleton log / pair outward integral 两族逐原证明拆 |
| E09.N05 | N03,N04,旧 cell bound | 单项 rounded product ≤ actual weighted feedback integral |
| E09.N06 | N05,原 finite atom partition | sum of products≤actual term，重复 label 保留；实际 knot atom 另证 |
| E09.N07 | W1.10,N06,旧 anchor | W1 ABI scaled candidate≤real W1 RHS；1/2 是否预乘权重必须从 bytes 确认 |
| E09.N08 | W2.27,N06,旧 point masses | total/Q≤actual weighted numerator；negativeRows 是正 feedback 的 lower-side 数组，不改变符号 |
| E09.N09 | N08,Q>0 | floor(total/5)/Q≤(total/Q)/5；W2 ABI quotient_error |
| E09.N10 | N09,W2.27 | scaled W2 candidate≤real W2 RHS |
| E09.N11 | N07,W1.11 或 N10,W2.28 | scaled candidate≤actual physical H at target；分别验收 |
| E09.T01 | J19 | actual initial table Sound；非零初值 |
| E09.T02 | old Sound, B13,N11 | 单个动作输出 Sound；不得读取 current |
| E09.T03 | old/current/candidate Sound at same cell | max current candidate≤real defect |
| E09.T04 | action not targeting cell | 该 cell 不变 |
| E09.T05 | T02–04 | list induction，原阶段 bank 全部动作从固定 old 读；需 exact ABI equality |
| E09.T06 | T05,J19 | stage induction 24→56→120→184→248；阶段 bank/base/K 各自身份 |
| E09.T07 | T06,原 stage history arrays/stream | 实际迭代输出等于或逐格支配原 saved 400 integers；逐阶段比较，不能直接采用控制数组 |
| E09.T08 | T07,原右端点比较/closed cell 规则 | 实际 H248 lookup≤real physical defect on full closed interval；保留两边 knot/min |
| E09.T09 | T08,E10,G/D实际 consumer | F086 ordinary 核 4(1-H248(max(2,L/w)))/L 为真实上界，因 H248≤real gain；A(s)=1 范围需实际证明 |

## 7. 设计冻结门
本轮不宣称以上所有行已不可拆。尤其 S10/11/15/16、B07–10、W1.08–11、W2.20–28、J01/10/12/13、N04/06/07/08、T06/07/08 是待下钻容器。下一步以真实 theorem declaration/value DAG、完整参数类型、原稿行号、source SHA、历史对象匹配、编译与公理来源，逐行冻结。对源外输入只登记已存在原稿所引定理及条件；不得用新的 axiom、sorry、admit、native_decide、unsafe。不能把尚未证明的 actual-family license 当作叶输入。没有 exact type、全部直接输入和传递输入、单步推导及确定验收信号，不允许 READY。当前 NOT FROZEN / NOT READY。后续完成设计才准启动施工。

# F031 原子级证明义务蓝图（设计审查版，禁止施工）

参考 F041/F043 ce77bc20d0ac102a4514afce41e5e0f6e5939538。冻结稿 b09e5791235ea2249ebc100db9d728251b276efa；历史 finite endpoint source parent 1ecde459cc9010d9805af755cd9dac0f14b52e56。独立设计分支 codex/f031-atomic-blueprint-20261210，不修改原证明分支。机器可读 [JSON](./F031_ATOMIC_PROOF_BLUEPRINT_20261210.json)。44 个设计节点、85 条依赖边；不是原子实例总数，不是完成比例。所有 construction_ready=false。

## 核心结论

F031: U0=4/Theta+I1+I3,c+I3,t。原四项可读上端点分母10^14，分子 668896321070235,76020940667,11960259849166,12313775；合计 680932614173843/10^14=6.80932614173843。精确端点另见 P2OriginalCertificateBudget.baseUpper。禁止把 G1–G22 或 F035 两个 reserve 算进 F031；F033 完整尾域是共享供应者。

12月9日已有严格/kernel 条件消费者；真正剩余切集不是重新积分，而是同一 rows 的四个前提：
```lean
hSource : rows.map Row.rect = (fixedRows.drop 18).map toRect
hGeometry : ∀ row ∈ rows, GeometryOK row
hNumeric : ∀ row ∈ rows, NumericOK row
hSum : (rows.map Row.upper).sum = originalRemainderUpper
```
其中 originalRemainderUpper=144428569432343675334761，originalMixedUpper=144431295236735014372135。prefix18 端点 2725804391339037374。source map 实际 DFS 首18与原 trial2 顺序不同，已核对 11308 个唯一索引、剩余11290行上界和一致、候选 piece_count 合计91161。这个数据核对不是证明。不能把 91161 当已核实的实际 piece 实例数。

## 停止规则

1. 每一叶必须问是否还可以拆成独立必要事实；一次实际定理调用可为原子，不为每条 tactic 造新定理。
2. 对每实例列出 exact Lean type、量词、所有值及来源、隐式 typeclass、实际输入声明、输出、具体推导与验收。仅有 schema 不代表实例输入已全列。
3. 未找到 proof recipe 或尚未枚举实际输入的标 FRONTIER/DESIGN_BLOCKED；不得把设计困难交给施工。D03/D04/N02 是当前未过的设计门，非可施工节点。
4. 已验收通用定理仅引用；历史 conditional consumer 不等于 premise 已证；Python 只生成数据。禁止扩大到 G3/F032/F037 或其他 F 公式施工。
5. 只有 ATOMIC_REVIEW_PASS + INPUTS_COMPLETE + READY 才允许施工。若某行失败，先返回设计层定位该具体原子，不得默认放宽预算或换积分。
6. 所有 finite inequalities 需 kernel checked proof，禁止 native_decide/new axiom/sorry/admit/unsafe。已有 cache tool 复用，不重复编译已有验收对象。

## 输入合同索引

- **L**：冻结稿 b09e5791235ea2249ebc100db9d728251b276efa numerical-appendix.tex 196–299；short/docs/FORMULA_LOCK_1106.md；F013 Theta=299/500, rho=19/96, mu=25/128, delta=1/100；F033 完整尾域；U0 原四项，不含 G 或两个 u。
- **D**：/workspace/f031-slava-fallback-20261206/primitive-2d-screen-20261206/trial2.json SHA256 32ea962dc334a34f639bdcaeb3d8e2a74ca5099beb58eb340328ab62e7160edf；leaves[i]=[X0,X1,Y0,Y1,U_Q80,piece_count]；DEN=805306368000,Q=2^80；整数/有理数；Python 数据不是证明。
- **T**：/workspace/f031-concrete-partition-20261208.ucf4n151/SOURCE_MAP.json SHA256 a3e0840b052055a7514cb3f6b959f8e21976f00f389069114145e5c1dcb1335d；依 chunk_details 原顺序展平 source_row_ids_dfs；11308 唯一行，前18=[0,1,2,3,4,5,7,8,9,6,10,11,17,13,53,14,54,15]；原 partition fixedRows，toRect z0=z1=0；不可用 trial2 原顺序代替 DFS。
- **P**：原 certify_compact_2d.py:59–185；冻结 certify_extended_prefix.py SHA256 1b77aa5deb90e0f39e06c776847a7e9fff27e23d584036955741b015ca05ad29，certify_conservative_chen.py SHA256 67b9429667e18786058e0fe58676fbe09d556868468f1281166cac2b55f8604e；Primitive(n=16384, end=12*n)，分支 chord、max_hull、zcore 切分；每行恢复完整 ZPiece（stop, plane(a,b,c,d), witness），不能从存储 piece_count 推断其值。Python 允许生成候选但不作为可信供应。
- **G**：P2OriginalCompactPrimitive2DLeaf.lean:19–65；Rect(x0,x1,y0,y1,z0,z1), ZPiece(stop,plane,witness), withZ, zmax=min(y1,(Theta-x0-y0)/3), zcore=min(y0,(Theta-x1-y1)/3,zmax), diag=(x0=y0 ∧ x1=y1), core=(stop≤zcore)；leafGuard、chain、innerTotal、boxCharge；logGuard=(0<logWidth.lo ∧ lo≤hi)。
- **C**：P2OriginalCompactPrimitive2DCap.lean:145–168；Witness=.tent s/.base/.above；check=decide(p.b≤1 ∧ p.c≤1 ∧ upper R p≤Theta ∧ sourceGate R p w)；upper 为仿射每系数按符号取端点；tent s: x1≤mu 且 upper(p-rise s)≤0 且 upper(p-fall s)≤0；base: x1≤mu 且 upper(p-basePlane)≤0；above: mu≤x0 且 upper(p-fall .x)≤0；对角 above 须 b=c。tent 枚举严格使用 Lean Tent 构造子，禁止默认 Python 的 y 分支合法。
- **N**：P2OriginalCompactPrimitive2DCore/FringeOuter/Outer/LogMoments/Fast；pieceCharge=if core then actualCoreCharge else fringeCharge；innerTotal 依次加；roundedBoxCharge=ceilDiv(total*logWidth(x).hi*logWidth(y).hi*(diag?2:4),Q^2)；boxCharge=if zmax≤delta then 0 else roundedBoxCharge。各函数按实际 Lean 定义闭式求值，不以 Python 值代替；如不可 kernel reduce 须返回设计门。
- **R**：/workspace/f031-row15-d9-20261209.abgq2iw4/VALIDATION.json、P4AOriginalCompactPrefix18Split.lean；/workspace/f031-concrete-partition-20261208.ucf4n151/VALIDATION.json、CHECKPOINT.json；/workspace/f031-original-certificate-20261209.g1uajzoq/VALIDATION.json、CHECKPOINT.json；/workspace/f031-original-basecost-20261209.d4sm7i61/VALIDATION.json、CHECKPOINT.json；/workspace/f031-original-finite-endpoint-20261209.z2st2uzt/VALIDATION.json、CHECKPOINT.json；只复用匹配源/对象/闭包。
- **E**：Lean4.33.0-rc1@62eed1db4d67327ec8120be05f1a1b0847d74561；Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1；goldbach 09b97db5764ade1246bfb77206baa1b124760958；严格 warningAsError、独立 leanchecker、reimport/#print axioms、type/value closure、源/olean/ilean/依赖 SHA256；白名单 propext Classical.choice Quot.sound；禁止 sorry/admit/new axiom/native_decide/unsafe。

## 设计 DAG

| ID | 分类 | 前置 | 输入 | 输出 | 确定推导 / 来源 | 是否还能拆 |
|---|---|---|---|---|---|---|
| B00 | GATE | — | L, R, E | 锁定根及源版本 | 原式与 P4AOriginalCertificateBaseCost 两声明 type；实际对象路径核对 | 一个根身份；尚未全生产闭包 |
| B01 | REUSE_AUDIT | B00 | R, E | 已验收前缀18及固定分割 | 核对 strict/kernel 源/对象/闭包；复用 originalCompactThird_le_prefix18_add_fixed_dfs_drop18；不再重证积分可加性 | 逐声明引用，不把历史条件声明当无条件 |
| B02 | REUSE_AUDIT | B00 | R, E, L | I1 与完整尾域供应 | originalFirstIntegral_le_budget_base_one；idealFunctional_le_compact_add_Tnew；对照原 four costs proof；F033 共享尾界只审实际依赖 | 若实际类型不匹配，另列 F033 缺口，不擅改 F031 |
| B03 | REUSE_AUDIT | B00 | R, E, G, C, N | 通用证书 soundness | row_sound, batch_sound, box_sound, chain_integral_sound；cap_sound；已有积分证明只调用 | 逐已验收声明审计，未付调用不得算完成 |
| B04 | REUSE_AUDIT | B00 | R, E, L | 原四项及 finite endpoint 消费者 | original_four_costs_le_baseUpper_sum; original_four_costs_lt_readable_bound; original_root_add_ideal_le_original_positive_sum; exists_original_certificate_finite_positive_endpoint | 条件内核验收，与卸载前提严格区分 |
| D00 | DATA_AUDIT | B00 | D, T | 验证输入字节和 DFS census | sha256；展平 chunk_details；检查长度11308、排列 0..11307、前18；冻结 remainder i=18..11307 | 仅数据审计，不是 Lean 证明 |
| D01 | DATA_AUDIT | D00 | D, T | 行 i 的唯一原索引 k、四个整数和 U_i | 取 k=ids[i]；从 trial2.leaves[k] 原样读入；禁止改变上界 | 每行一次数据读取；11290 实例 |
| D02 | SOURCE | D01 | D, G, T | 构造 Row.rect | R_i=⟨X0/DEN,X1/DEN,Y0/DEN,Y1/DEN,0,0⟩；Row.upper=U_i | 定义，不证明新几何；每行一实例 |
| D03 | FRONTIER | D02 | D, P, G, C | 恢复每行完整 ZPiece 列表 | 按 certify_compact_2d.py pieces 与 zcore 分割，以原候选 plane 及 witness 生成 stop；校验 piece count、全链；无合法 witness 则停 | 当前仅有 91161 个存储 piece_count；未枚举具体 endpoints/planes/witness，禁止称原子完成 |
| D04 | GATE | D03, B03 | P, C, N, E | 锁定有限求值器及查询前沿 | 枚举每 piece 实际 primitive/log 查询、所需网格节点、已有 checked-prefix；逐输入与 Lean 定义一致；若 closed decide 超资源，只使用现有已证 query/block 接口拆成有限等式 | 查询全集/实际求值接口尚未绑定；不是笼统的施工任务 |
| S01 | ATOM_SCHEMA | D02, B01 | T, G, E | 第 i 个 Rect 身份 | 证明 Row.rect r_i = toRect (fixedRows[i])，用原 chunk literal/pathBounds equality 与四坐标归约；单行 `rfl` 或 `decide +kernel` | 每行一次封闭等式；i 与 chunk 实际索引绑定前不 ready |
| S02 | ATOM_SCHEMA | S01 | T, E | 拼接 source list equality | 叶块 map cons/append 等式；用 congrArg₂ List.append 合并已证左右子块；根 RHS 精确 fixedRows.drop 18.map toRect | 一次 concat 合并为一个节点；树按已证 61 chunks，前缀裁剪固定 |
| G01 | ATOM_SCHEMA | D02 | G, D | 四个坐标正/宽度条件 | 分别证明 0<x0、x0<x1、0<y0、y0<y1；封闭有理比较 | 四个独立原子，每行 |
| G02 | ATOM_SCHEMA | D02 | G, D | x1≤19/96 | 有理交叉乘（正 DEN）/kernel decide | 一个不等式 |
| G03 | ATOM_SCHEMA | D02 | G, D | diag R=true 或 y1≤x0 | diag=true 分别等 x0=y0,x1=y1 后 decide；非对角走右支有理比较 | 按实际 row 分支固定，不搜索数学 |
| G04 | ATOM_SCHEMA | D02, D04 | G, N | logGuard x、y | 每轴分别证明 0<lo、lo≤hi；lo/hi 由 Lean logWidth 闭式或既有 log query equality 供给 | 四个整数比较；查询必须先绑定 |
| G05 | ATOM_SCHEMA | G01, G02, G03, G04 | G | leafGuard R | 按定义用 And.intro 串接各字段 | 每次 And.intro 一节点；无额外数学 |
| Z00 | ATOM_SCHEMA | D02 | G | 固定 zmax/zcore/diag 值 | 分别以定义归约为精确有理数/Bool，min 比较选择固定分支 | 三个独立等式，每行 |
| Z01 | ATOM_SCHEMA | D03, Z00 | G | zmax≤delta 或 delta<zmax | 一个有理比较；若空行，GeometryOK 的 implication 用 False.elim；boxCharge=0 | 分支证据，禁止遗漏空行 |
| Z02 | ATOM_SCHEMA | D03, Z00, Z01 | G | piece j 的 l<stop | l=delta 或前 piece.stop；一个有理比较 | 每非空 piece 一条 |
| Z03 | ATOM_SCHEMA | Z02 | G | piece.stop≤zmax | 一个有理比较 | 每 piece 一条 |
| Z04 | ATOM_SCHEMA | Z02, Z00 | G | stop≤zcore 或 zcore≤l | 按实际数值选支；一个有理比较 | 每 piece 一条 |
| Z05 | ATOM_SCHEMA | D03, Z02 | G, C | withZ rect 与 plane 参数 | 定义归约；p.b≤1 和 p.c≤1 分别 kernel decide | 两个独立不等式 + rect 等式 |
| Z06 | ATOM_SCHEMA | Z05 | C, G | upper(withZ R l stop,p)≤Theta | 按各系数符号选端点，封闭有理比较 | 一条 cap 上界 |
| Z07 | ATOM_SCHEMA | Z05 | C, G | sourceGate 分支 | tent: x1≤mu、upper(p-rise s)≤0、upper(p-fall s)≤0 分别验；base: x1≤mu、upper(p-basePlane)≤0；above: mu≤x0、upper(p-fall .x)≤0 | 每实际 witness 的每个比较独立节点 |
| Z08 | ATOM_SCHEMA | Z05, Z06, Z07 | C | check=true | 用已证 conjunct 构造 sourceGate/check，decide 等价 | 单次定义消费 |
| Z09 | ATOM_SCHEMA | Z00, Z05 | C, G | diag=true → witness=.above → p.b=p.c | 对实际 Bool/构造子分支；若皆真用有理等式，否则消去假前提 | 单个闭式命题 |
| Z10 | ATOM_SCHEMA | D03, Z00 | G | 最终 stop=zmax | 最后 piece 的 stop（空列表起点 delta）与 zmax 有理相等 | 链基例 |
| Z11 | ATOM_SCHEMA | Z02, Z03, Z04, Z08, Z09, Z10 | G | chain R delta zmax pieces | 从尾向头；每 j 用已证比较/check/对角/后缀链，按 chain cons 定义 And.intro；空尾用 Z10 | 每 cons 组装一个已知命题，不作积分推导 |
| G06 | ATOM_SCHEMA | G05, Z01, Z11 | G | GeometryOK r_i | And.intro leafGuard；非空支 fun _ => chain；空支用反证，空支不依赖 Z11 | 一条结构组装，每行 |
| N01 | ATOM_SCHEMA | D04, Z00, Z05 | G, N | core R stop 的 Bool 与实际 pieceCharge 分支 | 用 stop≤zcore 或其否；rw [pieceCharge, hcore] | 单个分支等式；fringe/core 不混用 |
| N02 | FRONTIER | N01, D04 | N, P, E | 全部实际 pieceCharge 闭式证据 | 对实际选定 core/fringe charge 逐 primitive integral/logWidth 查询调用已证等式，展开精确 max/min/ceilDiv，给出整数 v_ij；尚无实际完整查询目录 | 当前不能把「计算全部 charge」称已可执行原子；每个查询、一次整数运算必须列定值与供应者 |
| N03 | ATOM_SCHEMA | N02, Z10 | G, N | innerTotal 的每个后缀整数和 | 空尾=0；innerTotal R l (p::ps)=v_ij+tail；rw 定义及两条已证等式 | 一次整数加法，每 piece |
| N04 | ATOM_SCHEMA | N03, G04, Z00, Z01 | N, G | boxCharge 的确切整数 | 空行=0；非空按 roundedBoxCharge 代入 total、Lx、Ly、diag 因子、Q^2；一次整数 ceilDiv 等式（乘积各步分开） | 无额外积分；每行数值须锁定 |
| N05 | ATOM_SCHEMA | N04, D02 | D, G, N | NumericOK r_i | 将 boxCharge=v_i 重写；证明 v_i≤U_i（有理候选失败则 DESIGN_BLOCKED，不能修改原 U_i） | 单个整数不等式，每行 |
| H01 | ATOM_SCHEMA | G06 | G, E | 每块全称 GeometryOK | List.mem_cons 分解，head 用 G06，tail 用已证 suffix；或已验收等价的 List.Forall 适配 | 一次 cons 构造；平衡块拼接 |
| H02 | ATOM_SCHEMA | N05 | G, E | 每块全称 NumericOK | 同 H01，head 用 N05 | 一次 cons 构造 |
| H03 | ATOM_SCHEMA | D02 | D, E | 每块 Row.upper 精确和 | 空=0；cons 用 U_i 与 suffix 和，拼接用 List.sum_append；根=144428569432343675334761 | 一次整数加法/拼接；不是 Python sum 的可信化 |
| H04 | ATOM_SCHEMA | H01, H02, H03, S02 | R, G, E | 四个显式前提卸载 | 固定同一 rows，hSource,hGeometry,hNumeric,hSum 分别取 S02/H01/H02/H03 | 逐字段已证；不增加假设 |
| F01 | ATOM_SCHEMA | H04, B03, B04 | R, L | originalCompactThirdCorrection≤11960259849166/10^14 | exact originalCompactThird_le_frozen_compact_upper rows hSource hGeometry hNumeric hSum | 一次现成定理应用 |
| F02 | ATOM_SCHEMA | H04, B02, B04 | R, L | 真实 U0 ≤ 原精确 baseUpper sum | exact original_four_costs_le_baseUpper_sum rows hSource hGeometry hNumeric hSum | 一次现成定理应用 |
| F03 | ATOM_SCHEMA | H04, B04 | R, L | 真实 U0 < 680932614173843/10^14 | exact original_four_costs_lt_readable_bound rows hSource hGeometry hNumeric hSum | 一次现成定理应用 |
| F04 | ATOM_SCHEMA | H04, B04 | R, L | 真实 finite positive endpoint 的原 e0/m0 量词 | exact exists_original_certificate_finite_positive_endpoint rows hSource hGeometry hNumeric hSum | 一次应用；下游接口，不重做 uniform approx |
| F05 | GATE | F01, F02, F03, F04 | E, L, R | F031 最终原式及消费接口验收 | 审 type/value DAG，四个 finite premise 不再是 caller assumption；strict/kernel/reimport/axioms；登记 F032/F037 消费，不施工其本体 | 最终验收门，非原子证明 |

## 实例化规则（设计阶段，不生成证明）

- 行主键 F031.R.<五位DFS序号>，i=18..11307；source_index=ids[i]，不得按 trial2 原顺序取 drop18。子节点 F031.R.<i>.G01.xpos 等每个比较单独 ID；piece 主键 F031.R.<i>.Z.<j>，j 的真实范围由 D03 输出固定后才生成。chain 从尾到头；innerTotal 从尾到头；hSource 依原 chunk tree 拼接；hGeometry/hNumeric/hSum 分块后平衡拼接。
- D03 恢复具体 ZPiece：用原 generator 对固定矩形生成 cap affine 段、按 zcore 切分；每段选择可通过实际 Lean sourceGate 的 witness。若候选 plane 无合法 witness，不许可用 Python hull 本身充当证明。每行记录 [l,stop,p.a,p.b,p.c,p.d,witness,core] 精确分数、原 U_i、piece_count；实际 count 不符先审计。
- D04 对实际 Lean evaluator 展开调用图，查询去重但保留每行消费边；表网格 n=16384，节点/primitive prefix 缓存核对源与对象 SHA。按最小调用列 exact arguments/result/accepted theorem；超内存不是数学缺口，不能假定新的通用 checker 已经存在。
- N02 按具体查询目录产生节点：每个 integral/logWidth 查询等式、每个 max/min 比较、每个整数乘除/ceilDiv 等式单独登记；若已有接受的 closed reduction 可直接一次验证一个表达式，不能把尚不知如何化简的式子叫原子。完成 D03/D04/N02 的实例化、独立输入审查后重新锁定真实分母与进度。

## 真实根与接入顺序

```mermaid
flowchart TD
D[冻结数据与DFS] --> S[hSource]
D --> Z[具体ZPiece与几何]
Z --> G[hGeometry]
Z --> Q[实际数值查询与整数charge]
Q --> N[hNumeric]
D --> U[hSum]
S --> A[四前提卸载]
G --> A
N --> A
U --> A
A --> F[已验收原积分/四成本消费者]
F --> K[F031严格终端验收]
```

## 明确未完成与边界

- 当前验证了设计节点ID、输入组、引用、无环及数据行 census。未逐 piece 生成完整精确 witness，也未枚举全部实际 query 和计算证明；故不能称完整原子蓝图，更不能施工。
- 12月9日 archive restore 回执中 restore 本身 lean_verified/kernel_verified=false；原 strict/kernel 日志与 reimport 分开核对，不把 restore 说成独立复核。原 consumer 仍有四前提。
- /workspace/goldbach-line-a 的 .git 指向不可用的 Windows worktree 路径；/workspace/goldbach-line-fast 不是 git repo。本蓝图依据实际工作目录的 receipts/源码与冻结稿，未修改这些目录或活动 G19。
- 完整 F031 的 proof root 不要求 F032/G3 的真实 prime-limit/savings；有限端点只是原 F031 向下游的接口。若生产消费者使用不同对象，先做 identity 审计而非扩展证明范围。

# F031 原子级证明蓝图 V2（实际证书全量枚举；设计审查版，禁止施工）

继承 [V1](./F031_ATOMIC_PROOF_BLUEPRINT_20261210.md)，基准 89399058020e8a699c8be2e718e7156ed10afd5a。冻结稿及四前提、原成本端点、原 F031 范围均不变。本轮未编写或编译任何 Lean 证明。机器可读 [V2](./F031_ATOMIC_PROOF_BLUEPRINT_V2_20261210.json)，[数据清单](./F031_V2_DATA_MANIFEST.json)。

## 1. 真实剩余范围

已验收通用 row_sound/batch_sound/box_sound 与原四成本及 finite endpoint 条件消费者照旧复用。根仍为同一 rows 的四前提：hSource, hGeometry, hNumeric, hSum。不要重证已验收前缀18，不重新研究积分。原 remainder 11290 行，Q80 端点之和 144428569432343675334761。F031 不包含 G1–G22、F035 两份 reserve 的证明，也不施工 F037。

## 2. V1 三个设计门的数据部分

| 项 | 数量 | 核对 |
|---|---:|---|
| 原始剩余 DFS 行 | 11290 | 全部唯一索引，沿原顺序 |
| ZPiece 精确分段 | 91161 | core 79307，fringe 11854 |
| 具体几何比较 | 946542 | 全部 Python 精确有理数成立 |
| 不同 fastPoint 参数 | 465568 | 去重且保留依赖 |
| 不同 query 参数 | 230432 | 86 zero、190728 partial、39618 tail |
| 不同 integral 参数 | 255357 | 238006 sorted、915 constant、16436 zero-support |
| 不同 logI 参数 | 490 | 全部 22580 次行轴消费者 |
| piece→integral 引用 | 293691 | 全部引用存在 |
| 原函数前缀索引 | 84117 | 最大163840，不能仅证低阶表 |
| 原行整数 charge | 11290 | 全部与原 U_i 精确相等 |
| 完整分割 chunk / join | 61 / 60 | 使用原树，不造新分割 |

D03 的数据枚举、D04 实际查询与共享表 census、N02 的实际数值轨迹均已生成。8个分片计算全部成功；逐行重新算得原 U_i，无数值超界。独立 geometry census 与数值分段 census 逐项一致。以上是 **Python exact candidate data**，不是 Lean 证明。D03/D04/N02 不再存在“尚未枚举参数”的开放任务，但仍需审定模板的实际 Lean 类型、历史对象身份及可执行 proof term。本版未授予 READY。

## 3. 文件输入合同

所有文件已在 /workspace/f031-atomic-blueprint-20261210 实际生成，大小/哈希见 DATA_MANIFEST。大体量 gzip JSONL 留在指定编译环境；GitHub 放蓝图及可核对清单。原 trial2.json / SOURCE_MAP.json pin 沿用 V1。候选数值按字符串保存任意精度整数/有理数，禁止 float。

| 数据 | 实例内容 |
|---|---|
| F031_REMAINDER_ROW_CENSUS.jsonl | 每行 DFS/source index、四坐标整数、DEN、原 U_i |
| F031_D03_GEOMETRY_CENSUS.jsonl.gz | 每实际 ZPiece ID、start/stop、plane、witness、core |
| F031_D03_ATOMIC_COMPARISONS.jsonl.gz | 每比较 ID、lhs/op/rhs、输入行/段、预期 true |
| F031_D03_PIECES.jsonl.gz | 每段真实 A0/A1/C0/B0/D0、reciprocal、完整 integral role/args、old/paired 计算、整数 charge |
| F031_D04_TABLE_NODES.jsonl.gz | 32768..196608 的四整数字段、实际三个前驱 |
| F031_D04_BLOCK_SCHEDULE.json | 1280块的范围、起止精确前缀，前72标历史 |
| F031_D04_PREFIX_VALUES.jsonl.gz | 所有 prefix n 的两个整数端点、节点输入及 requested |
| F031_D04_PREFIX_STEP_SCHEDULE.jsonl.gz | 163760 个具体单 cell 输入前缀和输出前缀 |
| F031_D04_POINT_QUERIES.jsonl.gz | 每 q、预期 lo/hi、0/1/2个表节点输入 |
| F031_D04_PRIMITIVE_QUERIES.jsonl.gz | q、zero/partial/tail、prefix index、实际 point 输入、预期端点 |
| F031_D04_INTEGRALS.jsonl.gz | A,C,l,h、分支、point/primitive 依赖、预期两整数 |
| F031_D04_LOG_QUERIES.jsonl.gz | q、lo/hi、每个行轴消费者 |
| F031_N02_ROW_CHARGES.jsonl.gz | zmax/zcore/diag、两轴 logs、四 moment、inner、box、U_i、margin |
| F031_N02_SUFFIX_VALUES.jsonl.gz | 每段 exact suffix_before/after、next、charge |
| F031_D04_SOURCE_CHUNKS.json | 原61 chunks/60 joins，DFS区间、drop、实际 source IDs |

共享表历史锚点：Block0071 已有 strict/kernel 回执，i=41984、primitive n=9216，值 (69063081567732908449133,69063081845604873831974)。原全部网格 163840 个递推步骤（32769..196608），从当前确认锚点起尚有154624行、1208个128行块。不是断言其他分支没有更多已验收同源表节点，施工前审查并减除。历史块内部 9136 个所需前缀 step 是提取查询的设计节点，不是重复编译表节点。新 step 154624，总163760。

## 4. 原子执行合同

“原子”以一次已确定的具体定理应用/封闭有限等式/结构构造为界，而不是每个 tactic 或 CPU 运算。对于任何节点，禁止交给施工者寻找证明路线。若下面的实际类型或归约失败并需要新的数学推导，标 DESIGN_BLOCKED；若仅有限计算资源不足，按照已给的原定义子表达式继续分块并记录新的细分，不能偷偷改变目标。

| ID | 分类 | 输入 | 唯一输出 | 固定推导 | 停止依据 |
|---|---|---|---|---|---|
| V2-B00 | REUSE_GATE | R,E | 原 F031 生产根、版本、四前提及旧对象身份 | 冻结 V1 B00–B04；逐一核验 actual type/value DAG、source/object hashes、历史 strict/kernel/reimport。旧定理调用不重复证明。 | 身份审计门；未确认的对象不能计作已验收 |
| V2-D03 | DATA_PASS | D,T,P,G,C | 全部 11290 行的 91161 个具体 ZPiece | 读取 F031_D03_GEOMETRY_CENSUS 与 F031_D03_PIECES；逐行位置、端点、plane、witness、core 一致，失败为零。 | 数据已完全枚举；不是 Lean GeometryOK |
| V2-T00 | REUSE_AUDIT | R,E | PrefixOK 41984 reader0071；fastPrimitive 9216=anchor | Block0071.kernel.log EXIT=0；BLOCK_PUBLICATION.json 中 source SHA/anchor；核对实际缓存身份。 | 已确认历史锚点，非当前重新验收 |
| V2-T01 | INSTANCE | T00,table_nodes,block_schedule | 逐新 i 的 update 16384 i reader = literal HistoricNode | 使用 i、j=i−16384、三个已给定 predecessor 值和本行 ll/lh/hl/hh；展开 update/trapLo/trapHi/errL/errH，保留每层 floor/ceil；`decide +kernel` 或 exact 整数等式。 | 一次封闭 recurrence equality；154624 个候选新行 |
| V2-T02 | INSTANCE | T01,前块PrefixOK | BlockOK n prev rows | 对 Fin 128 的每个 index 使用该行 T01；复用 BlockOK Decidable，必要时分项组成，不重造数学。 | 一个结构汇总节点/块；新块1208 |
| V2-T03 | INSTANCE | T02,前块PrefixOK | PrefixOK (n+128) (extendRows n prev rows) | exact extendRows_sound n prev rows hp hb (by norm_num) | 一次已验收定理应用/块 |
| V2-A01 | INSTANCE | prefix_step_schedule,table_nodes,T03 或历史块 | fastPrimitive n = (L_n,H_n) | 输入 n−1 的精确前缀、块 reader、PrefixOK 限制、相邻两个表值；调用 primitive_block_sound reader (n−1) 1，展开 runFrom/advance，再核验两项有向整数累加。 | 一个真实 cell 的前缀转换；163760 个，旧内部9136，新154624；不重算旧锚点 |
| V2-Q01 | INSTANCE | point_queries,已证 lookup 表节点 | (fastPoint q).lo=L ∧ (fastPoint q).hi=H | 冻结 q=a/b,b>0；按 q≤2、q>12、整数 mesh、非整数 mesh 分支，展开 pointWith/numerator，核验 queryIndex/queryResidual；只重写记录的0/1/2个 lookup 等式，再做封闭整数除法/ceil。 | 一条具体单点查询；465568 |
| V2-Q02 | INSTANCE | primitive_queries,A01,Q01,tail表节点 | query q=(L,H) | zero: if q≤2 直接归约；partial: 固定 n=⌊16384q⌋−32768、a=grid n，rw 已证 prefix 及 fastPoint a,q,(a+q)/2；tail: 使用 fastPrimitive 163840 与 node196608 的 ll/hh，逐 floor/ceil。 | 一条具体原函数查询；230432 |
| V2-Q03 | INSTANCE | integrals,Q01,Q02 | integral A C l h=(L,H) | 按 l=h、A=0、A<0、A>0 和 t≤2；实际 sorted endpoints 在 census；非零斜率用两 query 值作差、除正 slope、floor/ceil 后 max0；零斜率用 fastPoint C 与 width。 | 一次 affine integral 的封闭求值；255357 |
| V2-Q04 | INSTANCE | log_queries,原 logI | (logI q).lo=L ∧ (logI q).hi=H | q=h/l>1，输入精确分数和两个整数；先 `decide +kernel` 分别检查两投影；资源拆分则按 I80.point、logPoint、sourceShift/RL/RH、reducedLogBounds、integerScale 的原定义归约。严禁把 Python log 值当公理。 | 490 个唯一精确对数；原 series soundness 已有供应 |
| V2-G01 | INSTANCE | atomic_comparisons,Q04,row/segment literal | 逐个封闭比较为真 | 使用记录 lhs/op/rhs，坐标/plane 比较用 norm_num 或 decide +kernel；logGuard 先 rewrite Q04，再比较。cap upper/rise/fall 的仿射端点按定义化为记录值。 | 946542 个具体比较；各有稳定 ID |
| V2-G02 | INSTANCE | G01,逐分段、下一段 chain | chain R l zmax (p::ps) | 先证 check=true：b,c≤1、upper≤Theta、witness 的 sourceGate；由实际分支构造 diag implication，逐个 And.intro；从尾部 l=zmax 开始，每段仅一次 cons。 | 91161 个 cons；不再研究几何 |
| V2-G03 | INSTANCE | G01,G02,row data | GeometryOK r_i | leafGuard 的固定7类条件按定义构造；真实非空 delta<zmax 已证，implication 使用完整 chain。 | 11290 个具体行；无空行 |
| V2-N01 | INSTANCE | pieces,Q03,Q04,row moment literals | pieceCharge (withZ R l stop) p core=U | core：展开 actualCoreCharge/coreCharge/oldCharge，按固定 split/weight 选择 oldPiece，rw trace 中各 integral 与两个 log 值，计算 floor、max。fringe：展开 rawCharge/pairedUpper/chosen/piece，按固定 split 计算 raw/paired，再 min。所有值/role/interval/weight/old或paired步骤在数据记录；每个独立 old/paired 子段先单独等式。 | 91161 个 piece charge；不包含分析估计 |
| V2-N02 | INSTANCE | suffix_values,N01,next suffix | innerTotal R l suffix=S | 空尾=0；从尾向前，rw [innerTotal,hPiece,hTail] 后核验 U+S_after=S_before；数据含 exact suffix。 | 91161 次递归 cons |
| V2-N03 | INSTANCE | N02,Q04,row charges | boxCharge R pieces=C | 非空行使用 roundedBoxCharge，固定 diag 因子 2 或4，Q=2^80，代入 exact inner/log_hi，ceilDiv 分母 Q²。 | 11290 次封闭整数等式 |
| V2-N04 | INSTANCE | N03,原 U_i | NumericOK row | unfold NumericOK; rw [hBox]; exact le_of_eq 已证 C=U_i，或 norm_num；全部候选 C=U_i。 | 11290 个具体整数比较 |
| V2-S01 | INSTANCE | source_chunks,row census,实际固定 rows_ref | 每个 Row.rect 的原 source 身份 | Row.rect 构造为 toRect 对应原四整数 Bounds（第五第六坐标为0），逐字段 exact rational equality；不能把 ZPiece z 区间写入 parent Rect。 | 11290 个具体 source 绑定 |
| V2-S02 | INSTANCE | S01,source_chunks | map Row.rect certChunk=(rows_ref.drop d).map toRect | 61 个原始 chunk，首 chunk 丢18项，后续 d=0；用逐行 eq/cons 合并，再按原60个 rows_ref=rows_left++rows_right 连接，drop18 仅作用原左侧前缀。 | 固定原树结构；一次 list append 或 cons 推导 |
| V2-H01 | INSTANCE | G03,各 chunk literal list | ∀ row∈rows,GeometryOK row | 从空列表到 cons，List.mem_cons 的 head/tail 两支；chunk 以 append 合并。 | 每行一次有限全称汇入 |
| V2-H02 | INSTANCE | N04,各 chunk literal list | ∀ row∈rows,NumericOK row | 同 H01，不能以 GeometryOK 代替 NumericOK。 | 每行一次有限全称汇入 |
| V2-H03 | INSTANCE | 原 row upper,source_chunks | (rows.map Row.upper).sum=originalRemainderUpper | 原顺序逐 cons 整数加法或按61块与60 join 组合；目标 144428569432343675334761；不能用哈希或 Python sum 作 Lean proof。 | 固定整数求和 |
| V2-F01 | ROOT | S02,H01,H02,H03,B04 | 原紧域上界与四成本上界 | 同一 rows 代入 originalCompactThird_le_frozen_compact_upper、original_four_costs_le_baseUpper_sum、original_four_costs_lt_readable_bound，各一次调用。 | 旧条件消费者卸载四前提 |
| V2-F02 | ROOT | F01,同四前提,B04 | 原 finite positive endpoint | exact exists_original_certificate_finite_positive_endpoint rows hSource hGeometry hNumeric hSum；原 e0,m0、reserve/4 不改。 | 旧条件定理一次调用；不扩大到 F037 |
| V2-F03 | GATE | F01,F02,E | F031 actual root strict/kernel/axiom/reimport | 独立内核复核、实际 type/value DAG、无未许可假设，正式记录 F032/F037 消费接口。 | 仅实际验收后可称 F031 完成 |

### 4.1 表/原函数：固定归约

使用 /workspace/f031-leaf-numeric-20261207/src/ImbalancedChen/P2OriginalCompactPrimitive2DCheckedRows.lean 的 table_step、extendRows_sound、primitive_block_sound。初值 HistoricNode=(0,0,Q,Q)，g=16384，Q=2^80；对每 i>32768，j=i−g，只取 i−1,j−1,j。trapLo 是两个内层 floor 再外层 floor，trapHi 是两个内层 ceiling 再外层 ceiling，不可合并方向。i≤49152 时 hl/hh=Q，否则按实际 update。逐 row 校验后组 BlockOK，并用 extendRows_sound 导出 PrefixOK。历史 prefix0071 只调用。所有 lookup 等式可由 PrefixOK 与实际 reader 的具体输入取得；reader 计算不允许重新展开全表。

对于一个 PSTEP n，hrows 由已证块 PrefixOK 限制到 32768+n；给 primitive_block_sound reader (n-1) 1 exact-bound hrows p_prev hp_prev。所得 fastPrimitive n = runFrom reader 1 (n−1) p_prev；仅展开一次 runFrom/advance、相邻两个节点的 endpoint/midpoint 计算，核验整数结果。无需全局 fastPrimitive 重新归约。

### 4.2 查询：没有隐藏分析目标

固定使用 P2OriginalCompactPrimitive2DFast.pointWith / P2OriginalCompactPrimitive2DQuery.fastPoint / query / P2OriginalCompactPrimitive2DAffineCandidate.integral，现有 soundness 已有消费者。点查询的整数 a,b 由 canonical rational q 唯一确定；mesh qidx=⌊a*g/b⌋，r=(a*g) mod b，r=0 只读一个节点，否则读两个。按 numerator 的整数线性插值及 interpError；不调用完整 tableArray 计算。query 的 partial 分支只读前缀及三个 fastPoint，tail 只读 fastPrimitive 163840 与 node196608，zero 分支直接归约。integral 的非零斜率先固定正斜率和有序 endpoints，之后只用 query 值，常数分支只用一个 point 值。logI 使用 P2HistoricLogPointInterpreter 的 literal integer algorithm；490条 q 及预期值均已固定。

### 4.3 几何与整数：每个实例独立

示例 F031.R.00018，source index16，XY=[45361397760,64015564800,36034314240,45361397760]/805306368000，diag=false，zmax=721/12800，zcore=2291/51200。第一段 l=1/100，stop=7871/179200，plane=(153/256,0,0,−3/8)，witness=base，core=true。该段的三个实际 integral 输入、输出及计算均在 PIECES / INTEGRALS。第一段 charge=101333136487559272；全行 inner=635921682755898360，boxCharge=201694731490314890，等于原 U_i。每个同类节点均以具体 ID 和实际值而非“证明一批盒子”表示。

原链从尾部开始核验，最后一段 stop=zmax 已列，前后 piece start/stop 在数据内逐项吻合。每个 chain cons 用已证 l<stop、stop≤zmax、core/fringe 位置、check=true、diag implication、suffix chain。hGeometry 只负责几何；hNumeric 只负责精确数值，二者不可替代。innerTotal 是递归 suffix，不将 Python forward sum 直接当 Lean 证明；SUFFIX_VALUES 已生成全部反向输入。

### 4.4 最终组装

hSource 使用原61个 chunk/60 join，且只对首 chunk 丢原 DFS 前18项。hGeometry/hNumeric 使用相同 literal rows 的全称 cons/append 组合。hSum 使用相同 rows 的 Row.upper 确切求和，不以 manifest 代证。四前提齐后调用 V1 已验收的三个上界消费者和 finite endpoint。实际最终验收还需复核依赖闭包、无额外假设、源/对象身份。

## 5. 本轮通过与尚未通过

- 已通过：全部候选数值、几何比较、查询依赖引用、source 行/块/顺序、suffix 递推、共享表实际端点、历史锚点数值核对。不是 Lean 内核验收。
- 尚未通过：逐具体声明的 Lean type/value binding，模板的实际 elaboration/可执行性检查，历史对象是否还可减量，生产根真实接入。这些是设计审查门，不得宣称 construction_ready。
- 未冻结最终原子总数：946542是明确比较节点数，其他查询/组装节点需按实际证明类型拆分并扣除历史复用。不能简单相加当完成进度。
- 首次单进程枚举 task a0ce60a8e4da4f51a512eb252b88a65b 达6000行后240秒超时，未被用作完成证据。随后8分片 task d9281e2a09394f08be846964abd9ed2f 成功；共享数据6201155592b74bc68f3e0f0a797d3520、原子比较/前缀计划 da6878eba174498caa5aa6689bd792dd 成功。本轮不修改 Lean 源码或其他公式。

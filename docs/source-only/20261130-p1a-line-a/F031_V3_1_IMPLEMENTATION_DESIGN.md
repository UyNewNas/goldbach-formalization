# F031 V3.1 — 施工实现设计（2026-12-10）

## 0. 生效边界

本文件替代 V3 的逐节点施工实现，不替代 V3 数学设计、原子 ID、原始定义、输入证书或四个根目标。冻结数学设计 commit 60011c39aeb16ba4ccb09fce9974411823cbcb5b；graph SHA256 753e8b46bd6d127cf01ccbccab2162d8af11e42e208f223e93012e6051a4e472。ROOT.finite 仍使用既有 type patch。原先的 run_frozen_table_batch.py 不得继续用于生产；从 T.045441 起不再创建 TableBatch0099* 等逐节点模块。本次只设计，不执行新数值表或生产证明。历史 T.032769–T.045440 共 12672 条表递推仍有效：9216 历史块 + 3456 本轮系列逐节点结果，初始常量区另计。未重新编译任何旧对象。

目标是让 Python 生成证书、Lean 证明通用验收器正确、Lean 内核验证有限证书的真实布尔结果。不是相信 Python 的 PASS；不是用 Lean 再生成原始大表；不是把已有原子义务全部标绿。有限数值事实必须有可信的证明，不能免去全部必要的核查，但不再为 163840 个表递推或 15474677 项逻辑义务逐个生成 Lean theorem。

状态：IMPLEMENTATION_DESIGN_SPECIFIED_PILOT_REQUIRED。设计已记录；待下述通用证明、代表性试验与绑定审计实际通过才允许大规模数据验收。不能把尚未实现的函数或等式当已有 Lean 声明。

## 1. 原始目标和已有供应者

采用 /workspace/f031-slava-fallback-20261206/primitive-2d-screen-20261206/trial2.json，SHA256 32ea962dc334a34f639bdcaeb3d8e2a74ca5099beb58eb340328ab62e7160edf，及已冻结的 V3 exact replay 数据。原证书 fixed DFS 11308 行，前18行已验收，剩11290行、91161 pieces。使用 canonical Rect (z0=z1=0)、原始 Q80 缩放及原始 charge，剩余整数和 144428569432343675334761。原 compact 上界 11960259849166/100000000000000；原可读 U0 上界 680932614173843/100000000000000。

直接复用（所有历史对象需核对 source/object/import closure hashes）：
- P2OriginalCompactPrimitive2DCheckedRows.initial_prefix, table_step, BlockOK, extendRows_sound, primitive_block_sound；
- F031CheckedRows.prefix0071, primitive0071 以及 V3 逐节点验收到 T.045440；
- P2OriginalCompactOriginalCertificateAcceptance.GeometryOK, NumericOK, row_sound, batch_sound；
- P4AOriginalCompactCertificateConsumer.originalCompactThird_le_frozen_compact_upper；
- P4AOriginalCertificateBaseCost.original_four_costs_le_baseUpper_sum、original_four_costs_lt_readable_bound；
- P4AOriginalCertificateFiniteEndpoint.exists_original_certificate_finite_positive_endpoint。

后四个消费者已经验收但有四个显式有限前提，不能算完整 F031：
  hSource : rows.map Row.rect = (fixedRows.drop 18).map toRect
  hGeometry : ∀ row ∈ rows, GeometryOK row
  hNumeric : ∀ row ∈ rows, NumericOK row
  hSum : (rows.map Row.upper).sum = originalRemainderUpper

Local256 八个已验收模块采用另一数值求积定义，仅作为技术参考，不可无声替换原始 boxCharge 或 V3 精确等式。任何改变原稿数值定义/界的方案需另行批准，不纳入本轮。

## 2. 证书数据与可信边界（D0）

D0.1 输入：V3_DATA_MANIFEST、原 trial2、历史源码、全部 exact replay 文件、冻结图与补丁。操作：Python 验证每份 SHA、记录数、ID/键唯一性、索引范围、依赖次序、源坐标与分支、整数和；输出只为数据 manifest，绝不产生 proof acceptance。输入不完整即 BLOCKED_DATA。
D0.2 输入：上述固定数据。操作：生成纯 Lean 字面值块；整数保留符号与精确位数，ℚ 规范化分子/正分母，节点键包含全部实参，所有索引范围检查，拒绝缺键、重复键冲突、错误类型。输出：可导入的纯数据模块及每块原子 ID 范围/集合；所有字面量是候选。字面块尺寸由 pilot 测定。
D0.3 输入：字面数据模块与原始定义。操作：所有跨块引用使用同一个实际 Lean 定义，或者由内核验证的有限等式连接；不能把哈希等式当数学等式。输出：严格类型绑定的 certificate bundle。
D0.4 对每类记录建立 typed statement（精确目标）和 local checks 的归属，原图每个 ID 有唯一 owner（含历史、块内、源树、根）；LOCAL 规则继承其父 family，若原图中某个独立等式由逻辑上更强的 checker 结果覆盖，提供推导。未证明的字面等式不因最终不等式成立就自动标绿。输出：完整逐 ID coverage manifest（初次映射尚需实现）。核对 80 规则无缺失无重复只说明规则覆盖，不是逐 ID 语义覆盖。

## 3. T — 共享表证书：禁止再建逐节点定理

数据：F031_D04_TABLE_NODES.jsonl.gz（163841 含初始边界）、F031_V3_TABLE_LOCAL.jsonl.gz、F031_V3_HISTORICAL_TABLE_READS.jsonl.gz，初始 i≤32768 由 initial_prefix；采用原 g=16384、终点196608。保留全部既有数值，Python 不重新选择或近似它们。

T.1 地址证明（一次）：以 128 为基础数据 tile（历史对齐，16384/128=128）。定义 TReader i：i≤32768 返回 initial；否则 b=(i-32769)/128，k=(i-32769)%128，读第 b tile 第 k 项，出界走显式拒绝或默认（所有合法读必须证明界内）。输入：tile 长度128、i 范围、相同 Lean 字面数据。输出：精确选择等式与边界证明。用 Nat.div_add_mod、mod_lt、div bounds、omega、分支化简。对于 i-1，k>0 在本 tile、k=0 在前 tile 最后项或 initial。i-16384 对应滞后128 tile 或 initial；i-16384-1 类似。i=49152/49153 是 recurrence 分支边界，明确核对。构建平衡 reader 或分层 selector；不得使用 1280 层串联 extendRows。
T.2 局部检查（一次通用定义）：对每个有效 tile，局部视图只读当前 tile、前一 tile 尾、滞后 tile、滞后前一 tile 尾（必要时 initial）；checkT := 对 Fin 128 的所有 k 检查原始 update 16384 i localReader = tile[k]，同时检查索引/长度。可用 List.all 的结构归纳反射或 bounded Fin Decidable。输出 checkT=true → ∀ k, 原更新等式成立。直接调用原始 update，不另写不同舍入；若需要加速，使用整数商余见证 p=q*d+r、0≤r<d、d>0，先证明与原 floor/ceil 定义等价再使用。每个 tile 一项有限检查，可多 tile 组成一个模块、一条 conjunctive/Forall 结果；绝不生成 128 个 theorem。
T.3 局部到全局（一次通用证明）：输入 T.1 精确地址、T.2 每块合取。用 update 只读取 i-1,i-g-1,i-g 的方程，重写局部 reader 为 TReader；输出 ∀ i∈[32769,196608], TReader i=update 16384 i TReader。以 initial_prefix 为基底，对 i 强归纳，table_step 替换真实 lookup，三个严格更小索引由 IH，得到 TAgree : ∀ i≤196608, lookup tableArray i=TReader i。不得归约 tableArray 或重新执行 state。可重用 extendRows_sound 的已验收证明结构；原 update_congr_prefix 为 private，若需接口则用原 update 方程证明同一三索引 congruence 一次。
T.4 历史适配：前72块用 prefix0071 + 历史 reader 的分块字面读取等式；T.041985–T.045440 使用已有 table_i 定理，通过有界 Fin case/已证明 tile 选择等式汇总成 T.3 所需的历史 agreement（不必复验历史 recurrence）。历史可直接作为强归纳区间的基底：i≤45440 的 TReader agreement，由这两类供应者给出。只为未覆盖 tile 做 T.2；原余151168个候选值仍要经过有限证书核查，但不再逐项构造定理。所有 tile 校验模块不 import 前一个校验模块，仅 import 通用定义及实际需用的数据块。最终平衡汇总。
验收边界：TAgree 之前不能给未验收 T.* 记数学 PASS；通过 TAgree 加字面值绑定，可按索引导出原 T.* proposition，不展开全表。

## 4. P/A/Q/I/L — 有界查询证书，不展开完整原始函数

统一数据接口：每个查询 record 携带完整 key、候选输出、局部实参、引用索引；checkedRef 在 Lean 比较实际 key 与被引用 record 的 key，并检查索引。证明 checkedRef=true → key 相等且取到同一 record；归纳/分块 Forall 提供该 record 的已证语义。不得只检查数值或引用号，避免错配相等数值。实现允许直接从已认证 reader 求值或使用 memo 证书，二者均必须有相同的原函数等式。中间值只在小局部记录中求值，不展开放大到全表。先证明下面函数级定理，再做批量字面检查。

P.1 输入 TAgree 或 TReader 的局部精确查找；W/P records。操作：按 pointWith 的 a≤2b、a>12b、mesh/interpolation 分类，证明 b>0、合法 queryIndex/residual 和读取的索引界；按原 numerator/ceilDiv/插值误差计算。输出 ∀ 已验 W record, pointWith (lookup tableArray) a b=value；fastPoint q 由 q.num/q.den 的绑定获得 P 等式。采用 V3AbstractTemplates W0/W1/W2/P 的具体方程；尾支读取终点196608。使用小局部视图与原始 pointWith 做 congruence，不展开表。
A.1 输入 TAgree、F031_D04_PREFIX_VALUES.jsonl.gz、V3_PREFIX_LOCAL、primitive0071 及零锚。操作：定义 AReader 的 tile 地址；对每一局部相邻前缀用 advance TReader n (AReader n) 与候选 AReader(n+1) 比较（只读相邻表项）。证明 AReader 0=fastPrimitive 0；对历史可用 primitive0071 精确锚或其它已有 anchor，不得假定锚之间全通过。使用 primitive_block_sound (k=1) + 归纳，把 checked recurrence 接为 AAgree : ∀ n≤163840, fastPrimitive n=AReader n。也可用 k=tile 长度直接证明末锚，但必须同时给内部任意 n 的 agreement（不只证明端点）。原 graph 的 163760 prefix nodes 因此按区间整体解锁；独立校验模块无需串联全前缀。
Q.1 输入 AAgree、P 等式或有界直接计算、终点 TAgree；V3_PRIMITIVE_LOCAL。操作：按 q≤2、2<q<12、q≥12；partialQuery 使用 cellIndex、grid、三 point keys、正确前缀 n；tailQuery 使用终点 primitive 和 tailPoint。用 Q0/Q1/Q2 方程，检查角色完整（即使同 key 出现多次）。输出 QueryAgree record 的原始 query 等式；一次 checker correctness 证明 + bounded record batch。
I.1 输入 QueryAgree、P 等式；V3_INTEGRAL_LOCAL；实际 A,C,l,h（包括全部参数）。操作：l=h、A=0、t≤2、A<0、A>0；由原 integral、sortedIntegral 方程重写；检查 s,t,a 键、max/floor/ceil。输出 IntegralAgree：∀ 已验记录, original integral A C l h=value，以及所需 sortedIntegral 子记录等式。重复记录通过真实 key 复用；不做 255357 个 theorem。
L.1 输入 V3_LOG_QUERIES/POINTS/ODD_STEPS，原 logI / logPoint / atanhBounds / oddLoop。操作：优先 bounded 32-step 直接原整数解释器求值；如开销大，用 32-step local state recurrence + 列表归纳证明原 oddLoop 等式；检查 range reduction、scale、正分母、两个端点、logTwoBounds。输出 exact original logI 等式及图内对应中间等式，非 Real.log 的未经证近似。490 queries 按批验证。
以上 P/A/Q/I/L：可采用 fused 局部 evaluator，不要求物化全部中间字面 record 为 Lean 定理；若保留每 ID 的等式验收状态，需要由 checker 的内部 trace correctness 或通用引理实际导出。不能只因最终 row bound 成立，就宣称所有中间记录的精确等式已证。

## 5. G/N — 几何与原整数 charge 检查

G.1 输入：原 Row、ZPiece、Rect、Witness、V3 row/geometry records。定义 checker 对原 leafGuard 与 chain 的结构逐项做布尔判定，或调用原 check/可判定局部谓词。chain.nil 检查 l=h；cons 检查 l<stop、stop≤h、stop≤zcore 或 zcore≤l、原 cap check=true、diag/above 条件、递归尾起点=stop。leafGuard 8 个条件及 logGuard 仍是原定义；log 值通过 L.1。空 support/非空分支按原 GeometryOK 的 implication。输出 forall rows GeometryOK，由 list induction + 原方程/decide_eq_true/已有模板得到。不得忽略 witness 分支或把几何只视为 Python 浮点检查。
N.1 输入：实际 Row/完整 piece 列表；I/L certified provider；F031_V3_PIECE_LOCAL 和 N02 row charges。定义 fast charge evaluator，将实际 I/L 调用通过 checkedRef 读取；每一个 lookup 的实际参数与原调用严格匹配。输出 charged value 与 original boxCharge 相等。实施顺序原式：row log moments/parameters → rawCharge/fringeCharge 或 core moments/oldPiece/oldCharge/coreCharge → pairedPiece/pairedUpper → pieceCharge → innerTotal → roundedBoxCharge → boxCharge。每一层仅 unfold 自己定义一层，rewrite 其已证子调用；分支使用原 if/Bool/geometry 规则，旧/new/split/unsplit/diag/empty support 全覆盖。证明 list fold 等于原 innerTotal（nil 和 cons，传递 stop 作为下一 l）。N.2 输入 charged value 和原 upper；检查整数 ≤，输出 NumericOK。允许把多个 row 的有限布尔结果汇总成 List.all = true；由一次 list induction 得 ∀ row∈rows, NumericOK row。不能以更宽松的 Local256 boxCharge 代替该等式；若未来改为直接证明上界而非精确 charge，则原字面等式节点不能继续声称验收，必须独立设计修订。
所有大数局部 checks 由内核检查，禁止 native_decide，禁止外部日志变为 Lean 假设。若 decide +kernel 巨大项难归约，缩小局部检查、用显式整数见证、反射/证明项分块，不能降低证明义务。

## 6. S — 原始源绑定与四前提组装

S.1 输入 F031_V3_SOURCE_BINDINGS.json 的61 chunks、60 joins、原 P4AOriginalCompactConcretePartition 的具体 rows_ref，cert chunks 的实际 Row.rect。对每 chunk 核对 Bounds 字面值与原 source term，首 chunk ref229 使用 drop18，所有 Rect 取原 toRect。输出 chunk.map Row.rect = (对应 original bounds).map toRect。不要归约整棵树，复用 List.map_append、drop_append_of_le_length（两次左侧 drop 传播）与原树 join 等式。
S.2 输入所有 G/N batch 结果、同一 chunk 定义。输出该 chunk 的 GeometryOK/NumericOK forall。S.3 对同一 chunk 的上界列表逐块 exact integer sum，输出 chunk sum=候选值；平衡合并 List.sum_append，最终精确 144428569432343675334761。
S.4 输入61 chunk 四类证明；依60 join 组装 hSource、hGeometry、hNumeric、hSum；forall 由 List.mem_append 分支，source 和 sum 由 append 同态，最终绑定 fixedRows/rows_11306。无重复、漏行、替换顺序或独立拼装不同列表。
ROOT.1 输入同一 cert 和 S.4 的四个证明，依原消费者精确应用得到 ROOT.compact、ROOT.U0_exact、ROOT.U0_readable、ROOT.finite（现有 type patch）。最终逐一 #print axioms、strict 编译、leanchecker 重放目标模块，核对所有依赖对象 hash 与来源，无新增 axiom/sorry/admit/native_decide/unsafe。只在全部根闭合后将 F031 标记 accepted；不动其他公式。

## 7. 施工门禁与可控进度

D1：先证明通用 soundness/checkedRef/address/transport/assembly 引理（逐个有明确输入输出；失败回设计，不把泛泛数学任务交给大批量施工）。D2：仅小样本 pilot，至少覆盖初始区、tile 交界、i=49152 与49153（用候选数据条件测试，不假装其真实全局 agreement）、最终 table index、mesh/interpolated/tail、prefix 锚内任意点、query三支、积分五支、log range reduction、所有 witness/diag/split/core/fringe/empty 分支，以及 ref229 drop18。故意篡改 value、key、index、missing record、row order、sum，确认 checker 拒绝；负例不替代 soundness。
D2 性能门槛：同原 64节点方法公平对比，记录 strict+kernel wall/RSS、导入 DAG 大小、certificate bytes、每条义务摊销；目标每模块覆盖多个基础 tile、无历史链线性增长。不得在无实际 pilot 的情况下承诺速度；如果 pilot 未明显改善，停止批量 rollout，定位 reducer/reader/lookup 并修正实现设计。单模块多 tile 以 2/4/8/16 逐级试，资源超限缩小，绝不回到独立 table_i 生成。用户未指定的实现尺寸只是 pilot 参数，不是数学改动。
D3：仅 D1/D2 实测通过后，按 dependency group 分块；纯数据与检查模块分离，独立模块只导入必要的数据及通用定理，避免串联全部历史 modules。使用 read-only symlink overlay 去重 LEAN_PATH（保持对象 SHA，检查同名冲突），复用既有 .olean。不改变 leanchecker。经源码核对，leanchecker 普通模式只 replay 目标文件新增声明、但需扫描搜索路径并加载 imports；不必假设它每次重验全部旧定理。优化针对实际扫描、导入、计算和内存开销。
D4：生成每 ID 的 accepted/conditional/not-run/blocked 证据记录，只有 soundness + concrete check + 原定义绑定 + 全部依赖已验收才记 accepted；通用定理编完不代表数据通过。把局部可判定检查和原子 ID 的覆盖关联保存，不强求一个 ID 一个 theorem。D5：四根的 strict/kernel/axiom/closure 全部完成。无完整证明不得宣布完成。
验收日志必须记录原始 freeze、source/input/object SHA256、实际依赖对象清单、模块和证明声明、每块覆盖 ID、检查结果、公理审计、资源耗时；Python 仅提供数据及工程 manifest。接受历史成果、不重复编译，不新开其他 F。停止条件：任何 hash/key/source/coverage mismatch、kernel FAIL、新数学缺口，立即冻结该块；资源失败只调批量，不改数学。

## 8. 下一施工起点（本文件只完成设计）

不再从 T.045441 写逐节点定理。首先 D0.2 typed tile schema + T.1 地址等式 + T.2 反射 lemma，随后 T.3 全局 agreement 与 T.4 历史适配小样本。接着 D2 代表性 pilot；通过后再批量验证。P/A/Q/I/L/G/N/S 的设计顺序与原 DAG 一致，可以先实现不依赖具体数据的通用引理。80 类规则分组见 F031_V3_1_IMPLEMENTATION_CONTRACT.json。现有 F031 V3 数学原子图保持不变。当前还没有 V3.1 的新增 Lean 证明验收，尤其未证明完整 TAgree、AAgree、查询/charge transport 或四根；原子图逐 ID coverage 未完成实现审计。

Workspace: /workspace/f031-atomic-blueprint-20261210/implementation-v3.1/

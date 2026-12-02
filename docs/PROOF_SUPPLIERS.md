# 唯一主供应者锁（short · NO CODE）

**本文件只锁定外部现有证明候选。锁定是指定责任入口和 Git Blob，不是宣告该公式已获核验证明。**

1106 冻结稿：`chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`。唯一对照快照：`goldbach-formalization/dev@477b2a329d47e33a0e38a986e229fecb5cbf68fc`。short 下无任何对应 Lean 文件。`FORMULA_SUPPLIER_MAP.tsv` 固定每条 F001–F108 的唯一主对接入口。

| ID | 公式覆盖 | 首选供应者 + 固定文件 blob（SHA 完整值见 TSV） | 尚未偿还的证明义务 / 核查状态 |
|---|---|---|---|
| S00 | F001–F010，F104–F108 | `CurrentMainTheorem.lean` `feb9f65c5e0268b93eec458cd0faa5151181aa2d`；辅以 `CurrentNumericalTransfer.lean` `f9ca13276bee9f9c734127dd69a87902eeecb258` | 逐式检查素数 p 唯一计数、平方 bad、排除余数 1、事件极限；最终转移**仍依赖 hLower/hUpper** |
| S01 | F011–F030 | `P1ActualVariableFifthFullMean.lean` `25ebe324a4451a367e8015950f295e712abee324` | 真实 Full87 owner/archives、第四/第五层历史及同一原始系数，文件标 SOURCE_ONLY |
| S02 | F031–F037、F103 | `P1OriginalFifthJointMeshSchedule.lean` `75dbba51557d166955e4802925c6b152ab776668` | 真实行库、全体 mesh、22 项增益、同源 `E_up+2u<K`，文件标 UNCOMPILED；不能仅用自由参数代替 |
| S03 | F093–F099 | `P2PairedCertificateCompletion.lean` `5eb05ecae2d4b8c5b95786be80c72654cea09951` | 17,572 个矩形的语义、互斥、积分、定向误差与算术注入；**完整根未通过既有编译验收** |
| S04 | F038–F042 | `Part3E1CompletedAggregate.lean` `bc8555d22185efca6e9b209d234d9cbf82be8f2b` | 局部 E1/有限 Cauchy 来源；不等价于任意 A 的 signed uniform PP |
| S05 | F043 | `Part3DistributionTargets.lean` `178e0fa5acc4f1c5b77b1ff0a3d6b933c9ef3fe6` | `UniformPrimeProductTarget` 只是**尚无证明的目标命题**；必须接入真实 rank/geometry/同 rho 解析估计，这是关键实质缺口 |
| S06 | F044–F051 | `P4BDirectPPUpperAssembly.lean` `82ecc7cb47e17873c05a1fb39fad30b8a3f454e6` | `hdensity`、`hUniformPP`、物理 domain cover 与 coprime 误差仍为入参；需真同系数结果 |
| S07 | F052–F083 | `CurrentChenMeanLedger.lean` `59e259fd376660af2a6209b00a68ed83794a3b87` | 11 项点态与真实均值、物理 lower sieve、H248/H312/H430、实际 `E(N)`；不能以 ledger 定义代替估计 |
| S08 | F084–F092、F100–F102 | `P5OriginalElevenEventualAssembly.lean` `d5639f38d8c3c55b4fce6138ce5a2a1671e10571` | 保留已有 `eventual_D12_of_joint_suppliers`（合并 U10+U11 的条件化 10-supplier）；全部 h₁… 和系数余量待真实消去 |
| S10 | 两大真实端点的最终消费者 | `P6ActualP4BP5Endpoint.lean` `1d543dc83cd59ed01ef6c8ff2f8e44784498ffea` | 终端条件化适配曾有单独 Lean 验证记录；**不证明其所有解析入参**；不得同时开发另一个 P6 |

## 双阶段消费约束（2026-12-02）
原 S00–S10 是供应者编号，保持原样；阶段分类见 [FORMULA_LOCK_1106.md](FORMULA_LOCK_1106.md) 和 TSV 新增三列。当前只将 S1 必需的原声明或 -S1 变体接入终端，不强求原精确版本全部先闭合。原供应者锁只作候选索引；实际共享声明仍须逐一审计，不得因 S2 延后某公式而删掉 S1 的共享依赖。S1 不默认要求完整 All22、完整配对或 G19，需按实际同 rho、动作表 K* 限制和严格预算证明。下文完整稿供应者验收仍适用 S2。

## 零代码依赖锁的规则
- 主供应者唯一；其他同类模块只列为依赖和候选，不并行开发同一数学定理。
- 外部已有编译证据只认定理声明、固定版本、transitive `#print axioms`、真实导入闭包；仅 SOURCE_ONLY、cached imported object、拷贝成功不算完成。
- 原始稿件必须保持同一个 `ρ_N` 的点态正性、密度与 signed distribution；单项末端数字不能跨历史行库复用。
- 真 Full87 与 17,572 选中格不需要重做搜索最优化，但每条被引用的行、父节点、边界、正负方向和误差都必须被核验。
- 1106 下界表允许将 U10+U11 作为联合估计（见 `numerical-appendix.tex`）；联合供应者还未证明。
- 若首选模块不能满足最终完整 statement，标记“缺失真正供应者”，不能把一个含 `hUniformPP` 的条件定理改名来冒充已证。
- 换供应者必须留下旧/新 Git blob、TeX label、完整声明差异、数学推导依据和核验证据；没有审查不得覆盖。

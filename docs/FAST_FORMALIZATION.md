# 快速形式化闭合方案 — 先文档，后按需引用现有代码

## 2026-12-02：当前默认优先级（覆盖下文原完整稿路线的调度）
按 [FORMULA_LOCK_1106.md](FORMULA_LOCK_1106.md) 的双阶段必要性锁与 [逐公式供应者表](FORMULA_SUPPLIER_MAP.tsv) 执行：S1 固定 b=3/4，只要求严格正计数余量；S2 恢复 b=0.74816865 原完整常数。下文原始完整稿路线保留为 S2 参考，不再默认要求 Full87/All22、全量配对或全部精细增益阻塞 S1。S1 候选 K1=6.761766≤K*=6.761767（现有动作表上限），G1–G16、未配对 W、零根成本反馈、c1=1.955；均须真实接口和严格预算验收，允许进一步裁剪。F043 及真实上下界不放松。G19、F093–F100 默认 S2（共享基础声明例外），F073 等按预算确定必要子集。任何实际任务必须连接当前终端必要声明；源码及旧证明状态原样保留。

## 0. 当前阶段：绝对零代码
仅有 README + 108 公式 + 精确外部供应者表 + 本计划。没有 Lean 工程、构建配置、证书数据或任何旧项目源码。此阶段不运行 Lean，不发“已绿”的声明。

## 1. 将 1106 证明压缩为两个终端
\[
\liminf_{2\mid N,\ N\to\infty}\frac{D_{1,2}(N)}{H_N}\ge c,\quad
\limsup_{2\mid N,\ N\to\infty}\frac{B_b(N)}{H_N}\le K\log(1/b),\quad
D_b=D_{1,2}-B_b.
\]
`c=49044063/25000000`、`K=8452171/1250000`，保持 `1/2<b<1`。现有 P6 transfer 可复用，**不编写第三套**。

## 2. 只按缺口推进
| 顺序 | 唯一数学端点 | 最短动作 | 不得替代成 |
|---|---|---|---|
| P0 | P3 signed PP | 对真实同系数、相应 rank 与几何族证明 `UniformPrimeProductTarget`；比对 1106 medium+HB+coprime 范围 | E1 局部结论、裸声明或未证假设 |
| P0 | P1 真实上筛密度 | Full87 实际行、动态 owner、历史、4/5/6/8 rank、22 gains、共同 mesh、两个误差预算；按原式证明 `E_up+2u<K` | 自由行库参数、未证明 upper source |
| P0 | P5 真实 11 项下界 | 精确 W、点态注入、真实物理 lower sieve、70+36 actions、H248/H312/H430、真实各项均值；选 10-supplier 联合 `U10+U11` | 只有一个 conditional coefficient assembly |
| P0.5 | P2 真配对证书 | 只核验 17,572 已选行、语义积分、原始计数注入、`g>558583/10^9`、一次 loss | 把数值证书当计算机运算黑箱 |
| P0.5 | P4 bad 上界 | 同一 `ρ_N` 接通 P3 signed PP + P1 density + 实际几何 + coprime，得到 `K log(1/b)` | 两个不相关 `ρ` 的条件化拼接 |
| P1 | 最终完备检查 | 逐个消去 hLower/hUpper/hCoefficient/hUniformPP/hdensity，检查 theorem 类型、全依赖和完整 root kernel | 只运行 imports-only `DevAssembly` |

## 3. 完整性验收门槛
- 每个 Fnnn 的 TeX 标签、对象、量词、符号、范围和 limit order 对应真实引用的 Lean theorem。
- 必要证书若是有限集合，可只验证**已选**合法子集和覆盖/upper 的完整域；不形式化候选搜索史。
- 先核对已验证 Lean/Mathlib 外部依赖，禁止重复证明；遇内存不足直接增加合规编译资源，不绕开 kernel。
- 禁止新 `axiom/sorry/admit/native_decide/unsafe`，禁止稿外定理新增工程化证明；难点分类为表达缺口、可补推导、手稿实质数学缺口。
- 只有真实无分析入参的最终 theorem + pinned reproducible build + `#print axioms` 合格才可宣称 1106 无条件形式化完成。

## 4. 当前状态
静态参考 dev 报告：3,821 Lean 模块中 462 在 DevAssembly 静态 imports 闭包；有 91 个 source-only/uncompiled 标记、142 个同路径冲突、P5 新分支尚未核对；这些数字**不是 short 的代码量或 kernel 结论**。short 现在仍是零代码。

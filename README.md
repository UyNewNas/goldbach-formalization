# short — 1106 公式锁与快速形式化

**阶段转换**：`short` 仍为零代码文档基线；`dev-short` 自该基线出发，逐批接入已有编译证据的 **P6 条件化终端 81-module 闭包**与 **P3 E1 局部已编译供应者 29 个增量模块**（共 110 个原有 Lean 模块）。不引入整套 `dev`、P1/P2 的待编译证书或 P3 的未闭合解析命题。

- 数学唯一权威：`UyNewNas/chen-imbalanced-semiprimes` 的 `release/20261106-aixiv@b09e5791235ea2249ebc100db9d728251b276efa`（英文 1106 TeX）
- 证明供应者只读定位：`UyNewNas/goldbach-formalization/dev@477b2a329d47e33a0e38a986e229fecb5cbf68fc`
- 不采用历史 `CURRENT_MANUSCRIPT_MAP.md` 的 2026-10-10 规格覆盖 1106 稿。
- **代码引入条件：某个具体公式缺口被确认 + 供应者 statement 精确匹配手稿 + 确实不可直接复用已验证成果；否则不引入任何代码。**

## 本轮新增的 Lean 实证成果

已在 Lean 4.33.0-rc1 下单独编译 `Short1106Endpoints.lean`，补上 1106 冻结稿 `b=3/4` 的严格 `0.0165H_N` 数值余量及**条件化**终端；详见 [108 公式迁移状态](docs/dev-short/FORMULA_STATUS.md)。真实上下界分析条件仍未消去。

数值附录 F036/F102/F103 的两份**精确有理数严格余量**也已单独通过 Lean 编译，但还没有把数值端点与真实积分/物理系数全部接通；详见 [数字标量验收](docs/dev-short/NUMERIC_SCALARS.md)。

## 文档索引
- [F001–F108 公式锁](docs/FORMULA_LOCK_1106.md)：固定手稿的量词、几何、符号、增益、误差与最终陈述
- [唯一证明供应者锁](docs/PROOF_SUPPLIERS.md)：列出候选供应者路径、固定 blob、剩余数学义务和实际状态
- [108 行公式→供应者表](docs/FORMULA_SUPPLIER_MAP.tsv)：每一行只有一个当前主负责端点，不表示已证明
- [最短闭合计划](docs/FAST_FORMALIZATION.md)：逐个消去真实终端条件，不构建额外通用库

## 最终数学目标
1. `liminf D₁,₂(N)/H_N ≥ c`，`c=49044063/25000000`。
2. `limsup B_b(N)/H_N ≤ K log(1/b)`，`K=8452171/1250000`，`1/2<b<1`。
3. 以 `D_b(N)=D₁,₂(N)−B_b(N)` 导出冻结稿一般结论及显式端点。

**当前状态为 PARTIALLY FORMALIZED / CONDITIONAL**：只迁入已有核验记录的精确源码，主定理仍有真实解析条件。参见 [第一批源码锁](docs/dev-short/IMPORT_AUDIT.md)、[P3 E1 增量源码锁](docs/dev-short/P3_E1_IMPORT.md) 与 [编译要求](docs/dev-short/BUILD.md)。

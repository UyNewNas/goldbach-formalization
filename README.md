# short — 1106 公式锁与快速形式化

**本分支为文档空代码基线**：没有复制 `dev`、`master`、P1–P5 工作分支中的 Lean 源码、脚本、证书数据、构建文件或 .olean。本阶段也不运行 Lean 编译。

- 数学唯一权威：`UyNewNas/chen-imbalanced-semiprimes` 的 `release/20261106-aixiv@b09e5791235ea2249ebc100db9d728251b276efa`（英文 1106 TeX）
- 证明供应者只读定位：`UyNewNas/goldbach-formalization/dev@477b2a329d47e33a0e38a986e229fecb5cbf68fc`
- 不采用历史 `CURRENT_MANUSCRIPT_MAP.md` 的 2026-10-10 规格覆盖 1106 稿。
- **代码引入条件：某个具体公式缺口被确认 + 供应者 statement 精确匹配手稿 + 确实不可直接复用已验证成果；否则不引入任何代码。**

## 文档索引
- [F001–F108 公式锁](docs/FORMULA_LOCK_1106.md)：固定手稿的量词、几何、符号、增益、误差与最终陈述
- [唯一证明供应者锁](docs/PROOF_SUPPLIERS.md)：列出候选供应者路径、固定 blob、剩余数学义务和实际状态
- [108 行公式→供应者表](docs/FORMULA_SUPPLIER_MAP.tsv)：每一行只有一个当前主负责端点，不表示已证明
- [最短闭合计划](docs/FAST_FORMALIZATION.md)：逐个消去真实终端条件，不构建额外通用库

## 最终数学目标
1. `liminf D₁,₂(N)/H_N ≥ c`，`c=49044063/25000000`。
2. `limsup B_b(N)/H_N ≤ K log(1/b)`，`K=8452171/1250000`，`1/2<b<1`。
3. 以 `D_b(N)=D₁,₂(N)−B_b(N)` 导出冻结稿一般结论及显式端点。

**本分支当前状态为 DOCUMENTED / NOT FORMALIZED；任何条件化适配器、SOURCE_ONLY 状态或 copied certificate 都不得写作已证明。**

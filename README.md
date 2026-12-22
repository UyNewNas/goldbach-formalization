# Goldbach 1+1.75 Lean 形式化仓库

[![Language: Lean 4](https://img.shields.io/badge/language-Lean%204-5c2d91)](https://github.com/leanprover/lean4)
[![Lean v4.33.0-rc1](https://img.shields.io/badge/Lean-v4.33.0--rc1-blue)](lean-toolchain)

## 主定理

Slava Chan 的[预印本](https://github.com/UyNewNas/chen-imbalanced-semiprimes)提出：每个充分大的偶数 $N$ 均可写为 $N=p+rq$，其中 $p,q$ 为素数，$r=1$ 或为素数，且 $r\le q^{3/4}$。

对每个固定实数 $1/2<b<1$，稿本的定量目标为

$$
\liminf_{\substack{N\to\infty\\2\mid N}}\frac{D_b(N)}{H_N}
\ge 1.96176252-6.7617368\log(1/b),
\qquad H_N=\frac{C_N N}{(\log N)^2}.
$$

$D_b(N)$ 按满足 $r\le q^b$ 的表示中不同的加法素数 $p$ 计数，每个 $p$ 只计一次，保留 $r=1$ 的表示。稿本不提供有效的 $N$ 阈值。[2026 年 11 月 6 日冻结版（中英文）](https://github.com/UyNewNas/chen-imbalanced-semiprimes/tree/a988cba584d803ae2856a0de50efb582f4f3dd6a/paper/release-20261106)。

**形式化状态：S1（$b=3/4$）核心推导已按混合标准完成验收。** 关键逻辑由 Lean 核验，有限数值由精确 Python 证书核验。本项目的形式化工作到此收尾；这不是整份预印本的全 Lean 内核证明。

## S1 核心推导验收完成（2026-12-22）

**源数学层面：内部独立核证通过（SOURCE_CLOSED，限 S1 的 $b=3/4$）。** 在原稿已登记的无条件解析定理及已审计的精确数值证书的输入边界下，未配对的 S1 证明链在原真实整数支撑与计数函数上接通，得到

$$
\liminf_{\substack{N\to\infty\\2\mid N}}\frac{D_{3/4}(N)}{H_N}
\ge 0.00110208339122363\ldots > \frac{1}{1000}.
$$

因此，每个充分大的偶数 $N$ 满足 $D_{3/4}(N)\ge H_N/1000>0$。上述小数为严格正的精确有理余量的近似显示；证明及精确分数见[独立源数学签收报告](https://github.com/UyNewNas/goldbach-formalization/blob/3d1938e414147b863caf7714ab068d3505cbf064/verification/p1a-line-a-20261130/evidence/S1TerminalUnpairedThreeQuarters20261222/INDEPENDENT_SIGNOFF.md)。本阶段未使用 GRH、配对删除收益、优先细分收益或更高代缺陷表收益。

| 验收层级 | 当前范围与状态 |
| --- | --- |
| F031 冻结单式混合验收 | 完成。[F031 独立签收](https://github.com/UyNewNas/goldbach-formalization/blob/6fb67d90cbbd7bc9d2b43f0d5be479c23633658f/verification/p1a-line-a-20261130/evidence/F031S1HybridAcceptance20261221/SIGNOFF.md)：原 11,308 行精确 Python 复核，复用已核验的 Lean 数学消费者；四项外部有限证书前提在 Lean 声明中仍显式保留。 |
| S1 源数学证明链 | 完成此次内部独立核查，限 $b=3/4$、上述表示数下界及登记的解析输入、数值证书边界。不是外部同行评审，也不是完整 Lean 内核认证。 |
| S1 最小必要混合形式化 | **内部签收完成（S1_HYBRID_ACCEPTED，限 $b=3/4$）。** [混合签收报告](https://github.com/UyNewNas/goldbach-formalization/blob/eaeb5af2166b84d116e5a3625eb383d0c8d05ed6/verification/p1a-line-a-20261130/evidence/S1MinimumNecessaryLeanCandidates20261222/S1-HYBRID-SIGNOFF-20261222.md)。复用历史核心定理，新增七个关键 Lean 逻辑模块与字面终端均通过 M4 严格编译、独立内核重放和标准公理审计。有限数值由精确 Python 证书承担；终端仍明确接受四项数值前提和九项具有独立源证明的实际计数/解析供应命题，后者未全部在 Lean 内核中实例化。这不是无条件完整 Lean 定理。 |
| 1106 原稿的两个更紧指数 | $b=0.74816964$ 和 $b=0.74816865$ 保留为原稿结论，**不纳入本项目的形式化范围，不再安排后续施工或验收**。本次 S1 验收不为这两档或原稿更强的计数下界背书。 |

S1 装配代码已收录至独立构建入口 [`ImbalancedChen.S1`](ImbalancedChen/S1.lean)；原始签收证据保留在独立归档分支。字面终端仍保留已登记的外部输入。下方模块表保留各模块的实际回执，作为历史施工记录；未闭合项不代表 S1 尚待验收，也不再作为后续施工清单。

复查入口与依赖边界见 [S1 装配指引](docs/S1-HYBRID.md)。

## 形式化工程概览

下图表示稿内证明义务如何汇入总装，不是 Lean 文件的导入图。

```mermaid
flowchart TD
    A["A · 精确计数与归一化<br/>D₁₂ = Dᵦ + Bᵦ；源质量、奇异级数、阈值转移"]
    P1["P1 · 原始筛系数与历史树<br/>构造实际父节点、first-exit 权重、历史与覆盖"]
    P2["P2 · 有限数值证书与积分界<br/>核验有理区间、积分下界、证书与误差预算"]
    P3["P3 · 实际筛系数的分布估计<br/>控制同一组实际系数的分布余项及 Fourier–Poisson 误差"]
    P4["P4 · 坏半素数上界筛<br/>衔接正上界筛、实际密度与系数，给出 hUpper"]
    P5["P5 · 陈氏计数下界筛<br/>配对删除、双筛及误差预算，给出 hLower"]
    MAIN["MAIN · 主定理总装<br/>用精确分解以下界减上界，得 Dᵦ 的结论"]
    P1 --> P4
    P1 --> P5
    P2 --> P4
    P2 --> P5
    P3 --> P4
    P3 --> P5
    A --> MAIN
    P4 --> MAIN
    P5 --> MAIN
```

## 模块状态

| 模块编号 | 模块名称 | 状态 | 模块 PR | 最新提交 |
| --- | --- | --- | --- | --- |
| A | 精确计数与归一化 | 组合验收通过，已合入 `master`；[验收回执](https://github.com/UyNewNas/goldbach-formalization/blob/780fe82a232f228e43f353cdf196bf520a847193/verification/part-a/current/RECEIPT.json) | [#9](https://github.com/UyNewNas/goldbach-formalization/pull/9)（已合并） | [`980068c7`](https://github.com/UyNewNas/goldbach-formalization/commit/980068c76fef46adf5974552e51f95625af7e4c0) |
| P1 | 原始筛系数与历史树 | 草稿已收录 4 个验收子节点，整模块未闭合 | [#10](https://github.com/UyNewNas/goldbach-formalization/pull/10)（草稿） | [`1eb38a70`](https://github.com/UyNewNas/goldbach-formalization/commit/1eb38a70d5cd494c3b1d577c8d01659effcdc573) |
| P2 | 有限数值证书与积分界 | 草稿已收录 6 个验收子节点，整模块未闭合 | [#11](https://github.com/UyNewNas/goldbach-formalization/pull/11)（草稿） | [`6f5ce7fd`](https://github.com/UyNewNas/goldbach-formalization/commit/6f5ce7fd0aa2931f3f38553567b7d45cb661cd65) |
| P3 | 实际筛系数的分布估计 | 草稿已收录 3 个验收子节点，整模块未闭合 | [#12](https://github.com/UyNewNas/goldbach-formalization/pull/12)（草稿） | [`e3007ef6`](https://github.com/UyNewNas/goldbach-formalization/commit/e3007ef6bf537e51b0c109bf24264a3d5ea3a955) |
| P4 | 坏半素数的上界筛 | 草稿已收录 2 个验收子节点，完整 `hUpper` 待闭合 | [#13](https://github.com/UyNewNas/goldbach-formalization/pull/13)（草稿） | [`ad78feec`](https://github.com/UyNewNas/goldbach-formalization/commit/ad78feecbe963b34143e16dd0cce999976eef321) |
| P5 | 陈氏计数的下界筛 | 草稿已收录 2 个验收子节点，完整 `hLower` 待闭合 | [#14](https://github.com/UyNewNas/goldbach-formalization/pull/14)（草稿） | [`781f405b`](https://github.com/UyNewNas/goldbach-formalization/commit/781f405b4d6393c17691afe4f98310111d2dc5d6) |
| MAIN | 主定理总装 | [条件式入口已有](ImbalancedChen/CurrentMainTheorem.lean)，无条件验收未完成 | 暂无独立 PR | [`00964560`](https://github.com/UyNewNas/goldbach-formalization/commit/00964560d324de25e602d51ed29f0734e5fc2c4c) |

最新提交按公开入口记录：A 为合并提交，P1–P5 为对应草稿 PR 的分支头，MAIN 为主分支最近一次修改总装源码的提交。分支头不等于验收版本；草稿 PR 收录的局部回执不代表其组合已通过编译、内核重放与公理审计。

## Lean 工具链与依赖

工具链：[Lean 4 v4.33.0-rc1](https://github.com/leanprover/lean4)（见 [lean-toolchain](lean-toolchain)）。下表为主分支 [lake-manifest.json](lake-manifest.json) 的锁定依赖；直接依赖声明在 [lakefile.toml](lakefile.toml)。

| Lake 包 | 仓库 | 固定提交 | 类型 |
| --- | --- | --- | --- |
| `goldbach` | [subfish-zhou/goldbach-lean](https://github.com/subfish-zhou/goldbach-lean) | [`09b97db5`](https://github.com/subfish-zhou/goldbach-lean/commit/09b97db5764ade1246bfb77206baa1b124760958) | 直接 |
| `mathlib` | [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4) | [`e4c91783`](https://github.com/leanprover-community/mathlib4/commit/e4c91783ca8e6a7c693ae624ade32fd22d4e43c1) | 直接 |
| `LeanArchitect` | [hanwenzhu/LeanArchitect](https://github.com/hanwenzhu/LeanArchitect) | [`78dd6684`](https://github.com/hanwenzhu/LeanArchitect/commit/78dd66840d3efe8c824c699fc03381cec817c271) | 间接 |
| `plausible` | [leanprover-community/plausible](https://github.com/leanprover-community/plausible) | [`b1c4a69a`](https://github.com/leanprover-community/plausible/commit/b1c4a69a7e247ab7df20460212001673d74f08c0) | 间接 |
| `LeanSearchClient` | [leanprover-community/LeanSearchClient](https://github.com/leanprover-community/LeanSearchClient) | [`0498c7c0`](https://github.com/leanprover-community/LeanSearchClient/commit/0498c7c070c143a3bf7379f4d99a2c63bb9d9715) | 间接 |
| `importGraph` | [leanprover-community/import-graph](https://github.com/leanprover-community/import-graph) | [`18a90119`](https://github.com/leanprover-community/import-graph/commit/18a90119a5d316358fde6c86e0ca24e59212e32c) | 间接 |
| `proofwidgets` | [leanprover-community/ProofWidgets4](https://github.com/leanprover-community/ProofWidgets4) | [`b1436dc7`](https://github.com/leanprover-community/ProofWidgets4/commit/b1436dc749e722c9920036b52cdc43b3451d0b69) | 间接 |
| `aesop` | [leanprover-community/aesop](https://github.com/leanprover-community/aesop) | [`57d3325b`](https://github.com/leanprover-community/aesop/commit/57d3325be72a842920813bcb40f96a6f7393c185) | 间接 |
| `Qq` | [leanprover-community/quote4](https://github.com/leanprover-community/quote4) | [`ee41917a`](https://github.com/leanprover-community/quote4/commit/ee41917ae11d38479fb8fb24745f7ca4bf0a784d) | 间接 |
| `batteries` | [leanprover-community/batteries](https://github.com/leanprover-community/batteries) | [`41bd267b`](https://github.com/leanprover-community/batteries/commit/41bd267b3f6b7252f6676af46d4ffc6783b64de9) | 间接 |
| `Cli` | [leanprover/lean4-cli](https://github.com/leanprover/lean4-cli) | [`da07ca80`](https://github.com/leanprover/lean4-cli/commit/da07ca808b6718cb2aed14dba154e5a08b8f8ecf) | 间接 |

稿内使用的 PNT（素数定理）与加权 Mertens 输入经 [RealHalfProductMassSuppliers.lean](ImbalancedChen/RealHalfProductMassSuppliers.lean) 从 `goldbach-lean` 复用：[PrimeNumberTheorem.lean](https://github.com/subfish-zhou/goldbach-lean/blob/09b97db5764ade1246bfb77206baa1b124760958/AnalyticNumberTheory/PrimeDistribution/PrimeNumberTheorem.lean) · [MertensTheorem.lean](https://github.com/subfish-zhou/goldbach-lean/blob/09b97db5764ade1246bfb77206baa1b124760958/MathlibNt/SieveTheory/Arithmetic/MertensTheorem.lean)。这两个输入用于未筛源质量，不替代实际坏半素数上界。默认分支构建使用 `lake build ImbalancedChen`；证据复验见 [Part A 复验说明](https://github.com/UyNewNas/goldbach-formalization/blob/780fe82a232f228e43f353cdf196bf520a847193/verification/part-a/current/README.md)。

## 许可证

本形式化仓库目前未发布顶层 `LICENSE`，也未声明统一的许可证。第三方依赖的许可见各自上游仓库；手稿与数值材料见各自发布页面。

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

## 构建与复核

统一入口为 [`ImbalancedChen.S1`](ImbalancedChen/S1.lean)：

```sh
lake build ImbalancedChen.S1
```

[Lean 字面终端](ImbalancedChen/S1LiteralThreeQuartersTerminal.lean)保留已登记的外部输入。精确 Python 证书与源证明见上面的签收报告。原有默认构建入口不变。

[历史工程与回执归档](https://github.com/UyNewNas/goldbach-formalization/blob/7e86b1128ae80f33ad9facceef0635c1aab91289/README.md#形式化工程概览) · [旧文档备份](https://github.com/UyNewNas/goldbach-formalization/tree/archive/pre-s1-review-cleanup-20261222/docs)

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

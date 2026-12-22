# 混合验收说明

验收对象为 2026 年 11 月 6 日冻结稿 *Theorem (1+1.75) on the Goldbach Conjecture*（[固定版本](https://github.com/UyNewNas/chen-imbalanced-semiprimes/tree/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106)）。本说明截至 2026 年 12 月 23 日。

## 范围与证明依赖

| 数学对象 | 验收结论 | 边界 |
| --- | --- | --- |
| 定理 1.1：$b=3/4$ 存在性 | 单独的未配对计数证明，以 $D_{3/4}(N)\ge H_N/1000$ 为终端 | 四项精确数值命题与九项源数学估计仍显式作为 Lean 输入。 |
| 附录 E：有限反馈算子 | 单步、双步有号权，正标记族同一总水平、Buchstab 传递、有限种子与递推 | 有号权的核心整数恒等式由 Lean 核验；解析筛接口、许可族和尺度由源数学核查。 |
| 定理 1.2：固定任意实数 $1/2<b<1$ 的下极限界 | 原始 $c,K$、两条实际计数界、规范化及最终相减均完成混合验收 | 一般定理的 Lean 声明仍接收两条实际计数界作为假设；本次以源数学审查和 Python 证据核查这些输入。 |

本验收既不是全 Lean 内核证明，也不是独立同行评审。其结论为在上述混合标准和所保留的证据范围内未发现未支付的逻辑缺口。不声称从零重证所有引用的解析定理或全量重新生成所有历史数值证书。

## Lean 复查

```sh
lake build ImbalancedChen.HybridReview
```

`HybridReview` 聚合存在性证明的装配、反馈有号权及一般计数传递。两份新增源文件均已在锁定的 Lean 4.33.0-rc1 / Mathlib 版本编译，独立 `leanchecker` 重放通过；装配入口编译通过。新增五个数学声明仅依赖标准公理（`propext`、`Quot.sound`，相应声明另有 `Classical.choice`）。未增加数值纯 Lean 重放或新项目公理。以下为源文件 SHA-256：

| 文件 | SHA-256 |
| --- | --- |
| [单步反馈](../ImbalancedChen/FeedbackOneStep.lean) | `694bbbb7deec7cbc71f879d37c0737ac26ec4587499788bdaee0272b9b0887b7` |
| [双步反馈](../ImbalancedChen/FeedbackSignedBands.lean) | `5e9b4984a802842753028d86864e43fc943d4d971b3da9498177c886fee49d34` |
| [装配入口](../ImbalancedChen/HybridReview.lean) | `9272e1d4d20feb3221ef46513be9308d70a4b20e66baf42e6b720c48db902dc7` |

[存在性证明的既有混合验收记录](https://github.com/UyNewNas/goldbach-formalization/blob/eaeb5af2166b84d116e5a3625eb383d0c8d05ed6/verification/p1a-line-a-20261130/evidence/S1MinimumNecessaryLeanCandidates20261222/S1-HYBRID-SIGNOFF-20261222.md) · [独立源数学核查](https://github.com/UyNewNas/goldbach-formalization/blob/3d1938e414147b863caf7714ab068d3505cbf064/verification/p1a-line-a-20261130/evidence/S1TerminalUnpairedThreeQuarters20261222/INDEPENDENT_SIGNOFF.md)。

## 数值复查

使用[原始数值补充 ZIP](https://doi.org/10.5281/zenodo.23755453)，SHA-256 `dcdd96cddfc28400995275385f75692d6ccfe594fc5b601e6df46e7f30fc5f5b`；其 `finite-construction-data.json` SHA-256 `45491a8bec6323dca8c6155c67debe0d436e677338a05dfa096bb8a86ee706dd`。数据保留原版，不在本仓库复制大文件。

从解压后的数值补充目录，用 Python 3.11+ 执行原稿[数值附录给出的命令](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/numerical-appendix.tex#L23-L63)：

```sh
python verify-package.py
python finite-data/reproduce-data.py --check
python finite-data/verify-finite-data.py
```

这些命令分别核对文件身份、有限数据抽取和递推/几何/精确预算。按附录的命令还可复查有序覆盖、原始数值见证与特定子域；有限复算不代替解析数学输入。

反馈的初始种子 $J_0=1/50$，使用 $J_{j+1}=0.020249+0.13J_j$ 四次，得到 $J_4=0.023273777353>0.02327$。此次独立核查包括 4,166,785 次种子二维定向原始检查、一维有理区间复算、全部 106 个动作的结构及 430 代最终 400 个表项的同步重放。248、312、430 代的使用与实际计数项匹配；不把有限表项当作许可族以外的解析证明。

总预算使用原始有理端点：
- 上筛：四项基准成本减 22 项非负节省；$K-E_{\rm up}-2u>9.6522\times10^{-8}$。
- 下界：原陈氏十一项权、配对删除、原始起始项与有限反馈；$R_{\rm low}-2B_{\rm low}-c>4.9061\times10^{-9}$。

复查保留原始有理区间方向、同一物理系数、父子分块、全负成本覆盖及两个独立误差预算。数值端不是普通浮点近似。

## 源数学核查及档案限制

原稿正上筛采用奇首退出、负下筛采用偶首退出；两条物理系数的方向及密度、素数乘积分布和固定中心计数的接线均已核查。坏半素数按 $r\le q$ 唯一计数，径向积分为 $\log(1/b)$，不额外乘二；与陈氏下界相减得到定理 1.2。所有参数先固定再令偶数中心趋向无穷。

本次精确复算与历史独立核验记录结合使用。少数旧四阶下筛独立输出、五阶历史嵌套档案、第四前缀恢复旧作者源文件和部分旧上筛逐块检查输出未能全部恢复；现存原始见证、独立回执、对应冻结数据、精确总和已核对。尤其五阶历史记录中恢复 24/36 直接原件，独立全输出保留，重新检查了 163251 行及另一侧 679 行。未把这些缺档描述成全新独立逐叶重放，第三方从零独立复现的档案完备度仍有此限制。

本仓库不将两条解析计数估计伪装为 Lean 已内核证明的命题，也不将 $b=1/2$ 或两个更紧指数的专门数值推论列为单独的形式化结论。

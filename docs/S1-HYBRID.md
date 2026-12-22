# S1 混合验收装配（$b=3/4$）

`lake build ImbalancedChen.S1` 构建七个已验收模块的统一入口；项目默认入口也导入该模块。字面终端的名字是 `ImbalancedChen.S1LiteralTerminal.eventually_realDb_threeQuarters_ge_oneThousandth`。

终端保留四项已独立核验的有限数值输入及九项有源证明的计数、解析输入。六个辅助模块并非全部进入终端的 Lean 证明依赖图。不把这套混合验收列为独立、无外部输入的 Lean 定理。精确 Python 数值证书继续从归档报告追溯，本次不重放。

- [独立混合签收报告及精确证书链接](https://github.com/UyNewNas/goldbach-formalization/blob/eaeb5af2166b84d116e5a3625eb383d0c8d05ed6/verification/p1a-line-a-20261130/evidence/S1MinimumNecessaryLeanCandidates20261222/S1-HYBRID-SIGNOFF-20261222.md)
- [冻结源数学签收报告](https://github.com/UyNewNas/goldbach-formalization/blob/3d1938e414147b863caf7714ab068d3505cbf064/verification/p1a-line-a-20261130/evidence/S1TerminalUnpairedThreeQuarters20261222/INDEPENDENT_SIGNOFF.md)
- 下界范围仅为每个充分大的偶数的 $D_{3/4}(N)\ge H_N/1000$；两档更紧指数不纳入。

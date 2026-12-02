# F044 原始 Full87 互素修正源码回溯

验收对象为 `c94b7a26306f624ff593e57fb98c840b28c01ab5` 的
`ImbalancedChen.P3BActualCoprimeMeanCorrection.eventually_original_full87_coprime_correction`。
定理源码和数学内容保持原提交中的精确公式。
[原定理](https://github.com/UyNewNas/goldbach-formalization/blob/c94b7a26306f624ff593e57fb98c840b28c01ab5/docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/P3BOriginalFull87CoprimeMeanCorrection.lean)

## 固定源码来源

- 六项旧对象从 A 线 `ffa1886656a1bd9f47dde64fdddccabf60fbe898` 的主树精确源码重编。五项的全部 12 个可达声明类型和值逐项相同。`P1HistoricalFifthIndexBridge` 复现了历史输入路径 `decl-audit-20261129/p1a-index-check/`，使私有名与宏卫生标识也复现。
- 原先列出的三项缓存变体从已发布的固定文件提取并重编。24 个可达声明的原始类型和值逐项相同，`P5OriginalFifthPhysicalRange.olean` 本身 SHA-256 也相同。A 主树中的三个替代源码在本验证环境分别出现 API、`Label5` 名称歧义和缺少限定名的问题，源码清单指向对应的已验证版本。
- 按实际声明模块递归追踪后，发现历史私有 `sourceIndex` 还读取 `P1HistoricalFifthTypedArchiveShape`。新增的这一项使用同一固定 A 源码包内的原缓存变体 `bc535cf54d970332a80596d77af3ba76549d2aaa`，实际重编通过。
- 找回原第六层 54 分块的历史生成器与编译回执。历史正式构建、独立内核回放和声明审计绑定源码 SHA-256 `e649f4ae271f77a69a9e2dcf12fa0f6a9ec7bb32f7cf905735180ba70564128d`。该次实际产物 SHA-256 `080d9ba3f440644a0ab29e575ce7810e6dd58b1ac4350c1cfe4aa4d09c9ab4f9` 等于 F044 加载的对象 SHA-256。先前验收还逐字节核对了原始 NPY 的全部 55,625,280 字节。
  [历史生成器](https://github.com/UyNewNas/goldbach-formalization/blob/c9d4639569f76433521b4a524e349f226b6d9ef9/ImbalancedChen/P4AOriginalSavedSixthArchive.lean) · [历史回执 Git 清单](https://github.com/UyNewNas/goldbach-formalization/blob/c9d4639569f76433521b4a524e349f226b6d9ef9/docs/p1/20261128/p15-saved-sixth-archive/GITHUB_PARTS.json)

A 源码与历史生成器均按 Git blob 和 SHA-256 标识。按 `compiler/recovered_source_pins.json` 选择六项固定主树源码、四项固定变体和历史生成器即可重现选取过程。每个模块只映射到一个选定对象。

## 验收结果

**F044 SOURCE_CLOSED（固定源码配置）**。向整个已恢复输入配置提交 c94b7a2 的原定理重新编译并独立回放成功。`#print axioms` 的传递结果仅有 `propext`、`Classical.choice`、`Quot.sound`。此前生成的定理对象 SHA-256 仍为 `4b54d058b3458b356496db9be1a398bbb9599f0634eba8ef26657a26b42811e1`。

按声明所在模块递归展开的类型和值依赖图，在旧配置与从固定源码恢复的配置中逐字节一致，共 1,920 个项目声明、248 个模块，SHA-256 为 `200922655f349546a33f7e38618ae80a15fde5f7cb11eb953be5772f9cfdbbbb`。对 IndexBridge 与 TypedArchiveShape 的 154 个可达声明也逐项比较了完整类型、值和引用，两侧全部一致。该验证使用编译器与独立内核实际输出，未重新构建所有已验收的供应模块。

本次闭合 1 条冻结手稿公式。实际原权族的有限 limsup、同一 Full87 `Q/ρ`、`cap = N` 和原始第四层数据均保留。F041、F043、F045 与主线 `hUpper` 仍为 OPEN。完整构建需要固定的 A 线及历史源码配置，独立的 B 分支普通 checkout 的全量构建在本次验证范围之外。

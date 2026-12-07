# 主线 C：F086 固定原子实际系数与 W 连接

## 本轮结果

**一个新模块、三个公开定理通过严格编译、公理审计和独立内核；真实增量对象完成独立目录恢复验证。固定原子的 literal outerSigma 已接到已验收的 W 三组卷积。新增完整原式 F 闭合数为 0，S1 终端闭合数为 0。**

分支 `codex/mainline-c-f072-20261201`，基线 `46b9d1dc0550410d1b4ec434afd106fd4920f35d`。
公式锁 `short@3d34cbc3cd9982c6664e3666f6edf6299f45a458`、1106 稿及稿外输入边界保持不变。
新增文件 378 行，无新定义，含 4 个私有辅助定理；原文件与已有定理签名没有修改。

| 公开定理 | 精确推进 |
| --- | --- |
| `rough_fine_word_squarefree_coefficient` | 对原 fine-label word 的平方自由 rough 产品，Cartesian fibre 大小等于原 `M_res = ∏_I m_I!`；允许重复及非相邻重复 labels。 |
| `retained_whole_slots_eq_physical_atom` | 消去原 rough 阶乘 normalization，对每个固定 prefix 与 small factor，每个保留的 d 在本 word 的产品 image 内恰计一次；同时对齐物理 rank、符号和 β。 |
| `actual_outerSigma_fixed_atom_W` | 将该有限和逐项改写为同一 selected-row 的原 outerSigma，并直接消费 C3 retained W regroup，得到原三组卷积及一界。 |

命名空间：`ImbalancedChen.P5Z.OriginalWPhysicalAtomNormalization`。
第一条是对既有精确计数定理的具体适配，后两条是本轮必要消费者。
`direct-dependency-graph.json` 分开记录 checked type 和 proof value 的直接依赖，并检查六条关键消费边。

## 原式保持与边界

原 `N/cap/w/Z/L`、selected `j`、box policy、row cutoffs、common β、四个 smooth factors、hsep、hdis、htrace 和 computed groups 均保持。
精确 μ fibre 定理的 outside 参数取 **1**，只对 rough d 使用 μ；证明内部的 `d.primeFactors.card = r`
同时对齐原 `(-1)^r` 和 β 的奇偶选择，不另加 rank 假设。
原 residual factorial 仅规范 rough slots，四个 prefix occurrences 不加入额外阶乘；右端三个 group factorials 保持原位。

左端仍为 `rough.filter (fun d => d ∈ DR)`，其中 DR 是当前固定 rough label word 的产品 image。
完整模数测试 `F(q) = if Squarefree q then H(q) else 0` 在物理和式上保留；W 端的 Fret 保留同一平方自由和 retained-rough 测试。
零 β、零 smooth factor、rank 0 与重复 labels 未被新假设排除。没有推出整个 rough support 已被 atom family 覆盖。

## 验收与复用

- 最终源通过 `lean -DwarningAsError=true`；其 SHA256、Git blob、olean 和 ilean 绑定在 receipts 中。
- 新模块通过 `leanchecker --verbose`；三个公开定理的传递公理仅为 `propext`、`Classical.choice`、`Quot.sound`。
- 实际 resolver 检查 1 个新对象和 4 个命名旧对象。唯一直接 import 为 C3 的 `P5OriginalWRetainedRoughSelector`。
- 阶乘归一化复用 `actualPrimeLabelBlocks_moebius_fibre_disjoint`。实际 donor 的历史编译源 SHA 为 `7eb4bfbc5f2d3c01ff43352ba904a87f5a6f12d0520daf442798244de428d508`，与当前 C HEAD 同名源不同；通过旧 checkpoint 及日志绑定真实对象，未把当前源码冒充编译源。
- 局部 word/groupBlocks 适配复用旧证明模式。没有迁移另外两个尚未绑定当前兼容性的缓存对象，没有重建旧依赖或重新计数既有组合数学成果。
- 四次编译保留完整轮次。前两次修正前缀 word 的 definitional equality、function composition 和 fibre rewrite 的显式参数；第三次只剩严格 linter 指出的多余 `ring`，删去后最终源通过。没有因此更改数学陈述或加强前提。

Lean `4.33.0-rc1` / `62eed1db4d67327ec8120be05f1a1b0847d74561`；
mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。
源码沿用隔离 source-only 约定，本轮没有宣称 production 根或全传递依赖重新构建。

## 真实对象包

复用未修改的 cache 工具 `aa43d92eeedb77234f4ab1a4be7aad9dab27341e`。
包中含真实新 `.olean/.ilean`、精确源和证据，依赖此前 C/B 对象及锁定工具链。
backup / inspect / restore / byte verify 通过；独立恢复目录重新解析 imports、输出完整声明/公理并检查目标 kernel，全部通过。
恢复后的审计日志逐字相同。selected-files 工具原有 `lean_verified: false` 保留原值，独立 Lean 验收另有 receipts。

归档：`f086-w-physical-atom-20261207.zip`，378106 字节。
SHA256：`6e6bccaedc30ba5192bfbebc2d620beacc8d0391704138a0005bdd7911040fa7`。
Manifest SHA256：`824ade87f25a1f9deb8cef1466476805fc496ebe3a698d03a3ebc70796c06d44`。
实际包已保存，最后可用编译副本保留；GitHub Release 未发布，当前没有可调用的 Release create/upload 能力。

## 下一必要缺口

本轮仅闭合固定原子内部的原阶乘计数、物理 rank 和 literal outerSigma 消费连接。
整个 rank/label family 的唯一对应、去重、覆盖和计数运输仍未完成；crossing/order/rough-wall 的全族覆盖与预算也仍开放。
同一实际系数上的 SW、signed PP、density/fallback 供应尚未齐备。

`ImbalancedChen.P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers` 的 `h₁₀₁₁`
和随后 `eventual_D12_of_joint_suppliers` 本轮均未实例化。
后续只沿原 atom family 的必要对应和覆盖继续，不扩大解析命题、筛权或 S2 范围。

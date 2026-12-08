# 原 S03：固定权完整全纯 Petersson 基的 packet 聚合

日期：2026-12-09（Asia/Shanghai）。基线提交：
`7398c536b088551d4242dcf77ff7e2ffcfbae1e5`。

本轮只推进原 S03 的一个必要稿内祖先：将已验收的实际单 oldspace
比较汇总回同一固定权的原完整 `formsBasis N (j+1)`。新增一个生产模块
`ImbalancedChen.Part3ActualHolomorphicPacketAssembly` 和一个私有原贡献应用。
完整 H、S03、F041/F043、hUpper、S1 及数值覆盖均不在本轮闭合。

## 已证明的有限汇总

令 `L_A` 表示上一轮已接受的 `packetMap N j A J b`，使用原实际 Forms、
原 cusp-one printed 系数、同一有限 `J`、同一 `b` 和原去相位。新结论是

\[
\sum_i |L_A(\mathrm{formsBasis}_{N,j+1}(i))|^2
\le \Xi^2 d(N)^3 d(A)^2
\sum_i |L_1(\mathrm{formsBasis}_{N,j+1}(i))|^2.
\]

这里 `d(n)` 是代码中的 `n.divisors.card`。原 `A>0`、`A.Coprime N`、
`0<n` 和 `n.Coprime A` 条件保留。没有 `card J` 或 oldspace 块数损失。

证明只做三步：

1. 在既有有限维、未缩放 Petersson 空间内，用已有 Riesz/Parseval 证明
   同一复线性泛函的完整基平方能量不变。以实际 oldspace 向量的
   `Orthonormal` 和 `span = ⊤` 构造拼接基，推出原完整基的精确分块等式。
2. 每块明确调用上一轮公用 `holomorphic_oldspace_packet_le`。
   原系数界 `‖ξ(i,d)‖ ≤ Xi` 和两个 `card ≤ d(N)` 给出
   `#τ · #ι · #τ ≤ d(N)^3`；原全纯 Hecke 界取 `Λ=d(A)`。
3. 按相同标量界有限求和并返回原 `formsBasis`。私有
   `checked_original_holomorphic_formsBasis_cut` 展开成原 printed Fourier 行，
   乘以原非负权 `1/(2*pi)`，保留原 `|k-1| ≤ V` 截断及端点。

## 输入边界

几何分解与原经典低层事实仍显式提供：实际子空间及其基，实际拼接向量
的正交性和完整张成，单位 dilation、展开及展开系数界，原除数基数界，
原全纯 Hecke 界，以及带原 cusp-one 相位的未去相位 ABL 系数关系。
`Xi` 位于 level、权、packet 参数之前；`lam` 位于 `J,b` 之前，且不依赖频率。
本轮没有证明这些外部结论的本体或其统一实例的存在。

所有 packet 能量等式和目标相对能量界均由证明推导，没有输入目标型
能量结论、自由 Fourier 行匹配或新外部公理。公用结论两侧均为原完整
`formsBasis`，并非由部分正交族替换原谱索引。

原稿有限推导来源为已有 `evidence/f041_packet_application_20261208/PACKET_APPLICATIONS.md`
第 3–4 节。检索与准入记录见 `ADMISSION.md`、`ADMISSION_REVIEW.md`、
`BASIS_REUSE_REVIEW.md`、`H_CONSUMER_REVIEW.md`；数学复核见
`MATHEMATICAL_REVIEW.md`。它们保留各自审查时的机器状态，最终状态以本文件
及对应机器回执为准。

## 机器验收

Lean `4.33.0-rc1`，提交 `62eed1db4d67327ec8120be05f1a1b0847d74561`；
Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。

严格编译使用 `-DElab.async=false -DwarningAsError=true`：生产 4.8004 秒，
私有应用 3.6655 秒，2/2 通过。独立 `leanchecker` 2/2 通过。
生产首轮仅在 Riesz 评价等式末尾缺少 coercion 的 `rfl` 收尾；修复后源码
与成功对象绑定，失败日志保留。没有为通过编译改变定理陈述或输入。

完整应用的 type/value 递归闭包为 **66,514** 个声明；项目内 **146** 个声明、
**16** 个模块；未解析引用 **0**；公理只有 `propext`、`Classical.choice`、
`Quot.sound`。对五个直接根保留独立 type/value 引用列表。Lean 审计和独立
Python BFS 均确认 **14 条实际证明值路径**，分别到达四个新证明根、三个
已验收 oldspace 供应者和七个原实际 Forms/Fourier/相位供应者。仅类型可达
不算消费。完整路径见 `ROOT_CONSUMPTION.json`；原图见
`src/holomorphic-assembly-project-edges.json`。审计执行 31.3044 秒。

实际源码与成功对象 SHA-256：

| 模块 | 源码 SHA-256 | `.olean` SHA-256 |
| --- | --- | --- |
| 生产 `Part3ActualHolomorphicPacketAssembly` | `ae55c73ea5754c5313de3ab9310bdae5cdb5c9c05bd00cdf7ac11ee4b684e4c7` | `4099040adf5ed338c25a89dd7482b363cef9f1450f78dbac864b1c7d122309f3` |
| 私有 `HolomorphicAssemblyApplicationCheck` | `ea9f49ba42dec77ebea27e5b65113fe5089efa83e74cc400c94d1f9b61e96ace` | `14651254d35cef1675ff0961f4ba039fbbcf5be17a8740b60f0d2552fb05eb0c` |

本轮只产生两个新模块的四个真实 `.olean/.ilean` 对象。旧模块重编为 0，
父对象不重复打包。父增量 `f041-holomorphic-oldspace-20261209.zip` 的 SHA-256：
`54841cd95c6162be0a6625b7c43dd762a04ba1ea23f06a4caca427e05cc4ea1a`。
父缓存身份和当前对象哈希见 `REUSE_SOURCE_BINDINGS.json`；逐文件哈希和
源码/对象对应见 `source-object-manifest.json`；恢复方法见 `RESTORE.md`。
`archive-summary.json` 和 `restore-record.json` 是打包后生成的外部回执，
不放入其自身正在绑定的归档。GitHub Release 状态另列，不由本地恢复代替。

## 精确进度与下一缺口

本轮新增 **1 个必要稿内祖先**：原实际固定权完整基 packet 聚合。
两条公用声明、私有能量/标量 helper 和私有贡献应用共同服务于这一个步骤，
不能分别累计为多个完整公式。完整原 F 公式、S1 和数值覆盖增量均为 **0**。

仍需在同一原对象上完成经典分解和统一系数界的实际实例、原 `H/k/RH`
及测度识别、跨全纯权聚合、Maass 部分、正 `δ` 下已有除数吸收的实际调用
和最终统一 `CR`，再接回保留完整 `hDiscretePacket` 的
`regularPacket_of_discrete`。既有跨权 `holSpectrum` 供应者已定位，后续应
复用；本轮有界读取没有找到它与泛型 H 数据的完整可调用识别。

F043 原 `Above(H_N,D_N)` signed tail 及其余 hUpper 义务保持 OPEN。
原八字段 `ClassicalInputs` 和 `B_EXTERNAL_INPUTS.json` 不变；S2 保持冻结。

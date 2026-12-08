# B / S03：原 H 原子测度与有限截断 packet

基线：`664bea4ff50795021dd9a25bc450833a406ba07b`。  
分支：`codex/line-b-m001-actual-s1-20261201`。  
活动路线：主线 B，S1 `b=3/4`；S2 保持冻结。  
本轮状态：**strict 2/2、独立 kernel 2/2、完整闭包及实际证明值消费审计均通过。**
归档和新目录恢复的最终实测身份由包外 `archive-summary.json`、
`restore-record.json` 与 `ARTIFACT_DELIVERY.json` 单独记录。

## 本轮完成范围

本轮把已验收的固定权完整 Petersson 基比较，连接到原 canonical H 原子
测度在原高度 cutoff 下的 packet 积分。新增工作限于这一必要稿内步骤：
实际 H 行的身份、截断后的内部可积性、原原子积分到有限完整基和的恒等式，
以及正负两个符号下的截断 H 比较。

本轮真实消费者是私有声明

```text
ImbalancedChen.Part3.M001.F041Drappeau20261203.checked_original_holomorphic_measure_packet
```

其来源为 `HolomorphicMeasureApplicationCheck.lean`。它消费本轮公开
`holomorphic_packet_integral_le`，后者通过实际完整基和消费上一轮
`ActualHolomorphicPacket20261209.holomorphic_formsBasis_packet_le`。
**这个私有实际应用尚不是完整 F041 根对新供应者的消费证明。** 原
`regularPacket_of_discrete` 中的完整 M+H 输入和最终统一 CR 仍待接合。

## 原对象、积分与有限和

全纯索引始终是既有完整基的字面 sigma family：

\[
H_N=\Sigma_{j:\mathbb N}\mathrm{BasisIndex}\ N\ (j+1),
\qquad k(j,i)=2j+2.
\]

在原 `Index N M H_N` 中，以
\(\iota_H(p)=\mathrm{inr}(\mathrm{inl}(p))\) 表示原 H 分支嵌入。
实际测度为原 `regularMeasure` 的 H 原子项

\[
\mu_H
=\sum_{p\in H_N}
  \operatorname{ofReal}\!\left(\frac1{2\pi}\right)
  \delta_{\iota_H(p)}.
\]

cutoff 保留原 `spectralCut (regularHeight t (holomorphicWeight N)) V`。
在 H 原子上，它恰为

\[
|k(p)-1|\le V,
\quad\text{即}\quad |(2(j:\mathbb R)+2)-1|\le V.
\]

私有 `holomorphicWeights V` 用 `range (⌈V⌉₊+1)` 后再过滤这个**相同的**
原条件。原条件蕴含 `j≤V≤⌈V⌉₊`，因此有限 carrier 不遗漏任何保留权，
也不放大原 cutoff。每个保留权都使用原 `formsBasis N (j+1)` 的全部向量。

`holomorphic_cut_integral` 在内部证明任意实值函数 `F` 对此 restricted
H measure 可积，并得到

\[
\int_{|k-1|\le V}F(v)\,d\mu_H(v)
=\frac1{2\pi}
  \sum_{j\in\mathrm{holomorphicWeights}(V)}
  \sum_{i:\mathrm{BasisIndex}\ N\ (j+1)}F(\iota_H(j,i)).
\]

证明以原 cutoff 的 indicator 和有限 sigma carrier 支付加权范数的有限
支持，再调用固定 Mathlib 的 `integrable_sum_dirac`、
`integral_sum_dirac`、`tsum_eq_sum` 与 `Finset.sum_sigma`。
可积性和积分身份都不是输入假设，也不依赖 Bochner 积分在不可积情形下的
默认值。这个有限高度步骤不需要新的无限谱收敛估计。

## 原行、两种符号与同一损失

`holomorphicRow` 使用原实际 `formsBasis` 向量、`sieveCoeff`、
`originalFrame` 和 printed factorial 归一化。`one=true` 时原 frame 就是
`cuspOneMatrix`，因而它直接接已有 `printedCoeffMap` / `packetMap`。
没有任意系数行族或自由 `hRowsMatch` 输入。

两边始终使用同一个任意有限 `J`、同一组 `b`，以及原 `signedRow` 和
`dephase`。同一有限和内部的相消保留。

- **`s=+1`：**在每个保留权的完整基上直接复用已验收的
  `holomorphic_formsBasis_packet_le`，再按原非负原子权求和。
- **`s=-1`：**原 `row` 的 H 分支在非正整数频率按定义延为零，因此 H
  原子上的 packet 和相应积分均为零。这里不把 Maass 或连续分支断言为零。

令 \(d(m)\) 表示正约数个数，最终相对损失保持为

\[
\boxed{\Xi^2 d(N)^3 d(A)^2.}
\]

同一个 `Xi` 位于所有权、分解与 packet 参数之前。有限权求和不增加
`V`、`card J`、权数或 oldspace 块数因子，也不改动原 `1/(2*pi)`。
原 `A>0`、`A.Coprime N` 和 `n∈J ⇒ n>0 ∧ n.Coprime A` 条件保持。

## 继续显式保留的原经典输入

本轮证明没有构造以下原外部经典数据的全局实际实例：

- 每个权下实际 oldspace 向量拼接的正交性和满张成；
- 实际 dilation 的单位范数、oldspace 基展开及其系数；
- 原统一 `Xi` 系数界，以及基和 dilation 索引的原约数基数界；
- 原全纯 Hecke 因子界；
- 实际 `sieveCoeff` 上保留原 cusp-one 相位的逐频率 coprime ABL 关系。

这些都是原实际向量、展开、标量与逐频率关系；没有相对 packet 能量界、
可积性或积分相等作为前提。单块 Cauchy–Parseval、相位取消和上一轮同权
完整基比较均复用已接受证明，不重复登记为本轮新增数学。

| 完整任务或覆盖 | 本轮关闭增量 |
| --- | ---: |
| 完整 H 经典实例 | 0 |
| 完整 trace 谱绑定 | 0 |
| Maass packet | 0 |
| 最终统一 CR 吸收 | 0 |
| 完整 S03 / F041 | 0 |
| 完整 F043 | 0 |
| `hUpper` / S1 根 | 0 |
| 数值 coverage | 0 |

原八字段合同、外部登记和 S2 均保持。本轮登记
**一个必要稿内 H 截断测度汇总步骤**；不能据此将上述任务改为闭合。

## 对象交付与父缓存

本轮只编译一个新生产模块和一个私有实际应用；交付脚本逐项检查四个真实对象：

| 模块 | 角色 | `.olean/.ilean` 数 |
| --- | --- | ---: |
| `ImbalancedChen.Part3ActualHolomorphicPacketMeasure` | `new_production` | 2 |
| `HolomorphicMeasureApplicationCheck` | `new_private_acceptance_only` | 2 |

旧依赖实际重编为 **0**，旧源恢复对象为 **0**。父缓存只读复用，不新建
缓存框架，不恢复历史 `PrintedHolomorphicRegularNorm` 的 general sieve 链。

固定 Lean `4.33.0-rc1`，commit
`62eed1db4d67327ec8120be05f1a1b0847d74561`；Mathlib commit
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。

父接受提交为 `664bea4ff50795021dd9a25bc450833a406ba07b`，父归档为
`f041-holomorphic-assembly-20261209.zip`，已登记 SHA256：

```text
a2463bbc0948811d8879478669391684e44b965870f204993b2c77574bbd348d
```

父目录为 `/workspace/b-f041-holomorphic-assembly-20261209-r1`；本轮工作
目录为 `/workspace/b-f041-holomorphic-measure-20261209-r1`。
父 `lean-path.txt` 的实测 SHA 写入 `setup-record.json`，归档与恢复脚本均
按实际字节复核该值。新包命名为
`f041-holomorphic-measure-20261209.zip`。

## 最终机器验收表

以下结果来自真实编译、独立内核、完整闭包与独立 Python 路径核对。对象
交付和恢复的自校验回执在包外保存，避免将归档自身哈希写进归档。

| 项目 | 最终结果 / 数量 | 耗时或身份 |
| --- | --- | --- |
| 新生产模块严格编译 | PASS | 29.459009925 s |
| 私有实际应用严格编译 | PASS | 23.102471705 s |
| 两模块独立 `leanchecker` | PASS，2/2 | 12.097137523 s / 9.539627318 s |
| 原私有应用 type/value 闭包审计 | PASS | 33.358911237 s |
| 闭包声明数 / 未解析数 | 67,706 / 0 | 项目 350 声明 / 46 模块 |
| 最终公理集 | 标准三公理 | `propext`, `Classical.choice`, `Quot.sound` |
| 直接检查根 | 7 | 6 个生产证明和 1 个私有应用 |
| 必需 value-only 消费路径 | 23 | 6 个新证明、4 个实际定义、13 个既有供应 |
| 可选别名真实 value 路径 | 2 | `HolomorphicIndex` 与原 `signedRow` |
| 复用源 / 对象绑定 | 9 项匹配 | 2 直接 import，7 传递供应 |
| 旧依赖实际重编数 | 0 | 原缓存对象哈希匹配，不冒称旧模块本轮重编 |
| 对象交付清单 | 2 模块 / 4 个真实对象 | 由 manifest 和归档脚本强制逐项检查 |
| zip 身份与 payload 哈希 | 包外实测回执 | `archive-summary.json` / `ARTIFACT_DELIVERY.json` |
| 新目录隔离恢复与严格导入 | 包外实测回执 | `restore-record.json` / `restore-import.log` |
| `TERMINAL_DELTA` | 1 个必要稿内祖先 | 完整 H/S03/F041/F043/hUpper/S1/coverage 增量 0 |

以上两项严格编译对应的源 SHA256 为：

- 生产：`c16ef5e8332a0c94ea836983d828cdcf65b774df38337939236f3b4f96214882`。
- 私有应用：`b879c2e05b060582f3ab259c296764d4ff7eb8d60cfd0eccca1cf449138fb173`。

验证任务为 `36c9195138c94c7390e3a43e56bf5eae`。全部路径沿项目声明的
proof value 边构造，单纯 import 或只在类型出现均不计为实际消费。
归档包含失败的局部 elaboration 尝试日志；最终 source/object 身份仅取
哈希匹配且 exit code 为 0 的严格编译记录。应用最后所需修复为显式
展开 `PNat.val`，没有替换测度实例或改变数学前提。

## 证据文件与复核入口

准入与复用边界见同目录 `ADMISSION.md`、`ADMISSION_REVIEW.md`、
`H_BINDING_REUSE_REVIEW.md`、`H_BINDING_SOURCE_METADATA.json`、
`MEASURE_REUSE_REVIEW.md`、`MATHEMATICAL_REVIEW.md`。限定 API 实测记录为
`API_PROBE.txt`；这些文件在包装脚本中均为必需 payload。

最终机器回执包括 `compile-records.json`、`kernel-records.json`、
`audit-record.json`、`src/holomorphic-measure-closure.json` 和
`src/holomorphic-measure-project-edges.json`。`ROOT_CONSUMPTION.json` 记录原
私有实际应用到本轮证明及旧供应者的实际 proof-value 路径；
`REUSE_SOURCE_BINDINGS.json` 绑定实际父缓存对象；`TERMINAL_DELTA.json`
记录准确局部增量及仍开放的原目标。

归档与恢复沿用已有 `archive_increment.py`、`restore_increment.py`，
命令和固定父缓存要求见 `RESTORE.md`。`src/RestoreCheck.lean` 核查六个生产
证明根与一个私有实际应用，并输出对应公理集。最终归档后的实测结果由
`source-object-manifest.json`、`archive-summary.json`、
`restore-record.json` 和 `restore-import.log` 保存。

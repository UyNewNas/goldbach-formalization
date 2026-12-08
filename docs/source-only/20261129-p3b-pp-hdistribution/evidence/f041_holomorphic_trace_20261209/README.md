# 原 sourceTrace 的 H 两项：同族归一化与完整谱和

日期：2026-12-09（Asia/Shanghai）。基线：
`768f10dc36e35f867126a65f79ebd53581226883`，分支
`codex/line-b-m001-actual-s1-20261201`。范围仍为主线 B、S1 `b=3/4`、
原 F041/F043 共享路线；S2 冻结。

**本轮支付原 `sourceTrace` 的两个 H 义务：同一实际全纯行的加权范数
可和性，以及原加权全谱和与 `holSpectrum` 的身份。** 正号保留原两 cusp、
频率次序和 `1/(2*pi)`；负号由原 H multiplier 归零。
唯一私有应用以这两项构造原 `sourceTrace`，再调用原 `termwise_trace`。
Maass 可和、逐 cusp 连续项可积和原完整 native 几何 trace 等式仍显式保留。

只新增一个生产模块 `ImbalancedChen.Part3ActualHolomorphicTrace` 和一个
私有验收模块 `HolomorphicTraceApplicationCheck`。既有四源的原字节恢复
及 26 个历史对象复核单列为恢复成本，不算新的数学节点。

## 1. 原式和实际对象

冻结稿为
[analytic-appendix.tex](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/analytic-appendix.tex)，
定位 `app:classical`、`ana:regular-norm`。原文件的 CRLF 字节已保留核对：
Git blob `7cf3bbb16cd8924565eb439e474e0674f04631da`；SHA256
`e2d46ac61f2ae2add02a9c432bc4defec3fd3449230e586d5445a44da01d1548`。
完整来源记录见 `MANUSCRIPT_SOURCE.json`。

继续使用上轮同一组定义：

```lean
HolomorphicIndex N := Σ j : ℕ, BasisIndex N (j + 1)
holomorphicWeight N v := 2 * v.1 + 2
```

`holomorphicRow` 是原完整 `formsBasis` 上的 printed Fourier 行；
`originalFrame true` 为 cusp-one，`originalFrame false` 为 infinity。
物理 mark `m` 位于未共轭的 cusp-one 行，自然频率 `n` 位于共轭的
infinity 行，因此原 `basisTerm` 的顺序为 **`N n m.natAbs`**。
这里的 `regularAtom` 没有 packet 的 `dephase`，本轮也没有添加该因子。

## 2. 新证明的准确内容

令 `v=(j,i)`、`k=2j+2`，从已有 `sieveCoeff_eq_scaled_R` 得到两行共同的
实数乘子

\[
\alpha_j=
\sqrt{\frac{(2j+1)!}{(4\pi)^{2j+1}}}\,(4\pi)^{j+1},
\qquad \alpha_j^2=4\pi\Gamma(2j+2).
\]

原 H multiplier 的系数为 `2`，原测度权为 `1/(2*pi)`，因而

\[
\frac1{2\pi}\,2\alpha_j^2=4\Gamma(k).
\]

结合两 cusp 的共轭位置，正自然 mark 的实际逐项恒等式为

\[
\left(\frac1{2\pi}:\mathbb C\right)
G(\mathrm{inr}(\mathrm{inl}\,v))
=\operatorname{basisTerm}(N,n,m,\Phi;j,i).
\]

其中 `G` 是原 `regularAtom`，`Φ = spectralTest ell Y`。负整数 mark
使原 `decide (m < 0)` 分支的 H multiplier 为零。

| 声明 | 作用 |
| --- | --- |
| 私有 `holomorphic_trace_scale_sq` | 原 printed 乘子的 Gamma 标量恒等式 |
| 私有 `holomorphic_trace_row_scaled` | 两个原 frame 上实际行与 `frameR` 的身份 |
| `holomorphic_trace_atom_positive` | 包含原 `1/(2*pi)` 的正号 `basisTerm` 身份 |
| `holomorphic_trace_atom_negative` | 原负号 H 原子为零 |
| `holomorphic_trace_sum` | 原完整 H 加权范数可和与正／负谱和身份 |

主定理保留 `N>0`、`Y>0`、`m≠0`、`n>0`，其 H 结论为

\[
\operatorname{Summable}\left(v\mapsto
\frac1{2\pi}\,\|G(\mathrm{inr}(\mathrm{inl}\,v))\|\right),
\]

\[
\sum_v\left(\frac1{2\pi}:\mathbb C\right)
G(\mathrm{inr}(\mathrm{inl}\,v))
=\begin{cases}
\operatorname{holSpectrum}(N,n,|m|;\Phi),&m>0,\\
0,&m<0.
\end{cases}
\]

它没有 `hSource`、完整 trace、自由行匹配、目标能量界或额外可和性参数。
完整权二族 `j=0` 包含在原 sigma 标签中。

## 3. 收敛直接复用现成供应

正号直接调用既有
`OriginalHolomorphicWeightSum20261112.holomorphic_absolute`，得到同一
`Σ j, BasisIndex N (j+1)` 上逐标签的范数可和。新逐项身份把它转为原所需
的 `w * ‖G‖`，其中 `w=1/(2*pi)`；没有把权重平方。

然后经 `Summable.of_norm` 得到复项可和，再用 `Summable.tsum_sigma`
和 `tsum_fintype` 合法重排，结果正是既有 `holSpectrum`。没有重建无限
谱收敛；也没有用 `weighted_petersson` 的分组范数可和替代逐标签绝对可和。

## 4. 真实消费者和保留输入

唯一私有应用 `checked_original_holomorphic_trace` 消费新定理的两个
结论，填入原 `sourceTrace`，调用原 `termwise_trace`，取得原
`regularMeasure` 的可积性与积分 trace 形式。其余原输入明确为：

- 原 Maass 加权范数可和性；
- 每个原 `Parameters N` cusp 的 `nativeContinuous` 可积性；
- 原完整 native 几何 trace 等式，H 项写为上述原 `holSpectrum`／零。

最后一项仍含同一 `G` 的 Maass 和、原 `1/(4*pi)` 连续项及
`exceptionalSum`。本轮证明 H 项的身份，未证明该完整几何等式。
完整 F041 根尚未消费此局部增量，不能据此登记完整 F041 已闭合。

## 5. 实测验证

| 验证 | 结果 |
| --- | --- |
| 新生产与私有应用 strict | 2/2，`-DElab.async=false -DwarningAsError=true` |
| 四个既有原字节模块 strict 恢复 | 4/4，源码 blob 保持不变 |
| 上述六模块独立 `leanchecker` | 6/6 |
| 选定历史缓存逐模块独立 `leanchecker` | 26/26；没有重新编译这 26 个模块 |
| 私有应用完整 type/value 闭包 | 82,131 个声明 |
| 项目闭包 | 1,535 个声明，152 个模块 |
| 未解析引用 | 0 |
| 公理集 | 仅 `propext`、`Classical.choice`、`Quot.sound` |
| 直接审计根 | 6 |
| 必需实际 value-only 路径 | 18/18 |
| 五个定义／别名的实际路径 | 5/5，均由实际图核实 |
| 既有供应源／对象身份 | 35/35：4 恢复、26 历史缓存、5 父层供应 |

五个观察项为 `basisTerm`、`holSpectrum`、`HolomorphicIndex`、
`sourceTrace`、`regularMeasure`；它们本轮均有实际 value 路径。
Python 独立从记录的 value 边重建消费路径，没有用 type 引用替代。
没有 `sorry`、新公理、`native_decide`、`unsafe` 或关闭告警的绕过。

最终源／对象身份：

| 模块 | 源 SHA256 | `.olean` SHA256 |
| --- | --- | --- |
| `Part3ActualHolomorphicTrace` | `23325f28315c844768458dc364a15ad90bbf48336d24b5021b66ccdeaeee4b74` | `05d986318f625ecaf6b0cd23e121aef7e87e267ec7d0a7d3b1e98622073fb550` |
| `HolomorphicTraceApplicationCheck` | `49fd21b060c2cd536d69a559aefeddf628b7002408330bca7ace4d1e5e92e5b8` | `cb49265b4a7163c22351cef195b64a8bc32feec159935fad628ceee8aa46b1e3` |

生产 strict 耗时 4.378 秒，私有应用 3.450 秒；独立内核分别为
11.043 秒、10.992 秒。完整闭包审计耗时 39.976 秒。失败候选与缩小的
cast 诊断日志保留，最终成功记录以源码和对象哈希精确匹配。

## 6. 有界恢复与交付

父缓存缺少的原源链固定为 `PeterssonHighStrip → HighStripFourierMass →
HolomorphicBasisMass → HolomorphicWeightSum`。四源共 27,809 字节，均按
当前 Git blob 原样恢复。其上游只选取 import 必需的 26 个历史 `.olean`
（11,673,464 字节）；对应源码全部匹配当前基线，缺失边界为零。
已有父层 Petersson space／pretrace 对象继续优先使用。

`f041-holomorphic-trace-20261209.zip` 保存 32 份模块源码及 38 个真实对象：
本轮严格编译的 12 个 `.olean/.ilean`，加 26 个历史 `.olean`。
历史对象单独标记、单独复核，不伪称本轮 strict 编译；旧恢复不计新数学。
整个 214 模块历史库、父缓存和 Mathlib 不重复打包。

归档的逐文件哈希与新目录恢复导入由 `archive_increment.py`、
`restore_increment.py` 执行；实际最终结果和归档 SHA 见同目录
`archive-summary.json`、`restore-record.json`、`ARTIFACT_DELIVERY.json`。
后两类交付回执在归档完成后生成，避免把归档自己的哈希写进自身。
GitHub Release 二进制上传未提供可调用接口，不能记作已上传。

Lean 固定 `4.33.0-rc1`，commit
`62eed1db4d67327ec8120be05f1a1b0847d74561`；Mathlib 固定
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。
完整恢复方法和对象角色见 `RESTORE.md`。

## 7. 增量与下一缺口

本轮计 **1 个必要稿内 H trace 同族绑定祖先**。原八字段与
`B_EXTERNAL_INPUTS.json` 原字节、外部定理本体边界及 S2 保持不变。

完整 H 经典实例、原 Maass 部分、完整 native trace 输入、M+H 汇总和
最终统一 `CR`，以及完整 S03/F041/F043/`hUpper`/S1 仍开放；数值覆盖
增量为 0。后续直接复用已接受的 H cutoff packet 与本轮 H trace 供应，
继续支付同一实际谱族的原经典适用性和剩余分量，不重证这些已付步骤，
不把未证稿内命题转成新外部输入。

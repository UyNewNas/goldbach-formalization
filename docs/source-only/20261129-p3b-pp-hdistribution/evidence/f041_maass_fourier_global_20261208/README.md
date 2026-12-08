# 主线 B：同一 Maass 代表的全正高度 Fourier 行已接入原 B15

基线为 `f279e1c85229a0104da877ee335d61bc60ce913e`，分支为
`codex/line-b-m001-actual-s1-20261201`。本轮只推进 S1（b=3/4）所需的
原 F041 同谱适用性中的一个局部缺口。

**新增结果：同一个原商空间代表 U 的非零 Fourier 系数，在全部 y>0 上
由一个固定系数 R 表示；该系数已经被原 Maass 异号 B15 的实际应用消费。**
这关闭一个必要的局部高度范围缺口。新增完整冻结公式、S1 终端与数值证书
覆盖均为 **0**；F041、F043、完整 hUpper 和原八字段结构绑定仍 OPEN。

## 1. 精确新增命题

公开供应者位于
`ImbalancedChen/Part3ActualImaginaryMaassFourierGlobal.lean`：

```text
ImbalancedChen.Part3.ActualImaginaryMaassFourierK20261026b.
  actual_normalized_cusp_frameFourier_eq_unique_imaginaryK
```

对同一 level N、归一化 cusp g 和原商空间代表 U，保留 U 的 quotient L²
条件，以及其原 chart pullback 的 C²、单位周期和特征值 `1/4+tau²` 的
Laplace 方程。对每个非零有符号频率 n，证明

\[
\exists! R\in\mathbb C,\quad\forall y>0,\qquad
\operatorname{frameFourier}(U,n,y)
=\operatorname{orderRadial}(n,i\tau,y)\,R.
\]

这里使用原 `orderRadial`，其归一化为

\[
\operatorname{orderRadial}(n,\nu,y)
=2\sqrt y\,K_\nu(2\pi|n|y).
\]

没有另选 U，没有引入自由 Fourier 形状或系数 ODE 前提，没有把逐点 y>0
的恒等式改成几乎处处恒等式。原特征基及其 native 数据尚未由本轮构造。

## 2. 原供应者复用与新增推导

原稿锚点为冻结 `analytic-appendix.tex` 的经典谱输入和原归一化，版本
`chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`，
blob `7cf3bbb16cd8924565eb439e474e0674f04631da`。本轮沿用已有源层适用性
记录；没有重做 S01–S08 文献审计或稿外定理本体。

直接复用的实际 Lean 声明是：

| 供应者 | 本轮用途 |
| --- | --- |
| `ActualImaginaryMaassFourierK20261026b.actual_nonzero_coefficient_eq_unique_imaginaryK` | 原 imaginary K 在 y>Y 的唯一表示 |
| `NormalizedCuspHighTailMeasure20261026b.normalized_cusp_quotient_raw_strip_energy` | 同一 quotient U 对每个 Y>0 的原 strip 能量 |
| `NormalizedCuspCompactFourierFubini20261026b.frameFourier_positive_height` | 原 frameFourier 与原周期积分的精确对应 |
| `ActualRealMaassFourierK20261026a.actual_nonzero_coefficient_eq_realK` | 已有全正高度实阶分支 |
| `Part3.M001.f041B15_opposite_trace_of_maass_basis` | 未改写的原 B15 消费者 |

新增推导只需一次重叠唯一性论证。先在 Y=1 取唯一 rho。给定任意 y>0，
令 `Y'=min(1,y)/2`；原 L² 供应者给出该 strip 的有限能量，旧分类定理
给出其系数 c。由于 Y'≤1，c 与 rho 在 y>1 上表示同一个原系数，旧唯一性
便给出 c=rho。这将同一个 rho 延伸到全部正高度。

再以原 Icc/Ioc/Ico 积分端点的零测性，把 `coefficient` 对齐到同一个 U 的
`frameFourier`。由于原径向因子含 2，准确取 **R=rho/2**。唯一性也由原
rho 唯一性推出，不增加新的 K 非消失假设。

## 3. 实际消费、量词与边界

`MaassFourierBasisApplicationCheck.lean` 是验收专用文件，两个辅助声明为
private。它在同一 `basis / U / lambda` 上，按原 `maassOrderAt` 分类：

- `lambda≥1/4`：调用本轮虚阶结果，包含 lambda=1/4 的零阶端点。
- `lambda<1/4`：直接调用已验收的实阶结果，采用同一 R=rho/2 归一化。

`checked_original_b15_from_native_cusp_PDE` 先固定 level、原 basis、其 U 代表
与 lambda，以及 `hU/hBasis/hu/hp/hPDE`，然后一次选择
`R : Bool → ι → ℤ → ℂ`，最后才量化所有算术原子、分块、网格、尺度、
模式及符号参数。两个 cusp 使用同一 U 和 lambda。

应用的 B15 结论从 `let D` 到结尾与旧定理逐字一致，原 `h(q)<0` 过滤、
相位、连续项和异常／正规谱标量保持。末句实际调用原
`f041B15_opposite_trace_of_maass_basis`；完整 type/value 闭包要求该消费者、
两个新供应者及四个原分类／strip/B15 供应者都被消费。

**本轮只在这个原 Maass 异号应用中供应 hFourier。** 它不构造完整实际
cusp eigenbasis，不处理 holomorphic 家族，不补齐完整双符号 `sourceTrace`，
也不构造八字段 `ClassicalInputs` 的值。当前 F041 production 根的证明体
尚未因此消费新供应者；此次实际消费根是上述私有原 B15 应用。

## 4. 必要的旧模块兼容修复

实际联合导入发现两个旧模块各自声明同一个
`ComplexOrderKBridgeSourceOnly.complexOrderK_real`。两者右端的 root 与
nested `realOrderK` 定义为同一积分，但重复全局声明阻止实谱、虚谱及 B15
同处一个环境。

最小修复涉及两份旧源：

- `Part3ActualGeneralKRightEndpoint.lean` 导入现有
  `Part3RealOrderKPositiveLaplace`，复用其恒等式；保留旧 root endpoint
  定义与命题，并在一处 simp 中显式展开两个定义。
- `Part3ActualImaginaryKNonzero.lean` 将旧 root namespace 的 open 写成
  显式 `_root_`，消除新导入后的名字歧义。

没有重证 K 理论、重命名公共数学声明或改变原 B15。7 个受影响的旧模块
重新编译；其最终对象与修复前的恢复对象分别记录。此项是集成修复，不计
新增数学进展。

## 5. 验收与成本

- 新公开供应者和实际应用均以
  `lean -DElab.async=false -DwarningAsError=true` 定向编译通过。
- 新的 2 个模块与恢复的 18 个必要旧模块，共 20 个对象模块，分别通过
  独立 `leanchecker`。没有重建整个 B 分支或祖先库。
- 实际应用的完整 type/value 闭包：**84,943** 个声明，type refs **15,694**，
  value refs **84,132**，project declarations **3,471**，涉及 **327** 个
  project modules；unresolved **0**。
- 公理恰为 `propext`、`Classical.choice`、`Quot.sound`。这个检查不解除
  原 basis/native 数据等显式参数。
- 工具链保持 Lean 4.33.0-rc1，Lean commit
  `62eed1db4d67327ec8120be05f1a1b0847d74561`，Mathlib commit
  `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。

原 imaginary 分类、strip 能量和 real 分类的对应对象在当前可访问缓存中缺失，
故定向恢复 18 个已验收旧模块；其源 blob 在基线逐个核对。其余依赖复用已有
1091 模块清单及原缓存。此成本显著小于重写 ODE、K 分类、strip 几何或新的
谱接口。缺失对象恢复、7 模块兼容重验、新数学与最终验收分别存证，不能把
20 模块核验称为 20 项新增证明。

本轮只有一个数学候选。原公开证明首次编译即通过；后续反馈来自旧对象
可用性、重复声明、名字解析和一处多余 tactic。修复未改变新增数学目标。
所有失败及最终成功日志保留；精确命令、耗时、资源与对象哈希见 JSON receipts。

## 6. 对象归档与下一缺口

增量归档 `f041-maass-fourier-global-20261208.zip` 包含上述 20 份源码、40 个
真实 `.olean/.ilean`、审计代码、完整 project edges、日志和恢复脚本。
`source-object-manifest.json` 逐项绑定最终源码、编译、kernel 与对象哈希。
恢复依赖已有 pinned 祖先缓存；新目录严格导入结果见 `restore-record.json`。

当前连接器未提供 GitHub Release asset 上传操作，因此不会把此包报告为
已上传 Release。可用包、SHA256、恢复结果与发布状态单独见
`archive-summary.json` 和 `ARCHIVE_AVAILABILITY.json`。

| 项目 | 本轮后状态 |
| --- | --- |
| 同一 U 的 imaginary Fourier 全正高度唯一表示 | 已验收 |
| 从原 native 数据供应原 Maass 异号 B15 hFourier | 已验收，原 basis/native 条件仍显式 |
| 实际谱数据与原八字段的统一 Lean 绑定 | OPEN |
| 完整 F041 / F043 / hUpper / S1 | OPEN |
| 新完整冻结公式 / S1 终端 / 数值覆盖 | 0 / 0 / 0 |

下一必需项仍是原实际谱数据的同一性与原输入适用性绑定，保留既有外部输入
边界。原 signed tail 继续精确为
`||Above(H_N,D_N)|| ≤ C_A*N/log(N)^17`，其中
`H_N=floor(sqrt(N)/log(N)^2097177)`、`D_N=floor(N^(191/384))`，同一
rho、width、history 和 physical cuts 不变。本轮未支付这条尾项。

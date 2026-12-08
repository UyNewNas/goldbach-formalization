# 原 S03 同权完整全纯 packet：实施准入

基线 `7398c536b088551d4242dcf77ff7e2ffcfbae1e5`，分支
`codex/line-b-m001-actual-s1-20261201`。主线 B，S1 b=3/4；S2 保留。

## 实际目标与原推导

固定原 level N、全纯权 k=2j+2，输出两侧都为既有
`formsBasis N (j+1)` 的原实际 packet 二次型，损失为
`Xi^2 * d(N)^3 * d(A)^2`。来源是既有
`evidence/f041_packet_application_20261208/PACKET_APPLICATIONS.md`
第3节式(2)、式(3)和第4节原正谱权聚合。

最近实际消费者是本轮私有的同权完整基正号贡献检查，保留原
1/(2*pi) 和 |k-1|≤V。后续经原 H 原子测度/height/row 识别、全权汇总及
Maass 分量接回原 `regularPacket_of_discrete.hDiscretePacket`。
本轮不声称该完整原消费者已经消费新供应者。

## 最小数据与证明边界

原分解给出实际 Forms 子空间、每块 ONB，以及这些实际向量字面拼接的
Orthonormal 和 span=top。保留原单位范数 dilations、展开、逐频率含相位
ABL 关系，以及 Xi、两类索引基数和全纯 Hecke 因子的原标量界。
Xi 在 N,j、所有分解数据、A、J,b 之前给定；分解与展开在 A,J,b 前给定。
乘子及其全部允许频率关系在选择 J,b 之前给定。

新的稿内工作为：同一实际 Fourier 泛函的 ONB 能量不变、有限分块等式、
原标量损失计算和完整 formsBasis 上的比较。不输入能量相等或 packet
能量界，不新增 RawInput、任意行族、hRowsMatch 或额外公理。

## 复用与成本决定

- 上轮 `holomorphic_oldspace_packet_le` 及实际 printedCoeffMap/packetMap
  已在同工具链 strict/kernel 接受。本轮直接复用，不重证 Cauchy 或相位取消。
- 原 Forms、Petersson norm、formsBasis、finite dimensional 及 Riesz 机制
  已实现。固定 Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1 的
  `sum_sq_norm_inner_left`、`OrthonormalBasis.mk` 和 `coe_mk` 已按源码核对。
  现成项目/Mathlib 已供应这些一般事实，无需扩大 PaperLib 检索。
- 两项有界审查确认原 canonical holSpectrum/full basis 入口存在，但所读
  源尚未提供与整个原 H/k/RH 合同的已实例化绑定；不重建实际空间或谱定理。
- 比较：直接把全部 dilations 合并再应用单块界会产生错误块数损失；
  新最大值框架还需再支付统一界；沿原式(3)逐块统一后相加即可保持原损失。
  本轮采用最后一条，不调整预算、原 F 类型或源码接口。
- 只需一个新生产模块、一个私有实际应用。预计项目依赖全部命中上轮缓存，
  不启动旧模块重编。新目标编译、独立 kernel、实际闭包和恢复成本实测后记录。

## 接受与停止条件

严格编译固定新模块/应用，独立 leanchecker，实际应用 transitive type/value
闭包及标准三公理，确认 proof-value 消费上一轮公开定理与原 formsBasis。
实际 .olean/.ilean 归档并新目录恢复；父依赖缓存身份单列。

若需要外部谱定理本体、不同谱族、目标能量输入或更广依赖重建，停止该候选
并重评；同因失败两次先诊断，不盲目增加分支。成功只计一个必要稿内
同权完整基祖先，新增完整原 F、S1 根和数值覆盖均为0。
原经典参数的全谱实例、H测度/行识别、全权与其他符号/Maass组装、原最终
CR吸收、其余八字段及Above(H_N,D_N) signed余项继续OPEN。

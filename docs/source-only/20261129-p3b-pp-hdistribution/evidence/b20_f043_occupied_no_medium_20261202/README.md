# F043 的实际 no-medium 留存频率分支

实际 rank-two 平滑投影中的每个占用 block pair，在原 `firstMedium` 为 `none` 时，现有两长变量估计给出所需的留存频率界。公开结论
`P3BActualNoMediumRetainedModes.eventually_occupied_noMedium_retainedMode_logAccuracy_of_modulus_support`
对任意固定精度 $A$ 及所有足够大 $N$，使用正、与 $N$ 互素、至多 $N^{3/5}$ 的模数和模长至多 1 的原带符号系数，得到 $N/(\log N)^A$ 的界。旧 compact 定理保持相同签名，回接同一证明。

该定理消费原 `blockPairWeight`、原占用见证、原 `modeBlockMass` 和同一 `finiteProductSignedError`。把两个原组各自唯一的长因子按位置取出，保留两个原右闭区间、短因子的联合卷积、粗糙条件、两组 Mellin 频率和原精确互素均值。B18 的通用两长预算组合原区间及联合短质量。其模数、系数和目标一路传入同一个有符号核。
[B18 两长算术预算](https://github.com/UyNewNas/goldbach-formalization/commit/19f4f74406c475ad2cd30d2a9b26482fca352b6a)

## 依赖与验收边界

- `P3BActualNormalizedOccurrenceCore` 保存实际角色和尺度归一化的原声明、名称及证明。旧 `P3BActualNormalizedOccurrences` 保留对 core 的导入和原 medium `attachRole` 桥，原名称与桥的证明正文保持。此次构建覆盖纯 core 及实际两长调用。旧全 medium 入口仍需完整 SW 供应者；B4 的相邻诊断对象只提供原 `roughChartCutoff` 等所需声明。
- `Part3LongProfileSupport` 提供限定命名空间中的三个原事实，分别是连续变差在整数采样下的界、原粗糙截断单调、以及 Brun projector 与原 `roughOneSlot` 的精确等式。三个原冷文件的字节保持。旧原 projector 等式的两个布尔分支通过原等价 `hcut` 明确接通。
- `P3BSelectedFibreSupport`、`P3BActualTwoLongShortPower` 和 `P3BActualTwoLongProfile` 接到这些纯支持声明。F043 本轮实际 W 消费者保留 original-owner assignment、两次位置提取、joint short mass 和 exact primitive mean。

6 个改动模块分别通过重编和独立内核回放。4 个公开声明的传递公理仅有 `propext`、`Classical.choice`、`Quot.sound`。type/value 审计覆盖 873 个项目声明和 97 个模块，通用实际 no-medium 根单独覆盖 620 个声明和 66 个模块。技术回执见 `compiler/`。旧诊断模块在这里仅作为其实际消费声明的输入，旧完整 SW 接口的编译未计入。B 原主线重编优先使用固定 B15 来源和 B18 已验收结果。
[固定 B15 源树](https://github.com/UyNewNas/goldbach-formalization/tree/747b98701dc654d30cf3b512e960cfb76258bdac)

F043 仍为 **OPEN**。Full87 实际原始第四层、`cap = N` 与同一 tagged $Q,\rho$ 的最终实例化保留在隔离草案，尚待混合导入核验。现有 P1 暖对象与实际 no-medium 声明切集比较有 42 个可达冷模块。该数字从已核验的真实消费者出发；全源导入账还包括旧 SW 及其他未使用声明。medium 的谱估计不受此回合结论影响。新增冻结公式、S1 变体及数值证书均为 0。

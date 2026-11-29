# P1–P5 最短形式化闭合路径：必要证明清单

> 分支：`dev`，初始集成提交 `4b9d2e95b777`；审查日期 2026-11-29。
> 下文导入闭包是基于源码 `import` 的静态可达分析，绝不等于 Lean kernel 对所有声明的验收。
> 此处的「标记」仅表示文件头出现 SOURCE_ONLY、UNCOMPILED、NOT_ROOT_ACCEPTED、NOT PASS 等字符串，而不是独立的编译检查。

## 联合验收入口

`ImbalancedChen/DevAssembly.lean`：**仅导入** P1、P2、P3、P4、P5、两条已有 P6 接口。不增加新定理，也不改变默认 `ImbalancedChen.lean`。运行 `lake build ImbalancedChen.DevAssembly` 测试导入链。此处即使通过，也只是模块编译，**不代表已证出无条件主定理**。

## P0 — 必须被真正证明或实例化的输入

| 分组 | 已有真实入口 | 导入闭包/状态标记 | 尚需消去的具体条件 | 立即动作 |
|---|---|---|---|---|
| P1.4–P1.6 | `P1ActualVariableFifthFullMean` | 304 / 71 | 实际历史行库、动态 owner、第四/第五层真实 signed gain、原始交叉 mesh/截断和尾项等所需条件 | 使用已有第四层→第五层共享链，实例化真实行库，不做泛化新库 |
| P1 joint mesh | `P1OriginalFifthJointMeshSchedule` | 69 / 6 | 完整 grid400 所有源行的连续核与穿越截面实例；该文件声明仍自标 SOURCE_ONLY/UNCOMPILED | 将已有 mesh 的实际参数连接到 P1.5/FullMean，而不是将任意模量假设当结论 |
| P2 | `P2PairedCertificateCompletion` | 276 / 12 | 数值证书对应的实际积分、真实 Buchstab 增益和实际计数加权注入在主定理中全部有桥接 | 复用已写 `complete_analytic_certificate`（17,572 网格行、严格下界），验证 kernel 和真实来源 |
| P3 | `Part3E1CompletedAggregate` / `Part3DistributionTargets` | E1 路径 57 / 0 | `Part3.UniformPrimeProductTarget` 在 `Part3DistributionTargets` 中是**定义出的未闭合命题**；E1 有限估计不等价于所需 signed uniform PP | 对 rank 2、cap=N、实际附着系数和真实几何 family 实证闭合；检验二阶/中间区解析瓶颈 |
| P4B | `P4BDirectPPUpperAssembly` | 83 / 2 | 显式 `hdensity` 与 `hUniformPP`，匹配 rho、cap 和固定带域；还需 `hgap`、hcover 等参数条件 | 仅调用同参数 P3/P4A 的**真实**输出，生成 `RealB` 上界 |
| P5 | `P5OriginalElevenEventualAssembly` | 34 / 0 | 11 项 `currentChenUpsilon1`…`11` 均值估计 `h₁`…`h₁₁` 与 `hCoefficient` 实际系数余量 | 按原手稿的加减号逐项证成，P1/P2 数值必须与 `E N` 同源 |
| P6 | `P6ActualP4BP5Endpoint` / `P6UniformPPP5Endpoint` | 81 / 0、102 / 3 | 条件化终端仍需 P5 解析下界和 P4B 解析上界；不应再复制一个转移定理 | 直接用现有终端接口，把真实 P4/P5 证明传入 |

注：数字为初始 dev 快照静态源码扫描的「闭包模块数 / 状态标记文件数」，不是已经验证的证明个数。P1 FullMean 路径与 joint mesh 路径的联合导入集合是 306 个模块（相对于 FullMean 只多 2 个）。

## P1 的可直接复用关系

`P1OriginalVariableFourthSourceLimit` 的 221 个依赖模块完全包含在 `P1ActualVariableFifthGlobalPositiveLimit` 的 259 个模块闭包中，而后者又包含在 `P1ActualVariableFifthFullMean` 的 304 个模块闭包中。**严禁重新并行构建这三条证明路径**；只处理新增的证明义务及真实实例。

## P2 证书的严格边界

`P2PairedCertificateCompletion.complete_analytic_certificate` 源码声称网格为 17,572 行，并给出常量增益严格积分下界 `558583/10^9`；目前通过其依赖链发现多个「SOURCE_ONLY/UNCOMPILED」标记，尚不能直接赋予 kernel 通过状态。该积分证书不自动证明关联到实际父树计数的算术注入或全部 signed gain；不能拿常量增益上界替代真实 Buchstab 增益的上界。

## P3/P4 的实质性关卡

`Part3DistributionTargets.UniformPrimeProductTarget` 是给出全体正 `A` 对数幂节省的均匀估计，不是形式化背景定义自动给出的定理。`P4BDirectPPUpperAssembly.eventually_RealB_le_currentK_log_of_actual_density_uniformPP` 将其作为 `hUniformPP` 接收，并同时需要 `hdensity`。尤其要证明物理有序带域属于 P3 可用的几何 family，不能把有跳跃的指示函数视为已授权的光滑族。

## P5 的有符号主系数

`P5OriginalElevenEventualAssembly.coefficient` 的结构是
`3*b1 + b2 - b3 - b4 + b5 + b6 - 2*b7 - b8 - b9 - b10 - b11`。
具体余量必须在统一行库与实际误差支付之后核验。终端已有 `eventual_D12_of_eleven_suppliers`，但它仍以这 11 个真实估计及系数下界为前提。

## 工作规约（速度优先）

1. 只按上述 P0 终端依赖链补缺，不进行全项目格式化、命名规范重构和无关引理开发。
2. 搜索已有 Lean/Mathlib 定理及现有来源，严格禁止在可靠已实现成果存在时重复证明。
3. 新增引理必须直指未消去的数学条件；防御性包装没有实用贡献时不新增。
4. 禁止新 `axiom`、`sorry`、`admit`、`native_decide`、`unsafe`。外部论文输入记录条件与来源，不将外部未证明结果包装为主证明。
5. 源码标记蓝色不等于绿；每个入口单独编译并完整检查依赖、kernel 结果后，再标绿。
6. 任一模块遇到不可推导的关键解析不等式，需明确标明**手稿实质数学缺口**，禁止用新增抽象框架隐藏。

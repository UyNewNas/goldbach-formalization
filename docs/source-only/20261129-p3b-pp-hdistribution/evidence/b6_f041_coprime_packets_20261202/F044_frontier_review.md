# B6：原式优先独立边界审查

## 结论与范围

本审查支持继续完成 F041 的实际 coprime packet 平方质量分割。它精确消除原谱估计第二项中的一个必要算术缺口；不证明谱表示、谱范数界或 Eq24，不能单独闭合 F041/F043。原始冻结公式新增闭合数在本审查中为 **0**。B6 的新 Lean 证明和验证由 root 另行记录，本审查没有提交编译任务、独立内核任务或 Git 写入。

同时更新 F044 的下一步：**最低成本候选应直接实例化已存在的真实 Full87 tagged rho 性质，不要求证明第三祖先 compact rho 等于最终深层 rho。** 原先“没有 compact-to-deep 身份桥”准确描述 B5 compact 定理的范围，但不是必经的证明任务。A 分支已有真正深层策略的对象和性质；是否可立即复用取决于它们各自实际消费的来源与对象，不取决于整个 A 根的 34 项来源缺口。

固定上下文：B 已接受 `9730e1cef9684cac60c29f892adae0ab0b2bac9d`；原式锁表 `short@3d34cbc3cd9982c6664e3666f6edf6299f45a458`；冻结稿 `chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`；本轮执行政策 v0.1.6。交叉读取时 A 分支 `codex/p1a-line-a-20261130` 指向 `ffa1886656a1bd9f47dde64fdddccabf60fbe898`。这些是本次实际读取的固定身份，不能自动视为以后仍最新。

## 1. F041 分割的真实消费者及必要性

实际起点是原 `f041ActualBeta`、`f041BetaImage`，已验收的 Poisson 恒等式 `f041BetaKernel_eq_poisson`，以及消费者 `f041W4SmoothBlock_eq_diagonal_add_poissonOffDiagonal`。本轮新目标在原像的非零有符号 dyadic 子集上，以 `A = a.residue.natAbs`、`u = |q.1| > 0` 分解

\[
u=\nu n,\qquad \nu\mid A^\infty,\qquad (n,A)=1.
\]

每个正 u 的 smooth 部分唯一，故实际 coprime fibre 的平方质量满足

\[
\sum_{\nu\mid A^\infty}C_\nu^2=B^2.
\]

这里的 `Cν²` 保留 `(n,A)=1`；四个物理系数参数组和实际 signed y key 不变。若换成去掉 coprime mask 的 `Bν²`，恒等式为假：A=2、仅 u=2 非零时，ν=1、2 同时重复计数。

这条精确恒等式用于冻结 analytic appendix 的 `ana:spectral-polynomial` 第二项。已有 `ExceptionalWeightGeometry.packet_power_cancellation` 消去 `(Aν)^θ` 与物理尺度中的 `Aν`，保留原 `16π²` 因子；`Y/ν≤Y` 后，ν 依赖只剩实际 `Cν²`，由其精确总和得到一个 `B²`。第一项允许逐包 `Cν²≤Bν²`，两种质量的用途不能混淆。`eq24Cost` 接受范数后再平方，平方质量不能再次作为范数输入。

因此新结果分类为 `ESSENTIAL_MATH`（唯一算术分解）和 `SOURCE_INSTANTIATION`（原实际系数的 fibre/reindex/phase）；不是任意函数分组包装。B5 只有纸面推导，本轮若通过指定构建和审计，实际减少一个未证必要祖先。仍未具备可调用的新完整谱消费者，所以应写“该必要祖先已验收”，不写“Eq24 已闭合”。

具体验收门槛：正 ν 与整除性、signed quotient 恢复原 q、fibre map 单射、unit phase 模长为 1、实际 T 支撑，以及 A=1/空 T/零系数均不得丢失。一般 y=0 对角项使用旧分离，不能为了分割把原 off-diagonal 外的项删掉。保留实际非零 support restriction 是正当域限制。

## 2. F041 未清偿的分析缺口

旧矩形范数和 Poisson 恒等式继续直接复用。B5 的实际振幅纸面推导尚须形式化 Fourier 分离、固定共同区间/相位、实际谱数组及注册经典输入的适用性。必须保留 `D/c`，提取 `D/C` 后的 Kuznetsov 正规化外因子是 `C√Z`，振幅含 `√ζ`。

逐个 separated term 不能继续保留原 sharp c carrier；应先利用原 ψ 支撑扩展 c 求和，再分离，分离项由测试函数支撑限制到 c≤20C。负 a' 的谱系数/基底奇偶正规化仍是原经典输入适用门槛。实际 regular/exceptional 范数界、无限谱壳与 smooth-packet 求和的 x^ε 支付、occupied packet 的 Y/ν>1/2 以及打印参数 V=P−1/2 的比较均未由有限质量恒等式解决。

本审查未新做经典定理检索或实现；也没有再做此前 803 个依赖源的广泛扫描。不能新增 `hSpectral`、`Eq24` 或自由谱数组假设来声称原式通过。

## 3. F044 的已有真实 Full87 复用路径

A 固定提交上，`P1Full87ActualTaggedCoefficient.rho` 定义为

```lean
P4AUpperTaggedBetaAttachment.rho
  (P1Full87ActualCompilerReads.keep delta n d m N)
  (P1Full87ActualCompilerReads.tag delta n d m N)
  N cap w z tau L
```

这是真实 Full87 finite-fallback policy 及其 causal finite read tag；并非第三祖先冻结的 compact policy。源 blob 为 `ed6350980c94db51ba8adcc80e14593c688887f0`。该 `rho` 定义及两个所需性质应直接复用：

- `P4AUpperTaggedBetaAttachment.rho_abs_le_one`，源 blob `89c76973d097f420d1ae56753c1af4dab83f1360`。对真实构造的所有 retain/tag、N/cap 和各尺度成立，无 raw-majorant、density、free coefficient-bound 假设。
- `P1Full87ActualTaggedSupport.data_physical_range`，源 blob `617e1a7fa5b98be916a7db8878ad2cb01f230391`。对该真实 policy，`0≤d.e`、`omega>0`、`ell<1/1000` 时选定一个 N 前的正 tau0；每个 `0<tau≤tau0`、`N≥2`，真实 rho 非零推出 `q<N^(599/1000)`。它包含 rounding 的实际支撑膨胀及 small-beta 因子，没有把 raw support 当最终 support。

固定 `omega=nu*beta²`、`ell=nu*beta` 时，A 已有参数选择保证这些条件。由于 `599/1000<1`，N≥2 直接给 q≤N。这与 B5 算术最终所需条件完全一致，无须改变 reciprocal-totient 预算、aStar、H_N 或误差常数。q>0 可从 support squarefree 获得，且全 support 求和应先删 rho=0 项，不能宣称整个未过滤 support 都满足半径界。

B5 已证明 `prime_divisor_signed_totient_sum_le`。其中实际 union-bound 主体 `labelled_coprime_correction_le_prime_budget` 当前是 private；未来精确重用时可把该必要声明公开或把同一个证明体接入两个实际消费者，避免复制一条新泛化链。公开可复用声明是 `MINIMAL_ADAPTER`，不计新数学或新 F。

## 4. 声明图切分：不是整个 34 项缺口

本审查实际取得并校验了 A 已记录的 `declaration-dag.json.gz`（SHA256 `336a1e658f7951bdc780e2b86299fe901e6a06459ddd8855d899286ad2ef1981`）和 `source-binding.json.gz`（SHA256 `729fadb1b60c3fffbe652516a05e562d340a6eb4daaa68ec9407106463f366d6`）。对子图沿 type/value 边分别及合并遍历，结果保存在 `consumed_source_cut.json`。这是对旧诊断证据的离线审查，不是本轮重新运行 Lean DAG 或内核。

| 已存声明 | 完整可达 project 声明 / 模块 | 所碰到的未决来源 |
|---|---:|---|
| `rho_abs_le_one` | 70 / 10 | 0 |
| `data_physical_range` | 1372 / 77 | 3 |
| 实际 `P1Full87ActualTaggedCoefficient.rho` 定义 | 1172 / 67 | 2，属于上行同三项 |
| 上述三个根合并 | 1435 / 81 | 3 |

三项是 `P1HistoricalFifthOriginalByteLiteral`、`P4AOriginalSavedSixthArchive`、`P5OriginalFifthPhysicalRange`。前者和后者已有保存的 cache source variants，审查记录表明公开声明文本/真实定义不变，差异为 proof-writing/API；但文本 diff 不能替代 elaborated 来源验收。SavedSixthArchive 当前源 blob `64570d2417a942e41e12f5642a7f727644a15eb7` 已找到，旧对象与该源的绑定未证明；旧对象 SHA256 `080d9ba3f440644a0ab29e575ce7810e6dd58b1ac4350c1cfe4aa4d09c9ab4f9`，大小 591,578,344 bytes，源还引用原 55,625,280-byte NPY 数据。不能据源文件仅约 7KB 推断重验廉价，也不能把完整实际载荷源替换掉。

`deep_rho_object_probe_manifest.json` / `.tsv` 列出该三根的 **81 个实际模块**、期待对象 SHA、大小、A 原路径、source blob 和来源状态，供 root 只读查 B/P2 已有匹配缓存。其合计旧对象大小 853,530,528 bytes；此数是记录大小之和，不是需要重新分配的磁盘量或编译峰值估计。77 是支撑定理单根数量，迁移真实 rho+支撑+abs 三根应使用 81。

若再把 d 字面固定为 `sourceData originalRows4 originalAdmission4 ...`，该 sourceData 子图另有 7 个未决来源模块，包括 `CommonSourceData`、owner/index/source registration；不应把泛 d 的真实策略性质自动说成这个精确源实例已闭合。反过来，也不能因为这些 sourceData 项存在而否定只消费泛 d 三根的已存数学性质。各消费者按自己的 full type/value 图追踪。

## 5. 原 F044 的量词与尚缺最小适配

冻结 argument 的 `eq:current-coprime-correction` 是固定有限非负 labelled prime-product 家族，秩有界，原始各素数≥N^aStar，aStar>0 在 N 前固定，同 W 的偶数目标 limsup 质量有限。结论是实际原上筛 rho 的 correction 为 `O(X_W N^(-aStar) log N)=o(H_N)`。它不是最终 `≤KJ` 的 positive product 根 F045，也不需要先证明 signed PP。

可复用 B5 有限界 `8 k X_W N^(-aStar)(1+log N)` 和原 `eventually_powerLog_le_singularNormalization`，无新幂次预算。原有限 limsup 到 B5 `hMass` 的严格适配仍未写：应使用项目 eventual-with-tolerance 语义取容差 1，或对实值 limsup 明确 filter/boundedness 门槛，再得到同一个 W 的 `X_W≤C N/log N`。多 rank 的固定有限家族用有限交/有限和组装；常数、aStar、rank、精度和 actual rho 必须全在 N 前固定。不能把 signed Fourier/Mellin 权套进要求 W≥0 的定理。

原积分/质量 F049 已接受，当前 smooth pair 还已有 correction 精确为零；重复对它实例化不能算 F044 新祖先。新的完整原 F044 应覆盖被冻结声明所要求的实际非负 marked/switching 家族，保留 m=N、m>N、重复素数及原 slot multiplicity，不额外要求 product<N。

## 6. 复用成本决策与根状态

| 候选 | 剩余实际工作 | 决策 |
|---|---|---|
| 重做 F049 或更换 K 接口 | 已验收源、对象与通用接口不变；没有新的数学缺口 | `REUSED_ACCEPTED`，不重做、不计数 |
| F041 实际 packet 质量分割 | 唯一分解、实际 fibre 重索引/相位、指定新源编译和审计 | 有界 `ESSENTIAL_MATH`，减少已定位必要祖先 |
| compact-to-deep rho 恒等式 | 不需要且未见同一对象依据；会人为加强任务 | 不建立此任务；直接消费真实 deep rho |
| F044 直接 Full87 rho 原式闭合 | 精准复用三根 81-module 子图、3 个具体来源点及必要 sourceData 实例；公开现成算术主体、limsup/有限家族适配、目标验证 | `COMPLETE_ORIGINAL` 候选；若 B 已有匹配缓存可降成本，当前迁移/重验成本未知 |
| 把 A 整根 34 项全迁移或生成新 rho 包装 | 无必要声明证据支持这种规模；会重复不消费的成本 | 不执行；先用本报告 manifest 精确探测 |

F038–F040 的实际 uniform auxiliary-SW/medium 许可与真实卷积估计仍需各自供应；旧 E1/finite Cauchy 只提供局部来源。F041 仍缺实际谱表示/界及 medium 终结。F042 仍须 actual Heath–Brown 分解与适用 family，不能由 F041 子项推断。F043 的 `UniformPrimeProductTarget` 在当前源是一个目标定义，真实 signed same-rho PP 仍 OPEN；不能把定义、局部 E1 或 coefficient abs bound 当证明。F044 有上述更精确原式复用方向，当前原根仍 OPEN。F045 还需同 rho pointwise/density/PP、correction 和真实正外包聚合。hUpper 与主线 B 终端保持 OPEN。

本审查下一动作是 root 对 **81 个对象指纹作只读可用性核对**，不启动完整 A 迁移；继续当前已开始的实际 F041 小闭包与统一审计。若匹配对象/来源已存在，后续 F044 改为直接原式实例化；若缺失，记录具体必要来源/成本后调度，不能用“所有 A 尚未闭合”笼统阻断。

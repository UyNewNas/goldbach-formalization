# C11：C10 固定总 norm 后的原范围与真实消费者审查

日期：2026-12-08。基底：`b7044b14ba9b7fbe6bfa2d576e5142aa10b3bb4a`。

状态：**READ_ONLY_SCOPE_REVIEW**。本记录不提供新 Lean 证明或编译验收。只读了原稿、实际 C8/C10 源码、已保存的历史 Geometry 源码和终端；没有运行编译、改动 proof 或推送。

## 1. 当前完成项与实际终端

已验收 C10 `OriginalWScalarNorm.exists_actual_outerSigma_all_rank_mesh_W_with_scalar_norm` 给出同一 selected W 行、同一 C8 mesh 和全 rank 原 atom 族的完整物理恒等式，并有一个在 N、A、prefix endpoints、smooth 参数及 H 之前固定的非负总绝对 scalar norm 上界。C10 源码 SHA256 为 `8e3349d9e6ddd5d0cfeac4ee495465b36fa38b74ed5ab4a34711c06334229434`。

这只关闭原稿 `coefficient-appendix.tex` 279–281 行中 fixed total absolute scalar norm 的有限组合义务。它不蕴含任何 progression discrepancy 的消去、PNT/SW、PP、密度近似或完整 policy 覆盖。

真实终端仍是 `P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers`，其未填的最后两项联合供应者为

\[
\forall\delta>0,\quad \forall^{\mathrm{eventual}} N,\quad
\mathrm{Even}(N)\Longrightarrow
\Upsilon_{10}(N)+\Upsilon_{11}(N,E(N))
\le (b_{1011}+2\delta)\,\mathrm{singularNormalization}(N).
\]

该文件本身是条件式有限/滤子组合，不应重新包装一次。它不从 C10 自动获得上述解析供应者。此回合的任何新子项必须继续连接这同一物理系数和该实际消费者。

## 2. 原稿的下一组必要条件

冻结原稿的相关顺序是：

1. 193–218：原 residual/group 阶乘 identity、三个 normalized group 及 small-prime beta 附着。
2. 223–231：global squarefreeness 保留在物理系数和密度中；只在 analytic tensor expansion 中移除，并支付实际 collision 与 exact-product-zero 误差。
3. 239–249：低 rough rank 的 complete support 留有低于一半的固定间隙；高 rank 使用三组 factorization。
4. 251–270：先固定有限估计、coarse policy、reserves、beta support、rank/mesh，再选局部 rescaling 和 moment 参数。
5. 272–278：用原三个 monomial 界，支付 A→U、两项 reserve、small-prime attachment 与 dyadic endpoint 成本，得到 restricted medium estimate 的四项 strict size tests。
6. 279–281：固定有限 atom 总 scalar norm；这是 C10 刚关闭的项。
7. 299–306 的 medium checks 表：complete scale/同一 residue、实际 rough medium sequence 的 auxiliary SW、complementary divisor bound、实际三组 modulus 支持、四项 strict size tests、moving-residue/spectral input，以及 uniform summation errors。

因此当前可并行于真正 B 线解析输入处理的原范围内 cut，是**同一实际三组的支持与 size/admissibility 许可**，或者**同一物理 rough selector 的 inner-cell / wall remainder 对接**。二者都需先检索实际已有供应者；本记录不宣称当前仓库没有这些证明。

## 3. 第一候选：真实三组支持与小素数附着后的许可

已保存的 `OriginalWWholeAtomGeometry.actual_W_halfopen_atom_preconditions`，对原选中 W 行与固定 rough outer cell，在原 `hmesh`、prefix/xi/endpoint/A 条件下，导出 alphabet disjointness、小素数分离与实际 allocator 的 `Trace`。

它的证明末尾已经调用

```lean
OriginalWWholeAtomGroups.actual_W_whole_atom_monomials
```

但只投影 `.1`，即 `Trace`。底层 `actual_W_whole_atom_monomials` 本来还给出实际三组 endpoint 的正性、第一组容量界，以及原三个 monomial 界。**不能由已导出的 Trace 单独推出这些大小界，也没有理由重新证明底层 greedy algorithm。**

最小的有用目标应让真实 coefficient support 消费已有 monomial 结论：对原 `out := groups ...`，`R1/R2/R3` 仍是实际 group slot products；在原实际非零 gamma/rho3 支持上，给出对应 endpoint 上界，并在原 beta reserve 中导出附着后的三组支持或 strict size 条件。没有具体消费关系的“任意三组都可估计”接口不准入。

### 第三组必须按非零权重支撑处理

C8/C10 中

```lean
small := actualSmallRosserSupport N cap w
rho3 := smallRoughRho small (R3 ...) (gamma3 ...) (beta r) (beta r)
```

`small` 的参数中没有 `betaLevel`。`smallRoughModuli small R3` 也是候选模数集合，不能仅由 membership 断言 small 因子受 `betaLevel` 控制。正确目标必须从 **实际 `rho3 q3 ≠ 0` 或一个实际非零 summand** 中提取 beta 权非零，并使用现成 beta-support 定理的精确结论；在读到该定理前，不能预设其是 `< betaLevel` 还是 `≤ betaLevel`。

这与原稿 274–277 的实际 small-prime attachment 成本有直接关系。它没有加入新的解析假设，也不是推广 policy 或 prefix 家族。

### 同一 mesh 的量词约束

C8/C10 的 existential API 没有返回 `hmesh`。C7 的 `exists_selected_W_row_uniform_mesh_budget` 则可提供满足全 rank 预算的 mesh。不能把这两个独立存在量词的 witness 当成同一个。

若新消费者同时需要物理恒等式、固定 norm 与 support permission，应先检索已有固定-mesh 核心或联合供应者。必要时只共享/参数化现有证明体并保留旧 API，不复制一条 all-rank/scalar 链，更不能把失去的 hmesh 直接变成最终调用者新假设。也可先关闭具有与现成 C6 一致的固定-mesh 输入的真实必要 support ancestor，但必须如实记录联合 witness 连接尚未完成。

## 4. 第二候选：实际 retained selector 与 wall remainder

C8/C10 的 Wsum 仍使用

```lean
Fret q := if Squarefree q then retainedRoughTest ... H q else 0
```

同时，原 `outerCells` 定义只要求 cell 与 `roughRegion` 相交。它不保证该 cell 中每一个 log point 满足原 strict rough/order gates。

现有 `PresievedRoughGateMeshReserve` 已有：

- `roughRegion_dictionary`：原 strict upper-prefix gates 与严格 descending order 的准确字典；
- `crossing_cell_wall`：outer cell 不属于 inner cells 时，把实际 point 定位到一个 proper affine row strip；
- `actual_point_fine_cell_or_wall`：原 rough point 的 inner-cell 或 wall 分解。

这些原几何结果应直接复用。它们只是支持定位，不是 arithmetic wall mass 或 progression discrepancy 的大小界。

因此，若准备把物理 Wsum 输入要求纯三组 tensor 的 medium theorem，必须明确：

1. 在同一实际 inner cells 上，原 residual selector 如何由真实 tuple/rough-factor 身份得到；
2. outer/inner 差异如何被同一实际 wall 支持承载；
3. 该 wall 的真实计数/密度/误差预算由哪个已验收供应者支付；
4. squarefree collisions 与 exact products equal to N 仍按原稿分别收费。

不能把 `retainedRoughTest` 或 global squarefreeness 在等式中直接抹去；不能用连续超平面零测性删除算术 boundary primes；不能假设一个没有证明的全模数绝对 L1 小误差。

本项只有在没有精确现成供应者时才值得新增最小身份/支撑适配。若现成 wall theorem 已经覆盖，应直接消费并记录复用，不再证明 `crossing_cell_wall` 一遍。

## 5. 原 PP 应用的真实解析边界

原稿 491–503 的 `coef:prime-product-insertion` 目标是同一有限 upper/lower/marked 系数：

\[
\sum_q \rho_N(q)E_q(N;W)
=O_{A,W}\bigl(N(\log N)^{-A}\bigr),\qquad A>0,
\]

count 与 exact coprime mean 使用同一 coefficient，并对该固定有限族及充分大偶数 N 一致。

其证明并非只有“固定 norm 后两层求和”。511–639 行还依赖实际 trim、prime-power 删除、HB convolution、complete local scales、Fourier norm/tail 与 mixed moments、实际 rough `1`/Möbius medium slot 的 auxiliary SW、complementary coefficient truncation、restricted medium 输入，以及 no-medium Brun 和 low-rank BV 分支。

这些应与 B 线真正的 shared suppliers 对接；C10 的有限 norm 只是允许在已得到适用的 stronger local logarithmic accuracy 后汇总。若现阶段只能写出

> 假设每个实际 atom 已满足所需解析误差界，则总和也满足误差界，

这只是把缺失的解析结论放入新的 caller 假设。除非发现真实现有 consumer 的有限组合类型差异且可直接接上已验收 local supplier，否则它是 **DEFENSIVE_DUPLICATE / CONDITIONAL_WRAPPER**，不能作为本轮必要祖先闭合。

无需等待完整 hUpper，亦不得自行展开证明稿外谱定理。原稿许可的外部输入仍须保持来源、条件和适用范围显式；本稿内的真正 shared 解析推导若缺失，则记录精确命题并沿原 B 路径处理。

## 6. 准入与终端增量建议

| 候选 | 当前范围判断 | 准入前必须确认 |
| --- | --- | --- |
| 同一实际 W 三组的 nonzero-support/monomial/小素数附着许可 | 可作为原范围内必要 ancestor | 无重复供应者；实际 beta 非零 support；同一 mesh；真实 restricted-medium 消费者 |
| 同一 inner/outer rough selector 与实际 wall remainder 身份/支撑 | 可作为原范围内必要 ancestor | 直接复用现成 crossing 几何；实际 tuple/rough-factor 身份；所需算术预算的真实接口 |
| 任意有限族的抽象误差求和或假设 local PP 的新 wrapper | 不准以此计新进展 | 只有找到已验收 local supplier 和真实现有 consumer mismatch 才重新评估 |
| 扩展到所有 policy、全部新 prefix family 或新解析根框架 | 不在本轮范围 | 用户另行授权且有必要性论证 |

建议优先检索第一项的 beta-support 与原 monomial 实际 consumer；它可直接对应原稿 272–278 的未导出许可，并与 B 线真实解析证明分工清楚。最终选择须由当前实际源码、已验收对象和 precise type/value consumer 决定，不能仅依据模块名称或这里的候选排序。

本审查没有新增证明或闭合数：F086、h1011、S1 root 均继续 OPEN。已经验收的 rank、mesh、物理恒等式、one-bounds 与 C10 固定总 norm 保持验收，不重编、不回退。

## 7. 本次实际读取的身份

| 本地来源 | SHA256 |
| --- | --- |
| `recovery7/research_scope/coefficient-appendix.tex` | `267af54481f344e806d4cb3ad602aa7f32020b930845e2aa152b7daaa2f9a440` |
| `recovery7/repo/ImbalancedChen/P5OriginalElevenEventualAssembly.lean` | `fe9f3612342efd20a130513ea43343bb72818a54b4a53493546d562126aa63dd` |
| `work8/c6/downloaded/objects/round/evidence/geometry-donor/P5OriginalWWholeAtomGeometry.accepted.lean` | `eb7c92ec444a9dbfae5074cbc0f6155c59cd97fe6ae55d56c9279492e0dc62cb` |
| `recovery7/research_scope/P5PresievedRoughGateMeshReserve.lean` | `eb9978f4225c12e4f7dc0c4ffbdbe1e1c61226542fa915a2945b71ebdbeec988` |
| `work10/src/ImbalancedChen/P5OriginalWScalarNorm.lean` | `8e3349d9e6ddd5d0cfeac4ee495465b36fa38b74ed5ab4a34711c06334229434` |

对 `P5OriginalWRetainedRoughSelector.lean` 的生产根路径进行了一次 Git 只读查找，返回 404；其源码可能在既有 source-only/donor 位置，因此本审查**没有据该路径 404 断言声明不存在**。上述 selector 判断来自已验收 C8/C10 的字面使用；具体 selector API 可用性由复用审计继续定位。

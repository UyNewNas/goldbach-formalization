# F086 最小复用说明

本轮沿用固定 W 槽分配及其三组支持。原有链条先由 `ImbalancedChen.P5Z.OriginalWWholeAtomCoefficientRegroup.W_whole_atom_signed_fibre_regroup` 重组原 Cartesian fibre，再由 `ImbalancedChen.P5Z.OriginalWWholeAtomNormalized.W_whole_atom_normalized_regroup` 换成原 within-label 归一化 gamma，最后由 `ImbalancedChen.P5Z.OriginalWWholeAtomBetaConvolution.W_whole_atom_beta_regroup` 将同一 common beta 接到第三组。新 consumer 只对最后一个定理实例化 `H'(m)=G(m)*H(m)`，没有重证这条重组和归一化链。

新增数据对象仅为 `ImbalancedChen.P5Z.OriginalWActualSmoothWeight` 下的 `prefixPrimeSet` 缩写、`primeSmoothWeight` 与 `smoothWeight`（记为 `G`）。前者直接缩写原 prefix prime set；素数权保留四个实际 smooth 因子，`G` 使用带重数的 `primeFactorsList` 作乘法延拓，并在零处取零。由 `G(e)=1` 和乘法性，原有限 fibre 直接给出 `rho3'=G*rho3`；由 `0≤G≤1` 继承原系数界。rank sign、共同 beta、原 residual factorial、三个 group label factorial 及全局 `Squarefree` 测试均保持原位置。

附着恒等式只展开原有限求和：每个 pair 满足 `e*d=q`，两支 beta 完全相同，因此无需除以 beta 或假设其非零。零 rank、零 beta 和支持外零系数均保留。新的加权 gamma 只是原 gamma 乘以 `G`，没有改写原定义或另设归一化常数。所有选择仍在同一固定盒和同一组 word 上进行；`htrace`、`hdis`、`hcut` 沿用原前提及几何供应者，不加入逐 tuple 分组、独立 gamma 上界或新覆盖假设。

`ImbalancedChen.P5Z.OriginalWActualSmoothWeight.actual_outerSigma_eq_smoothWeight_rank_beta_fibres` 将实际支持上的四因子表达式改写为 `G`，仍保留原 `actualSmallRosserSupport` 与 `fixedRoughSupport (ordinaryRetainOdd L)`。`ImbalancedChen.P5Z.OriginalWWholeAtomSmoothConvolution.W_whole_atom_smooth_beta_regroup` 则保留任意 `H : ℕ → ℝ`。两者尚未给出“原 retained-rough selector 是完整模数的某个具体 H”的构造及对应证明，也未完成 whole-family 的分解与覆盖。`outerCells` 提供的 padded 条件和 W trace 不能删除原 rough selector。

已检查的 `P5LiteralWeightedPrimeWord` 使用公共 prime carrier 与 `ℝ≥0` 权重，直接采用会增加 carrier 编码、类型转换和原 W 归一化适配；`P5WeightedLabelMultinomialComparison` 提供系数比较，并非本轮实际三组卷积接口；`P5ZU1011AdoptedRowSmoothTensor` 对应二维 adopted mask。当前任务可直接复用已验收 W consumer，因此不引入这些文件及其额外证明路径。

本轮推进止于原平滑权重与固定盒有限卷积的相容性，不增加分布、密度或跨盒汇总结论。本说明只记录静态复用理由与范围。strict compile、声明 axiom 输出、两个模块的 kernel replay 和最终源对象绑定，均以父任务实际 receipts 为准。

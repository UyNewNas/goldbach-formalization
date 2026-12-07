# F045/F050/F051：原 tagged 上界终端接入当前 Above 余项

基线：`7a507ae95d531f59ec942b92a6642f4fc73dfe99`；B 分支 `codex/line-b-m001-actual-s1-20261201`。分类 **INTEGRATE_OR_REUSE**，不是新增解析本体。

## 原稿与当前消费缺口

冻结 `chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`，`paper/release-20261106/en/argument.tex`，Git blob `90234d94460f1d7d59982635d7bf54c9b19250da`：`eq:current-PP`、`eq:current-coprime-correction`、`prop:current-positive-product`、`eq:current-bad-mass`、`eq:current-bad-bound`。同一精度先固定系数与一个平滑外包宽度，随后 N→∞；原有 F049 质量、四壁和筛余数开销直接复用。

真实消费者：`ImbalancedChen.P3BWallPaidTerminal.eventually_RealB_le_densityConstant_log_of_same_rho_smooth_logCube`，源 blob `0098bf59da82c7d93304dd7beef8ae2c233a7983`。它仍要求独立的 `hSmooth`：`∀δ,widthMax>0,∃one width≤widthMax`，同一 width 上同时有原 exact coprime correction≤δH_N 和完整 PP≤C N/log³N。

已验收供应者：`tagged_smooth_outer_coprime_sum_eq_zero`，blob `a53b1e5420b7c1bd419c57d45fe202229d377b2a`；`eventually_tagged_smooth_error_le_high_conductor_above_remainder`，blob `5e2021768a40f701547d5377f3465e3aa661b2df`。后者以 P=3 给出 `D*N/log³N+C*log¹⁴N*E`，在同实际非 Brun 行 `E=C_A*N/log¹⁷N` 时正好满足旧消费者。两者尚未在原 tagged 上界终端共同消费。

## 最小工作与范围

只增加一个实际 tagged 上界终端；它直接调用上述三个旧声明。类型中的 Q/rho 为原 `P4AUpperTaggedBetaAttachment.support/rho`，cap=N；keep/tag 及小素数/附着参数在 δ 后、N 前选择。沿用原 densityConstant 参数和全 b 结论，不新增 S1 链、不换 compact policy、不重证 F044/F049、不改变 ClassicalInputs 八字段。

保留 `hMajor`、`hDensity`、原 active support cap、历史 first tests/preservesFirst、原 ClassicalInputs，以及同一 `modeHighRemainderAbove` 估计作为显式原输入；不宣称这些前提被证明。消去原独立 full PP/coprime correction 的 `hSmooth` 输入。

从 `hAbove` 选择的一个 width 同时满足原墙预算、`trim+width<κ/(4(1+κ))`、`2width≤baseline(b,trim)−19/96`。解析变量可直接取原许可范围内的 a=19/192、alpha=19/96；ζ≤1/1000 给 18ζ<a。原终端的 trim 与解析 κ 必须区分。cutoff 保持 `floor N^(191/384)`，P=3 对应 `floor(log N^(subhalfConductorExponent 19))`，即指数 2097178；不展开巨型幂。

## 复用与成本决定

原完整 F043 尚缺真实 above 解析估计；本轮不解决它，也不重启已排除的全 Medium cover。已通过的 Full87 obstruction、HB3、F044、F049、四壁和经典输入适配保持其原状态。新接线有确切原 hUpper 结论作为消费者，实际删除 `hSmooth` 独立输入，因此不同于不改变任何终端前提的薄诊断。

目标为一个模块。先检查现有精确对象；仅在必要依赖缺失或源不匹配时恢复/重建，避免为了 literal Full87 的定义包装恢复大 P1 archive。无需外部新数学供应者：这是三个已准入项目证明的实际组合，PaperLib 否定审计继续有效，无需重复搜索。

验收：严格目标编译、独立 leanchecker；最终声明完整 type/value 递归闭包与三条真实供应者依赖检查；标准三基础公理；source/object 绑定；真实增量对象归档与恢复导入检查。Release 上传能力若仍缺，单独标记未完成。保持 G19/其他任务与旧缓存不变。

停止条件：出现相同根错误两次先诊断；三种候选上限；若最终 proof 不消费两个实际供应者或为编译新增数学假设，拒绝验收。原 F043、无条件 hUpper 与完整公式闭合计数仍为 0，除非完整原前提另有实际闭合证据。

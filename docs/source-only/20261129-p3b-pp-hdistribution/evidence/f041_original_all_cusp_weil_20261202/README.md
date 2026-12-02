# F041 原全部 cusp 的有限滤波及 Weil 上界

对实际整 cusp 矩阵 \(g\)，原 `cuspSum` 保留分母 \(C>0\)、横向周期 \(N\)、全部提升后的底行剩余类，以及原固定标记和带符号 Fourier 频率。原 `cuspSum_eq` 按 \(N\) 个频率槽求和。满足整除条件的槽贡献带相位的完全 Kloosterman 和，其余槽取零。分母和 level 均覆盖合数及一。[原有限滤波](../../ImbalancedChen/Part3OriginalHolomorphicCuspFilter.lean)

原物理 Kloosterman 和接到已验收的 CompleteWeil。三重最大公因数整除固定标记的绝对值，因此，对 \(m\ne0\)，统一代价为
\[
N\,\tau(C)\sqrt{|m|}\sqrt C .
\]
除以实际最低权二层的 \(C^2\) 后，用已验收的除数次幂界得到可求和的 \(C^{-5/4}\) 上界。该上界保留完整的外部因子 \(N\)，适用于所有实际 cusp 和全部带符号 Fourier 频率。[原对象 Weil 应用](../../ImbalancedChen/Part3OriginalHolomorphicCuspWeil.lean)

原 Fourier 正交性模块源与历史 Git blob 完全一致。原 `integral_cusp_gate`、`cuspSum_eq`、`cuspSum_bound` 定理陈述与历史稿固定。三模块实编、实际 cusp-one 类型检验、七公共根公理审计、独立内核回放均通过。图记录项目及 MathlibNt 依赖的类型和证明值边。[验收回执](compiler/final_verification_receipt.json)

F041 仍为 OPEN，新增冻结公式闭合数为 0。下一步将该界接入原缩放 Fourier 核的全部物理层，再证明局部一致的 Hecke Abel 极限。

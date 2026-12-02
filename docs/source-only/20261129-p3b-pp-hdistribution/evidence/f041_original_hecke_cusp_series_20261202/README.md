# F041 原全 cusp Fourier 层的一致收敛

原 Fourier 层保留所有正分母 \(C\)、带符号频率 \(n\)、任意实际整 cusp 矩阵和原横向相位 \(e(nx/N)\)。频率估计在任意 \(y\ge H>0\) 上为同一缩放 Fourier 核给出可求和上界，零频也包含在内。[原层与频率估计](../../ImbalancedChen/Part3OriginalHeckeCuspSeries.lean)

层上界直接复用已验收的原 cuspSum CompleteWeil 界。原层的 \(1/N\) 与有限滤波的 \(N\) 权相抵，余下 \(C^{-2}\) 使除数代价可求和。该二维可求和上界同时适用于 \(k\ge2\) 和 \(0\le s\le1\)。级数在每个闭高度区域上一致收敛并连续，高 cusp 界保留同一衰减 \(y^{1-k}\)。已直接核验 \(k=2,s=0\) 的 \(y^{-1}\) 实例。[六根验收回执](compiler/final_verification_receipt.json)

实编、六个公共根公理审计与独立内核回放均通过。原层定义及四条主定理陈述按历史源码逐符号比对。F041 仍为 OPEN，冻结公式新增闭合数为 0。下一步核验真实分母逐项的 Poisson 重组，并识别同一 Poincaré 序列的 Abel 极限。

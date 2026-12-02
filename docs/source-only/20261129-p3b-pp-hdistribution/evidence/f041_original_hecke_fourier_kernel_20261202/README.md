# F041 原 Hecke Fourier 核的统一衰减

保留原有复解析核、权 \(k\)、正则参数 \(0\le s\le1\) 和原实尺度 \(0\le M\le A\)。逐点验证了原一阶、二阶导数，调用已固定 Mathlib 的两次 Fourier 微分恒等式。对任意实频率 \(\xi\) 和 \(k\ge2\)，原 Fourier 变换范数至多 \(\pi\)，乘以 \((2\pi |\xi|)^2\) 后至多 \(((k+2+A)^2+k+6+2A)\pi\)。显式类型检验已覆盖 \(k=2,s=0\)。[原核及证明](../../ImbalancedChen/Part3OriginalHeckeFourierKernel.lean)

实编、四个公共根公理审计、独立内核回放均通过。四条公共定理陈述与历史稿逐符号核对，回执记录了对象及依赖图。仅依赖固定的 Mathlib Fourier 和反常积分模块。[验收回执](compiler/final_verification_receipt.json)

F041 仍为 OPEN，冻结公式新增闭合数为 0。该界供原分母 Fourier 层的统一可求和上界及后续 Hecke Abel 极限使用。

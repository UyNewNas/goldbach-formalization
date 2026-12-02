# F041 原 Hecke 序列的实际 Abel 极限与 Petersson 识别

对每个正 level、权 \(2r\ge2\)、正标记 \(m\) 与实际整 cusp 矩阵，原 slash Hecke–Poincaré 序列在实参数 \(s\to0^+\) 时局部一致趋于原零参数展开。极限保持原 cusp 变换关系，包含权二。统一支配界使用原未缩放双曲载体，未加权的高 cusp 衰减为 \(y^{1-2r}\)。[实际 Abel 极限](../../ImbalancedChen/Part3OriginalHeckeLimitFamily.lean)

独立按原正分母在 \(s=0\) 证明全纯性，接回唯一可能的零分母项。该极限是原 cusp-form 全空间中的同一 cusp form。支配收敛把实际 Petersson 配对送到原竖直 Gamma 质量乘原宽一 Fourier 系数，故精确得到 cuspLimit 等于原 Pvector，均为实际未缩放的同一 Petersson 内积。[原形式与 Riesz 等式](../../ImbalancedChen/Part3OriginalPeterssonCuspLimit.lean)

两模块实编，原 cusp-one 的权二局部一致极限与趋零实例、权二实际 Pvector 等式均通过。四公共根仅依赖 propext、Classical.choice、Quot.sound，独立内核回放通过。回执固定原有十条公共陈述、源对象及实际声明依赖。[验收回执](compiler/final_verification_receipt.json)

F041 仍为 OPEN，冻结公式新增闭合数为 0。下一步在原两个具体 cusp 的同一归一化坐标中，将这个 cusp form 的 Fourier 系数换成物理 Kloosterman–Bessel 行，接回固定权 Petersson 等式及外层 signed 谱估计。

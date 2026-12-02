# F041 实际 Laplace K

沿用实际 K 的双曲积分及原 I 倒 Gamma 系列，证明原 `cutPlaneKWithZero` 与实际右半平面 Laplace K 相等。原来的零阶、非零纯虚阶和开正阶窄条均保留。二阶小参数系数来自实际反演后的正则 Gamma 积分，实轴等式在阶数连续性下接到边界，再在复参数右半平面使用恒等定理。两个相移点 `ε ± Iq` 直接实例化到原积分。

原紧支测试的积分边界与 F041 保持 OPEN。 新增冻结 F 公式闭合数为 0。

[编译与依赖回执](compiler/final_verification_receipt.json)

# F041 原主支 K 的正谱边界旋转

t04 的 `regular_rotation`、`regular_threshold` 与 `complementary_rotation` 已验收，保留两个原虚轴参数、两侧相位、K 配对的因子 4、常规核的 (2π) 以及零阶的 `-8 * actualJOrderDerivative 0 q`。常规项保留所有实数 t，补谱项保留 `0 ≤ a < 1/2`。

原非整数阶 K 表达式与零阶 I 负导数定义逐字保留。原倒 Gamma 系列的阶数全纯性以及两条斜率极限给出同一个表达式在零阶的可去极限。两个实参示例直接对原 `cutPlaneKWithZero` 在 `±Iq` 取值。[编译与依赖回执](compiler/final_verification_receipt.json)

后续 `boundary` 仍需把原主支表达式在右半平面与实际 Laplace K 绑定，并把其参数全纯性用于紧支测试积分的极限。F041 保持 OPEN。新增冻结 F 公式闭合数为 0。

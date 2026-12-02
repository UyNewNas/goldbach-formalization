# F041 原正谱复 strip 变换

原 `complex_strip` 在同一 B65 密度 `h` 和紧支撑余弦 profile 上成立。对于全部 `|Im ξ|<1`，`hhat` 等于 `ξ/π · tanh(πξ/2) · Phat`，并给出 `zero_mass`。有限宽度为 `π`，上下边界相位、垂直边消失及分部积分均保留原归一化。

直接复用已验收原投影中的绝对指数可积性及同一原密度。两个模块通过警告视为错误编译、两条原式实例、六条标准公理报告及独立 `leanchecker` 回放。[编译与依赖回执](compiler/final_verification_receipt.json)

F041 保持 OPEN。把复 strip 变换接入 B15 仍需原正号边界旋转、阈值二阶矩及作用于实际 native 谱数据的标量和。本轮新增冻结 F 公式闭合数为 0。

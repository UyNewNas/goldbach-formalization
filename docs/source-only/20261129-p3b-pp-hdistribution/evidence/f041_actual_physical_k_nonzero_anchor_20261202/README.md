# F041 实际物理 K 的非零锚点

对任意固定复阶 ν，原双曲 Laplace K 满足大参数公式 `√q exp(q) K_ν(q) → √(π/2)`。Lean 回放了原换元、Gaussian 支配和极限，以及原 `physicalK ν a y = √y K_ν(a y)` 的非零锚点。对任意 `a > 0` 与高度 `Y`，锚点严格位于 `max 1 Y` 之上。

原几何系数的参数 `ν = s - 1/2` 与 `a = 2π|n|` 直接实例化，保留整数标记及任意复阶。[编译与依赖回执](compiler/final_verification_receipt.json)

原几何系数与实际 native 右系数的接线及 F041 保持 OPEN。新增冻结 F 公式闭合数为 0。

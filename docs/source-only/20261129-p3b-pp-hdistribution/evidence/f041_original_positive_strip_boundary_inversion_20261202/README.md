# F041 原正谱 strip 边界与余弦反演

实际 `B` 保持相同的紧支撑 Laplace 项及带原符号的奇数矩修正。验证了整个函数、平移 `πi` 的精确反射、两侧边界值以及闭 strip 上一致的 `exp(-|x|)` 界。精确的顶边公式供后续轮廓积分使用。`Q`、原密度 `h` 和 `B` 的定义均保留存档字节。

`cosine_inversion` 对所有 `q ≥ 0` 接回同一未加权 `spectralTest ell Y q`，保留半轴积分和 `π/2`。归档中的一般偶 Fourier 桥由已验收模块供给。边界模块用 Mathlib 双曲函数微分接口恢复归档证明所需导入。

两方警告视为错误编译、两条原式实例、九条公理报告及两次独立 `leanchecker` 回放通过。审计记录查看实际类型与证明值依赖。[编译与依赖回执](compiler/final_verification_receipt.json)

F041 及实际余项投影 `original_projection` 均保持 OPEN。投影仍依赖原密度、四分之一轮廓和低余弦项的核验。

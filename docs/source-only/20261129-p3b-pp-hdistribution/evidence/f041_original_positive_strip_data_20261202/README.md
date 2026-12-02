# F041 原正谱 strip 的实际输入

`div_support` 将原 `testDiv` 的闭支撑限定在 `[Y/16,16Y]`。对同一个测试，`div_laplace_diff` 验证整性，`div_laplace_bounds` 通过一次分部积分给出闭上半平面一致界。`div_wave_Ioi` 与 `div_wave_integrable` 把原正半轴波积分接回这个 Laplace 项。

五项公理报告、直接实际测试实例和独立 `leanchecker` 回放已通过，支撑、系数和原九条定理签名逐一核对。[编译与依赖回执](compiler/final_verification_receipt.json)

F041 保持 OPEN。实际奇数矩积分及原投影仍待验收。

# F041 正号 Petersson 的原 cusp-one 有限算术

`bad_modulus` 证明非互素的原物理正分母整行消失。`good_modulus` 把 `cuspSum N C cuspOneMatrix m n` 等同于同一有向行的 `cuspOneMatrixSum N C h m n`。结论对原有两个整数频率成立，保留相位 (e(n/N))、原模数 (C) 和逆剩余类。

`P3FiniteKloostermanUnitScaling` 使用原完全 Kloosterman 和的单位替换。它保留频率公式中的原 Fourier 参数和比例因子。两份源沿用固定归档的公开声明。对旧单位逆元 API 的适配和矩阵项的定向化简只在证明体内。

使用 B50 的固定 Lean 和 Mathlib 环境编译。五个公开根仅依赖 `propext`、`Classical.choice`、`Quot.sound`。非互素与互素两支独立实例均通过。两模块经独立 `leanchecker` 回放。完整正号的固定权 Petersson、标量谱和实际 F041 上界仍待完成。本轮新增冻结公式闭合数为 0。

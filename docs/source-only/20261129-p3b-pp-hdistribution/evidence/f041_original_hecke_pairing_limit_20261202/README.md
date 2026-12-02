# F041 原正则化 Petersson 配对及其全基投影极限

实际 `GammaInfinityCosets N`、同一权 (2r) 的 slash action 和原 Hecke seed 定义原 Poincaré 序列。逐项密度恒等式将原 `heckeP` 与已验收的 Hecke 条带积分连接，得到 `hecke_pairing`。对全部 (s>0) 及 (r\ge1)，该未缩放 Petersson 配对等于原 q-expansion 系数乘同一 Hecke Gamma 质量。

在原实际 cusp-form 全空间上，原全正交基按原共轭方向取系数，得到 `holComponent_eq`。当 (s\downarrow0)，`holComponent_limit` 把该全基投影在原 Petersson 范数下收敛到 `Pvector N r 1 m`，包含明确权二实例。[原定理源码](../../ImbalancedChen/Part3OriginalHolomorphicPoincare.lean)

编译、原权二实例、五公共根公理审计与独立内核回放通过。图记录类型和证明值边；历史稿源比对固定两条主定理陈述。[验收回执](compiler/final_verification_receipt.json)

F041 仍为 OPEN，冻结公式新增闭合数为 0。尚需实际 Poincaré 序列的局部一致 Abel 极限、其 cusp form 识别及原物理 Kloosterman–Bessel 行。

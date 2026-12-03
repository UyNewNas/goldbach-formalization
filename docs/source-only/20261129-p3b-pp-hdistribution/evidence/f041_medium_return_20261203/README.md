# F041 的原 Medium 终点回代

对应冻结稿 `analytic-appendix.tex` 的 `ana:dispersion-bound`、`ana:smooth-tail` 与 `argument.tex` 的 `eq:current-medium-conclusion`。`f041RestrictedMedium_of_actual_signed_Eq25` 的结论是原有 `RestrictedMediumTarget F`，保持原 `MediumAtom.signedError`、模数权、移动剩余类和任意实数对数精度。

以 `exists_fixedCutoff_cauchy_E2_of_uniformAuxiliarySW` 为实际 Cauchy 消费者，在原有 admissibility、辅助 SW 和同一实际逐块 Eq. (25) 输入下，直接使用 `actualSquareRetainedCRT_eq_V_mul_actualSquareE2` 将已验收的 E2 上界代回。Cauchy 系数中的 `Q1 * 2^j` 与 E2 的相反因子精确消去。取整对数精度并支付 beta 二次矩后，原 dyadic 二重和的块数由原 `actualProductCap` 和 `dyadicIndexCarrier` 控制。最后复用 `signedError_sub_tail_sub_deleted_sum_norm_le` 与 `exists_actualSmoothTailSignedError_log_saving`，得到完整 `‖signedError‖` 的原目标上界。

本步消去终点所需的 Cauchy 预算归并、两层 dyadic 求和、原精确乘积修正与原光滑尾项。`hSpec` 限定在原索引载体内，保留原 beta、signed/dyadic 载体、符号、标记、两个相位及实际共同频率区间，并要求一个统一 `Kblock` 与尺度阈值，块损失为 `x^(σ/280)`。下一数学输入是从登记的经典谱定理对同一实际对象推出这个精确的 `hSpec`。完整 F041 仍为 OPEN。

编译环境、独立内核回放、传递公理及源码指纹见 `compiler/verification.json`。编译环境对已有 `P3BM001ActualCrossNonzero` 和 `P3BM001AuxiliarySWConsumer` 使用父提交的逐字节源码重编，采用已经验收的 E1 供应者。

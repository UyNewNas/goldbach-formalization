# F041 的实际非零 CRT 和式回代

对应冻结稿 `analytic-appendix.tex` 的 `ana:E2-final`。`f041ActualSquareE2_return` 将 `f041ActualE3_cell_return` 用于有实际非零 Lambda 权的 `d` 和三个 cell，消去未占用项，随后通过 `actualSquareRetainedCRT_eq_E3FixedD` 按原式的 `V/d` 系数汇总。这里对整数 dyadic 区间支付 \(\sum_d 1/d\le1\)，再用实际光滑支撑的 \(D\le x^{\sigma/10}\) 单独支付原稿的 \(1/D\)。

`exists_actualSquareFullCRTNonzero_retained_power_tail` 补回实际被截掉的非零 CRT 模式；没有实际 Lambda 支撑的空块两式均为零。对于原始 \(D=2^j\) 和 \(T=U/(\log x)^{\mathrm{sep}}\)，Lean 同时控制 `actualSquareRetainedCRT` 和 `actualSquareFullCRTNonzero` 的绝对值除以 \(V\)，共同上界为

\[
K\,\frac{U^2}{D Q_1}\bigl(1+\sqrt{1+\sqrt{K_{\rm block}}}\bigr)x^{-\sigma/2}.
\]

实际消费者是 `actualDyadicSquareSum_clean_restored_eq_zero_add_nonzero` 的非零 CRT 项，随后由 `actualDyadicSignedBlock_norm_le_correction_add_sqrt_dispersion` 回到原 signed block。这一步消去该消费者所需的 E3 cell 汇总和非零 CRT 截断尾项。显式保留实际同一 beta、正负号、Fourier 区间的逐块 Eq. (25) 输入，其损失指数在本步取为 \(\sigma/280\)。同族经典谱输入和统一损失预算，以及 E1、清洁条件恢复、SW 项和原 Medium 尾项的最终归并仍待接入。冻结稿 F041 的终点 `eq:current-medium-conclusion` 仍为 OPEN。

编译与独立内核回放见 `compiler/verification.json`。公理报告与项目声明的类型和证明值依赖图同目录可读。

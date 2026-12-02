# F041 原正谱紧支撑余弦 profile

`testDiv` 使用实际 `spectralTest ell Y q / q`。原正支撑严格在 `Y/16` 和 `16*Y` 之间，因此负半轴反射保留原余弦积分，`q=0` 附近的除法光滑性来自支撑。`cosineTest_apply` 保留对正半轴的原积分和 Mathlib `2π` Fourier 频率换算。

`profile_apply` 将同一个积分取在 `s=cosh u`，`weighted_profile_L1` 验证 `cosh u` 乘该 profile 范数的可积性。偶 Fourier 桥复用原两条声明及原命名空间，并从只有在 K 专门实例才需要的导入中抽出。相关声明与存档签名的比对、实际测试实例、两次独立内核回放、五条公理报告及类型和证明值依赖均随包保存。[编译与依赖回执](compiler/final_verification_receipt.json)

F041 保持 OPEN，`OriginalPositiveStrip.original_projection` 的其余步骤尚待核验。

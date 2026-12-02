# F041 原固定权 Petersson 全空间与预迹

实际 Γ₀(N) 在上半平面的可数平移覆盖整个上半平面。每一份原 carrier 的平移都有同一商测度。连续拉回函数若在该商测度下几乎处处相等，则在整个上半平面逐点相等。[商空间证明](../../ImbalancedChen/Part3Gamma0QuotientContinuousFaithfulness.lean)

保留原稿的全空间 `CuspForm (levelGroup N) k` 和任意正 level，按实际模形式范数乘积证明有限维。固定权 `2r` 的 Petersson 内积使用原 `gamma0Carrier N` 和 Mathlib 未缩放的双曲体积，得到了全空间的完备标准正交基，包含权二实例。[有限维证明](../../ImbalancedChen/Part3OriginalHolomorphicFiniteDimension.lean) [内积与基](../../ImbalancedChen/Part3OriginalHolomorphicPeterssonSpace.lean)

实际两个 cusp frame 保留原点 `1` 和 `cuspOneMatrix`，原 Fourier 系数按相同共轭顺序进入 Riesz 表示及全基求和。`normalized_P_coefficient` 得到原稿 `4π Γ(2j+1)`，其左端仍是 Riesz 代表元的系数。[预迹](../../ImbalancedChen/Part3OriginalPeterssonPretrace.lean) [固定权等式](../../ImbalancedChen/Part3OriginalPeterssonNormalization.lean)

原有限维文件与指定历史 Git blob 逐字节一致。空间迁移复用已验证的商测度，预迹从历史文件提取并复用已验收的 vertical mass 与 Fourier 缩放。编译、两个实际 cusp frame 的固定权类型检验、权二类型检验和独立内核回放均通过。16 个公共根仅依赖 `propext`、`Classical.choice`、`Quot.sound`。依赖图分别记录声明的类型和证明值边。[编译与回放回执](compiler/final_verification_receipt.json)

F041 仍为 OPEN，冻结公式新增闭合数为 0。正轨的下一步是证明原 `s > 0` Hecke strip unfolding 及其权二 Abel 极限，随后将 Riesz 代表元与实际 Poincaré 序列和物理 Kloosterman–Bessel 几何行识别。

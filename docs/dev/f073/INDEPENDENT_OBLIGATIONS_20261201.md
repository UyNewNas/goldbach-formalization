# F073 数值证书后的独立数学义务审计

## 后续验收状态（2026-12-01）

以下原始审计保留当时缺口的追溯记录，其中“尚缺”的 F075 局部端口已经由后续实际证明补齐；不应再按历史文字重复推进。

- 原 sourceBank 恢复策略的模数支持、rounding loss、直接物理密度与计数入口，已经在 `cc699907`、`7ae87d29` 验收发布。
- 本轮进一步消费完整 F073 积分下界，证明同旧策略的实际 raw 增益、同一个物理系数的数值密度增益及实际 `3U1+U2` 中的认证恢复贡献。
- 对同一个实际 rounded rho，经典短模数范围与完整 modulus-prime 均值修正已经支付；计数式明确保留相同系数的 singleton PP 尾项。
- 七个目标/直接 provider 的严格编译、独立内核重放和 35 条声明的公理审计已通过。完整数值 DAG 没有重跑。
- F072 完整 W-inclusive 旧策略许可与基底密度、F043 真实长模数 PP 小量仍 OPEN。完整 F075、hstarts、hLower 仍未关闭；本轮新增完整锁定公式关闭数为 0。

在上述已发布的 `a1015665` 基础上，后续又完成以下真实局部步骤：

- 当前实际 rounded rho 的上端 collar 和 lower trim 已支付到任意正的归一化余量；具体 C∞ profile 直接构造，没有自由 smooth 几何前提。最终计数保留同一系数的两个 `compiledSmoothTailPP`，原恢复分子只计一次。
- `P2OriginalLowerBoxAuxiliary` 证明真实有理闭盒的 Gamma、物理/辅助层级二分法、W 初始化余量及统一网格阈值；闭盒最小值没有被等同为有序子区域的 infimum，完整 W 许可仍开放。
- 最终 29 个模块的严格编译与独立重放、53 条声明公理审计通过。B 的准确已验收除数供应者被直接复用；未新增数值抽样或重跑 F073 DAG。
- F043 仍缺实际 smooth PP 小量及其真正的导数族、dyadic/HB/Fourier/SW 接线。当前统一 epsilon、kappa_0 的 boundary 结论不自动给出后续分布所需的相对 buffer 预算或依赖实际有限族的 moment 参数次序。

精确声明、量词、误差预算和回执见 [最新验收结果](../f075/20261201-smoothed-starts-result.md)。以下原始审计继续保留历史问题定位，不能将已经补齐的旧局部缺口重复计为待办。

## 原始审计记录


基准：`mainline-c-20261130@4aee0d25c4350102779fb6bf208fd78670a9db89`。本审计不为 F072/F075/F043 新增编译或内核重放证据。F073 全量任务已由独立数值流水线验收完成，见 `20261201-full-result.md`；以下三个算术义务仍保持 OPEN。

## 结论

F073 的全量整数目标已经通过，Final 已复用 `sourceRestoreTotal_sound` 把它接到实际 `sourceBank` 的恢复积分。已有 `tendsto_sourceBank_restore` 将该积分接到同一个旧 boxed tent policy 的恢复前后 `rawFullStart` 密度差。该链中不需要重证单盒、prime tuple、积分或有限并集。

这还不能直接代入最终 `hstarts`：当前旧 selector 明确拒绝 W 分支；已有完全支付 rounding 与 modulus bound 的 F075 消费者只接受 `retainEven (compactPlan ...)`，而恢复后的 policy 是 `restoredStartRetain ...`。另有同一恢复后 rounded rho 的 signed PP 尚待 B 供应。

## 已有精确入口与可复用项

- `P5OriginalRestoreSourceBank.tendsto_sourceBank_restore`（实际 namespace 为 `ImbalancedChen.P5OriginalRestoreThirdEnvelope`，文件 `P5OriginalRestoreSourceBank.lean:278`）输入 `(S : CompactStart) (bank : CandidateBank m) (buffer : ℚ) (hb : 0 < buffer) (hS : S.start = .second) (he : (S.epsilon : ℝ) ≤ 1/25)`；输出一个共同正 buffer `rho ≤ 1/2500`，以及恢复前后真实 `rawFullStart` 差乘 `log N / singularSeries N` 收敛到完整恢复积分。
- `P5OriginalRestoreIntegerSource.lean:298` 的 `sourceRestoreTotal_sound` 没有自由数值假设，将原整数求和除以 `2^80` 送到同一积分。
- `P5OriginalCoefficientArithmetic.lean:63` 的 `slantedRestoration = 5900940623085383187303 / 1208925819614629174706176`，其分母恰等于 `2^80`。
- `P5OriginalFixedDensitySupplierAssembly.lean:40` 的 `originalGroupedStarts = 3 * savedL1 + savedL2 + ordinaryStartChange - removedH248 + weightedSixIntegrals + slantedRestoration`。恢复项只加到 L2 一次；最终 Chen 总组合还另有整体四分之一，不能再给恢复项额外倍数。
- `P2LowerFiniteCellBetaCompiler.rho_minorant`、`rho_abs_le_one`、`rho_at_product` 对任意 raw policy 成立，所以恢复后 policy 的物理点态下筛和 small/rough 附着基本代数不需重证。
- `P5OriginalStartsCommonBetaCount.exists_original_common_beta_grouped_count_paid_beta_below` 的 `ra rh : List ℕ → Bool` 任意，可直接以恢复后 h-policy 实例化；它已经支付共同 beta 与排除中心素数损失，保留实际 rounding 与 signed sharp error。
- `P5OriginalStartsRoundedSupport.rounded_nonzero_has_retained_witness` 与 `P5OriginalStartsRoundingWalls.rounding_difference_has_mixed_witness` 对任意 policy 成立，恢复后 policy 仍可复用。

## F072：W 分支许可和完整旧策略

直接源码阻塞：`P2OriginalLowerWholeBoxBranchSelect.lean:137–146` 的 `formRankEligible` 对 `(3, .wSlot _)` 返回 `False`。当前 `CandidateBank`/`select` 路线因此只证明 tent 分支选择；不能把它报告为含 W 的完整原始下筛策略。

`P5OriginalRestoreThirdEnvelope.third_W_le_boxUpper`（第 86 行）仅证明几何上界

`153/256 - 3*t/8 ≤ thirdBoxUpper lo hi`

假设只是 `lo 2 ≤ t`。它既不提供 W 的因子分解/分布许可，也没有取消上述 selector 的 `False` 分支。

`actual_boxed_third_trace_le`、`tendsto_boxed_restored_slab`、`tendsto_sourceBank_restore` 均针对既有 boxed tent selector。对于真正包含 W 的旧策略，仍须先有正确的原策略定义、W 的源许可及其实际第三 cap 上界，不能只把 `False` 改为 `True`。

另外，其他 `P5OriginalJointCommonBetaModel` / ALL16 模块中的 W 属于 U10/U11 joint upper source，输出 `jointPresievedSigma`；不能作为此处 start lower policy 的 W 许可。

## F075：恢复后 policy 尚缺的具体端口

用下列既有表达式记恢复后的 h-policy（仅本审计简写，不新增 Lean 定义）：

`rhRest N := restoredStartRetain (old N) (restoreFamilyPick sourceBank (pick N)) (restoreFamilyLevel sourceBank (pick N) (Q N))`。

### 1. 真实 rounding loss 的小量

需要为这个确切 `rhRest` 建立与 `exists_compact_roundingLoss_paid` 同形的结论：固定原始 coarse policy、sourceBank、正 presieve exponent 后，对每个 `delta > 0`，选一个与 N 无关的正 fine mesh 上限，使充分大偶数 N 满足

`actualSmallEulerProduct N cap (N^alpha) * roundingLoss (rhRest N) N cap (N^alpha) (N^(19/125)) tau ≤ delta * singularSeries N / log N`。

现有 `exists_compact_roundingLoss_paid`（`P5OriginalStartsRoundingWalls.lean:652`）硬编码 `retainEven (compactPlan S table buffer) ...`，不能直接 rewrite 成恢复后 policy。最短数学补件是证明恢复 policy 的同 label 混合纤维只能落在：既有旧策略墙、有限 m800 pick 边界、恢复后 frozen residual cube 边界。随后复用已经证明的 `AffinePrimeWallReserve.exists_actualPrimeAffineWallStrip_mass_lt` 及现有 reciprocal-weight/Fubini 论证。无需重造 prime-wall 小量理论。

### 2. 同一恢复后输出 rho 的物理层级

需要对 `P2LowerFiniteCellBetaCompiler.rho (rhRest N) N (commonCap N) (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N)` 证明其非零支持的模数上界，最终保持严格 `q < N^(299/500)`。

当前 `compact_raw_modulus_le_topCap`、`rounded_rough_modulus_le`、`rounded_physical_modulus_lt`、`common_rounded_physical_modulus_lt_theta` 均把 compact policy 写进结论。`boxedPlan` 定义上就是 `compactPlan S (boxedTable …) rho`，所以旧 boxed 分支的 ceiling 可以直接实例化既有结果。真正需要补的是恢复后同一 retained 路径的二分归纳：未触发第四祖先 flag 时回到旧 support；触发后由 rank-4 admission 获得完整 frozen lower Rosser admissibility，并用 `ordinaryParityRosserPolicy_eq_full_on_valid_prefix` 传播到后继（包括 odd bypass）。随后才得到恢复后 raw retained modulus 的同一 `topCap = 153/256` 上界，再复用同 label witness、rank 乘 mesh 误差和 small beta 因子预算。`sourceBank_row` 的 cap、full/selected-square 及 `restore_history_admissible` 已提供恢复部分的具体几何供应者，但尚无该 restored output 的完整支持定理。

### 3. 原旧策略的真实基底密度

F073 仅证明恢复差值，不证明旧原策略的全部基底。仍须把真实选中行库（包括 W）及其 old third/fifth/telescope 与

`3 * savedL1 + savedL2 + ordinaryStartChange - removedH248 + weightedSixIntegrals`

匹配。任意 `CandidateBank m` 参数不是上述保存常数的认证。

## F043：必须交付的同一个 rho

精确算术误差入口是 `P5OriginalStartsCommonBetaCount.sharpError`（第 45 行），定义等于 `compiledSharpError`，后者在 `P5OriginalStartsOneSidedCentre.lean:149` 定义为：

`P5OriginalSharpPrime.totalPiError N (P2LowerFiniteCellBetaCompiler.support N cap w z) (P2LowerFiniteCellBetaCompiler.rho policy N cap w z tau L)`。

其中 `totalPiError` 就是

`∑ q ∈ support, rho q * (chenPrimeAPCount N N q - #(chenPrimePrefix N) / φ(q))`。

最终 hstarts 最小需要对实际 `ra` 和 `rhRest` 的组合误差有任意精度下界：

`-delta * singularNormalization N ≤ 3 * sharpError epsilon N (cutoffA N) tau (ra N) + sharpError epsilon N (cutoffH N) tau (rhRest N)`

对每个正 delta、充分大偶数 N 成立。B 供应的同 rho signed PP 绝对值小量足以推出它，不能换为裸 support 大小或无符号和。

已有 `singleton_PP_eq_total_prime_mean_add_correction` 与 `abs_totalPiError_le_three_parts` 可以复用有限恒等式和校正。现成条件定理 `original_sharp_prime_logAccuracy_of_smooth_and_actual_lowerTrim`（`P5OriginalSharpPrimeSynthesis.lean:189`）的系数是未舍入的 `actualLowerSmallRoughRho`，前提为 `hSmoothSignedPP` 与 `hActualLowerTrimSignedPP`，不是当前 rounded compiler 的 rho。`raw_attachment_eq_actual` 只识别 raw attachment，不识别 finite-cell rounded rho；因此不能无证明地套用该条件定理消去 `compiledSharpError`。

注意 `sourceBank_common_history` 的实数 buffer `rho` 与 F043 物理系数函数 `rho_N` 含义完全不同。

## 到真实下筛密度与最终消费者的最短顺序

1. 已完成全量数值 Final，得到原分子除以 `2^80` 的实际 sourceBank 积分下界；该数值与 `slantedRestoration` 一致，正式声明及回执见最终验收记录。
2. 直接消费已有 `tendsto_sourceBank_restore`，得到相同旧策略的 normalized raw density 增量最终不低于 `slantedRestoration - delta`。只是常数识别和已有 Tendsto 的 eventual 下界，不需要新积分或单盒证明。
3. 固定完整原旧策略及基底密度（F072/W 与现有真实行库供应者），在同一个策略上加上恢复项。
4. 用通用 beta-paid grouped count 立即接入恢复 policy；补其专属 rounding-loss 与 full modulus 端口，再接 B 的同 rounded rho signed error。
5. 现有最终入口 `P5OriginalCoefficientArithmetic.eventual_mean_of_fixed_original_grouped_suppliers`（`P5OriginalFixedDensitySupplierAssembly.lean:122`）所需 `hstarts` 精确为：

   `∀ delta : ℝ, 0 < delta → ∀ᶠ N in atTop, Even N → (originalGroupedStarts - delta) * singularNormalization N ≤ 3 * currentChenUpsilon1 N + currentChenUpsilon2 N`。

该终端已有，无需新增八组总装配接口。F073 数值/积分完成只推进其中 restoration 供应项，不可宣布整个 hstarts 或 hLower 完成。

## 恢复后模数供应者的下一步（源码推导，尚未编译）

原 `qCap` 的三个端点分支提供一个统一上界：设实际 mask 端点和 L≤H、三分支最小值 M，则 `4*M ≤ 3*(1+L)/2 + (57/64-3*H/2) ≤ 153/64`，故 `qCap ≤ 153/256 - 1/13977600 < 153/256`。`m800Region_disjoint` 使同一 history 至多选中一个 box；有限和 level 可用 `Finset.sum_eq_single` 化为该项或零。该几何上界本身尚不能替代上面的 retained-path 归纳。P2 缺四个相关前置缓存，未为这条独立义务重建整条依赖链；本轮没有将该推导计作 Lean 新进展。

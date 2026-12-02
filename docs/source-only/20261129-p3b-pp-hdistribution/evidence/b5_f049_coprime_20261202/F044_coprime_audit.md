# F044 原手稿边界审查与 actual-compact correction 候选

## 结论与范围

截至本子任务交付，**原 F044 和 S1 全 G1–G16 策略闭合均计 0；本轮只可验收当前 actual-compact correction supplier。** 独立源审查指出：当前 `actualExtendedThirdCompactUpperPolicy` 冻结第三祖先的 level，而冻结稿原 rho 还包含第 4/5/6 层及选中第 8 层改动；两者尚无同一性证明。原稿只要求原 rho 有固定界 M，当前 compact 实例证明的是 |rho|≤1。不得把这个实例认作原完整系数，亦不得以泛化一个 M 参数掩盖策略同一性缺口。本子任务不再添加 M 泛化或同类包装。

旧 114 条链已经编译了当前实际光滑二素数外包的精确零修正及其真实上界消费者；它只覆盖该粗糙度门和该系数对象下的特殊家族。原稿 F044 还允许较小正指数的原始素数，因此需要真正的 prime-slot union bound。新候选完成的正是这一算术步骤在当前 compact 系数上的实例与 little-o 传递，保留其当前真实 B consumer 的价值，但不越过上述原 rho 边界。

本子任务交付两个新的 SOURCE_ONLY 候选：

1. `P3BActualCoprimeMeanCorrection.lean`：对当前实际 compact policy 的同一 `attachedUpperModuli` / `attachedUpperCoefficient`，任意 rank-k 非负原始素数权重，给显式有限界
   \[
   |\mathrm{Correction}_N(W)|\le 8kX_WN^{-a_*}(1+\log N).
   \]
   仅要求非零 W 的每个原素数至少为 N^{a_*}，以及 N^{a_*}≥2。没有 hcoprime、hBudget、任意 rho 或未证明的支持截断作为最终定理入参。
2. `P3BActualCoprimeMeanCorrectionTerminal.lean`：直接复用原 `PowerErrorBudget.eventually_powerLog_le_singularNormalization`，从原命题明示的同一 W 的质量条件 X_W=O(N/log N) 推出任意 tolerance>0 下 eventually Even N ⇒ |Correction|≤tolerance·H_N。

以上还需要 root 的真实编译、公理审计及规定的 kernel replay。本子任务没有执行编译或 Git 写入。数学范围是**当前 B 条件终端所消费的 actual-compact policy 家族及其原始非负 W**；它与冻结稿全部上筛改动及 S1 G1–G16 策略的同一性仍未证明。原始锁表只给冻结陈述和旧供应者，不是可直接继承的 closed 状态。即使这两个候选完整编译、审计、重放通过，也只更新 actual-compact supplier 的状态，不能增加原 F044 或 S1 全策略闭合计数。

## 冻结来源

- 手稿 commit：`b09e5791235ea2249ebc100db9d728251b276efa`。
- 手稿 `paper/release-20261106/en/argument.tex` blob：`90234d94460f1d7d59982635d7bf54c9b19250da`。
- F044 来源：`eq:current-coprime-correction`，原证明段 378–407；命题的完整 W / mass 条件在 360–374。
- B 当前 head：`a87d67baf3f2c95b548695870e027da820a7a02f`。
- short 当前 head：`3d34cbc3cd9982c6664e3666f6edf6299f45a458`。
- 锁表 `docs/FORMULA_LOCK_1106.md` blob：`58f5cad3f9285cd1b42a6d73b671b435b0ba8af6`。
- 供应者映射 `docs/FORMULA_SUPPLIER_MAP.tsv` blob：`6bf562b64a9d7f75dd3d5e70fa70c30e5de1a538`。

源文件链接：

- [冻结 F044 手稿](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/argument.tex)
- [当前 short 公式锁表](https://github.com/UyNewNas/goldbach-formalization/blob/3d34cbc3cd9982c6664e3666f6edf6299f45a458/docs/FORMULA_LOCK_1106.md)
- [当前 short 供应者映射](https://github.com/UyNewNas/goldbach-formalization/blob/3d34cbc3cd9982c6664e3666f6edf6299f45a458/docs/FORMULA_SUPPLIER_MAP.tsv)

## 原式及全部适用边界

原稿固定一个有限、非负、原始素数带标签的 prime-product family，rank 有统一上界，权重有统一界。每个原始素数至少为 N^{a_*}，a_*>0 固定；完整乘积为 O(N)；几何限制属于原许可家族。记

\[
X_W=\sum_{\mathbf p}W_N(\mathbf p),\qquad
X_W^{(q)}=\sum_{(p_1\cdots p_k,q)=1}W_N(\mathbf p).
\]

命题明示假设

\[
\limsup_{N\to\infty,\ 2\mid N}\frac{\log N}{N}X_W\le J<\infty.
\]

F044 要求对原实际上筛系数，

\[
\left|\sum_q\frac{\rho_N^{\rm up}(q)}{\varphi(q)}(X_W^{(q)}-X_W)\right|
\ll X_WN^{-a_*}\log N=o(H_N).
\]

rho 可以带符号；W 在这个正乘积命题中非负。原 rho 的固定有界性是 |rho|≤M，而候选的当前 compact 系数供应者给 |rho|≤1；这是明确的实例边界。禁止把 W 的非负性误移到 rho。稿内证明是先证 ℓ|q 的加权 reciprocal-totient 预算，再对固定个数的原始素数槽作 union bound；没有 N^{theta_*} 模数个数损失。光滑外包可有 m≥N。每个固定近似精度中，点态 majorant、density、PP 和 correction 必须是同一 rho；不同精度之间允许换系数。

候选的有限结论甚至不需要 smoothness、product O(N) 或原始素数互异：这些不是 coprime union bound 的必要前提，不是被偷偷删除的误差项。little-o 消费**同一 W**的原始质量前提。该质量前提只是原 proposition 已写出的条件，不是把目标 correction 作为输入。

## 当前锁表为什么尚未闭合

当前映射中 F044→S06→`ImbalancedChen/P4BDirectPPUpperAssembly.lean`，锁定 blob `82ecc7cb47e17873c05a1fb39fad30b8a3f454e6`，状态为 `conditional-signed-PP-and-density`。`PROOF_SUPPLIERS.md` 的 S06 同样说明 hdensity、hUniformPP、domain cover / coprime 等仍需真同系数证明。

该旧路径在当前 B 和 short 头均返回 404；不可据此假定证明已被替代并验收。直接按锁定 blob 读取得到原全文：其 terminal 是 `eventually_RealB_le_currentK_log_of_actual_density_uniformPP`，消费 sharp `P4BLabelledPairDictionary.W` 的 `UniformPrimeProductTarget` 和 hdensity。它自己明确没有证明这个不连续 sharp W 的几何许可；不应把它作为原光滑 PP 的已证供应者。不可从这份旧接口推导原 F044 closed。

## 已有实际零修正：应复用，不应重造

`P3BSmoothOuterCoprime.smooth_outer_labelled_coprime_sum_eq_zero` 已证明：对实际 `smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff kappa N) width`，在

- hb:0<b，hnu:0<nu，2≤N；
- epsilon²≤r，0<width；
- 2*width≤baseline b kappa−nu*r；

下，同一个 attached Q/rho 的 correction 精确等于 0。它的粗糙性由实际 smooth profile、实际 labelled-product fibre 和实际 sieveProduct 支持证明，不把粗糙性作为外加 hcoprime。

直接真实消费者：

`P3BSmoothOuterUpper.RealB_cast_le_actual_smooth_outer_density_add_PP`

其 proof-value 明确调用 `smooth_outer_labelled_coprime_sum_eq_zero`，从 `P3BIntegerShift.RealB_cast_le_labelled_outer_density_plus_PP` 中消掉 correction，保留 signed PP、sieve ceiling、完整 cutoff+1。

该链进一步进入 `P3BSmoothOuterBudget.eventually_RealB_le_actual_smooth_budget_of_density_constant` 及 `P3BActualRetainedModeUpperTerminal.eventually_RealB_le_densityConstant_log_of_compact_retained_modes`。此现有上界终端的剩余硬切集仍是实际 hDensity 和实际 hModes；再造二素数 correction=0 包装不会减少它。

## 新候选的真实证明路径

1. 对任意 p prime、q>0、p|q，有 φ(q)≥(p−1)φ(q/p)。使用 pinned Mathlib 的 `Nat.totient_mul_of_prime_of_dvd` / `Nat.totient_mul_of_prime_of_not_dvd` 分两种整除情形；因此这里不需额外添加 squarefree 前提。
2. q↦q/p 在 p|q 的模数集合上单射，且其像在 Icc 1 D 内。调用既有 `sum_reciprocal_totient_subset_le_log`，得到
   \[
   \sum_{q\in Q,\ p\mid q}\frac{|\rho(q)|}{\varphi(q)}
   \le\frac{4(1+\log\max(1,D))}{p-1}
   \]
   （Q 内 q>0、q≤D、|rho|≤1）。这是原稿缺的真实 prime-divisor 预算，非仅掩码恒等式。
3. 完整 labelledProduct 与 q 不互素，必有一个原始 prime slot 整除 q。对槽求和，只产生 k，不假定素数互异，也不丢失标号重数。W≥0 用于原正乘积命题的 union bound；rho 保持在外层 signed sum，估计时按绝对值支付。
4. 在实际 compact coefficient 中移除 rho=0 的模数，严格保留原求和。既有 `activeModuli_geometry` / `attachedUpperCoefficient_nonzero_le_coarse_cap` 供应 q>0、|rho|≤1、q≤N^thirdPrefixTheta。thirdPrefixTheta=299/500<1，故对 N≥2 可取 D=N；没有自由 hSupport。
5. 用 p≥N^{a_*}≥2 得 1/(p−1)≤2N^{−a_*}，主有限界的常数为 8k。这个常数与 W 无关，因此原固定有限家族可统一使用其 rank 上界与共同正指数。
6. 同一 W 的质量 X_W≤C N/log N，加上 eventually log N≥1，使有限界≤16kC N^{1−a_*}。直接调用已有 `eventually_powerLog_le_singularNormalization (16*k*C) (1-aStar) 0`；aStar>0 恰好给所需 θ<1。没有复制 PowerErrorBudget，也没有新增 singular-series 假设。

`prime_divisor_signed_totient_sum_le` 是仅新增的公共必要有限预算；其他 generic union / reciprocal 步骤为局部 private 定理。实际公开终端不接受任意 rho，不接受由外部提供的 prime-divisor 预算或 correction。

## 完整乘积=N 与 >N 的审计

候选的 carrier 始终是 `labelledPrimeTuples k P`，保留重复素数与原始槽。其定义只有所有槽为素数的筛选，没有 `labelledProduct t < N` 或 `≠N` 的 filter，也没有 Nat.sub、tau(N−m) 或 tau(0)。唯一模数裁剪是 rho(q)=0 项，在同一个原系数上精确消零。

原 integer-shift consumer 使用 `Nat.ModEq q m N ↔ q ∣ Nat.dist m N`，对 m=N 与 m>N 都成立。coprime correction 不等于完整 signed PP 误差。事实上实际 q 与 N 互素时，若 m=N，该 tuple 的 coprime-mask correction 为 0；但是 congruence kernel 的 diagonal 仍属于 F043，不能由 correction=0 推出其谱/分布估计。候选没有用这个特殊对角观察删任何 tuple。

## 同 W 质量前提的实际绑定

原有限 limsup 前提蕴含 terminal 所用 `∃ C≥0, eventually Even N → X_W≤C*N/log N`：取原 limsup 的固定余量 1，并把常数增大为 |J|+1 即可。这里没有要求一个比原稿更强的收敛率、精细 J、PNT 余项或密度。

当前实际 smooth pair 的这个质量前提不需要新分析假设，已有供应链为：

1. `P3BUpperShellPaid.exists_uniform_three_wall_budget hb hb1 htheta hbelow 1 zero_lt_one`，其中 0<theta<baseline b kappa，先给 omegaMax>0。
2. 固定 0<omega≤omegaMax 后，`P3BThreeStripReduction.eventually_four_strips_le_of_three_strips hkappa zero_lt_one` 供应四条 strip 的 δ/2 预算。
3. `P3BSmoothOuterMass.eventually_smoothPhysicalPairOuterRamp_mass_le_of_strips hb hb1 hkappa homega zero_lt_one` 得**同一个** smoothPhysicalPairOuterRamp 的质量≤(log(1/b)+1)N/log N。

当 0<b<1 时 C=log(1/b)+1>0。必须保持先固定 omega，再 N→∞；不能将这个结果扩展到任意大的固定 width。这三个模块以及 sharp `RealHalfProductMassSuppliers` 都在旧 114 条鲜编译收据内。无需新增 smooth pair correction 包装，因为它已有精确零修正。

sharp `P4BLabelledPairDictionary.W` 的源质量则由精确 labelled/source 字典与 `RealHalfProductMassSuppliers.tendsto_realHalfProductSource_manuscriptCutoff_mass_of_suppliers` 供应。这个质量事实不能把 sharp W 变成 licensed smooth PP 家族。

对其他 marked / switched 原始 W，terminal 保留的同 W 质量仍为原 proposition 明示条件；不可用 bad pair 质量替它。若新的 C 消费者选择此 terminal，需把该消费者自己的真实 W、rank、aStar 与质量供应者实例化，不能凭名称认定同源。

## 证据与接受层级

旧 114 条确有以下 source/object 绑定的 exit-0 编译：

| 模块 | source SHA256 | 作用 |
|---|---|---|
| P3BActualOuterIntegerShift | da8f06737eb34aadc44b4a8449d2e6a293f81280162d4cfaeece6014a6c71450 | 保留完整整数移位与 correction |
| P4BLabelledOuterPushforward | 184aafce262acd91a2f8ab561a53cc09522cb14d8afad729d31ccf77fcf7343e | 完整产品 fibre / source 等式 |
| P4BOuterCoprimeElimination | ea6b54f4d44071d1476e4015f1e51c002e5be72f9631778b9ae541bb3f0f8f63 | 既有粗糙支持消元 |
| P3BSmoothOuterCoprime | e9a51ef206941a30b5281513a86d5d198a509a1986b3a69a3e52dffaff73e51c | 实际 smooth pair 的精确零修正 |
| P3BSmoothOuterUpper | 4df30aaab81bed6270522b9294c7b691a82382e3ad175688601f39dda0bdebe4 | 上一行的真实直接消费者 |
| P3BActualAttachedCoarseCap | 67ccd0f07fce71f9c6a74c41f458dded9cb45420f64d2b5619d8dbd21b3e8983 | 实际活跃 q≤N^theta |

`TotientReciprocalBudget` 和 `PowerErrorBudget` 在旧 evidence 中只是哈希记录的 cached object，邻接源码与 HEAD 一致，**没有**它们本身的 fresh-build receipt。`ActualSmallRoughAttachment` 的旧 cached object 也没有该邻接源码绑定。不能把 cached 文件存在解释为完整依赖源级重编译或 fresh kernel replay。

旧 10 个独立 replay 模块不含以上零修正 / coarse-cap 模块；虽然较高 upper 终端复用了它们，仍不得称所有 imports 已独立重放。root 可在新候选验收时对目标做 #print axioms，并按现有规则 replay；建议同时 fresh compile 两个小预算模块，减少新 F044 关键 proof-value 的旧缓存来源边界。

完整旧证据子集在 `evidence_subset.json`。来源身份在 `source_bindings.json`。本子任务自己新编译数=0；数值覆盖=0；新验收原冻结公式数=0。root 的后续真实编译结果应另行记录。

## 类型与证明输入审计

有限主声明只依赖：原 compact policy 的已证参数范围、N≥2、N^{aStar}≥2、同 W 非负、同 W 非零原素数槽下界。`haStar>0` 留给 little-o terminal；其有限形式无须增加这个冗余条件。

little-o terminal 额外依赖：aStar>0、同 W 的 eventual 质量 O(N/log N)，以及相同 family 的 eventual 非负/粗糙度。没有 hDensity、hModes、hUniformPP、hcoprime、任意错误系数 rho、外部实际误差上界、已证明目标本身等循环入参。



### actual_compact_prime_product_coprime_correction_le

```lean
theorem actual_compact_prime_product_coprime_correction_le
    {e h epsilon aStar : ℝ} {m N k P : ℕ} (cap : ℕ → ℕ)
    (hN : 2 ≤ N) (he₀ : 0 ≤ e) (he : e ≤ 1 / 384) (hepsilon : epsilon ≤ e)
    (hpower : 2 ≤ (N : ℝ) ^ aStar)
    (W : (Fin k → Fin (P + 1)) → ℝ)
    (hW : ∀ t ∈ labelledPrimeTuples k P, 0 ≤ W t)
    (hrough : ∀ t ∈ labelledPrimeTuples k P, W t ≠ 0 →
      ∀ i : Fin k, (N : ℝ) ^ aStar ≤ ((t i).val : ℝ)) :
    let retain := fun M => actualExtendedThirdCompactUpperPolicy e h m M false
    let Q := attachedUpperModuli 1 thirdPrefixRho epsilon retain cap N
    let rho := attachedUpperCoefficient 1 thirdPrefixRho epsilon retain cap N
    |∑ q ∈ Q, rho q *
      (((∑ t ∈ labelledPrimeTuples k P,
          if Nat.Coprime (labelledProduct t) q then W t else 0) -
        (∑ t ∈ labelledPrimeTuples k P, W t)) / (Nat.totient q : ℝ))| ≤
      8 * (k : ℝ) * (∑ t ∈ labelledPrimeTuples k P, W t) *
        (N : ℝ) ^ (-aStar) * (1 + Real.log (N : ℝ))
```

### eventually_actual_compact_coprime_correction_le_singularNormalization

```lean
theorem eventually_actual_compact_coprime_correction_le_singularNormalization
    {e h epsilon aStar : ℝ} {m k : ℕ} (cap P : ℕ → ℕ)
    (he₀ : 0 ≤ e) (he : e ≤ 1 / 384) (hepsilon : epsilon ≤ e)
    (haStar : 0 < aStar)
    (W : (N : ℕ) → (Fin k → Fin (P N + 1)) → ℝ)
    (hW : ∀ᶠ N : ℕ in atTop, Even N →
      ∀ t ∈ labelledPrimeTuples k (P N), 0 ≤ W N t)
    (hrough : ∀ᶠ N : ℕ in atTop, Even N →
      ∀ t ∈ labelledPrimeTuples k (P N), W N t ≠ 0 →
        ∀ i : Fin k, (N : ℝ) ^ aStar ≤ ((t i).val : ℝ))
    (hMass : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ labelledPrimeTuples k (P N), W N t) ≤
        C * ((N : ℝ) / Real.log (N : ℝ))) :
    let retain := fun M => actualExtendedThirdCompactUpperPolicy e h m M false
    let Q := attachedUpperModuli 1 thirdPrefixRho epsilon retain cap
    let rho := attachedUpperCoefficient 1 thirdPrefixRho epsilon retain cap
    ∀ tolerance : ℝ, 0 < tolerance → ∀ᶠ N : ℕ in atTop, Even N →
      |∑ q ∈ Q N, rho N q *
        (((∑ t ∈ labelledPrimeTuples k (P N),
            if Nat.Coprime (labelledProduct t) q then W N t else 0) -
          (∑ t ∈ labelledPrimeTuples k (P N), W N t)) /
            (Nat.totient q : ℝ))| ≤
        tolerance * singularNormalization N
```

## 本轮终端表

| 字段 | 状态 |
|---|---|
| 目标 | F044，eq:current-coprime-correction |
| 实际消费者 | 原 positive-product；现有 B smooth upper 消费者已用零修正；新一般 rank-k 终端面向同实际 compact coefficient 的原 W |
| 阻塞集（前） | 一般原始 prime-slot reciprocal-totient 预算、同 W little-o 归一化、真实系数/家族实例与验收 |
| 必要旧供应者 | TotientReciprocalBudget、实际 coarse cap / one-bound、PowerErrorBudget；精确版本见上述来源与证据 |
| 本轮数学候选 | 原 ℓ|q 预算、真实 compact Q/rho 上一般 rank-k correction、同 W O-mass 到 epsilon H_N |
| 本子任务接受层级 | SOURCE_ONLY；父任务进行实际编译，子任务未运行编译 |
| 新增必要数值覆盖 | 0 |
| 新验收原冻结公式数 | 0；即使候选验收通过，原 F044 与 S1 G1–G16 全策略闭合仍为 0 |
| 阻塞集（后） | 新候选真实编译/依赖审计/独立replay；third-ancestor-frozen compact rho 与原第4/5/6及选中8层 rho 的未证同一性、原 M-bound 范围；其他 W 消费者自己的质量绑定 |
| 下一必要数学任务 | F043 / F041 真 signed estimate；只在原消费者确需一般 F044 时集成此候选，不复制已证 smooth-pair 零修正 |

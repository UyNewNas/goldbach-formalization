# 原 tagged HighConductorAbove 上界接线：独立范围审查

审查基线：B 分支 `codex/line-b-m001-actual-s1-20261201`，HEAD `7a507ae95d531f59ec942b92a6642f4fc73dfe99`。

**源级审查结论：通过。** 新文件只给原 same-rho 上界消费者补齐已准入的两个实际供应者，删除独立的 `hSmooth` 输入；仍把真实 above 估计、原点态上界、原密度、原 active cap、原 history 以及原经典输入保留在定理类型中。分类为 `INTEGRATE_OR_REUSE / SOURCE_INSTANTIATION`。这不是 F043 本体、A 密度或无条件 `hUpper` 的闭合。

本报告是独立源级、类型和范围审查；严格编译、独立 kernel、最终 type/value 递归闭包、生产 source/object 绑定及归档恢复，以主线程的实际编译凭据为准。没有在此审查中启动编译或修改候选 Lean。

## 1. 被审查的唯一新公开声明

文件 `candidate/ImbalancedChen/P3BTaggedHighConductorUpperTerminal.lean`，9840 bytes。

- Git blob：`ef0ad20eba2f4692f6fb284e31c8e33adbd9b17a`。
- SHA256：`13871028a89d73995adb5e303a3a3c757fd3a93cbeb660371daf0919a16e2a2e`。
- 根声明：`ImbalancedChen.P3BWallPaidTerminal.eventually_RealB_le_densityConstant_log_of_tagged_high_conductor_above`。
- 文件有 1 个公开定理；无 `sorry`、`admit`、新 `axiom`、`native_decide` 或 `unsafe`；未出现 compact policy/attachment 引用。

新结论与原消费者相同：

```lean
∀ tolerance : ℝ, 0 < tolerance → ∀ᶠ N : ℕ in atTop, Even N →
  (RealB b N : ℝ) ≤
    (densityConstant * Real.log (1 / b) + tolerance) * singularNormalization N
```

`b`、`densityConstant` 的角色不变；不以新数值常数代替原密度输入，也不把这条已有全 b 形式的条件消费者计作新 b 区间覆盖。

## 2. 三条现有证明的实际消费

| 角色 | 实际使用的声明 | 已核对 source Git blob |
|---|---|---|
| 原上界消费者 | `P3BWallPaidTerminal.eventually_RealB_le_densityConstant_log_of_same_rho_smooth_logCube` | `0098bf59da82c7d93304dd7beef8ae2c233a7983` |
| 同系数精确互素修正 | `P3BWallPaidTerminal.tagged_smooth_outer_coprime_sum_eq_zero` | `a53b1e5420b7c1bd419c57d45fe202229d377b2a` |
| 当前 P=3 的完整 PP 支付 | `P3BActualTaggedSmoothRemainder.eventually_tagged_smooth_error_le_high_conductor_above_remainder` | `5e2021768a40f701547d5377f3465e3aa661b2df` |

三份本地源字节的 Git blob 均与准入记录一致。新 proof 首先 `apply` 原上界消费者，再在该消费者的 `hSmooth` 目标中调用 zero-correction 与当前 Above PP 供应者。原 F049 质量、四壁、整数平移、筛端点和 half-product 端点均通过原消费者复用，没有另造同结论证明。

原独立 `hSmooth` 所要求的是：每个正精度和正 width 上限，有一个正 width 在该上限内，使同一 width 的 exact correction 至多 `delta*H_N`，且完整 signed PP 至多 `C*N/log^3 N`。新声明不再把这两个结论作为前提；它们出现在 proof 中，并由两个现有供应者得到。因此这次接线确实减少原终端的独立前提，而非未被终端消费的诊断包装。

## 3. 原物理数据与量词顺序

同一 `delta` 下，所有输入和两个供应者都使用：

```lean
w := (N : ℝ) ^ (ω delta)
z := (N : ℝ) ^ (19/96 : ℝ)
L := (N : ℝ) ^ (ell delta)
Q := P4AUpperTaggedBetaAttachment.support N N w z
rho := P4AUpperTaggedBetaAttachment.rho
  (keep delta N) (tag delta N) N N w z (tau delta) L
```

- 枚举 cap 明确为 `N`，不是新的 compact cap。
- `ω, ell, tau, e, m, keep, tag` 可以依赖原精度 `delta`；它们在 width 选择和 `N → ∞` 之前固定，没有把原密度配置无声固定为一个 `tau`。
- `hMajor`、`hDensity`、`hCap` 都保留 `∀ᶠ N, Even N → …`，没有强加所有 N 的数学断言。
- `hCap` 仍只约束同一 Q 上的非零实际系数：`rho q ≠ 0 → q ≤ N^(3/5)`；没有把支持集整体截断或重定义 rho。
- history 的 `preservesFirst` 和 `historicalFirstTests` 都直接传给原 Above PP 供应者，所用 cap、w、z、keep、tag 与同一精度的数据一致。

`hAbove` 精确采用原许可的选择式量词：

```lean
∀ delta widthMax : ℝ, 0 < delta → 0 < widthMax →
  ∃ width : ℝ, 0 < width ∧ width ≤ widthMax ∧
    ∃ CA : ℝ, 0 ≤ CA ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ s : Row K b trim width ζ, s.N = N →
        ¬ (wideBrunEligible N s.order s.pair ∨
           oneBrunEligible N s.order s.pair) →
        ‖modeHighRemainderAbove
          ⌊Real.log (N:ℝ)^(subhalfConductorExponent (3+16))⌋₊
          ⌊(N:ℝ)^(191/384:ℝ)⌋₊ s N
          ((N:ℝ)^(ω delta)) ((N:ℝ)^(19/96:ℝ)) (tau delta)
          ((N:ℝ)^(ell delta)) (keep delta N) (tag delta N)‖ ≤
          CA * (N:ℝ) / Real.log (N:ℝ)^17
```

没有改成 `∀ width` 估计。`CA`、随后所得 `D,C` 在 N 增长之前固定；行 s 在该选定 width 的原 `Row` 类型中量化。两项 Brun 判据及其实际补集不变。

## 4. 一个 width 同时支付两项误差和原墙预算

原消费者提出 `widthMax > 0` 后，proof 取

```lean
reserveGap  := κ / (4*(1+κ)) - trim
geometryGap := baseline b trim - 19/96
ceiling := min widthMax (min (reserveGap/2) (geometryGap/2))
```

`htrimReserve`、`hbelow` 确保两个 gap 正，从而 `ceiling > 0`。只调用一次 `hAbove delta ceiling`。该调用选出的同一个 width 满足：

1. `width ≤ widthMax`，因而保留原消费者已经支付的几何墙预算。
2. `trim + width < κ/(4*(1+κ))`，满足原解析储备。
3. `2*width ≤ baseline b trim - 19/96`，同时供实际 PP 的几何 gap 和 exact coprime cancellation 使用。

原上界消费者中的几何 `kappa` 实参确实为 `trim`，对应 `htrim : 0 < trim`；解析 `κ` 只送当前 Above PP 供应者，二者没有混用。

原 PP 供应者的辅助 `alpha,a` 分别实例化为 `19/96,19/192`。`ζ ≤ 1/1000` 给出 `18*ζ < 19/192 < 19/96`，不加入新解析假设。

对 zero-correction 需要的 `w ≤ z`，proof 由明确保留的 `ω delta ≤ 19/96` 和最终 `N ≥ 2` 使用 rpow 指数单调性得到。没有用 `ω delta > 0` 错推这条比较。随后以同一 `V := smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff trim N) width` 调 exact-zero 定理；`mul_div_assoc` 只对齐原修正项的括号。最后用既有 `eventually_singularNormalization_pos` 得 `0 ≤ delta*H_N`。

## 5. 精度账与 private scalar 的精确核对

P=3 的原供应者给：

```text
|PP| ≤ D*N/log^3 N + C*log^14 N * R,
D>0, C≥0.
```

新 `hAbove` 的 `R := CA*N/log^17 N` 非负，故得到 `(D+C*CA)*N/log^3 N`。新终端的常数 `D+C*CA` 严格正，证明只用 `D>0`、`C≥0`、`CA≥0`。

已独立读取同一 HEAD 的 `P3BActualTaggedHighConductorRemainder.lean`，Git blob `4b79d2c8a244d92224deefa089a4d6251fa19cb6`。其中 private 恒等式的精确类型为：

```lean
private theorem conductor_log_budget (D C DL N R l : ℝ)
    (P : ℕ) (hl : l ≠ 0) :
    D*N/l^P + C*l^14*(DL*N/l^(P+14)+R) =
      (D+C*DL)*N/l^P + C*l^14*R
```

新 proof 的调用为 `conductor_log_budget D C CA (N:ℝ) 0 (Real.log (N:ℝ)) 3 hl.ne'`，再 `simpa only [add_zero,mul_zero]`。P+14=17，因而恰好对齐；`hl.ne'` 来自最终 `log N ≥ 1`。这不是未付 logarithmic loss。

两个实际切口保持原值：物理模数切口 `floor(N^(191/384))`；导子切口 `floor(log N^(subhalfConductorExponent 19))`，其指数为 2097178。候选保留符号指数，没有展开巨型幂，也没有将 above 区域换成此前已被原 witness 排除的全 Medium 覆盖命题。

## 6. 原经典输入合同与未闭合项

已重新读取同一 HEAD 的 `P3BM001ActualMediumClassicalSpectralReturn.lean`，Git blob 仍为 `3176576378d6e4c145794a96984889b78229c589`。八项解析字段仍是：

`trace`, `test`, `regularSieve`, `regularPacket`, `gap`, `exceptionalPacket`, `exceptionalFixed`, `exceptionalAverage`。

原七个非负系数参数和这八项解析合同未改；新候选仅传递原 `inputs : ClassicalInputs …`，未增字段、换定义或补证稿外经典本体。其原参数仍为

```lean
J (min (1/4 : ℝ) ((((ζ/2000)/280)/8)/(44*(κ+120))))
```

保留的真实未决输入是同 actual non-Brun 行的 above 估计、同系数 pointwise majorant/density/active cap 与历史策略、原 ClassicalInputs。新证明没有声称这些输入已经供应。因此新增完整冻结公式闭合数 0，新增数值覆盖 0；无条件 F043、F045/F050/F051 及 `hUpper` 不因这一条条件接线改为 CLOSED。literal P1 Full87 wrapper 与 A 密度配置的一体化实例化，也不能从本报告推出。

## 7. 历史验收复用凭据

### 原 same-rho 终端

记录目录 `evidence/f045_original_smooth_same_rho_consumer_20261202/` 的 README blob 为 `342467003d5a1f4bd350f548ac5f5c75a5188453`，明确声明条件消费者独立核验，尚未共同实例化 A 的实际密度和 B 的 signed PP。`compiler/final_verification_receipt.json` blob 为 `d074d997103da6e6ddd1fa16fa6a44489566aeed`：

- Lean `v4.33.0-rc1`，commit `62eed1db4d67327ec8120be05f1a1b0847d74561`；Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。
- 源 Git blob `0098bf59da82c7d93304dd7beef8ae2c233a7983`；SHA256 `3aa05787b291b97bc6d5b99e8487cec087ddd16e0701ea7e5636e4d5c52a65f4`，7002 bytes。
- olean SHA256 `8d781aa1e92edbe8911969bb866429d174f30b92d2e182998134c288d8771da2`。
- build 7.795 s、audit 40.458 s、replay 8.795 s，均 exit 0；413 project declarations / 59 project modules；仅 `Classical.choice`, `Quot.sound`, `propext`。
- 原有序 LEAN_PATH 首目录 `/workspace/line-b-f045-same-rho-smooth-upper-20261202-xd4BcK/lib`。
- 这份记录目录没有载明独立 archive 名/SHA，不能据此虚构一个可恢复归档。

供本轮归档复用的三份原字节副本已保存：

| 本地文件 | 同一 HEAD 的原 `compiler/` 文件 | Git blob |
|---|---|---|
| `borrowed-same-rho-binding.json` | `reached_object_bindings.json` | `26b3990cbb2664380c303bc16da7136960b244ce` |
| `borrowed-same-rho-verification-receipt.json` | `final_verification_receipt.json` | `d074d997103da6e6ddd1fa16fa6a44489566aeed` |
| `borrowed-same-rho-ordered-lean-path.txt` | `ordered_lean_path.txt` | `59f9ffaa60aa701fe4a1b09d39971b44244e374d` |

`borrowed-same-rho-binding.json` 共 59 条模块 object path/SHA256 绑定，17079 bytes，SHA256 `58952563fb6cc65d2b6b2d6ad290378b637dd5fd50ebab15fb3f24c670ed3bf5`。这是一份已有 object 绑定表，不能改述为 59 模块的独立 source 绑定表；根声明的 source/object 对应另由原 verification receipt 明载。

### exact-zero coprime 供应者

记录目录 `evidence/f045_tagged_smooth_coprime_zero_20261207/` 的 README blob 为 `2defd05954623ecb79d1e1e982301be253768768`：

- 源 commit `611f4e50b9f400fab85f57cff62e93f2c0290b4d`，Git blob `a53b1e5420b7c1bd419c57d45fe202229d377b2a`，SHA256 `26fe918def0c6ef7beb927bb5d563ada12962aeebe11ccf1280028348eaa428d`。
- 用户备份 `4d5633b91d51501eac7786fa6141558392eaf86b` 的 `p2-extra-12` context；同 Lean commit、原有序 imports 与 exact IR facets，隔离首目录。
- strict build task `950abcba6ce84404a4151d9b063759cf` exit 0；kernel/audit task `362c425671cf4398928307da5b2daf91` exit 0；root combined refs 17937、type refs 3573、value refs 17799、unresolved `[]`；96 project declarations / 21 modules；三基础公理。
- olean SHA256 `f07cb75bf9086d648a9c474d698a7df5110645c0118d9c155312edb8e6f5a483`；ilean SHA256 `bdc8ce23085010523c600b784f0bda254640fa3e3c38bb0def9d68d377fdf514`。
- 实际归档 `/workspace/p2-migration-20261207/p0-replay-20261207/f045-tagged-coprime-20261207.zip`，45796 bytes；SHA256 `960f432af8017e9e025ef37631df9453cd32e982ea244b76a494d2bde03a8235`。
- 11 个文件 hash 核验，restore root `restore-f045-tagged-coprime-20261207`，严格导入和独立 kernel replay PASS；仍需原 backup/native-facet 环境。原记录明确未上传 GitHub Release。

以上历史记录支持复用，而不自动充当本轮新 root 在同一生产环境中的 kernel/closure 证据。本轮只应对必要的新组合与确实缺失、源不匹配的依赖作补充验证，不为消费 literal tagged coefficient 重建无关 Full87 历史归档。

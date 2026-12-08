# C15 具体候选独立源码范围审核

## 判定

**SOURCE_SCOPE_PASS；可以进入本轮已授权的新模块编译验收。** 未发现扩大冻结证明范围、增加 caller 数学假设、缩窄原参数域、替换原系数或混用 mesh/阈值的问题。本报告是首轮编译前的源码审阅；未运行 Lean/compiler、依赖公理审计、独立内核或 Git，不能据此声称编译或根定理通过。

审核对象为 `work15/src/ImbalancedChen/P5OriginalWDyadicNumericGates.lean`，196 行、10946 bytes，SHA-256：

```text
bd68eea9bf9726632c3af1c6d353fdf5e12ad339ce0d5b4af318b82750cf4bc0
```

基线为 C14 HEAD `3ef1bcc85c9b992a0b1f55ec996582b036de7100` 的 `P5OriginalWMeshNumericGates.lean`，本地读取源码 SHA-256 `244a9bef2c3b0d52afc4e4171b55e97c9be89e08041f2351ea3eaa0cfa9cea25`。独立读取了候选全部正文、C14 完整 public header、原 dyadic 定义与 `numeric_downward` 类型/正文；没有仅依赖父代理的 `header-binding.json` 结论。

## 1. 完整 public type 的机械保留

独立脚本从 `theorem` 起提取到 public ` := by` 前的全部 header。C15 只新增一段 283-byte 的 conjunct；将其删除并把 public 定理名恢复成 C14 名称后，**全部 header 字节与 C14 相同**。没有白空格归一化、参数重排、符号更名或删除其他假设。唯一数学增量为：

```lean
∧ ∀ k1 ∈ indices abc.1, ∀ k2 ∈ indices abc.2.1, ∀ k3 ∈ indices abc.2.2,
    U1011OriginalFifteenMediumNumericGates.NumericGates
      N x U (length k1) (length k2) (length k3)
      (U1011OriginalFifteenMediumNumericGates.sigma n eta)
```

| 完整 header | 字节数 | SHA-256 |
| --- | ---: | --- |
| C14，包含原定理名、不含 ` := by` | 6974 | `0d70f574001e54c1cda6e4049f35d38ce83aea802ed948414272366cdcf2ece7` |
| C15，包含新定理名、不含 ` := by` | 7264 | `8a77c56c8a9d0a44f98e89b72a46394aa70cffe88ce2e7a4cffd92d8569ce38d` |
| C15 删除唯一新增 conjunct，并恢复原定理名 | 6974 | `0d70f574001e54c1cda6e4049f35d38ce83aea802ed948414272366cdcf2ece7` |

另一独立截取方式仅取定理名后的换行至 ` := by` 前：旧 header 为 6907 bytes，SHA `6bdc7345546f885d727ccf6ca3138a14760763c2ed585d7c611fced0b1fb2a17`；新 header 为 7190 bytes，SHA `4cfc3eccb988c92c32a0834d26b58dee6776f7d6333d940723d5b7a3081cb78a`。删除同一 283-byte conjunct 后也逐字节等于旧段。因此上述保留结论不依赖生成脚本或 header-binding 元数据。

## 2. 关键参数、完整域与原 family

| 核查对象 | 候选中的实际状态 | 判定 |
| --- | --- | --- |
| 外层 n、eta、nu、epsilon | 原类型、三项正性、`epsilonBudget`、selectedCells 与 W policy 完全保留 | PASS |
| mesh 的顺序 | 单一 `∃ mesh` 在 N、x、U 和 atom 之前；proof 只取 C14 原 witness 一次 | PASS |
| 全 rank mesh budget | 每个 `r ≤ rankBound nu epsilon` 原 `(r+2)*step ≤ delta` 保留 | PASS |
| numeric 参数 | c/C 正性、`0<kappa≤sigma/200`、`0<kappa0<kappa/(4*(1+kappa))` 原样保留 | PASS |
| N 阈值 | 从 C14 直接获得同一个 N0、`2≤N0`；仍对所有 `N≥N0` 成立 | PASS |
| 完整 x 窗与 residue-scale | `c*N^(1-kappa0)≤x≤C*N`，`1<x`、`C⁻¹*x≤N≤x^(1+kappa)` 无改变 | PASS |
| 完整 U 窗 | `x^(2*zeta)≤U≤x^(1/3+zeta/2)` 全范围，无固定 U 或活动性附加条件 | PASS |
| U 与 innerQuery | 两组 whole/dyadic gates 均为 `NumericGates N x U ...`；`A := innerQuery x U zeta` 只进入原 allocator endpoints 和合法 query 界 | PASS |
| prefix/width 条件 | 原 aP≤bP、相邻 separation、xi/2 width、所有 lower/padded-upper 条件全保留 | PASS |
| actual outer cells | 所有 r≤R 和所有原 `J∈outerCells ... mesh`，未改域、加滤条件或截掉 r=0 | PASS |
| 三个 whole endpoints | `betaEndpointFactors N (gridBox n j) eta bP v A (nu*epsilon)` 原样；三个 ≥1 和原 whole gates 一起保留 | PASS |
| beta 指数 | numeric endpoint、family betaLevel 和 outerSigma 均使用原 `nu*epsilon` | PASS |
| physicalResidual | 原局部 ell 只用于 outerCells、rough domain/test；未替代 beta 指数 | PASS |
| family 中的 A | 仍为独立的全部 `1≤A≤N^(1/3)`；未被 numeric 部分的特定 innerQuery 缩窄 | PASS |
| 原 scalar 常数 | 完整 `∃C≥0` 在 family 的 N 和 atom 之前，proof 直接返回原 hfamily | PASS |
| smooth/label/group 系数 | 原 G、gamma1/gamma2/gamma3、groupBlocks、occurrenceLabel、small Rosser、rho3 全部字节保留 | PASS |
| 标记 multiplicity 与符号 | `(-1)^r`、重复标签 factorial 分母和三组 factorial 外部 scalar 均保留 | PASS |
| 原 signed identity | 原 small/TP/rough 三重和、outerSigma、F/Fret、Wsum 及全 rank/cell 汇总完全保留 | PASS |
| 原 norm 与 scalar bound | 三系数 one-bound 与整个 family 的 absolute scalar norm 都保留，没有重证或删项 | PASS |

原 family 的两个 C 名称仍分别处于原 numeric window 和 family scalar 常数的独立量词作用域；没有因表面同名而混用。

## 3. dyadic bank 与实际消费

唯一新增公开断言覆盖三组 **全部原** `indices abc.i`，没有额外 `piece≠0`、support witness、active filter 或第二个 bank。原定义 `indices Q = range(log2(floor Q)+1)` 包含最后一个 `log2(floor Q)`；Q=1 时仍含 k=0。三组 `length` 都是原 `((2^k : ℕ) : ℝ)`，没有变成 `2*length` 或其他端点包络。

C13 `actual_W_atom_dyadic_reassembly` 的 endpoints 使用 `bR(labels i)`；本候选中的 `v i = logPrimeMeshPoint ... ((J i).val+1)` 与保留 family 的 `aR/bR/labels` 定义对应。因此在原 family 取 `A=innerQuery x U zeta` 和 beta 指数 `nu*epsilon` 时，这里断言的 bank 正是 C13 原实际三系数分解中的 bank。候选没有重证或替换 C13 finite identity。

应准确登记直接复用：候选 import C14 与原 `P5UniqueHalfOpenDyadicFactors`，proof/value 直接调用 C14 public theorem、原 `length_one_le` 和原 `numeric_downward`。**未直接调用 C13 reassembly**，也未返回其 dyadic 重组恒等式；C13 是这个具体 bank 的既有实际 identity 证据。C15 解决其数值适用性，不解决 Fret 与 Medium discrepancy 的身份。

## 4. 私有适配与 proof 逐步检查

候选仅声明一个 private theorem 和一个 public theorem，没有新增 def、structure 或公共泛型 wrapper。

私有 `dyadic_length_le_of_mem_indices` 的输入为 C14 已有 `1≤Q` 加原 indices membership。证明依次使用：

1. `Nat.le_floor hQ` 得 `1≤floor Q`，从而 floor 非零。
2. `Finset.mem_range.mp hk` 和 `Nat.le_of_lt_succ` 得 `k≤log2(floor Q)`。
3. 原已使用的 `Nat.le_log2` 得 `2^k≤floor Q`。
4. `exact_mod_cast` 到实数，加 `Nat.floor_le`，得 `length k≤Q`。

没有重建 log2 理论，没有声称 membership 能推出系数非零。Q≥1 条件排除了 floor=0 的退化情况；该条件由 C14 对三个实际 endpoints 已经供应。

Public proof 对原声明只分解一次：

```lean
obtain ⟨mesh, hmesh, hnumeric, hfamily⟩ := C14_theorem ...
refine ⟨mesh, hmesh, ?_, hfamily⟩
```

numeric 部分依次原样返回 N0、hx/hxN/hNx、A 的两项界、三个 endpoint 下界和 whole gates。新的 U 非负性由已返回 `1<x` 与原 U 下窗推得，没有增加 caller 义务。最后三个 `length_one_le`、三次 private helper 和一次既有 `numeric_downward` 形成新结果；传给 `numeric_downward` 的全局 U 是原 U，最后一项 hg 是同一 N/x/U/sigma 的原 whole gates。

这实现了已准入的唯一缺口，旧 monomial 或实幂单调性并未在新模块重复证明。Elaboration 是否全部接受仍待真正 Lean 编译，本报告不把源码推理当作 compiler PASS。

## 5. 反扩张与报告边界

候选源码静态检索未发现 `axiom`、`sorry`、`admit`、`native_decide` 或 `unsafe` token；无自由 hNumeric/hGeometry/hSupport 假设，无完整 MediumAtom 或 MediumAdmissible 声明，无 stage-II/新行/新策略/新精度任务。这个静态检索不代替传递公理审计。

准予继续的验证范围是该新模块和真实新声明的 strict compile、依赖/公理审计及独立 kernel。已验收 C14、原 dyadic supplier 和其他未变旧对象按旧证据复用，不为此次新适配机械重编译。若出现编译失败，先按实际错误修局部 API，不展开新的泛型框架。

通过这些验收后，合理增量仍为 **一个必要数值适配祖先**；原冻结 F 公式、h1011、S1 根闭合数均为 **0**，新增必要有限数值覆盖为 **0**。完整实际 Medium 构造、原 Fret-to-discrepancy 身份、同族 SW/signed Medium/PP/density 和独立误差支付继续 OPEN。

本报告写入时只修改此 Markdown 文件。候选源码和 C14 基线内容均未由审阅者更改。

## 附录 A：首轮实际错误与唯一必要修复

本附录在首轮实际编译回执之后追加；上文首轮源码审核正文和原候选 SHA 保留不变。追加前报告 SHA-256 为 `857e4bf467c967bf9e30f61fcd6dddff8a94b7f82de3eb39090887bd0ef6b608`，8874 bytes。以下编译事实来自父代理取得的实际回执，审阅者未自行运行编译。

首轮为 **compile exit 1**，实测编译用时 **241.219426 秒**；这是实际失败回执，不是 timeout。唯一已报告错误位于私有 helper 的 `Nat.le_floor hQ`：hQ 的类型为实数 `1 ≤ Q`，API 此处要求 `↑(1 : Nat) ≤ Q`。此前在等待回执时对 public 大 let 类型可能耗时的推测，不是已观测失败原因，不能作为本次改写 public proof 的依据。

父代理拟执行的唯一替换为：

```lean
-- 候选 1
have hf : 1 ≤ Nat.floor Q := Nat.le_floor hQ

-- 候选 2
have hf : 1 ≤ Nat.floor Q :=
  Nat.le_floor (by simpa only [Nat.cast_one] using hQ)
```

**修复范围审核：PASS。** `simpa only [Nat.cast_one]` 仅证明 API 所需的自然数 1 强制转换等于同一个实数 1，仍完全来自原 hQ；没有新 caller 假设、边界、索引范围、数学余量或新公共接口。私有 helper 的声明、public header、mesh/阈值、原完整 family 和下降定理调用均应保持原样。无需为这个错误更改 `omega`、重写 log2 证明或调整大 public conjunction。

候选 1 原源码 SHA-256 仍为 `bd68eea9bf9726632c3af1c6d353fdf5e12ad339ce0d5b4af318b82750cf4bc0`。**候选 2 精确源码 SHA-256：待父代理提供并据本地实际文件核对后追加。** 当前附录审核的是上述唯一替换的范围；候选 2 是否编译成功，须以其独立新回执判定。首轮失败源码和日志应按原记录保留，第二轮不覆盖其结果。

## 附录 B：候选 2 精确源码与实际错误日志复核

本节更新附录 A 中候选 2 的待核对状态。已独立读取并比较冻结首源 `work15/attempt1/src/ImbalancedChen/P5OriginalWDyadicNumericGates.lean` 与现候选 `work15/src/ImbalancedChen/P5OriginalWDyadicNumericGates.lean`；程序断言首源仅替换上述一行即逐字节等于现候选，结果通过。未出现其他源码差异。

| 项目 | 独立核对结果 |
| --- | --- |
| 候选 1 SHA-256 | `bd68eea9bf9726632c3af1c6d353fdf5e12ad339ce0d5b4af318b82750cf4bc0` |
| 候选 2 SHA-256 | `b4ec10fe336d0b100a09d393d781d15c2dd0899b7849e09a13cdc7ca67e02b52` |
| 候选 2 大小 | 196 行，10983 bytes |
| 唯一源码变动 | 第 42 行新增 `by simpa only [Nat.cast_one] using hQ` coercion 证明 |
| 候选 1/2 public header | 逐字节相同 |
| 两版共同 public header SHA-256 | `8a77c56c8a9d0a44f98e89b72a46394aa70cffe88ce2e7a4cffd92d8569ce38d` |

已读取本地首轮 `task-output.log` 与 `task-state.json`：任务 `85441e27cb4743dd9a00ef14e0fa7d4d` 为 `failed`、exit 1、cancel 0、日志未截断；strict compile 用时 `241.21942615509033` 秒，唯一诊断为第 42 行 `Nat.le_floor hQ` 中 `1 ≤ Q` 与所需 `↑1 ≤ Q` 的 application type mismatch。这独立确认附录 A 的错误分类，而非 timeout 或 public 大类型失败。

候选 2 的范围结论仍为 **SOURCE_SCOPE_PASS**，并保持本报告最初全部 public/header/family 审核结论。父代理已将第二轮提交为任务 `2401ec7346d84c60a8fa92c8c61f8320`；本节不预判它的编译、audit 或 kernel 结果。审阅者没有调用编译环境，也没有修改任何 Lean 文件。

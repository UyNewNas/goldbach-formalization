# F044 独立范围审查：实际 compact 系数的 coprime correction

## 结论

**两个候选在各自写出的数学契约下未发现反例；可验收为实际 compact 系数的完整有限算术估计及其条件明确的 o(H_N) 供应者。原冻结 F044 保持 OPEN，也不能据此宣称 S1 的最终全部策略已覆盖。**

关键缺口是实际系数的源身份：新定理固定第三祖先后冻结层级的 `actualExtendedThirdCompactUpperPolicy`；原稿最终上筛系数包含第四、第五、第六及第八层的后续替换。目前没有给出这两个系数相同、或原稿所需全部家族只消费这个 compact 系数的证明。把常数 1 改成一般 M 不能解决这个身份问题，本审查不建议新建一般 M 包装。

这是独立只读数学/源码审查。没有修改两个候选、没有运行 Lean 编译或内核检查。root 的实际编译、axiom audit、replay 应单列凭证，不归为本子代理执行。

## 1. 审查对象及固定版本

当前 B head：`a87d67baf3f2c95b548695870e027da820a7a02f`。

| 对象 | 精确标识 |
|---|---|
| 新有限估计 `b5_coprime/P3BActualCoprimeMeanCorrection.lean` | 审查 SHA256 `a08c41947e5a9a3f591d520a1a359854d85f33fe53dc86ea2ecdfc37f514fe9d` |
| 新渐近终端 `b5_coprime/P3BActualCoprimeMeanCorrectionTerminal.lean` | 审查 SHA256 `0a222f7abb7a3f3d3f77fc74faa49b1a4d0e35ed0e50ff9cb7b3ba1e24b0d526` |
| 冻结 `paper/release-20261106/en/argument.tex` | manuscript commit `b09e5791235ea2249ebc100db9d728251b276efa`；blob `90234d94460f1d7d59982635d7bf54c9b19250da` |
| `ImbalancedChen/ActualExtendedThirdCompactUpperRho.lean` | 当前 head 的 Git blob `f163c5ad9aa686b47df814d292699c5aedf6f7dd` |
| `docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/P3BActualAttachedCoarseCap.lean` | blob `50851ef53565bda23c935f380a8cfa379099d20b` |
| `ImbalancedChen/ActualSmallRoughAttachment.lean` | blob `28c930a8464a16d9acfb2b3580465f11def99acc` |
| `ImbalancedChen/PowerErrorBudget.lean` | blob `2800f9c8fee478bb06bc4342aa6da853d3afef82` |
| `ImbalancedChen/SingularSeries.lean` | blob `d7e2d4a957b4647e259378f91e2a8c27c7d095c8` |

当前谱/密度消费者 `P3BActualRetainedModeUpperTerminal.lean` 使用的 retain 与新定理逐字同形，均为 `actualExtendedThirdCompactUpperPolicy ... P false`；它的 hDensity/hModes 本身仍为条件。此同形关系只能证明**当前 compact 消费链内部**没有换 rho，不能证明 compact 已实现冻结稿最后的 rho。

## 2. 原稿究竟要求什么

argument 361–367：固定有限个非负 labelled prime-product 家族，秩有界、权一致有界，每个原始素数 ≥N^(a*)，其中 a*>0 固定；product=O(N)，几何限制为原来许可的固定限制；同一 W 的质量满足

\[
\limsup_{N\to\infty,\,2\mid N}\frac{\log N}{N}X_W\le J<\infty.
\]

argument 378–388：对原稿的实际 `rho_N^up`，先证明

\[
\sum_{q:\ell\mid q}\frac{|\rho_N^{up}(q)|}{\varphi(q)}
\ll \frac{\log N}{\ell-1},
\]

再按固定的原始素数槽 union bound，得到

\[
\left|\sum_q \frac{\rho_N^{up}(q)}{\varphi(q)}
(X_W^{(q)}-X_W)\right|
\ll X_WN^{-a_*}\log N=o(H_N).
\]

argument 400–407 特别保留 m≥N 的正外包，并要求每个固定精度下 pointwise、density、distribution 三处采用同一个 rho；不同精度可使用不同系数。

## 3. 系数身份缺口：精确源码证据

### 3.1 冻结 rho 有后续历史层级改动

冻结 argument 213–218 明确：第四、第五、第六层改动是按各自父 cap 的连续替换，随后第八层落在 `30+15+13+29=87` 个指定域。278–286 又显示第八层 cap M 相对于 R6 的增益，依赖实际八素数前缀 S8、t8。295–306 将这一实际策略作有限因果近似并附着正/负 small-prime beta 权，最终得 `rho_N^up`，只宣称某个固定 M 下 `|rho_N^up(q)|≤M`。

S1 当前候选 G1–G16 仍使用第四、第五、第六和必要第八层；阶段一并没有自动把这些策略改成仅第三层冻结。

### 3.2 当前 compact policy 在第三祖先固定 level

`ActualExtendedThirdCompactUpperRho.lean`（blob `f163c5ad9aa686b47df814d292699c5aedf6f7dd`）86–97：

```lean
def actualExtendedThirdCompactRawLevel (e h : ℝ) (m N : ℕ)
    (history : List ℕ) : ℝ :=
  (N : ℝ) ^ actualExtendedThirdCompactCellLevel e h m
    (primeHistoryLogCoordinates (N : ℝ) 3 history)

def actualExtendedThirdCompactUpperPolicy (e h : ℝ) (m N : ℕ) :
    Bool → List ℕ → Bool :=
  thirdCappedUpperPolicy (actualExtendedThirdCompactInitialPolicy e m N)
    (actualExtendedThirdCompactRawLevel e h m N)
```

145–156 的 `actualExtendedThirdCompactUpperPolicy_on_cell` 把长度 ≥3 的整个后续 history 改写为在同一 `actualExtendedThirdPhysicalLevel e m j` 上的 ordinary policy。

159–165 给出明确的不变性：

```lean
theorem actualExtendedThirdCompactFrozenLevel_append
    (e h : ℝ) (m N : ℕ) (later history : List ℕ)
    (hlen : 3 ≤ history.length) :
    actualExtendedThirdCompactRawLevel e h m N
      (rosserAncestor 3 (later ++ history)) =
    actualExtendedThirdCompactRawLevel e h m N
      (rosserAncestor 3 history) := by
  apply congrArg (actualExtendedThirdCompactRawLevel e h m N)
  unfold rosserAncestor
  rw [List.length_append, Nat.add_sub_assoc hlen,
    List.drop_length_add_append]
```

274–278 的 actual moduli/rho 就是把这个 retain predicate 代入 `actualSmallRoughModuli` / `actualSmallRoughRho`；311–313 给此具体系数的 one-bound。

### 3.3 新 F044 定理确实锁定该 compact 对象

新有限估计 255–257，以及新终端 49–51，均把 Q/rho 设为

```lean
let retain := fun M => actualExtendedThirdCompactUpperPolicy e h m M false
let Q := attachedUpperModuli 1 thirdPrefixRho epsilon retain cap
let rho := attachedUpperCoefficient 1 thirdPrefixRho epsilon retain cap
```

`P3BActualAttachedCoarseCap.activeModuli` 19–23 只是从该 Q 删除 rho=0 的 moduli；102–119 的几何结论也只针对该对象。新有限估计 279–294 证明全 Q 与 active Q 的 correction 和相同。因此没有暗中替换实际 compact 求和，但也没有把估计扩展为原稿深层策略系数的类型/恒等式。

以上是**范围缺口**的证据，不是已证明两个 rho 在某个具体 q 上不相等。当前没有精确身份桥，不能用函数名字或物理 construction 共享来认定它们相同。

## 4. 有限估计本身的检查

新有限根给出精确常数

\[
|E_N|\le 8k X_W N^{-a_*}(1+\log N).
\]

没有发现以下问题：

- 把素数槽改成 HB 复合槽：输入 carrier 是实际 `labelledPrimeTuples k P`，每一槽确实为素数。
- 删除 m=N 或 m>N：完整 labelled carrier 保留，估计只处理 coprime mean 的 mask。
- 错加 N^theta：q/p 的像注入，随后 reciprocal-totient sum 的 log bound，没有用模数个数作粗界。
- 平方/重复槽漏计：union bound 允许重复素数槽，最多多计 k 次，不要求 tuple product squarefree。
- q=0：activeModuli_geometry 已供应 q>0，totient 分母正性由此获得。
- 先对 rho 取绝对值后冒充 signed PP：此处只是在原 correction 的一个绝对值内作三角界，并不证明或改写 PP discrepancy。

`hW≥0` 只要求在真实 prime carrier 上成立；roughness 只对 `W≠0` 的 tuple 使用。这与原非负家族匹配。产品 O(N)、W 的逐点统一上界和固定几何在这一个算术估计中不必使用；用更弱的已列假设完成此步没有改变其结论。

非负性是真门槛：例如 Q={3}、rho(3)=1，k=1，W(3)=1、W(7)=−1，其余为零，则 X_W=0，但 X_W^(3)=−1，correction 绝对值为 1/2。以 X_W 而非绝对质量为右端的估计不可能覆盖这样的有符号 W。新定理已排除它；报告中不能把该结果用于任意 Fourier/Mellin signed/complex mode。

## 5. hMass 与原 limsup：纸面正确，当前未作形式化适配

在原稿通常的有限 limsup 意义下，质量前提确实足够：令

\[
f(N)=\frac{\log N}{N}X_W(N).
\]

从 even-target `limsup f≤J<∞`，取固定余量 1，得到充分大偶数上 `f(N)≤J+1`。取 `C=max(0,J+1)`，再用 N/log N>0，便得新终端的

```lean
∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, Even N →
  (∑ t ∈ labelledPrimeTuples k (P N), W N t) ≤
    C * ((N : ℝ) / Real.log (N : ℝ))
```

因此 hMass 不是偷加一个与原稿无关的分析假设；但**所审两个新文件没有 Lean `limsup` 假设，也没有从它推得 hMass 的声明/调用**。在 `b5_coprime` 的 Lean 文件内，`limsup` 只出现在终端文件第 13 行注释。这条原 limsup→hMass 的桥目前是纸面推导，不是两个新 root 自身已经证明的接口。

如后续选用实值 `Filter.limsup` 形式，应核实其有界/滤子条件，而非只写一个裸实值 limsup 不等式；也可直接沿项目既有 eventual-with-tolerance 语义取 tolerance=1。不要把数学 limsup 的有限性语义省略掉。

当前实际 smooth W 的质量可以绕过该一般桥，直接消费已有供应者：

1. `P3BUpperShellPaid.exists_uniform_three_wall_budget`；
2. `P3BThreeStripReduction.eventually_four_strips_le_of_three_strips`；
3. `P3BSmoothOuterMass.eventually_smoothPhysicalPairOuterRamp_mass_le_of_strips`。

其前提为 `0<b<1`、κ>0，某个 theta 满足 `0<theta<baseline b κ`；固定 δ=1 后给出 omegaMax>0，对每个先选定的 `0<omega≤omegaMax`，充分大偶数上同一个 `smoothPhysicalPairOuterRamp` 的质量 ≤`(log(1/b)+1) N/log N`。新两个文件目前没有进行这个具体 W 的实例化。

而且这个实际 B smooth pair 家族在适当更强的 roughness gap 下已经有 `P3BSmoothOuter.smooth_outer_labelled_coprime_sum_eq_zero`；新非零 correction 供应者的范围价值是较小 a* 的其他原始素数槽家族，不能把重复实例化已有零 correction 计作新的原式进展。

## 6. aStar、even 滤子、归一化与有限家族

### 固定 aStar 是正确且必要的

终端把 aStar 放在 N 前，假设 `0<aStar`；随后一次性取得 `2≤N^aStar` 的 eventual 阈值。这与原稿“some fixed a*>0”吻合。对同一正外包应先固定 width/precision，再从实际 nonzero support 取得这个统一正指数。

不能允许 aStar 随 N 趋零。例如沿 N=2p（p 为大素数，p≠3），取 rank-2 非负原始素数家族 `(3,q)`、3≤q≤N/3、权1，及 bounded squarefree modulus coefficient rho(3)=1。所有 original primes ≥3=N^(log 3/log N)，但此变化的正指数没有统一正下界。X_W 约为 N/(3 log N)，coprime correction 为 X_W/2，不能是 H_N 尺度的 o(1)。这说明必须保留固定 aStar；新定理已经保留。

### even 量词和归一化无问题

`∀ᶠ N in atTop, Even N → ...` 表示一个阈值之后的全部偶数；与原 even-target 极限相同。hW、hrough、hMass 的 eventual 阈值在 proof 中取有限交，不把误差要求施加于奇数，也没有逐 N 选 C。

`SingularSeries.lean` 100–101、124–129 定义

`singularNormalization N = singularSeries N * N / log(N)^2`，

且 singularSeries 正是 C2 乘原目标素因子修正，与 short F003 的 H_N 一致。终端使用 `PowerErrorBudget.eventually_powerLog_le_singularNormalization`（52–88）在 theta=1−aStar<1、log power 0、系数16kC 上支付误差；得到

\[
|E_N|\le16kC N^{1-a_*}=o(H_N).
\]

没有除以 X_W 或 J，故 J=0 情形不会产生除零问题。C 可依赖固定家族、precision、aStar，但必须在 N 前固定。不同精度可重新选择参数，与原稿 404–407 匹配。

### 固定 rank 与一般有限家族仍须映射

终端是单个固定 rank k、单个 W_N。相同 rank 的有限家族可把非负权相加并保留 labelled multiplicity；不同 rank 的有限家族则需按 rank 分组并作有限求和，或给一个明确的有限家族适配。这是有限组装问题，不是新分析定理，但当前两个文件未给该映射。不能把 k 换成任意随 N 增长的秩；上界中显式含 k。

`P N` 是 prime tuple 的枚举上限，`cap N` 是附着模数构造的枚举 cap，两者类型和使用位置已区分。实际 family 的 product=O(N) 并不自动证明某个预先固定的 P=N 包含全部外包；实例化时应证明其支持包含于所选 P。当前定理允许任意 P N，因此本身没有截掉 m>N 的问题。

## 7. 尚未清偿的精确范围门槛

| 门槛 | 当前状态/需要的证据 |
|---|---|
| 真实完整 rho 身份 | **主要 OPEN 项**：原冻结深层策略或 S1 实际选定 G 策略的系数，必须与被估计的实际 Q/rho 有已证恒等式，或直接把同一算术证明用于该真实系数并消去其支持/系数界前提。 |
| S1 策略覆盖 | 不能从当前 conditional compact hDensity/hModes 反推 G1–G16 实现；需要 A 的实际策略/系数供应及其同一对象证据。 |
| 原 finite limsup→hMass | 纸面已解释；所审两个文件未形式化该适配。可使用正确滤子/有界条件的接口，或直接由现成同 W 质量供应者实例化。 |
| 同一个 W、P 与质量 | 对每个实际被消费的 family，把 original labelled W、prime enumeration carrier、coprime mass 和 X_W 确切绑定；不得换成 abs/mode surrogate。 |
| aStar 固定且正 | 从实际非零权支持取得统一正指数；固定精度与 width 在 N 前选定。当前 theorem 参数顺序正确，实际实例证据需给出。 |
| 有限/多 rank 家族 | 若原 F044 报告覆盖整个有限 family，而非单 rank W，需 finite aggregation/labelled multiplicity 映射；目前没有该实例。 |
| 枚举 cap 完整性 | 实例化 cap 时证明覆盖原 physical coefficient 的必要支持；任意小 cap 的估计不能代表原无限记号下的完整系数。当前 compact consumer 的 roughPrimeCap 是已有具体选择。 |
| 精度顺序 | 在每个固定精度下 Q/rho/W/width/aStar/C 一致，再 N→∞，最后精度→0；当前局部 theorem 允许此正确顺序，但不自动提供所有精度的源身份。 |

## 8. 本轮可报告状态

- 可报告：对**指定实际 compact attached coefficient**、任意满足已列非负/原始素数槽 roughness 的固定 rank W，F044 形状的有限 correction 界；在同 W 质量 O(N/log N) 前提下，完整 even-target o(H_N) 结论。编译/回放证据由 root 的实际回执另附。
- 原冻结 F044：**OPEN**。
- S1 最终全部系数/策略的 F044 义务：**未闭合**。
- 本次独立范围审查新增原公式闭合数：**0**。
- 下一必要动作：源系数身份与实际消费者范围接线；本审查不提出一般 M 常数版、额外平方估计或其他包装定理。

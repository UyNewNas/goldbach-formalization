# C6 固定 rank 物理家族 W 消费者：只读语义审查

## 审查对象与结论

- 主线基线：`6ca67fed3af116a1303fc97b8ebfae52f33139e3`。
- 源文件：`work6/src/ImbalancedChen/P5OriginalWPhysicalAtomFamilyW.lean`。
- 本次最终复核的源 SHA-256：`6f4834baab1fd60f091f48cb192766c4a9a038f05daa88031209e6fd0ef5bd5a`，157 行。相对首读候选 `a072cce2bf6d52386eb59a2da499b4a371eb3b697878622a07cefda08faa4b66`，唯一变化是 C5 调用显式指定 `(r := r)`；已通过还原该文本后所得原 SHA 核对，数学声明及作用域没有变化。
- 新增 1 个模块、2 个 imports、1 个公开定理；没有新的顶层定义或私有 helper。系数和 `Wsum` 均为定理内的局部 `let`。
- 公开定理：`ImbalancedChen.P5Z.OriginalWPhysicalAtomFamilyW.actual_outerSigma_fixed_rank_mesh_W`。

**结论：语义与已约定的 C6 窄范围一致，未发现阻止提交的数学范围问题。** 本文只记录读取上述源码、C4/C5 消费者和既有 Geometry 供应者所得的语义判断；不是编译、公理、kernel 或缓存恢复验收。后续源码修改应以主代理重新验收的最终字节为准。

## 原物理系数和支持保持

左端逐字保持 C5 的物理对象：同一 `N`、selected row `j`、prefix `aP/bP`、smooth 参数、原 `actualSmallRosserSupport`、原四 prefix slot carrier，以及 `fixedRoughSupport (ordinaryRetainOdd L) N cap w Z` 中满足 `d.primeFactors.card = r` 的原 `d`。乘入的是 literal `outerSigma ... (ts.prod * (e * d))`，没有替换成新定义的抽象系数。

所有行常数使用同一个 `B := gridBox n j`，并由原 `hp : boxPolicy B = wPolicy` 统一为 W：`Z = rowZ wPolicy B eta N`、`L = rowD wPolicy B eta N`、`cap = ceil Z`、`rho = nu * epsilon^2`、`w = N^rho`、`betaLevel = N^(nu * epsilon)`。粗端点使用同一 `rho/zeta/mesh`，atom 家族是原 `outerCells r rho zeta ell mesh`，没有改成 inner cells、完整 mesh 或假设已可分解的新家族。

左端 `F q = if Squarefree q then H q else 0` 仍作用于完整模数。右端严格保持

```lean
Fret q = if Squarefree q then retainedRoughTest N cap w Z L H q else 0
```

并在完整乘积 `a * b * q3` 上求值。因此原 retained-rough selector 和全局 squarefree 两者都没有被删除、分散到各 group 或替换为 outer-cell 成员条件。对原 crossing cells 的精确有限和仍成立，但这不表示 cell 中任意 tuple 已通过原 rough gate，更不表示 wall 误差已经支付。

## rank、β、smooth 权和阶乘

| 项目 | 实际声明与 C4 的对应 |
| --- | --- |
| 物理 rank | 左端筛选 `d.primeFactors.card = r`，每个 `J` 的 slot word 长度同为 `r`；C5 负责原 `d` 的唯一归属。 |
| 符号 | 原 `(-1 : ℝ)^r`；没有引入 prefix 或 small 部分的 Möbius 符号。 |
| 小素数 β | 同一 `betaLevel`，由 `Even r` 选择原 `actualSmallRosserPlus/Minus`；按 C4 原样附到第三组。没有非零 β 假设。 |
| smooth 权 | 每组使用同一个 `G := smoothWeight N aP bP inner deltaSmooth fine cell`；没有替换四个原 smooth 因子。 |
| residual 归一化 | `c J = (-1)^r / M_res(J)`，`M_res` 是原 rough label word 各标签出现次数的阶乘乘积。 |
| group 标量 | 原 `c J * M1(J) * M2(J) * M3(J)` 全部留在外面，没有误称该标量一界。 |

结论中的 family bound 精确是 `∀ J ∈ atoms, ∀ q, |gamma1 J q| ≤ 1 ∧ |gamma2 J q| ≤ 1 ∧ |rho3 J q| ≤ 1`。这是家族中逐 atom、逐整数的三项一界，不是 atom 总数、总绝对 scalar norm 或家族和的一界。

## 几何供应与真实依赖减少

声明保留原 selected W row、`hab`、相邻 prefix 端点分离 `hsep`、`xi`/width reserve、prefix 上下端点范围、固定 rank mesh 预算 `(r+2) * meshStep ≤ delta`，以及 `1 ≤ A ≤ N^(1/3)`。这些是既有 `actual_W_halfopen_atom_preconditions` 的原条件；没有加入调用者提供的 `∀ J, Trace`、`∀ J, Disjoint`、排序或覆盖前提。

局部 `hcut` 从同一 W certificate 的 `xi > 0`、`cutoffExponent ≤ B.lo 3 - xi`、`width ≤ xi/2`、`B.lo 3 - width ≤ aP i` 推得，未新增外部 cutoff 假设，也未将较弱的 `w ≤ N^(aP i)` 误作 `Z` cutoff。

证明中的真实消费者路径为：

1. 每个原 `J ∈ atoms` 调用 `actual_W_halfopen_atom_preconditions`，取其 `hg.1` 字母表不交和 `hg.2.2` 实际 computed Trace。
2. 两项实际供应直接传给 C4 `actual_outerSigma_fixed_atom_W`，得到该 atom 的三项一界和原 triple-sum 恒等式。
3. 调用 C5 `actual_outerSigma_fixed_rank_mesh_decomposition`；以 `Finset.sum_congr` 逐项消费 C4 的等式。

因此 C5 的物理 family 分解首次直接接上 C4 W 消费者，C4 的逐 atom trace/disjoint 前提在本 adapter 内被原 Geometry 供给。没有把这些待接前提藏到新的全家族假设中。`hsep` 仍是原 prefix 条件；rough `outerCells` 本身并不能推出它。

## 边界与未闭合项目

定理没有增加 `r > 0`、`rho < zeta`、`outerSigma ≠ 0`、`β ≠ 0` 或 atom 非空假设。空 rank 和退化 mesh 的处理沿用 C5/Geometry/C4 的原全范围陈述；本轮没有为获得 W 恒等式另行排除这些情况。H 仍是任意完整模数函数。

冻结 `coefficient-appendix.tex` 的整 atom endpoint W 分组、原 residual 阶乘恒等式及“先 reserve、再 mesh”的参数顺序支持本次连接；源文件未将保留全局 squarefree 的精确物理恒等式宣称为已完成 analytic tensor expansion。

本轮允许记账的增量仅为：**固定原 selected W row、原 prefix 几何和固定 rank mesh 预算下，literal 物理 `outerSigma` 和等于原 W triple sums 的有限家族和，并具有逐 atom 三项一界。**

仍未闭合：全 rank 的共同 mesh/总 scalar norm，prefix 全族和其他 policy 的统一覆盖，crossing/order/rough-wall 误差预算，去除 global squarefree 的 collision 估计，以及解析 SW/PP/density、F086 完整结论和 `h1011`。完整原式 F 闭合增量为 **0**；S1 终端闭合增量为 **0**。

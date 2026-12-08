# C11 实际 W 系数支撑候选：范围与同一 mesh 审核

日期：2026-12-08。基底：`b7044b14ba9b7fbe6bfa2d576e5142aa10b3bb4a`。

结论：**PASS_SOURCE_SCOPE_AND_LITERAL_C10_IDENTITY**。候选恰好实现已准入的实际支撑接口：同一原 W atom 的 `gamma1`、`gamma2`、`rho3` 非零时，整数因子为正，并分别不超过既有 `betaEndpointFactors` 的三个坐标。公开命题没有新增 caller 假设；没有改变 C10 的 mesh 选择或 atom 族。

本记录是只读源代码与数学范围审核，不是 Lean 编译、kernel 或 axiom 审核结果。本审核未编译、未修改 Lean proof、未修改已有模块、未推送。

## 1. 审核对象与唯一新增公开命题

- 候选：`work11/src/ImbalancedChen/P5OriginalWPhysicalSupport.lean`，221 行。
- 当前候选 SHA-256：`4cc23ce85017d7e9135ac70803276140316df21d08350385311b80d37fdddb63`。
- 当前候选 Git blob：`2e5c564bd2880a5afb74054db4b76030f059655f`。
- 首次审核候选 SHA-256：`498840c9e92a5d511b4f1e849e250ca134c32ba18b949ffa10025757d2e34c82`。
- C10：`work10/src/ImbalancedChen/P5OriginalWScalarNorm.lean`。
- C10 SHA-256：`8e3349d9e6ddd5d0cfeac4ee495465b36fa38b74ed5ab4a34711c06334229434`。
- 前置范围准入：`work11/support-admission.md`；终端边界审核：`work11/scope-review.md`。

### 单次局部兼容性修正

主执行者报告，首次编译只需在私有 `actual_group_gamma_support` 的原第 85 行显式化 `Nat.castRingHom` 到自然数 coercion 的化简。当前版本唯一改动为：

```diff
-        simpa only [List.map_map, Function.comp_def] using
+        simpa only [Nat.coe_castRingHom, List.map_map, Function.comp_def] using
```

本审核只读计算了当前文件的 SHA-256 与 Git blob，并在内存中撤去这一个新增 simp lemma；所得完整文件 SHA-256 恰等于上列首次审核 SHA。因而已确认文件其他字节、公开 statement、两个 helper 的其余证明与全部实际对象定义均保持不变。本次修正没有增加假设、改变证明范围或改变 C10 实例化身份；本报告结论继续有效，并绑定当前候选 SHA。审核者未重跑编译。

### 公开命题

候选恰有 1 个公开 theorem 和 2 个 private theorem。唯一公开项是：

```lean
ImbalancedChen.P5Z.OriginalWPhysicalSupport.actual_W_atom_coefficient_support
```

它的结论为：

```lean
(∀ q : ℕ, gamma1 q ≠ 0 → 1 ≤ q ∧ (q : ℝ) ≤ abc.1) ∧
(∀ q : ℕ, gamma2 q ≠ 0 → 1 ≤ q ∧ (q : ℝ) ≤ abc.2.1) ∧
(∀ q : ℕ, rho3 q ≠ 0 → 1 ≤ q ∧ (q : ℝ) ≤ abc.2.2)
```

这里 `abc` 字面定义为原 `OriginalWWholeAtomMediumGates.betaEndpointFactors N B eta bP (fun i => bR (labels i)) A ell`。不是新建一套 endpoint、partition 或 coefficient family。

公开参数只有原实际对象的 `N cap B eta w Z ell A aP bP aR bR labels inner deltaSmooth fine cell`。没有 `hmesh`、`hdis`、Trace、Antitone、cutoff separation、endpoint ordering、`hN` 或解析估计假设。结论中的非零前件只是所述支撑的定义条件。私有 helper 的 `hgamma3` 由另一个私有 helper 在主证明中直接提供，不向 caller 转移义务。

## 2. 与 C10 相同 mesh、相同 atom 的逐项身份

取 C10 已给出的同一 `mesh` 和同一 `C`，并保留 C10 原有 `n eta nu epsilon j N aP bP A inner deltaSmooth fine cell`。固定 C10 原 rank 和 atom 的 `r`、`J : Fin r → Fin (mesh + 1)`。候选的参数实例化如下：

| 候选参数 | C10 原对象 |
| --- | --- |
| `B` | `gridBox n j` |
| `w` | `(N : ℝ) ^ (nu * epsilon ^ 2)` |
| `Z`、`cap` | 原 `rowZ wPolicy B eta N`、`Nat.ceil Z` |
| 候选 `ell` | **`nu * epsilon`** |
| `aR` | `logPrimeMeshPoint (nu * epsilon ^ 2) (cutoffExponent wPolicy B eta : ℝ) mesh` |
| `bR` | `fun k => aR (k + 1)` |
| `labels` | `fun i : Fin r => (J i).val` |
| 其余参数 | C10 的同名原参数 |

**名称易混处已核对：C10 自己的局部 `ell := (physicalResidual wPolicy B eta : ℝ)` 服务 rough region；它不是本候选的 beta 指数。实例化候选时必须传 `nu * epsilon`。** 这样候选 `betaLevel := N ^ ell` 才与 C10 的 `N ^ (nu * epsilon)` 定义相同。

在上述替换下，以下对象逐字展开后相同：

| 候选局部对象 | C10 对应对象和身份 |
| --- | --- |
| `P`、`Q` | 相同 `atomSlotSets` 与 `labelSet`，保留全部原 prime 与 rough endpoint 参数 |
| `out` | 相同 `OriginalWWholeAtomGroups.groups`，使用相同 `bP`、`bR ∘ labels` 和 `A` |
| `g1`、`g2`、`g3` | 相同 left/middle/right word，经相同 `occurrenceLabel` 与 `groupBlocks` |
| `R3` | 相同原 right tuple box 的 `List.prod` image |
| `G` | 相同 `smoothWeight N aP bP inner deltaSmooth fine cell` |
| `gamma1`、`gamma2`、`gamma3` | 相同 `G q * gamma Q gi q`；没有删掉 smooth factor |
| `small` | 相同 `actualSmallRosserSupport N cap w` |
| `beta` | 相同 `Even r` 分支和原 `actualSmallRosserPlus`/`Minus`，同一 `betaLevel` |
| `rho3` | 相同 `smallRoughRho small R3 gamma3 beta beta` |

候选对任意给定 `aR bR labels` 成立，因此直接应用于 C10 已选 mesh 导出的这些函数；既不需要先从 C10 导出 `hmesh`，也不需要重新选择或细化 mesh。C10 的原 `r ∈ range (R + 1)` 与 `J ∈ outerCells ... mesh` 仅限定已有 family；支撑命题对其中每个实例直接成立。这里不增加 rank、atom 或 policy 的证明任务。

`r = 0` 或某个 group 为空也包含在同一实例中：空 list 的 product 为 1，公开结论使用 `1 ≤ q`，没有人为排除 unit mass。

## 3. 两个私有 helper 的必要性与边界

### 3.1 原 gamma 非零到原 tuple fibre

`actual_group_gamma_support` 仅服务同一实际 prime slot、rough slot 和三个 group word。它复用旧 normalized 模块的 `occurrence_set_eq`、`slotBox_map`、`groupBlocks_word`、`raw_coefficient_perm`，建立原 raw tuple coefficient 的相等。

随后由 `gamma ≠ 0` 排除 raw coefficient 为零，取非空的实际 product fibre。各 prime 为正给出 `q > 0`；原 slot 的 endpoint 上界给出 product 上界。Nat floor 仅用于复用已有 `actualPrimeSlotBox_prod_le_upper`，再转回原实数 `wp`。

这条路径不消费旧 `actual_group_gamma` 的 disjointness 前提，也不重证 label permutation 或 normalized one-bound。它保留原 repeated-label factorial normalization：使用的仍是既有 `gamma` 定义，未替换为任意 coefficient。

### 3.2 原 rho3 非零到非零 beta 附着

`actual_W_rho3_support_of_group_support` 从原有限和 `rho3 q ≠ 0` 提取至少一个非零 pair term。相同 `beta` 同时占原 minus/plus 参数，故该 term 为 `gamma3 d * beta e`。由其非零分别取得原 gamma 与 beta 非零。

beta 上界来自 `actualSmallRosserPlus_active` 或 `actualSmallRosserMinus_active` 的严格 `e < betaLevel`；`SmallPrimeSupportedAt` 同时给出 `e ≠ 0`。再用 `q = e * d` 和原 right group 上界，得到 `q ≤ betaLevel * rightUpper` 与 `q > 0`。

该证明没有把整个 `smallRoughModuli small R3` 误当成受 betaLevel 控制的支撑。它不需要 small/rough 因子分解唯一性或 cutoff separation，也没有从候选 carrier 的 membership 直接推出 beta cutoff。

## 4. 原稿必要接口与既有消费者

冻结 `recovery7/research_scope/coefficient-appendix.tex` 的 272–278 行，从原 group monomial reserves、小素数只附着第三组，走到真实三因子的 dyadic size conditions。旧 `P5OriginalWWholeAtomMediumGates.lean` 已给出同一 endpoint triple 的四项 `NumericGates`：

```lean
(wp weight out.left,
 wp weight out.middle,
 (N : ℝ) ^ ell * wp weight out.right)
```

候选精确补上“原实际非零系数支撑落在这些 endpoint 以内”的接口。已有 `UniqueHalfOpenDyadicFactors.numeric_downward` 可以消费实际非负因子与这些坐标上界；既有 dyadic positive-integer coverage 也可消费 `1 ≤ q`。本候选没有重证 monomial、four gates 或数值单调性。

这不表示任意 C10 参数已经自动满足旧 whole-box gates 的全部前提。该旧定理的 local scale、`A = innerQuery ...` 及原 endpoint/rough 几何条件仍由原消费者按现有接口提供；本候选只连接实际系数与同一 endpoint triple。

## 5. 接受边界与后续门禁

源代码扫描未见 `sorry`、`admit`、新增 `axiom`、`native_decide` 或 `unsafe`。这只是文本审核，不代替编译与 `#print axioms` 的核验。

本候选没有更改 C10 的 scalar norm、`c`、全 rank finite sum、`Fret`、Squarefree 或 retained rough selector。它没有提供 wall/collision error、SW、PP、BV 或 h1011 的实际解析估计，也没有关闭 F086、h1011 或 S1 terminal。终端状态应继续沿用既有 OPEN 边界。

**建议：按本 SHA 接受范围与字面实例身份；Lean 编译、导出 type/axioms、依赖闭包和持久化由主执行者单独核验。** 若候选 SHA 后续改变，需将本记录与新版本做差异绑定；纯 helper 编译修正不自动改变本结论，但应确认公开 type 和以上字面对象仍相同。

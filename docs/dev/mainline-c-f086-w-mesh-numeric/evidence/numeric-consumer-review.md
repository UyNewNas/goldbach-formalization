# C14 numeric consumer 合并候选只读审阅

日期：2026-12-08。审阅对象：`work14/src/ImbalancedChen/P5OriginalWMeshNumericGates.lean`，359 行，19269 bytes，SHA-256 `244a9bef2c3b0d52afc4e4171b55e97c9be89e08041f2351ea3eaa0cfa9cea25`。

**源级结果：参数和对象匹配；未发现需要在首轮 strict 前修改的数学错误或明显 elaboration 阻塞。** 本子任务没有改源码、编译或运行远端任务。该结论仅限 source review，不替代父代理的 strict、完整声明审计、独立 kernel 和来源绑定。

## 1. 同一个实际 mesh 的作用域

公开 theorem `OriginalWMeshNumericGates.exists_actual_outerSigma_all_rank_mesh_W_with_numeric_gates` 只在 proof 第 262–263 行调用一次 `exists_selected_W_row_uniform_mesh_budget` 取得 `mesh,hmesh`。外层 existential 的这个 witness 同时控制：

1. 公共 `∀r≤rankBound` budget；
2. numeric 部分所有实际 `outerCells`、`v` 和 `roughWidth`；
3. physical identity 中的 `aR/bR/labels/atoms` 以及 scalar norm。

没有从另一存在性结果选第二个 mesh；C10 family 的实际结论通过原 C6 fixed-rank identity 和原 C10 scalar bound 在这个 witness 上重接。numeric 部分没有把缺失 budget 转为调用方假设。

## 2. 原窗口与参数顺序

| 条件 | 合并候选 | 原 supplier 对照 |
| --- | --- | --- |
| 小参数 | `heta,hnu,heps,heBudget` | W whole-box threshold 同次序直接传入。 |
| Scale 常数 | `c>0,C>0` | 原 native/W threshold 均一致。 |
| κ | `0<kappa`, `kappa≤sigma n eta/200` | 无放宽或改常数。 |
| κ₀ | `0<kappa0`, `kappa0<kappa/(4*(1+kappa))` | 无放宽或改量词。 |
| x 窗 | `c*N^(1-kappa0)≤x≤C*N` | 使用完整原尺度，保持 residue `N`。 |
| U 窗 | `x^(2*zeta)≤U≤x^(1/3+zeta/2)` | 两个 supplier 与公开结论完全一致。 |
| query | `A=innerQuery x U (zeta n eta)` | 同一原 query；无独立自由 query 假设。 |
| W policy | `j∈selectedCells`, `boxPolicy(...)=wPolicy` | 不增加 ordinary policy `<15` 条件。 |

## 3. 两个已验收 threshold 的正确合成

第 272–277 行分别实例化：

```lean
OriginalWWholeAtomMediumGates.exists_actual_W_whole_box_medium_threshold
U1011OriginalFifteenMediumNumericGates.exists_original15_medium_numeric_threshold
```

第 278 行取 `N0 := max Nw Nq`。`hNw.trans (le_max_left _ _)` 给 `2≤N0`；`N≥N0` 分别经 left/right projection 得 `Nw≤N` 和 `Nq≤N`。`N>1` 从 `2≤Nw≤N` 得到，无额外假设。

两个 threshold 都在 `N,x,U` 之前选出。scalar norm 的常数也在 `N` 之前由同一个 mesh 定义。没有交换原渐近参数量词，或使 mesh 依赖 `N/x/U`。

## 4. hquery projection 正确

native threshold 的返回 conjunction 为：

```lean
1 < x ∧ C⁻¹*x ≤ N ∧ (N:ℝ) ≤ x^(1+kappa) ∧
  ∀ U, U_lower → U_upper →
    let A := innerQuery x U (zeta n eta)
    1 ≤ A ∧ A ≤ (N:ℝ)^(1/3:ℝ) ∧
      ∀ E m, m∈marks ... → selectedPolicy ... < 15 → ...
```

因此 `(hquery N hNq' x hlow hupp).2.2.2` 正好是 U continuation。第 288 行 `hA.1` 与 `hA.2.1` 给两项 query bounds；它们均位于 native Mark/policy 条件之前。候选没有误用后半部只适用于 ordinary policies 的 gates。

公开 numeric 部分同时返回 `1≤A≤N^(1/3)`，所以后续可用这些边界实例化同一 theorem 的 physical-family 部分（其 A 参数为任意满足原范围的 A）。这种 conjunction 设计足以把两个部分用于同一个实际 query。

## 5. hnum 应用顺序与实际几何

第 298–305 行实际参数顺序对齐原 W theorem：

```lean
U hUlo hUhi j hj hp bP hlo hhi hu2 hu10 hu32
v hv0 hvanti hvlate roughWidth (hmesh r hr) hcubes
```

其中 `r` 在旧 theorem 中为隐式参数，`v` 的定义通过 `J : Fin r → Fin(mesh+1)` 固定其类型。没有把 `r` 错当成显式参数；`hmesh r hr` 正好支付同一个 r 的 `roughWidth`。

prefix 侧条件来自原已给输入：

- `hu2`：原 grid lower positive 接 `hlo 2`；
- `hu10`：`hsep (0:Fin 3)` 接 `hab 0`；
- `hu32`：`hsep (2:Fin 3)` 接 `hab 2`。

后两项使用 `Fin.succ/castSucc` 的定义计算，分别为 `bP1≤aP0≤bP0`、`bP3≤aP2≤bP2`。其类型转换是通常 definitional equality，没有改 ordering 或添加假设。

实际几何 helper 仅从 `outerCells` witness 和原 common-parameter/prefix reserve 产生 `hv0/hvanti/hvlate/hcubes`。roughWidth 严格保持 `(r+2)*logPrimeMeshStep`，并保持原 strict cube conclusion。没有复制 `actual_W_whole_atom_monomials`、beta attachment 或四项 numeric proof。

## 6. A、beta 与原组端点一致

numeric 部分的 `betaEndpointFactors` 使用：

```lean
N (gridBox n j) eta bP v A (nu * epsilon)
```

physical 部分 `out := groups N B eta bP (...) A` 的 `(...)` 由 `bR(labels r J i)` 展开即为同一 `v i`。numeric 部分 A 的公共合法性允许直接将其用于该 physical 参数。physical 的 `betaLevel` 也是 `N^(nu*epsilon)`。

physical 部分另一个局部 `ell := physicalResidual` 只用于原 rough domain、retention 和 `outerCells`；它没有被误传作 beta 指数。原 Squarefree、retainedRoughTest、rank sign、label factorials 和 smooth coefficients 在本报告检查的合并文本中保持原形。

## 7. Lean 风险范围及验收边界

source review 未发现确定的参数 arity、conjunction projection 或数值类型错误。仍须由实际 strict 检查：

- 各处 `let` 对 `B,z,v,roughWidth,betaEndpointFactors` 的 definitional equality；
- implicit `r` 的 elaboration；
- `Fin.succ/castSucc` 两项 ordering 的 definitional reduction；
- 整个新声明的大 let 类型对旧 compiled supplier 的实际实例化。

这些是首轮新对象 strict 应解决的普通验收项，不构成要求扩大数学范围、修改原公式或预先重编旧对象的理由。若有错误，应按实际 error 精确修复，不以新增 caller `hA/hv0/hcubes/hgates` 假设规避。

本报告不验收 dyadic active-block gates、dyadic cardinality/log-chart 误差、实际 MediumAtom 全部属性、SW、signed PP、density、wall/collision 或 F086/h1011/S1 根。新增 root 闭合及 finite coverage 均为 0；新对象的必要祖先信用等待父代理 strict/kernel/audit 结果。

## 8. 对照来源

- W threshold：`work11/runtime-sources/P5OriginalWWholeAtomMediumGates.lean`，SHA-256 `56c911019070e936c4ad0056143485c11988250305d075096b7d3351be4c45b2`。
- Native threshold/query：`work11/geometry-sources/P5ZU1011OriginalFifteenMediumNumericGates.lean`，SHA-256 `9a085fc0a248957dff974e3c5db284506cb922bbceca0b36a3858f53ed5898ae`。
- 本轮几何片段及出处审阅：`work14/geometry-reuse-review.md`，SHA-256 `3b56e63f5d717ba14972df3db871275c572c40933f950ad1d30512bb641ddfea`。

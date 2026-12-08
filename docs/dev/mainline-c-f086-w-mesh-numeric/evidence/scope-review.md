# C14：主线 C 同一 mesh 数值几何接口的范围准入审阅

日期：2026-12-08。基线：`UyNewNas/goldbach-formalization@bcaa1a5ba47b3404c6241705fed29de0fcbc2d0d`，分支 `codex/mainline-c-f072-20261201`。

## 1. 审阅结论

**准入范围是原 W / F086 必要消费者的同一 witness 信息传递；分类为 `INTEGRATE_OR_REUSE / MINIMAL_ADAPTER`。** C13 已核验原 signed Wsum 的实际 dyadic carrier 重组，其检查点明确保留 same-witness geometry / four-gates 接线为 OPEN。原 whole-W 数值供应者已经存在，不应重证 monomials、small-beta attachment、局部尺度转换或四个严格 gates。

本报告只读检查精确本地源码、C13 检查点及冻结稿，并比较技能的 reuse-first、两阶段事项和 terminal-control 规则；没有 Lean 编译、远端任务、网络、Git mutation 或旧源码修改。下面是准入与源级审阅，不新增任何内核验收信用。具体候选及实际成本仍须由主执行锁定，候选尚未在本报告中认证。

用户目标仍为 S1：原计数 `D_(3/4)(N)>0` eventually on even N。本轮不改变 F001–F108 原式、冻结原常数、完整负域、政策/权、参数顺序或外部输入边界。

## 2. 真实消费者和最小必要链

直接已有消费者：

```lean
ImbalancedChen.P5Z.OriginalWWholeAtomMediumGates.exists_actual_W_whole_box_medium_threshold
```

其实际结论给出原 `betaEndpointFactors` 三个端点均至少为 1，以及 `NumericGates N x U abc.1 abc.2.1 abc.2.2 (sigma n eta)`。原 `NumericGates` 是四个严格不等式，定义没有缺少数学证明；缺的是把原实际 mesh atom 的几何事实供给这个已证 theorem。

同一实际 `v` 上必须供应：

```lean
(∀ i, 0 ≤ v i)
Antitone v
(∀ i, v i ≤ u 2)
roughWidth ≤ (delta wPolicy (gridBox n j) eta : ℝ)
(∀ i, Even i.val → cube v i <
  (physicalResidual wPolicy (gridBox n j) eta : ℝ) + roughWidth)
```

实际实例保持：

- `u := bP`；`v i := logPrimeMeshPoint (nu * epsilon^2) z mesh ((J i).val + 1)`。
- `roughWidth := ((r : ℝ)+2) * logPrimeMeshStep (nu * epsilon^2) z mesh`。
- `A := innerQuery x U (zeta n eta)`，beta exponent 为 `nu * epsilon`。
- 完整 scale 是 `x=UV`，residue 是 `N`；C10 局部 `ell := physicalResidual ...` 不能替代 beta exponent。
- 原 fixed-small-parameter、eventual N threshold、完整 x/U 窗、prefix lower/padded upper、prefix order 和 actual outer-cell membership 均保留。

必要链为：原统一 rank 预算 mesh 的存在性 → 同一 mesh 上 C10 原 family 的精确有限身份/一界/固定 scalar norm → actual outer-cell 端点事实 → 原 whole-W four gates → C13 同三系数的 dyadic lengths 可用旧 `numeric_downward` 继承 gates → 原同族 Medium admissibility 的数值部分 → 尚未完成的 signed Medium / PP 和 F086 联合负项 `h1011`。

最后实际终端消费者是：

```lean
ImbalancedChen.P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers
```

其未付前提仍是每个 `delta > 0`、充分大偶数 N 上的真实

```lean
currentChenUpsilon10 N + currentChenUpsilon11 N (E N) ≤
  (b1011 + 2 * delta) * singularNormalization N
```

本轮信息传递只解除这条链中的精确必要祖先，不能直接消去该解析/均值前提。

## 3. 已有证明和真实类型差异

| 既有证明 | 已有内容 | 当前差异 | 本轮准许的最小处理 |
| --- | --- | --- | --- |
| C7 `exists_selected_W_row_uniform_mesh_budget` | 在 N 前选择对 `r ≤ rankBound nu epsilon` 共同有效的 budget mesh | 此预算不在后续 C7/C8/C10 的公共结论中 | 原存在性直接复用；不重证 mesh 存在性 |
| C6 `actual_outerSigma_fixed_rank_mesh_W` | 指定同一 mesh 和它的预算后，原 fixed-rank W identity 与一界 | 需要已存在的真实 budget 输入 | 让新的共同 witness 真实供给预算；不转成新 caller 缺失假设 |
| C8 `exists_actual_outerSigma_all_rank_mesh_W` | 原 rank fibre 精确汇总 | 公共存在类型不输出 hmesh | 优先复用已有 fixed-mesh 接线或共享提取；保留旧公开 API |
| C10 `exists_actual_outerSigma_all_rank_mesh_W_with_scalar_norm` | 原 family、一界、精确 signed identity、N 前固定 absolute scalar norm | 公共存在类型不输出 hmesh | 保留原 family/标量结论，在一个共同 existential witness 上附带预算 |
| C6 geometry `actual_W_halfopen_atom_preconditions` | 现 proof 已推导 `hv0`、`hvanti`、`hcubes`、`hlate`；公开结果为不交、小素数分离及 Trace | 中间 endpoint facts 未输出 | 若本轮实际需要 geometry 输出，最小共享提取现有证明；不重证 allocator/monomials |
| `exists_actual_W_whole_box_medium_threshold` | 原整体三单项式、beta attachment、尺度窗和四个严格 gates | actual mesh 的几何输入未实例化 | 消费旧 theorem，不写第二套 strict-gate 证明 |
| C13 `numeric_downward` 旧供应者 | 原严格 gates 可向缩小的正 dyadic lengths 传递 | 起点 actual endpoint gates 必须真实具备 | 有起点后直接实例化；不能以它代替起点 |

这不是任意已有 C10 witness 的性质恢复。C10 只断言 `∃ mesh`，没有公开指定 canonical mesh。一个有效的加强结论可以一次选择真实 budget mesh，并在该同一 witness 上得到原 C10 的全部结论及预算。它不需要等于任意先前 `Classical.choose` 出的 C10 witness；但若先固定一个 C10 witness，随后独立取得另一个 budget mesh，就不能无证明地把两者视为同一对象。

## 4. 本轮的最小闭合层级

**可接受的最小新祖先**是一个核验后的联合存在结论：同一 mesh 在 N 前确定，原全部允许 ranks 的 budget 成立，该同一 mesh 支持原 C10 family 的 identity、一界及固定 scalar norm。它解决真实的 witness 信息遗漏，可计 **1 个必要适配祖先**；不能把各层转接、投影或 private helper 分别计为多个数学成果。

若本轮只达到这个层级，应将 actual endpoint geometry 输出和原 four-gates 实例化继续标为 OPEN。允许不在同一轮强行重构四个旧模块；应由已检查的具体实现成本决定是否连同 geometry 输出完成。反之，若已给出预算但未在同一 witness 上保留原 identity/family/norm，则不能宣称上述必要祖先已闭。

若进一步完成同一 atom 的 endpoint facts 与原 four-gates 消费，应按联合实际结论诚实记录完成范围，避免把旧 gates 的直接复用计为“新证明四个数值条件”。仍不自动构造完整 `MediumAtom`、完整 `MediumAdmissible` 或证明 `RestrictedMediumTarget`。

## 5. 不得扩大或弱换的范围

- 不改变 `gamma1/gamma2/rho3`、原 normalized group words、三组 factorial、外部 signed scalar、实际 beta support、smooth weights、`Squarefree` 和 `retainedRoughTest`。
- 不把原精确 signed identity 改成绝对值 bound；不吸收外部 marked multiplicities 到系数。
- 不增加未证的 caller `hmesh`、rough geometry、uniform analytic supplier 或四 gates 前提并称实际 family 已闭。
- 不把任意抽象 row bank、surrogate coefficients 或另一 mesh 当作原实际对象。
- 不重证已验收 rank truncation、allocator、monomial、four gates、C10 norm、C11 support、C12 coprime、C13 dyadic algebra；仅在真实必要共享提取/类型差异处修改。
- 不把 finite atom norm 当作随 N 增长的 dyadic chart bank norm。对数 chart 个数的误差支付仍独立。
- 不默认推进 G19、All22、98,668 恢复盒、全配对、精细网格、其他 prefix/policy 家族、S2 常数/精度或稿外 theorem formalization。
- 不新增 `axiom`、`sorry`、`admit`、`native_decide` 或 `unsafe`。

## 6. 成本门槛、验收和停止规则

新实现前须锁定确切 target type 与必要 closure：先比较一个新最小模块直接消费已接受 fixed-mesh/private suppliers、原证明共享提取后旧 API 投影、跨 C7/C8/C10 加强输出三种路线。共有原 proof 能直接消费时，不应为了表面更整齐而重编译整个旧链；重复建立平行 C7→C8→C10 证明链也不因“新增文件”而自动更便宜。当前实际新编译时间与 changed closure 成本均 **未知**，不得给虚假精确排名。

最低验收与交付要求：固定候选源码/hash；严格 Lean 编译；全部新声明（含 private/compiler-generated）type/value 直接边和公理审计；独立 kernel；精确 source/object binding；新增真实对象的 archive/restore；保持原已接受证据。缓存复用不得叫本轮 fresh replay，有限 named manifest 不得叫完整 production transitive DAG source 认证。最终根 clean build 未运行则明确未运行。

出现下列任一情况应暂停当前实现并重评，而不是通过扩大范围绕过：

1. 为了拼出类型必须新增缺失数学的 caller 假设、换系数/mesh 或减小原负域。
2. 候选只给无实际消费的更一般接口，或只能反复重做旧有限代数而无法输出联合预算结论。
3. 遇到独立 analytic estimate、full Medium/SW/PP 或 logarithmic chart-cost 证明；它们需要另一次真实义务准入，不顺带添加。
4. 需要大量旧模块重编译或大规模任务：先做 bulk necessity / optimization 评估，只验证真实变化 closure。
5. 两次同类失败或默认三候选预算耗尽：诊断精确失败/源码和对象差异，不复制新变体掩盖失败。

## 7. 允许的本轮状态账本

| 项目 | 本审阅后的状态 / 计数 |
| --- | --- |
| C13 actual signed W dyadic reassembly | `REUSED_ACCEPTED`；不重计 |
| 原 uniform mesh、rank assembly、norm、monomials/four gates | `REUSED_ACCEPTED`；只验证必要变化 closure |
| 同一 witness budget + 原 family 联合结论 | 准入候选；未编译前 `SOURCE_ONLY / NOT_ACCEPTED` |
| 新必要祖先闭合 | 本报告 **0**；联合实际结论通过完整验收后可记 **1** |
| 新原 F086 闭合 | **0** |
| 新 S1 根 / h1011 闭合 | **0** |
| 新独立必要有限数值覆盖 | **0** |
| 完整 Medium / signed PP / SW / density | **OPEN** |
| dyadic chart logarithmic cost、wall/crossing/order/selector/collision 支付 | **OPEN** |
| Release / Git / archive | 独立工程状态；不得作为数学闭合信用 |

## 8. 读取并核对的精确本地证据

| 文件 | SHA-256 |
| --- | --- |
| C13 `checkpoint.json` | `dc8fa4c71763e70c1cc18d3ea2ee8d35650d1e8380203fd72b79c5bfefa34c47` |
| C13 `README.md` | `b1293403c779b67859c768e5c472e781a4274d47789bec53e0df281342fd613e` |
| `work13/mesh-reuse-review.md` | `91e3781f10bc41b8f7eccc31db01e292ee3c018d5ba6956d9b11b38a10436933` |
| C7 `P5OriginalWUniformRankMesh.lean` | `772a5fbc4e7b150e775f9c76776f4b831991fa6e14c8d0e2ccccf8736a0b8cd2` |
| C8 `P5OriginalWAllRankMesh.lean` | `161f77a612d30a23de54d369cc589d9e37f5be8c4ffc48269ca9c04670169328` |
| C10 `P5OriginalWScalarNorm.lean` | `8e3349d9e6ddd5d0cfeac4ee495465b36fa38b74ed5ab4a34711c06334229434` |
| C6 accepted `P5OriginalWWholeAtomGeometry` | `eb7c92ec444a9dbfae5074cbc0f6155c59cd97fe6ae55d56c9279492e0dc62cb` |
| `P5OriginalWWholeAtomMediumGates.lean` | `56c911019070e936c4ad0056143485c11988250305d075096b7d3351be4c45b2` |
| frozen `coefficient-appendix.tex` | `267af54481f344e806d4cb3ad602aa7f32020b930845e2aa152b7daaa2f9a440` |
| `P5OriginalElevenEventualAssembly.lean` | `fe9f3612342efd20a130513ea43343bb72818a54b4a53493546d562126aa63dd` |

冻结稿身份为 `UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`。已核对的稿内步骤是 coefficient appendix 原 common mesh / parameter order、small beta attachment 与 dyadic three-factor representation，以及 medium checks 表中 complete scale/residue、实际三模数、四 strict tests 和独立 uniform errors。它们支持本报告的必要链，也限定本轮不能把有限接线升级为解析闭合。

## 9. 主执行选定路线后的追加判定

主执行随后选择：**单个新模块直接复用旧预算存在性、C6 fixed-rank、C7 rank 截断及 C10 private norm 常量，在一个共同 witness 上给出 budget 与原 C10 family。现有已验收对象不修改。** 计划中的新增代码约为 30 行 finite-rank sum 接线及 20 行 norm 汇总；这些是当前方案的源级估计，实际候选及编译成本尚未核对。

该路线符合 `MINIMAL_ADAPTER` 准入。理由是原 C10 公共类型确实丢失 budget，直接投影不可行；新的量词接线消费已有编译数学，不重新证明 rank 截断、原 W identity 或 scalar bound。与修改 C7/C8/C10 三个输出点并重验失效 closure 相比，保持旧对象不变有具体的工程成本优势。不能据此把这约 50 行接线称为新的 rank/norm 数学，也不能据当前估计宣称全局最优。

**同轮加入原 C6 outer-cell endpoint facts 的最小提取，并直接实例化已有 whole-box threshold，仍属于同一个必要 four-gates 接线缺口。** 没有“每轮只能一条 lemma”的限制；若几何 agent 的实际方案有界，这样可避免下一轮只为继续同一接线再次支付验收成本。准入条件为：

1. 导出的仅为旧 geometry proof 已有 `hv0`、`hvanti`、`hlate`、`hcubes` 及同一 mesh 预算；用原 actual outerCells 的 witness，不新增替代性 caller geometry。
2. 保持同一 `mesh/r/J/bP` 和原 W group 定义；四 gates 使用 `A := innerQuery x U (zeta n eta)`，beta exponent `nu * epsilon`，所有旧尺度/参数窗口显式保留。
3. 若几何中间事实无法从现有已编译常量直接投影，只提取必要局部推导；不为此复制 whole monomial / allocator / numeric proof，不建立第二条通用几何框架。
4. 几何输出被本轮实际 four-gates 消费，而非只是预备一个泛化 API。若后续发现需要显著更多模块或新数学，应按原 stop rule 重评，不能以“同轮完成”忽略成本。
5. 完成后的新增必要祖先按一个实际共同 mesh 的 four-gates 接线事项计 **1**；private helper、旧 norm/四 gates 复用、投影均不另计根或新数学。

本追加判定仍是方案准入，不是候选验收。实际 candidate scope、Lean 公理/类型/证明边、源码对象绑定和独立 kernel 结果须另外审核。完整 MediumAdmissible、Fret/discrepancy 身份、UniformAuxiliarySW、signed estimates 和 F086/h1011/S1 roots 均维持 OPEN。

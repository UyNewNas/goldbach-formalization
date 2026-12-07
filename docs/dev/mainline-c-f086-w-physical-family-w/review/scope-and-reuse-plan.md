# C6：原 W 行的固定 rough-rank 家族恒等式

## 固定来源与目标

- 实测 C 分支：`codex/mainline-c-f072-20261201`，基线 `6ca67fed3af116a1303fc97b8ebfae52f33139e3`。
- 公式锁：`short@3d34cbc3cd9982c6664e3666f6edf6299f45a458`；F086 原陈述不变。
- 稿源：`UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`，`paper/release-20261106/en/coefficient-appendix.tex`。
- 活动目标：S1 的真实十一项下界供应；本轮仅完成其必要固定-rank W 系数祖先，未建立新 S1 弱化公式。
- 实际下游：`ImbalancedChen.P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers` 的 `h₁₀₁₁`，随后 `eventual_D12_of_joint_suppliers`。本轮不会实例化该解析终端。

稿内 Three-factor representations 指定整 atom 的端点与同一个 medium A 决定 W 分组；Coefficient identity 保持 M_res、外置原三组阶乘、同一共同 beta 与完整模数 squarefree；Parameter order 在预先固定 reserves 后要求 `(J+2)τ` 小于余量。本轮固定 r 的 `(r+2)meshStep ≤ delta` 仅是该已有条件的原实例。

## 真实缺口与已验收供应

| 已验收声明 | 已有内容 | C6 的实际用途 |
| --- | --- | --- |
| `OriginalWPhysicalAtomFamily.actual_outerSigma_fixed_rank_mesh_decomposition` | 原 retained rough 的固定 rank 物理和精确分解到原 outerCells | 作为整个有限和的左端身份 |
| `OriginalWWholeAtomGeometry.actual_W_halfopen_atom_preconditions` | 在原 W policy、prefix/xi/endpoint 条件、固定 rank mesh budget 与 A 范围下，由每个原 houter 得到 alphabet disjointness 和 computed groups Trace | 对每个 J 真正供应 C4 的 hdis/htrace，不能将它们留作新的全家族假设 |
| `OriginalWPhysicalAtomNormalization.actual_outerSigma_fixed_atom_W` | 单个原物理 atom 等于已规范的 W triple sums，且三个系数一界 | 对原 outerCells 的每个 J 应用，再按 C5 求和 |

C4 还需要 `cutoffExponent ≤ aP i`。它由同一旧几何证明中的 `cutoffExponent ≤ lo₃−xi`、`width ≤ xi/2`、`lo₃−width ≤ aP i` 局部推出。Geometry 输出的 `w ≤ N^(aP i)` 单独不足以供应该 Z cutoff；不偷换前提。

## 最窄目标

一个新模块，公开主定理 `actual_outerSigma_fixed_rank_mesh_W`：在同一原 selected W row、固定 r、原 prefix 端点与 xi/mesh reserves、同一 A 下，给出每个原 J 的三个系数一界，以及

```text
literal outerSigma 的原 rank-r retained 物理和
  = ∑ J ∈ original outerCells, 原 C4 W triple sum(J).
```

保留同一 N/cap/w/Z/L、原 prefix/small carriers、实际四个 smooth 因子、`(-1)^r`、按原 rank parity 选择的 beta、原 rough multiplicities 和三个 group factorials。每项 `Fret` 继续保留完整模数 squarefree 和原 `retainedRoughTest`。不加 beta 非零、sigma 非零或 r 正性前提。

`hsep` 是原 prefix 端点条件，不能从只描述 rough 坐标的 outerCells 推出。原 W policy、hab、prefix 端点包围、xi reserve、mesh budget、A 范围均保持明示；它们并非本轮证明出来的所有 prefix 家族覆盖。

## 剩余成本比较与准入

| 路线 | 尚需工作与证据 | 决策 |
| --- | --- | --- |
| 直接组合已验收原供应者 | 一份目标模块，局部 cutoff 推导，逐 J 已证实例，有限 sum_congr；新模块 strict/axioms/kernel 与真实对象恢复 | 采用：INTEGRATE_OR_REUSE |
| 重建 W 算法、排序或阶乘计数 | 重复已有 Geometry/C4/C5 数学及其验收；没有新的消费者类型收益 | 拒绝重复工程 |
| 改建更弱 S1 系数/替代网格或同时展开全 rank、墙预算 | 原供应者已经支持所需固定-rank目标；额外证明和重验成本未有必要性依据 | 不采用，不扩大当前范围 |

已验收本地项目供应足够，按 PaperLib gate 在本地匹配处停止外部检索；本轮没有需要从头证明的非平凡上游数学。未生成网格行、数值证书或批量编译任务；本轮是一份参数化定理的目标编译，不是枚举全部 cells。

C5 的实际对象和缓存直接继承。Geometry 的源码/对象用旧 accepted checkpoint 定向绑定；其原对象在 C5 刷新 LogPrime 后的环境下做一次必要 kernel 兼容核验，不重编 Geometry 或全依赖链。实际时间只按本轮 receipts 记录，不从源码长度估算节省倍数。

## 验收与停止条件

源码通过固定 Lean/Mathlib 的 warningAsError 编译、公开定理的完整 type 和传递 axioms、独立 leanchecker；审计 type/value 分开，检查主定理实际消费 C5、Geometry、C4 的三条直接 proof-value 边。只允许既有基础公理 propext、Classical.choice、Quot.sound。

没有新增 axiom/sorry/admit/native_decide/unsafe。最多三类具体 proof 修复；同一根错误两次后重新诊断。若发现 Geometry 不能在原前提下供应 C4，就记录精确缺口而不是添加 caller Trace/Disjoint 假设。

对象包采用既有不变缓存工具，包含真实新 olean/ilean、精确源与证据，做独立目录恢复、字节核对、import/axiom/kernel 检查。仅归档本轮必要增量，保留已有 C/B 缓存。GitHub 发布通道此前受阻；未获得新的登录授权，不重试被拒绝的浏览器认证，也不把备用保存报告成 Release。

## 终端 delta 边界

前：C5 精确原 mesh 分解已验收，但分解右端尚未实际消费 C4；C4 的逐 atom htrace/hdis 尚未统一由原几何接线。

若本轮验收通过：这两项逐 atom 前提由原 Geometry 实际供应，得到固定 rank 原 W 行的家族有限恒等式及一界。新增必要数值覆盖为 0。

后仍开放：全 rank 的共同 mesh 和有限总 scalar norm、所有 prefix/policy 家族、crossing/order/rough-wall 预算、去 squarefree 的 analytic tensor expansion、SW/signed PP/density/fallback、h₁₀₁₁ 与最终下界。完整原式 F 闭合增量和 S1 终端闭合增量仍为 0。

# C15：原 W 完整 dyadic bank 的四个严格数值门槛

本轮只关闭一个必要数值适配祖先：在 C14 返回的同一 mesh、同一 N 阈值、同一原参数窗上，为 C13 原实际三因子 bank 的每个成员证明 lower-length `NumericGates`。原 whole-atom gates、完整 W family、全部 ranks/cells、符号、factorial、smooth weight、Squarefree/retainedRoughTest 和 scalar norm 均保留。

新增模块为 `ImbalancedChen.P5OriginalWDyadicNumericGates`，公开声明为 `ImbalancedChen.P5Z.OriginalWDyadicNumericGates.exists_actual_outerSigma_all_rank_mesh_W_with_dyadic_numeric_gates`。删除唯一新增 dyadic conjunct 并恢复原定理名后，完整公开 header 与 C14 逐字节相同，SHA-256 为 `0d70f574001e54c1cda6e4049f35d38ce83aea802ed948414272366cdcf2ece7`。不存在新 caller 数学假设、活动性筛选、额外 mesh 或阈值。

## 唯一数学增量

对原 `abc := betaEndpointFactors ... (nu * epsilon)`，原 whole-endpoint `NumericGates` 仍作为结论保留，新增：

```lean
∀ k1 ∈ indices abc.1, ∀ k2 ∈ indices abc.2.1, ∀ k3 ∈ indices abc.2.2,
  NumericGates N x U (length k1) (length k2) (length k3) (sigma n eta)
```

`length k = ((2^k : ℕ) : ℝ)`，不是 `2 * length k`。三个 bank 完整保留，零 coefficient pieces 和单位因子仍包括在内。唯一私有 helper `dyadic_length_le_of_mem_indices` 用原 `1 ≤ Q` 和 `k ∈ indices Q` 推出 `length k ≤ Q`；随后直接复用已有 `numeric_downward`。

实际 proof/value 直接调用 C14 public supplier、`length_one_le` 和 `numeric_downward`。C13 `actual_W_atom_dyadic_reassembly` 提供同一 bank 的历史实际身份；本轮没有直接调用该 reassembly，也没有重新证明或返回其有限和恒等式。numeric 部分的 `A = innerQuery x U (zeta n eta)`、原 Medium 变量 `U`、beta 指数 `nu*epsilon` 与原量词顺序均保留。

## 已完成的有限验收

第 2 个源码候选通过；首候选仅在 `Nat.le_floor hQ` 的 `1` 强制转换处失败，局部改为 `Nat.le_floor (by simpa only [Nat.cast_one] using hQ)`，公开 header 不变；[首轮 FAILED 证据](evidence/attempt1/README.md)完整保留。

原 audit 命令 exit 0，但打印含 59 个省略标记，不能作为完整 TYPE/VALUE 证据；只在独立 FullPrint driver 增加 `pp.maxSteps 1000000` 后，由另一个 task 完成无省略审计。源码、对象及原始验收记录全部未改，source attempt 仍为 2，audit harness correction 为 1。

| Gate | 实际 task | 状态 | 实测秒数 | 日志 SHA-256 |
| --- | --- | --- | ---: | --- |
| compile | `2401ec7346d84c60a8fa92c8c61f8320` | PASS | 28.754908 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| audit | `2401ec7346d84c60a8fa92c8c61f8320` | exit 0 / print elided | 5.856574 | `c2291c6bd7ea16dd76e7d90fd72e24e4fa5b16d6db88663b45a49a8fb25f1d8c` |
| resolution | `2401ec7346d84c60a8fa92c8c61f8320` | PASS | 0.037178 | `d1fee61e403c3bdf4e4e6c11e00d8fb612ddcf7e5865094f09fff175cecb3673` |
| kernel | `2401ec7346d84c60a8fa92c8c61f8320` | PASS | 34.572868 | `e1980472754c1dba6c9c976cf54f046168562e91982d4069421165350ac06718` |
| audit-complete | `9ca982fb30924dbbabe6d5c53c59de27` | PASS | 28.697072 | `28397227c5dc3be566ce1dac381ff28055bb721b546b4a2e17aba181f68219bb` |

验收 gate 耗时：第二源码候选原四门 69.221528 秒（含原 audit 5.856574 秒），完整审计补正 28.697072 秒，合计 97.918600 秒；另计首轮失败 compile 241.219426 秒，failed + 原四门 + 补正共 339.138026 秒。该合计不含后续归档/恢复、传输和人工分析时间。

新声明审计覆盖 3 个声明：1 个 public、1 个 handwritten private、1 个编译器生成声明。实际允许公理集合为 `Classical.choice, Quot.sound, propext`。直接 type/value 依赖共 478 条，其中 type 180 条、value 298 条，完整列表见 [依赖证据](evidence/direct-dependency-edges.json)。

继承 C14 的 29 个 source/object binding，再加入本轮 1 个，合计 **30 strong bindings / 33 named runtime objects / 3 runtime-only donors**。旧 named 对象 32 个按链接复用，旧证明模块重编译数为 0。ActualSmallRosser、SmallRoughAttachment、Part3DistributionTargets 三项仍为 runtime-only；历史 compile-source provenance 未认证，当前同名源码未反向绑定旧对象。 全 production transitive DAG 接受性未宣称。

## 增量归档与恢复

归档 `f086-w-dyadic-numeric-20261208.zip` 为 985466 bytes，SHA-256 `01303898469c0cb04f791515326e2eef7373b1dfd610efa8ff1447d040d75c3d`；内部 manifest SHA-256 `580621864f923535b4c97a287b46df42a4226e2d46238bac7f9f9314077b7b96`，实际 128 条归档记录。

归档只包含本轮新模块的 regular `.olean/.ilean`、精确源码、驱动与证据。它需要 C14 及更早 donor 对象和锁定 Lean/mathlib 环境，不能作为独立完整编译环境或全依赖重建包。backup/inspect/restore/verify 四门和恢复后的 resolution/audit/kernel 共七门均 exit 0；恢复后 33 个 named 对象 SHA 全部匹配，只有新对象 1 个来自增量包。

恢复 audit 实测 28.297225 秒，与 task `9ca982fb30924dbbabe6d5c53c59de27` 的 `audit-complete.log` 逐字节相同；恢复 kernel 实测 31.196174 秒，与源码 task `2401ec7346d84c60a8fa92c8c61f8320` 的 kernel 日志逐字节相同。下载核对通过全部 128 条大小/SHA及安全路径，源码和驱动与锁定本地输入相同。归档保存成功且完整文件 SHA 未变；私有保存回执及 provider IDs 未进入 Git 文本。

Release 状态按实际 restore 回执保留为 `NOT_ATTEMPTED_THIS_TURN`；本 stager 不发布或修改 Release。本轮验收是上述 isolated module 验收，没有 production root build 或 CI 通过声明。

## 原始证据与源码

- [checkpoint.json](checkpoint.json)：实测值、依赖范围、继承身份与剩余义务。
- [candidate manifest](candidate-manifest.json) 与 [header binding](evidence/header-binding.json)：原 C14 完整类型的逐字保留。
- [source/object manifest](evidence/resolved-source-object-manifest.json) 与 [runtime manifest](evidence/resolved-runtime-object-manifest.json)：30 strong / 33 named 的有限绑定。
- [恢复回执](evidence/restore-acceptance.json) 与 [下载核对](evidence/download-verification.json)。
- [独立完整审计补正回执](evidence/audit-harness/correction-1.json) 与 [原六项审计记录冻结清单](evidence/audit-harness/attempt-0/preserved-original-files.json)。
- [精确 Lean 源码](../../source-only/20261208-f086-w-dyadic-numeric/src/ImbalancedChen/P5OriginalWDyadicNumericGates.lean)。

原始和补正后的全部 raw audit/proof 日志（含 `audit-complete.log`）只保留在已核验增量归档中；Git 文本只保存其 SHA、大小、回执和完整直接依赖列表。四份源码报告全部归档为 Git 文本，报告本身不增加 formal credit：

| 报告 | SHA-256 |
| --- | --- |
| [scope-review.md](evidence/scope-review.md) | `4325d5c05a62c4425f96a23e196d4402e894bf948d42c11914625f4d51837495` |
| [candidate-scope-review.md](evidence/candidate-scope-review.md) | `86537151e9e4ff83f591350af476e76b7e340f7ffda963b3efdcfbbdda944a16` |
| [dyadic-reuse-review.md](evidence/dyadic-reuse-review.md) | `ac5c734b312c5a1becda70e8e1f83efe4313617ce722ea28e29575a5ba3b7025` |
| [consumer-review.md](evidence/consumer-review.md) | `2c0a6987a01bffae4701bd143cf2fa1f5c55b9b6b91b2f89b12b00d2409946f4` |

## 闭合增量及下一缺口

必要祖先 **+1**；原冻结公式、F086、h1011、S1 根和新增有限覆盖均 **+0**。本轮不构造 `MediumAtom`，不证明 full `MediumAdmissible`，不新增 unit/coprime wrapper，不提供 `Fret` 到实际 discrepancy 的身份或 SW/signed Medium/PP/density 估计。

后续真实缺口仍为实际 alpha/beta/interval 与 complete-scale 字段、原 retained test 到 discrepancy 的关系、同族 auxiliary SW/full signed Medium/PP/density，以及 logarithmic chart 和原 crossing/order/rough-wall/selector/collision 等独立误差支付。不得把这些义务作为新增自由假设后记为已完成。

# A / F031：仅原 source ID10 的复用准入

日期：2026-12-08（Asia/Shanghai）。已核本地与远端父提交：
`3be03bbefd6ef7078d250ad3757e411ec1f7fece`，分支
`codex/p1a-line-a-20261130`，仓库 `UyNewNas/goldbach-formalization`。
本文件是编译前的准入记录，不是新证明的验收回执。

## 目标与原稿边界

活动阶段为 S1 `b=3/4`。F031 的同一实际基础成本
`U0 = 4/Theta + I1 + I3,c + I3,t` 服务 F037 的同一实际 rho 密度。
本轮只减少原 compact 分量当前固定 DFS 余项的一项。原 1106 公式、
S2 `b=0.74816865`、原核、积分域、排序、截点、真实系数与两独立误差不变。
没有 B/C 或 G19 的证明、缓存或任务变动。

原稿锚点沿用已经核对的不可变版本：
`UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`，
`paper/release-20261106/en/numerical-appendix.tex`，blob
`428e5fb4cd92b01b72119d795b8eeb01c67e3ccd`。
公式锁为 `short@3d34cbc3cd9982c6664e3666f6edf6299f45a458` 的
`docs/FORMULA_LOCK_1106.md`。

原二维分区数据来自提交 `0342e015d83ae2f2afbec67770dc90fa1a4e64d3` 的
`verification/p1a-line-a-20261130/evidence/F031Primitive2DCandidate20261206/F031-primitive-2d-candidate-and-pilot.tar.gz`。
archive SHA256 `326b227693acf00efb53efc71bc7d5ef2f1c99045c924b32e48634bce205d989`；
trial2 SHA256 `32ea962dc334a34f639bdcaeb3d8e2a74ca5099beb58eb340328ab62e7160edf`；
原树 SHA256 `4712b0c2ebb740bace93fff104cdce8a17cd54f7c2bdbd75ceed42fa5715da31`。
本轮几何审查从 Git 原字节重新核对来源，不修改这些输入。

## 实际消费者与唯一缺项

当前已接受根：
`ImbalancedChen.P4AOriginalCompactPrefix10Split.originalCompactThird_le_prefix10_add_fixed_dfs_drop10`。
前十项 ID 顺序为 `0,1,2,3,4,5,7,8,9,6`，合计上界
`408775553472567672 / 2^80`，仍有11298项实际积分。
既有几何已经覆盖原完整固定分区，本轮新增几何覆盖为0。

本轮唯一选定 ID 为 **10**，原 DFS 零基位置10。字面整数 Bounds 为
`[36034314240,45361397760,26707230720,36034314240] / 805306368000`。
对应同一实际叶使用

```lean
def row10 : Rect :=
  ⟨2291/51200,721/12800,849/25600,2291/51200,1/100,2291/51200⟩
```

原路径 `11306→11049→229→10→9→8→7→-11` 已给出该叶的全部 XY 字面边界；
本叶 raw path 与 literal 相同。其他祖先或兄弟的 raw rho 上界不能据此也视为字面相等。
新数值目标为原 `leafRegion row10` 上同一 `compactKernel` 的积分不超过
`15937485957185360 / 2^80`。精确余项拆分只使用
`fixedRows.drop 10 = [row10Bounds] ++ fixedRows.drop 11`。
若验收，prefix11 上界为 `424713039429753032 / 2^80`，仍保留11297项实际积分。

## 复用与成本选择

已经接受的供应者 `P2OriginalCompactPrimitive2DRow6D95.actual_d95_le`
给出实际归一化 gap 在19/2处的 `744169601899728 / 2^80` 上界。
row10 的旧参数门值为 `178199/18328`，高于19/2的余量为 `4083/18328`。
故只需新的实际原行实例化，**不新增点值定理，不重证 cell18，不建立新点表**。
同一 z 端点允许直接复用 `row6Inner_literal = 57786020156246884`；
同一 y 区间允许复用 `row6LogWidth_values`，只核证 row10 的新 x-log。

| 路线 | 尚未支付的工作 | 准入决定 |
|---|---|---|
| 原 ID10，复用已接受 D95 | 一个新 x-log/outer 数值实例、原行实际积分与 prefix11 接线、受影响模块验收和对象归档 | 选择；新覆盖仅[10] |
| 紧邻原 ref7 的[10,11]组 | 组门值仅41733/5768，小于19/2；不能使用此 D95 门控 | 本轮拒绝扩组，不计覆盖 |
| 旧 primitive / cross2048 / local512 | 原积分区间分别仍有154624或候选20480/5120；尚有精确缓存/查询/实际积分接线成本 | 沿用前轮成本与未验收边界，不启动批量作业 |

原 ID10 候选收费为 `37912197227604117 / 2^80`；本轮候选低
`21974711270418757 / 2^80`。在其他候选收费及原 G1–G4 条件账本均保持时，
条件全域分子变为 `144429607256612065918123`，条件裕量约 `4.595980531389504e-6`。
此试算只用于选择，不支付其余真实积分或 G 端点。

已定点读取并核对实际已接受 Outer/Soundness/FringeOuter/Leaf 对象和源。
现有 `actual_kernel_le_proxy`、`integral_boxWeight`、`boxMass_pos`、
`outer_rounding_sound` 和标准积分单调性可直接复用；既有具体 next3 的证明
没有任意 Rect 参数，不能冒称已证明 row10。使用一份具体 row10 消费证明，
不为后续未知行新增通用框架。整盒系数必须为 **4**，不使用对角半盒系数2。

## 验收计划与停止条件

只新增数值模块 `P2OriginalCompactPrimitive2DRow10D95`、消费者模块
`P4AOriginalCompactPrefix11Split` 及实际声明诊断模块 `Prefix11Acceptance`。
直接复用现有80个项目导入对象，逐项匹配上一轮指纹后置入隔离 overlay；
不重编不变的旧供应者，不重复扫描已查明的四成本缓存/Release 边界。

目标模块执行 pinned Lean strict 编译、独立 leanchecker、公理与实际 type/value DAG 审计；
单独从新 row10 数值根确认已接受 D95/logY/inner 供应者可达，避免只经旧 prefix10看见它们。
原全积分精确 prefix11 等式作为独立验收根。验收源码、日志、真实对象使用原缓存工具
归档，并在新目录恢复、检查实际导入与独立内核后，发布到同一授权分支。

原 `lean_cache.py` 复用提交 `aa43d92eeedb77234f4ab1a4be7aad9dab27341e`；
Lean4.33.0-rc1、mathlib/goldbach及控制文件沿用前轮固定版本，不升级依赖。
未通过 strict/kernel/DAG/恢复前，新覆盖一律为0；失败源码和回执单列保留。
同一根失败两次则重新分析，不无界堆尝试。若编译器/对象不可用，明确未验收。

下一 source ID11 的门值为 `41733/5768 < 19/2`。在ID10之后必须重新评估该真实缺项；
本轮不把 D95 模板复制到后续余域，不推断其余行已获数值控制。

## Terminal delta（编译前）

`S1 b=3/4 / F031→F037 | 原ID10实际积分及prefix11消费者 | 11298项余积分、四成本兼容对象、实际增益与独立误差/密度 | 已接受D95、同z/y算术、原分区与prefix10 | 候选待验收 | 当前新增0，验收目标仅[10] | 若验收余11297 | 原F/S1新闭合0/0，F031/F037 OPEN | ID11先重评门控与预算`

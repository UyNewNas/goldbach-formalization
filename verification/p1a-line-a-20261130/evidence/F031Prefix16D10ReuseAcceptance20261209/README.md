# A/F031：原 ID14 的 D10 复用与 prefix16 验收

日期：2026-12-09，Asia/Shanghai。

**原 ID14 的实际积分上界、原固定 DFS 的 prefix16 消费者均已通过严格编译、独立内核、实际声明依赖和公理审计。新增三个普通对象已打包，并在新目录完成实际导入及独立内核复验。F031/F037 仍 OPEN；原 F 与 S1 根新增闭合均为 0。**

本轮仅推进 S1 `b=3/4` 下 A/F031 的一个原始叶，继续服务同一实际物理上筛的 F037。冻结 1106 公式、S2 目标、积分域、核、排序、截点及两份独立误差均保持原样。

## 1. 版本与上轮成果

- 仓库：`UyNewNas/goldbach-formalization`。
- 授权工作分支：`codex/p1a-line-a-20261130`。
- 本轮开始及结束只读核验的远端 HEAD：`8148526b703b8caae6280911f9c9724b153d6d3d`。
- 已完整验收但尚未发布的 ID53/prefix15 增量，按原暂存字节保存为本地提交 `9121cff040974e39c743e53a8de71ca747f2fc18`。原工作树及其暂存内容没有修改。
- 本轮以该本地提交为源码父版本。ID53 是旧成果复用与待发布成果保全，不计作本轮新证明。
- 本目录自身的提交身份由 Git 历史记录，不预填自引用提交 SHA。

上轮来源：[prefix15 验收](../F031Prefix15D10ReuseAcceptance20261208/README.md)。

## 2. 本轮确切结论与进度

新数值声明：

```lean
ImbalancedChen.P2OriginalCompactPrimitive2DRow14D10.originalRow14_numeric :
  (∫ t in leafRegion row14, compactKernel t) ≤ q80 64502646895657528
```

直接消费者：

```lean
ImbalancedChen.P4AOriginalCompactPrefix16Split.
  originalCompactThird_le_prefix16_add_fixed_dfs_drop16
```

其结论为：

```lean
originalCompactThirdCorrection ≤ q80 2371039833412920970 +
  ((fixedRows.drop 16).map
    (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum
```

`q80 n = n / 2^80`。原完整积分的精确等式、take16 对应及 drop15 原拆分也作为独立根核验；所有未计入数值前缀的实际积分仍显式保留。

| 指标 | 本轮前已验收 | 本轮后已验收 |
|---|---:|---:|
| 固定 DFS 已有数值上界的原 ID 数 | 15 | 16 |
| 已消费的分组及单叶数值贡献 | 8 | 9 |
| 尚需数值界的实际余积分 | 11293 | 11292 |
| 前缀 Q80 分子 | 2306537186517263442 | 2371039833412920970 |
| 本轮唯一新增数值 ID | — | 14 |
| 新几何分区、gap 端点、log 值、inner/outer ceil 证书 | — | 0 |
| 新闭合原 F / S1 根 | — | 0 / 0 |

原 ID 顺序为 `[0,1,2,3,4,5,7,8,9,6,10,11,17,13,53,14]`。

## 3. 稿内来源、实际域及复用证明

冻结来源为 [数值附录](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/numerical-appendix.tex)，Git blob `428e5fb4cd92b01b72119d795b8eeb01c67e3ccd`。有理盒包围和完整边界贡献支撑本叶上界；F031 原式为 `U0 = 4/Theta + I1 + I3,c + I3,t`。

原 archive 提交为 `0342e015d83ae2f2afbec67770dc90fa1a4e64d3`。原 trial2 行：

```text
[45361397760,64015564800,17380147200,26707230720,"105362907237610131",2]
坐标分母：805306368000
DFS零基位置：15
原路径：11306→11049→229→228→20→14→13→-15
```

冻结 archive、trial2、producer、原分区树和实际字面分区均已绑定哈希；见 [ROW14_REUSE_SCREEN.json](ROW14_REUSE_SCREEN.json) 与可复现的 [screen_id14.py](screen_id14.py)。物理盒为：

```lean
row14 : Rect :=
  ⟨721/12800,407/5120,221/10240,849/25600,1/100,849/25600⟩
```

实际叶保持 `compactRegion ∩ box`。完整盒含 `z>y` 的点，因此仅将非负可积 majorant 扩大到完整盒；实际核系数保持 **4**。原行末尾的 **2** 是分段数。原 core/fringe 两段同用 basePlane，整叶 D10 已充分，不需新增切面或分段积分证明。

本轮直接复用：

- `OriginalThirdTailActualIdealSourceOnly.actual_d10_le`；
- `P2OriginalCompactPrimitive2DLeaf0TailArithmetic.tailInner_literal`、`tailLeaf_literal`、`logWidth_values`；
- `P2OriginalCompactPrimitive2DOuter.actual_kernel_le_proxy`、`outer_rounding_sound`；
- `OriginalThirdBoxMomentsSourceOnly.integral_boxWeight`、`boxMass_pos`；
- 原实际核可积性、`P2OriginalCompactPrimitive2DFringe.proxy_arguments`、`P2OriginalCompactPrimitive2DLeaf.leaf_eq_slab`。

固定侧条件经 Lean 重新核验：

| 条件 | 精确值 |
|---|---:|
| `A0 / C0` | `97/200` / `−11/8` |
| 原参数整盒下界 | `89989/6792 ≥ 10` |
| x 比值 | `2035/1442 ≤ 1617/1024` |
| y 比值 | `1698/1105 ≤ 1617/1024` |
| 倒数 z 宽之比 `W14/W0` | `539/283 < 2` |

令 `L0=log(1617/1024)`，旧 D10 的 Q80 分子 `G=1053377669279429`，旧内层整数 `I0=38630362268565331`，旧外层整数 `N0=16125661723914382`。保留真实核系数4后，已核结论使用：

```text
I14 ≤ 4 Lx14 Ly14 W14 G/2^80
    ≤ 8 L0² I0/2^80
    = 4 (2 L0² I0/2^80)
    ≤ 4 N0/2^80
    = 64502646895657528/2^80。
```

旧叶只提供标量证明，新数值根不依赖旧叶的实际积分上界或几何覆盖。项目已有供应者已充分，不新增 PaperLib 或稿外数学供应者。

## 4. 必要性与剩余成本选择

本轮准入前只比较三种同一原叶路线；详细记录保存在 [PRECHECK.md](PRECHECK.md)。

| 路线 | 本叶充分 Q80 分子 | 尚未支付的工作 |
|---|---:|---|
| 整叶 D10＋旧标量 | 64502646895657528 | 已选：固定侧条件、实际积分适配及原消费者接线 |
| 原 core/fringe 分别使用 D10 | 同一整数 | 额外 split、可积性和两段求和，当前预算无需增加这些工作 |
| 原 primitive 保存收费 | 105362907237610131 | 实际 reader/query/primitive 与保存整数的绑定尚缺，兼容恢复和验证成本未知 |

已有 D10、算术和导入对象直接复用，旧对象重建为0。没有启动全量网格或后续叶的批量任务。该选择仅用于 ID14，不声称全域最优。

替换后完整候选收费的条件余量约 `3.383126327089435e−6`，其精确分数见筛查文件。这仍依赖其他候选收费和原 G1–G4 条件输入，不能用于宣告实际余项、G 端点或 F037 验收。

## 5. 实际编译、内核和声明闭包

工具链：Lean `4.33.0-rc1`，提交 `62eed1db4d67327ec8120be05f1a1b0847d74561`；mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`；goldbach 依赖 `09b97db5764ade1246bfb77206baa1b124760958`。锁文件未升级。

验证工作目录：`/workspace/f031-row14-d10-20261209.y0k89nxb`。

实际执行命令：

```bash
python3 /workspace/f031-row14-d10-20261209.y0k89nxb/run_modules.py \
  ROW14_PREFIX16_ACCEPTANCE_1 \
  ImbalancedChen.P2OriginalCompactPrimitive2DRow14D10 \
  ImbalancedChen.P4AOriginalCompactPrefix16Split Prefix16Acceptance
```

任务 `e67e3b5cab224e399d32f3aad2f598da` 六阶段全部 exit0，无失败重试；每个阶段的完整命令、源码/对象 SHA、stdout、时间和 RSS 均在 [VALIDATION.json](VALIDATION.json) 与 raw/metrics 中。

| 模块 | strict 秒 | kernel 秒 |
|---|---:|---:|
| `P2OriginalCompactPrimitive2DRow14D10` | 14.161 | 12.418 |
| `P4AOriginalCompactPrefix16Split` | 3.094 | 9.176 |
| `Prefix16Acceptance` | 3.100 | 9.002 |
| 合计 | 20.355 | 30.596 |

合计50.951秒。该单次观测不用于外推剩余全域工期。

后处理任务 `0a42046ac4cd465a823c564c31f852d7` 成功。实际 type/value DAG 含1513个项目节点，完整上界根1490个，新数值根563个；新数值根的18项必需供应者全部可达。五个独立验收根仅依赖 `Classical.choice`、`Quot.sound`、`propext`。项目公理与禁止依赖为空。92个实际项目导入中90个旧对象精确匹配，三个新普通对象另行记录。

独立源码审查 [SOURCE_AUDIT.json](SOURCE_AUDIT.json) 的历史状态不回写；[SCOPE_VALIDATION_BINDING.json](SCOPE_VALIDATION_BINDING.json) 将它与实际六阶段、源码/对象、DAG、公理和导入证据绑定。

## 6. 对象归档、恢复与传输

使用既有缓存工具 `aa43d92eeedb77234f4ab1a4be7aad9dab27341e`，未重新开发缓存工具。

任务 `41473dd79b4442f3ab53ad269442d12f` 完成打包、恢复、实际导入、三个模块独立内核复验及导出，全部 exit0。新恢复目录为 `/workspace/f031-prefix16-restore-20261209.d7gnlqld`。恢复后的92个实际导入对象均核对一致。

| 资产 | 字节 | SHA256 |
|---|---:|---|
| `bundle/manifest.json` | 15003 | `b0b47f5a4b45be3501bf70044e0c243f50a2c216682ea5d8ea847636a43cec34` |
| `bundle/objects.tar.gz.part00000` | 593830 | `0f3aa3f7eaa8bb2bdc49d0668b333c99a01c33dee9fd21cad328813ea016b10f` |
| `bundle/SHA256SUMS` | 171 | `ac5f11d9f347f789494e5d9a61735072a7b4af8b72046d90df97ad9e09942e6a` |

归档47个文件、未压缩1344474字节，三个实际新增普通对象。它借用90个既有项目导入及既有包环境，`standalone_complete_environment=false`。完整独立环境恢复仍不是本次验收结论。

导出53个成员、875456字节，SHA256 `b1e7a3ae497ad5b3a6fa9fbfd56183587251e90abff739c407292dbdf3213d30`。传输任务 `7dc2796bc49144a58a5ac1f2baf61c04` 的整体与每成员字节/SHA均匹配。现成缓存工具在本地再次检查归档，得到 `ARCHIVE_VERIFIED`；本地字节检查与已完成的 Lean/kernel 验收分别记账。

关键证据：[CHECKPOINT.json](CHECKPOINT.json)、[ARCHIVE.json](ARCHIVE.json)、[TRANSPORT_VERIFICATION.json](TRANSPORT_VERIFICATION.json)、[LOCAL_BUNDLE_INSPECTION.json](LOCAL_BUNDLE_INSPECTION.json)。

## 7. 发布状态与下一精确义务

GitHub push 被自动审批拒绝：审查将证据、生成归档、日志与本地环境元数据的外发认定为缺少它认可的明确授权。拒绝后没有改用其他通道重试。远端在北京时间08:34只读复核仍是 `8148526…`。本轮所有代码与验收工作继续完成，发布状态记录在 [PUBLICATION_STATUS.json](PUBLICATION_STATUS.json)。

本地提交保留两份成果：上轮 ID53/prefix15 已验收字节和本轮 ID14/prefix16 新验收。**尚未推送，也尚未上传 GitHub Release。** 发布确认是剩余操作；对象包的本地/编译环境恢复通过与远端发布状态严格分开。

下一固定 DFS 原 ID 为 **54**，本轮仅登记身份，未筛查其域、参数门或收费。当前未解决义务包括11292项实际余积分的充分总界、四成本消费者的兼容对象/必要集成、所选实际 G 端点与完整误差/密度组装。历史四成本源码及验收保留，不把缓存缺失重算成新数学缺口。

## Terminal delta

`S1 b=3/4 / A→F037 | F031原ID14 | 原紧区积分prefix消费者 |
前：prefix15＋11293实际余积分 | 复用已验收D10、标量、积分与固定分区 |
本轮：唯一新ID14实际积分界与原消费者接线 | 15→16，新增几何0 |
后：prefix16＋11292实际余积分 | strict/kernel/DAG/axioms/增量恢复通过 |
原F闭合0、S1根闭合0、F031/F037 OPEN | 下一原ID54`。

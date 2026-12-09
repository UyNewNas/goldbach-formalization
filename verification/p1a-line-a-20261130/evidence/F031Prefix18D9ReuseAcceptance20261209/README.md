# A/F031：原 ID15 的 D9 复用与 prefix18 验收

日期：2026-12-09，Asia/Shanghai。

**原 ID15 的实际积分上界与固定 DFS 的 prefix18 消费者已通过 strict 编译、独立内核、实际声明依赖和公理审计。三个新增普通对象已归档，并在新目录完成实际导入及独立内核复验。F031、F037 保持 OPEN；原 F / S1 根新增闭合均为 0。**

## 1. 范围、父版本与本轮进度

本轮仅推进 S1 `b=3/4` 下 A/F031 的下一原始叶 **ID15**。冻结 1106 公式、原区域、核系数、排序、截点、两份独立误差及 S2 目标保持原样，B/C/G19 未修改。

仓库为 `UyNewNas/goldbach-formalization`，分支为 `codex/p1a-line-a-20261130`。源码父版本为本地已验收的 `c715653090fce5fc2d3caa6ef6f782e977aad35f`，对应 [prefix17](../F031Prefix17D10ReuseAcceptance20261209/README.md)。本轮只读查询远端仍为 `8148526b703b8caae6280911f9c9724b153d6d3d`；前述本地父版本尚未发布。本目录自身提交身份由 Git 历史记录。

| 指标 | 本轮前 | 本轮后 |
|---|---:|---:|
| 已有数值上界的固定 DFS 原 ID 数 | 17 | 18 |
| 已消费的分组及单叶贡献 | 10 | 11 |
| 尚需数值界的实际余积分 | 11291 | 11290 |
| 前缀 Q80 分子 | 2435542480308578498 | 2725804391339037374 |
| 本轮唯一新增数值 ID | — | 15 |
| 新几何分区、gap 端点、log 值、inner/outer ceil 证书 | — | 0 |
| 新闭合原 F / S1 根 | — | 0 / 0 |

顺序保留为 `[0,1,2,3,4,5,7,8,9,6,10,11,17,13,53,14,54,15]`，先前成果没有重复计数。

## 2. 已验收的数值声明和真实消费者

[P2OriginalCompactPrimitive2DRow15D9.lean](P2OriginalCompactPrimitive2DRow15D9.lean) 提供：

```lean
originalRow15_numeric :
  (∫ t in leafRegion row15, compactKernel t) ≤ q80 290261911030458876
```

[P4AOriginalCompactPrefix18Split.lean](P4AOriginalCompactPrefix18Split.lean) 提供：

```lean
originalCompactThird_le_prefix18_add_fixed_dfs_drop18 :
  originalCompactThirdCorrection ≤ q80 2725804391339037374 +
    ((fixedRows.drop 18).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum
```

`q80 n = n / 2^80`。原完整积分的独立精确等式、`take18` 对应、单项切片和
`fixedRows.drop 17 = [row15Bounds] ++ fixedRows.drop 18` 均完整保留。prefix17 与 ID15 各消费一次，11290 项真实余积分仍显式存在。

## 3. 稿内来源、参数变化和实际证明

沿用已核的冻结[数值附录](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/numerical-appendix.tex)，blob `428e5fb4cd92b01b72119d795b8eeb01c67e3ccd`。原 F031 仍为 `U0 = 4/Theta + I1 + I3,c + I3,t`。此前有效的原稿、全域成本和恢复边界审查继续沿用，仅重新核对本叶变化事实。

原 archive 提交为 `0342e015d83ae2f2afbec67770dc90fa1a4e64d3`。固定来源为：

```text
原行：[45361397760,64015564800,26707230720,36034314240,"56046305366463061",2]
共同坐标分母：805306368000
DFS零基位置：17
路径：11306→11049→229→228→20→19→15→-16
固定字面位置：tailRows_229[16]
```

raw 与 normalized XY 完全相同：

```lean
row15 : Rect :=
  ⟨721/12800,407/5120,849/25600,2291/51200,1/100,2291/51200⟩
```

原实际域保持 `compactRegion ∩ Icc (lower row15) (upperPoint row15)`。完整盒含 `z>y` 的点，只有非负可积 majorant 扩大到完整盒；真实 C/order/cube/cutoffs 保留。实际核系数为 **4**，原行末尾的2是原分段数。

| 固定侧条件 | 精确值 |
|---|---:|
| `A0 / C0` | `24239/51200` / `−11/8` |
| 整盒 old 参数门 | `168711/18328 ≥ 9` |
| 门减9.5 / 门减10 | `−5405/18328` / `−14569/18328` |
| x 比值 | `2035/1442 ≤ 1617/1024` |
| y 比值 | `2291/1698 ≤ 1617/1024` |
| 物理倒数 z 宽 | `W15 = 177900/2291` |
| `W15/W0` | `4851/2291 > 2` |

整叶 D10、D95 门和前轮两倍宽度条件都不适用。本轮因此消费已验收的现成声明：

```lean
ImbalancedChen.P2OriginalCompactPrimitive2DRow11D7D9.actual_d9_le :
  actualSieveGap (9 : ℝ) / (2 * Real.exp Real.eulerMascheroniConstant) ≤
    q80 4341968680965807
```

令 `G9=4341968680965807`、`I0=38630362268565331`、`N0=16125661723914382`、`L0=log(1617/1024)`。新固定有理数比较在 Lean 中由 `norm_num` 证明：

```text
W15*G9 ≤ 9*I0
9*I0 − W15*G9 = 24083211271731494589/2291 > 0。
```

这不是新 inner-ceiling 证书。结合真实核比较、积分可积性、`integral_boxWeight`、`outer_rounding_sound`、`tailLeaf_literal` 与 `logWidth_values`，得到已核链：

```text
I15 ≤ 4 Lx15 Ly15 W15 G9/2^80
    ≤ 36 L0² I0/2^80
    = 18 (2 L0² I0/2^80)
    ≤ 18 N0/2^80
    = 290261911030458876/2^80。
```

没有强制消费旧 `tailInner_literal` 或 `actual_d10_le`，也没有借用旧实际叶数值上界充当本叶覆盖。D9 供应者源码和接受对象 SHA 已绑定；来源和比较细节见 [ROW15_REUSE_SCREEN.json](ROW15_REUSE_SCREEN.json)、[screen_id15.py](screen_id15.py)、[PRECHECK.md](PRECHECK.md)。

## 4. 三条同域路线与条件预算

| 路线 | 充分 Q80 分子 | 新增实现负担 |
|---|---:|---|
| 整叶 D9＋旧 outer 标量 | 290261911030458876 | 已选并验收：固定门、log、带权宽度比较及真实消费者 |
| 原 core D95 / fringe D9 | 80628308619571910 | 增加原 zcore 的实际 split、两项估计和聚合接线 |
| 原 primitive 保存候选 | 56046305366463061 | reader/query/primitive 对保存整数的实际绑定、兼容恢复和验收仍未付 |

整叶方案满足当前条件预算且新增接线较少；两段方案收费更小，但要增加真实分段证明。本轮选择仅针对 ID15，不声称全余域最优或将单次计时外推为总工期。没有启动后续叶批量或新数值表。

本次相对原候选收费增加 `234215605663995815`，新条件 whole 分子为 `144431295236735014372135`。选定替换后条件余量为：

```text
472250435020600551769084564226927989481219 /
147591355096220122794678061909935321513984000000
≈ 3.1997160993116667e−6。
```

其余候选收费和 G1–G4 仍是条件输入。这个余量没有替代实际余积分，也没有计作实际 G 端点或 F037 验收。

## 5. 实际 strict、内核和依赖闭包

工具链固定为 Lean `4.33.0-rc1` / `62eed1db4d67327ec8120be05f1a1b0847d74561`，mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`，goldbach `09b97db5764ade1246bfb77206baa1b124760958`。

任务 `db66605e4aed491aac7e06039e41d2d6` 实际执行：

```bash
python3 /workspace/f031-row15-d9-20261209.abgq2iw4/run_modules.py \
  ROW15_PREFIX18_ACCEPTANCE_1 \
  ImbalancedChen.P2OriginalCompactPrimitive2DRow15D9 \
  ImbalancedChen.P4AOriginalCompactPrefix18Split Prefix18Acceptance
```

每份源码分别经过 `warningAsError=true` strict 编译和 `leanchecker -v` 独立内核检查。

| 模块 | strict 秒 | kernel 秒 |
|---|---:|---:|
| `P2OriginalCompactPrimitive2DRow15D9` | 12.726 | 14.138 |
| `P4AOriginalCompactPrefix18Split` | 2.800 | 9.500 |
| `Prefix18Acceptance` | 3.009 | 9.377 |
| 合计 | 18.535 | 33.015 |

六阶段首次全部 exit0，合计 **51.550 秒**。完整命令、源/对象 SHA、stdout 和 RSS 见 [VALIDATION.json](VALIDATION.json)、原始验收记录及 metrics。

实际 type/value DAG：项目节点 **1557**，最终上界根闭包 **1528**，新数值根闭包 **560**。新数值根的 **17** 项必需供应者全部可达。五个独立验收根仅依赖 `Classical.choice`、`Quot.sound`、`propext`；项目公理和禁止依赖为空。旧实际叶数值根未进入新数值闭包。

实际项目导入为96个：94个旧对象哈希全部匹配，加上两份新证明模块。另有一份验收模块；三个新增普通对象在 [NEW_OBJECT_IDENTITIES.json](NEW_OBJECT_IDENTITIES.json) 中记录。独立源码审查 [SOURCE_AUDIT.json](SOURCE_AUDIT.json) 保留原有 pending 历史状态，由 [SCOPE_VALIDATION_BINDING.json](SCOPE_VALIDATION_BINDING.json) 绑定实际源码/对象及最终验收。

## 6. 对象归档、恢复和传输

沿用缓存工具提交 `aa43d92eeedb77234f4ab1a4be7aad9dab27341e`。任务 `66171556db174172ae69ad53946baace` 完成实际依赖审计、范围绑定、归档、恢复、导入、三个内核复验和导出，exit0。

恢复目录为 `/workspace/f031-prefix18-restore-20261209.2fzrpzfd`。五个恢复/import/kernel 阶段全部 exit0；三个新普通对象和96个实际项目导入对象均核对一致。

| 资产 | 字节 | SHA256 |
|---|---:|---|
| `bundle/manifest.json` | 15118 | `682b97415804d29dc879af32d60494a8e4e5651e7e3475b5502ba560d7a6614e` |
| `bundle/objects.tar.gz.part00000` | 598078 | `5fd79de3d0d14cf94943a42b68d02ca7ed6399c7ffd67d18f9eef1c2c6ab8a79` |
| `bundle/SHA256SUMS` | 171 | `480a0eff7ace980501d085046dd3d1ed31c60dd47b20f4963cdb79424d64095c` |

归档47个文件、未压缩1342194字节，借用94个既有项目对象及既有包环境。`standalone_complete_environment=false`，不声称完整独立环境恢复。

导出53个成员、904061字节，SHA256 `e46fff39ccf3b7e5c18e021b3c8cf574ce2d252c64a0aa140bed03ed0950e5c4`。传输任务 `12c4e519b36b4638a42723e539435a22` 的整体及每成员字节/SHA均匹配；现成工具本地检查得到 `ARCHIVE_VERIFIED`。字节检查与 Lean/kernel 数学验收分别记录。

证据：[CHECKPOINT.json](CHECKPOINT.json)、[ARCHIVE.json](ARCHIVE.json)、[TRANSPORT_VERIFICATION.json](TRANSPORT_VERIFICATION.json)、[LOCAL_BUNDLE_INSPECTION.json](LOCAL_BUNDLE_INSPECTION.json)。

## 7. 发布与下一精确义务

此前 GitHub push 被自动审批拒绝，理由是证据、生成归档、日志及环境元数据的外发缺少该审查认可的明确授权。本轮没有重试 push、替代发布或 Release 上传；四份 checkpoint 保存在本地提交链中，详见 [PUBLICATION_STATUS.json](PUBLICATION_STATUS.json)。发布状态与上述数学验收、增量恢复分别记录。

下一原始 ID 为 **16**，DFS零基18；本轮只登记身份，未筛查其域、参数门或收费。剩余终端义务为11290项实际余积分的充分总界、四成本消费者兼容对象及必要集成、所选实际 G 端点、两份独立误差和密度组装。旧四成本源码及历史验收继续保留。

## Terminal delta

`S1 b=3/4 / A→F037 | F031 原 ID15 |
前：prefix17＋11291实际余积分 |
复用：实际D9、旧outer标量、积分及固定分区 |
新增：ID15实际积分上界与prefix18消费者 |
后：prefix18＋11290实际余积分 |
strict/kernel/DAG/axioms/增量恢复通过 |
原F闭合0、S1根闭合0；F031/F037 OPEN |
下一原ID16，仅身份交接。`

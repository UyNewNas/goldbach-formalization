# A/F031：原 ID54 的 D10 复用与 prefix17 验收

日期：2026-12-09，Asia/Shanghai。

**原 ID54 的实际积分上界和固定 DFS 的 prefix17 消费者已通过 strict 编译、独立内核、实际声明依赖及公理审计。三个新增普通对象已归档，并在新目录完成实际导入和独立内核复验。F031、F037 保持 OPEN；本轮新增原 F / S1 根闭合为 0 / 0。**

## 1. 本轮范围与父版本

本轮仅推进 S1 `b=3/4` 下 A/F031 的下一原叶 **ID54**。冻结 1106 公式、实际积分域、核系数、排序、截点、两份独立误差和 S2 目标保持不变；B、C、G19 未修改。

- 仓库及分支：`UyNewNas/goldbach-formalization`，`codex/p1a-line-a-20261130`。
- 本轮源码父版本：`57858467c4681064c45f5611b1e9b3cc9178e85c`，即已验收的 [prefix16](../F031Prefix16D10ReuseAcceptance20261209/README.md)。
- 前两份本地成果为 ID53/prefix15 的 `9121cff040974e39c743e53a8de71ca747f2fc18` 和 ID14/prefix16 的上述父版本。它们没有重复计入本轮新增证明。
- 本轮开始只读核验的远端 HEAD 仍为 `8148526b703b8caae6280911f9c9724b153d6d3d`。父版本尚未发布。本目录自身提交身份由 Git 历史记录。

## 2. 已验收的数学结论

数值供应者：[P2OriginalCompactPrimitive2DRow54D10.lean](P2OriginalCompactPrimitive2DRow54D10.lean)。

```lean
originalRow54_numeric :
  (∫ t in leafRegion row54, compactKernel t) ≤ q80 64502646895657528
```

直接消费者：[P4AOriginalCompactPrefix17Split.lean](P4AOriginalCompactPrefix17Split.lean)。

```lean
originalCompactThird_le_prefix17_add_fixed_dfs_drop17 :
  originalCompactThirdCorrection ≤ q80 2435542480308578498 +
    ((fixedRows.drop 17).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum
```

这里 `q80 n = n / 2^80`。完整原积分的独立精确等式、`take17` 对应、原 `drop16` 拆分和单项切片等式一并保留。旧 prefix16 与新增 ID54 各消费一次；11,291 项实际余积分仍显式存在。

| 指标 | 本轮前 | 本轮后 |
|---|---:|---:|
| 已有数值上界的原固定 DFS ID 数 | 16 | 17 |
| 已消费的分组及单叶数值贡献 | 9 | 10 |
| 尚需数值界的实际余积分 | 11292 | 11291 |
| 前缀 Q80 分子 | 2371039833412920970 | 2435542480308578498 |
| 本轮唯一新增数值 ID | — | 54 |
| 新几何分区、gap 端点、log 值、inner/outer ceil 证书 | — | 0 |
| 新闭合原 F / S1 根 | — | 0 / 0 |

原 ID 顺序为 `[0,1,2,3,4,5,7,8,9,6,10,11,17,13,53,14,54]`。上述前缀之和在 Lean 中按精确整数核对。

## 3. 原始来源与证明边界

沿用已核的冻结[数值附录](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/numerical-appendix.tex)，blob `428e5fb4cd92b01b72119d795b8eeb01c67e3ccd`。原 F031 仍为 `U0 = 4/Theta + I1 + I3,c + I3,t`。

原 archive 位于提交 `0342e015d83ae2f2afbec67770dc90fa1a4e64d3`。原 trial2 行及固定 DFS 身份为：

```text
[64015564800,82669731840,17380147200,26707230720,"76988892617709237",2]
坐标分母：805306368000
DFS零基位置：16
路径：11306→11049→229→228→20→14→13→-55
固定字面行：tailRows_229[15]
```

raw 路径边界与 normalized literal 完全一致。物理盒为：

```lean
row54 : Rect :=
  ⟨407/5120,657/6400,221/10240,849/25600,1/100,849/25600⟩
```

来源、原树、producer、固定字面表和先前验收证据的 SHA 在 [ROW54_REUSE_SCREEN.json](ROW54_REUSE_SCREEN.json) 中；[screen_id54.py](screen_id54.py) 给出可复现的精确 Fraction 筛查。[PRECHECK.md](PRECHECK.md) 保留准入时的条件预算与路线比较。

实际叶保持 `compactRegion ∩ box`，仍含原 C、排序、cube 与截点约束。完整盒有 `z>y` 的点，因此证明只把非负可积 majorant 扩展到整盒。实际核系数始终为 **4**；原行末尾的 **2** 是原分段数。原 core/fringe 使用同一 basePlane，整叶 D10 已充分。

本叶在 Lean 中重新实例化的侧条件为：

| 条件 | 精确值 |
|---|---:|
| `A0 / C0` | `11823/25600` / `−11/8` |
| old 参数的整盒下界 | `28415/2264 ≥ 10` |
| x 比值 | `2628/2035 ≤ 1617/1024` |
| y 比值 | `1698/1105 ≤ 1617/1024` |
| 倒数 z 宽之比 `W54/W0` | `539/283 < 2` |

复用现有 `actual_d10_le`、`tailInner_literal`、`tailLeaf_literal`、`logWidth_values`、`outer_rounding_sound`、`integral_boxWeight`、实际核可积性及 cap/proxy 供应者。令 `L0=log(1617/1024)`、`G=1053377669279429`、`I0=38630362268565331`、`N0=16125661723914382`，已核证明为：

```text
I54 ≤ 4 Lx54 Ly54 W54 G/2^80
    ≤ 8 L0² I0/2^80
    = 4 (2 L0² I0/2^80)
    ≤ 4 N0/2^80
    = 64502646895657528/2^80。
```

旧 leaf0 提供标量证明；新数值根不依赖旧叶实际积分的数值上界来提供 ID54 覆盖。未新增稿外数学输入。

## 4. 有界路线选择与条件预算

本轮只比较三条同一 ID54 路线：

| 路线 | 充分 Q80 分子 | 决定及尚需工作 |
|---|---:|---|
| 整叶 D10＋旧标量 | 64502646895657528 | 选定；固定侧条件与实际消费者适配已经验收 |
| 原 core/fringe 分别 D10 | 同一整数 | 需额外 split、可积性与求和接线，本轮预算无需增加 |
| 原 primitive 保存收费 | 76988892617709237 | reader/query/primitive 对保存整数的实际绑定仍未付，兼容恢复及验收成本未知 |

旧对象重建为 0，没有启动新网格或后续叶批量。以上选择仅针对 ID54 的新增实现负担，不声称全余域最优或由单叶计时推出总工期。

本轮相对原候选收费的变化为 `−12486245722051709`。替换后的完整候选收费分子为 `144431061021129350376320`，条件余量约为 `3.3934547074742892e−6`。精确分数见筛查文件。这个余量仍依赖其他候选收费和原 G1–G4 输入，不能用于宣告实际余项或实际 G 端点已验收。

## 5. 实际编译、独立内核与依赖审计

工具链固定为 Lean `4.33.0-rc1` / `62eed1db4d67327ec8120be05f1a1b0847d74561`；mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`；goldbach `09b97db5764ade1246bfb77206baa1b124760958`。

工作目录：`/workspace/f031-row54-d10-20261209.6p3ztwuj`。实际任务 `0ea12d588990401789a6bcc39678a669`：

```bash
python3 /workspace/f031-row54-d10-20261209.6p3ztwuj/run_modules.py \
  ROW54_PREFIX17_ACCEPTANCE_1 \
  ImbalancedChen.P2OriginalCompactPrimitive2DRow54D10 \
  ImbalancedChen.P4AOriginalCompactPrefix17Split Prefix17Acceptance
```

每份源码分别使用 `warningAsError=true` 的 strict 编译和 `leanchecker -v` 独立内核验证。完整命令、源码/对象 SHA、输出和 RSS 在 [VALIDATION.json](VALIDATION.json)、原始六阶段回执和 metrics 中。

| 模块 | strict 秒 | kernel 秒 |
|---|---:|---:|
| `P2OriginalCompactPrimitive2DRow54D10` | 9.266 | 10.076 |
| `P4AOriginalCompactPrefix17Split` | 3.478 | 10.209 |
| `Prefix17Acceptance` | 3.301 | 9.325 |
| 合计 | 16.045 | 29.610 |

六阶段首次全部 exit 0，合计 **45.655 秒**。实际 type/value DAG 含 **1535** 个项目节点，上界根闭包 **1509** 个，新数值根闭包 **563** 个。新数值根的 **18** 项必需供应者全部可达；五个独立验收根仅使用 `Classical.choice`、`Quot.sound`、`propext`。项目公理和禁止依赖为空，旧实际叶数值根未进入新数值证明闭包。

实际导入共94个项目对象，其中92个旧对象均精确匹配既有 pin；本轮三个新普通对象在 [NEW_OBJECT_IDENTITIES.json](NEW_OBJECT_IDENTITIES.json) 中另记。独立源码审查 [SOURCE_AUDIT.json](SOURCE_AUDIT.json) 保留其原有“等待编译”历史状态；[SCOPE_VALIDATION_BINDING.json](SCOPE_VALIDATION_BINDING.json) 将它与最终源码/对象、六阶段、DAG、公理及导入身份绑定。

## 6. 增量归档与恢复

沿用缓存工具提交 `aa43d92eeedb77234f4ab1a4be7aad9dab27341e`。任务 `6fe60fb5e2e5478b88b04023cf14971d` 完成最终绑定、归档、恢复、实际导入、三个独立内核复验及导出，exit 0。

新恢复目录为 `/workspace/f031-prefix17-restore-20261209.rknkr2u4`。五个恢复/import/kernel 阶段全部 exit 0，三个新增普通对象及94个实际导入对象均核对一致。

| 资产 | 字节 | SHA256 |
|---|---:|---|
| `bundle/manifest.json` | 15064 | `625fc885be082a600c542844bfce3466d3258425037f5a549d607aee272fd4b4` |
| `bundle/objects.tar.gz.part00000` | 602062 | `01d6374b50cb9fa173124a61815d7eb2fd3941ef27f4d33c0ee19121a271b79c` |
| `bundle/SHA256SUMS` | 171 | `a9d95555beace29e203e416d45f689515308032826cdff122ae7d7491f223d63` |

归档47个文件、未压缩1362704字节。恢复借用了92个既有项目对象及已有包环境，`standalone_complete_environment=false`；这不是完整独立环境恢复。

导出53个成员、891979字节，SHA256 `d0d353f1e2ad8cd92beb7c355133a9db21f6fd251bbc1108d50aedfd6c212ae3`。传输任务 `ff0f67fb78e147ffa8944210371da5e1` 的整体及每成员字节/SHA均匹配；现成缓存工具的本地检查得到 `ARCHIVE_VERIFIED`。字节检查与 Lean/kernel 数学验收分别记账。

证据：[CHECKPOINT.json](CHECKPOINT.json)、[ARCHIVE.json](ARCHIVE.json)、[TRANSPORT_VERIFICATION.json](TRANSPORT_VERIFICATION.json)、[LOCAL_BUNDLE_INSPECTION.json](LOCAL_BUNDLE_INSPECTION.json)。

## 7. 发布状态与下一原始义务

上一轮的 GitHub push 被自动审批拒绝，理由是外发证据、生成归档、日志与本地环境元数据缺少该审查认可的明确授权。当前请求继续推进主线 A，但没有明确确认那项发布。本轮没有重试 push，也没有通过其他通道发布；详见 [PUBLICATION_STATUS.json](PUBLICATION_STATUS.json)。

三份 checkpoint 均保留在本地 Git 提交链中，GitHub push 和 Release 上传尚未完成。发布阻断不改变上述实际数学验收和恢复结论。

下一固定 DFS 原 ID 为 **15**，零基位置17；本轮只登记身份，未筛查其域、参数门或收费。余下开放义务为11291项实际余积分的充分总界、四成本消费者的兼容对象/必要集成、所选实际 G 端点，以及完整误差和密度组装。已有四成本源码与历史验收继续保留。

## Terminal delta

`S1 b=3/4 / A→F037 | F031 原 ID54 |
前：prefix16＋11292 实际余积分 |
复用既有 D10、标量、积分和固定分区 |
新增：仅 ID54 实际积分上界及 prefix17 消费者 |
后：prefix17＋11291 实际余积分 |
strict/kernel/DAG/axioms/增量恢复通过 |
原 F 闭合0、S1根闭合0；F031/F037 OPEN |
下一原 ID15，仅身份交接。`

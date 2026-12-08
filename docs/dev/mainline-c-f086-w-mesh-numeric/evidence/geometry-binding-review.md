# C14 三个几何供应者的有界来源核对

日期：2026-12-08。范围仅限主执行指定的三个模块：

- `ImbalancedChen.P5PresievedRoughGateMeshReserve`
- `ImbalancedChen.P5OriginalPresievedOuterAtomArithmetic`
- `ImbalancedChen.P5OriginalWWholeAtomGeometry`

主执行拟合并的新增模块为 `P5OriginalWMeshNumericGates`，其中原 geometry proof 的必要事实将供同一 mesh 的原四项数值条件使用。此报告检查既有本地 C5/C6/C7 receipts、已下载 archive 内容和指定源码；没有远端命令、编译、Git 或全 DAG 找源。

## 1. 结论及当前证据层级

三个模块均在历史已验收 geometry checkpoint 中有精确 source SHA-256、Git blob、olean SHA-256、ilean SHA-256，并记录 strict/kernel PASS。

`P5OriginalWWholeAtomGeometry` 的精确 accepted source 已在本地，能直接重算 source hash 与 blob；C6 还记录了其在刷新后 LogPrime 环境中的独立 kernel PASS。

`P5PresievedRoughGateMeshReserve` 有 C5 已冻结 accepted source 的明确远端路径和 resolver 对象测量 receipt，但本地只有不匹配的旧源码版本。本轮不得把它们当作 accepted source。主执行可复用已有精确 receipt，然后在同一新 resolver 上重测相应源/对象 hash。

`P5OriginalPresievedOuterAtomArithmetic` 的历史 checkpoint 足以锁定源/对象身份；本地没有找到该精确 source 或对象。主执行需要从给定历史 archive 或精确 Git blob 取回源字节，并重测实际解析对象，才能在本轮 manifest 中写入当前绑定已匹配。

这是三个指定对象的有限绑定，不声称完整 production DAG 已完成 source provenance。

## 2. 共同历史证据

本地文件：

`work8/c6/downloaded/objects/round/evidence/geometry-donor/geometry-accepted-checkpoint.json`

- bytes：4780。
- SHA-256：`af69e4c86ab6a3781a201081c9c41a05b608b27f8a9d66b3f6be0d891a3c7377`。
- 状态：`ISOLATED_STRICT_AND_KERNEL_PASS_RESTORE_PASS_NOT_PRODUCTION_ROOT_ACCEPTED`。
- toolchain：Lean `4.33.0-rc1`，commit `62eed1db4d67327ec8120be05f1a1b0847d74561`。
- geometry compile task：`359cc0a090184cc8876f40617651d86c`，exit 0，strict/kernel PASS。
- geometry axioms：`propext`, `Classical.choice`, `Quot.sound`。
- 三个 recovered modules 中的前两个即本轮 RoughGate 与 Arithmetic，均分别记录 strict/kernel PASS。

共同历史 archive：

```text
/workspace/c-f086-w-geometry-20261207/f086-w16-halfopen-geometry-20261207.tar.gz
```

- bytes：610338。
- SHA-256：`d4d01580df3315829fddbb31b7096a9d285c4af2218656c8dbbd7b5bdad677fd`。
- manifest check：PASS；任务 `319190e97fde490592bb6e48fea979dc`。
- restore：PASS；任务 `ee57b4b3095d45aa824162d80c6828d2`。
- restore directory：`/workspace/c-f086-w16-geometry-restore-20261207.Lkz6r1`。
- 仍需要 prior donor objects；不是完整独立环境。Release 当时未发布。

本 agent 没有在当前远端重新打开 archive，因此不能陈述该 tar 的当前 hash 或各 member 路径已重测。主执行应先检查当前实际 archive hash，再按三个指定模块的 exact source hash 寻找/验证 member，避免臆测路径后接受未经验证文本。

## 3. P5PresievedRoughGateMeshReserve

### 已锁定身份

| 字段 | 精确值 |
| --- | --- |
| source SHA-256 | `a448d8bc7c28b875da608422153a79fbf1d2141a25d1f6b9ca0f2af7005a5c8c` |
| accepted compiled Git blob | `ab46c2d075797d6ff73dc0b7c5294ef17d38fc29` |
| source commit | `80b2c89fd8a3538549a924bafa478707596a53b3` |
| original unrepaired blob | `27f9ca802734e169b58d114f66f13226242424f2` |
| olean SHA-256 | `b1d85829457f82a85e9b001d05936839a043cec030205f839f46d82766d2a631` |
| olean bytes | 397704 |
| ilean SHA-256 | `0605b23d008a216b37953576ac879604599a5a689062e7f38f843b46291327b2` |

已有的 accepted source 路径由 C5 receipt 明确记录：

```text
/workspace/c-f086-w-physical-family-20261207/evidence/mesh-donors/rough-gate/P5PresievedRoughGateMeshReserve.accepted.lean
```

当时 resolver：

```text
/workspace/c-f086-w-physical-family-20261207/lib/ImbalancedChen/P5PresievedRoughGateMeshReserve.olean
```

当时真实 object 路径：

```text
/workspace/c-f086-w-geometry-20261207/lib/ImbalancedChen/P5PresievedRoughGateMeshReserve.olean
```

该完整条目在：

`work8/c7/downloaded/objects/round/evidence/binding-receipts/c5-log-prime-bindings.json`

- bytes：3834；SHA-256：`577ac9a66bcfe16eed354e50963ce5538e01273001f89e3e8434c7bcd41c17fe`。
- `reused: true`，`recompiled_existing: false`，`current_resolver_hash_matched: true`。
- binding basis 明确说明：accepted geometry checkpoint source/object；当时 C HEAD source 不同；刷新 LogPrime 后对该 Gate 的 kernel check 已通过。

同一条目也出现在：

`recovery8/c7_binding/raw/docs/dev/mainline-c-f086-w-physical-family/checkpoint.json`

该 checkpoint SHA-256 为 `7de8be26f3f4ca4d88d238a4501cc61d4c0bf87f420a039f991d829148d72ebd`。

### 不可用于绑定的两个本地 source

| 本地文件 | bytes | SHA-256 | Git blob |
| --- | --- | --- | --- |
| `recovery7/repo/ImbalancedChen/P5PresievedRoughGateMeshReserve.lean` | 5962 | `9d9fb1c39785a7139e6416a1455bfe024070588bee88502259de52b147232d77` | `27f9ca802734e169b58d114f66f13226242424f2` |
| `recovery7/research_scope/P5PresievedRoughGateMeshReserve.lean` | 5963 | `eb9978f4225c12e4f7dc0c4ffbdbe1e1c61226542fa915a2945b71ebdbeec988` | `86e1dd92058b56fe041b9f9367125f2bdb4fd10f` |

两者都不等于 accepted source SHA。历史 checkpoint 说明 accepted 版本做了 `ContinuousLinearMap.proj` 类型显式化、旧 simp 参数及 `Not`/`zero_apply` 兼容性调整，theorem statements 不变。本轮不能根据 statement 相同而把旧 source 绑定到 accepted olean。

## 4. P5OriginalPresievedOuterAtomArithmetic

### 已锁定身份

| 字段 | 精确值 |
| --- | --- |
| source SHA-256 | `4a34cb54250891f31495bc5d206500ee580c7c2e68d0d78ce43e8afe32114c70` |
| accepted compiled Git blob | `03def1ab1a37484194e651e3a6e29fcb20cfcfab` |
| olean SHA-256 | `53bf09a918314395c097ed1bc0e19b181b5c33831e21dcc0972804958916a7e7` |
| ilean SHA-256 | `d86f09f5853e8a07ada5f53f8fc10a0ed57176d56a59fd4d4c3f1e549e0d3cc6` |
| historical strict/kernel | PASS / PASS |

这条 binding 位于上述 `geometry-accepted-checkpoint.json` 的 `objects` 数组；`work11/reuse-sources/20261207-f086-w16-halfopen-geometry-checkpoint.json` 也保留该条。

本地有界搜索没有找到该模块源码、olean、ilean 或单独 resolver receipt。该条没有记录自己的 source commit、bytes 或实际 resolved path；不能将 geometry 主模块的 source commit 自动赋给它。

最小补证方法是主执行从共同历史 archive 取出本模块并验证上表 hashes，或读取精确 Git blob `03def1ab1a37484194e651e3a6e29fcb20cfcfab` 得到 source，再核对当前 resolver 实际找到的 olean。不能用当前 root 的同名文本而不比对历史 hash。

合理的远端候选位置是 geometry isolated root 的 `src/ImbalancedChen/` 与 `lib/ImbalancedChen/`；**本地证据未明确记录 Arithmetic 这两个具体完整路径，需主执行实际定位后填写**，不要把路径猜测写成已观察事实。

## 5. P5OriginalWWholeAtomGeometry

### 已锁定身份

| 字段 | 精确值 |
| --- | --- |
| source SHA-256 | `eb7c92ec444a9dbfae5074cbc0f6155c59cd97fe6ae55d56c9279492e0dc62cb` |
| source Git blob | `182755402c53c100fe6f74c0d4177f6496dd2f3e` |
| source bytes | 10771 |
| source commit | `b70ad0e3e5fef4743a3bc0027d9c3ee4d4ebffd7` |
| olean SHA-256 | `538a781d608444c7749ffdaf57745e9fbf23474fdcd6da56eec9762add2783da` |
| olean bytes | 626352 |
| ilean SHA-256 | `c87371bc54944b5a797d6b8d2ff5eac1bb60db270b561104d0c9be4235e1ed3b` |
| ilean bytes | 51753 |

本地精确 accepted source：

```text
work8/c6/downloaded/objects/round/evidence/geometry-donor/P5OriginalWWholeAtomGeometry.accepted.lean
```

C6 archive 的 `round/evidence/geometry-donor/P5OriginalWWholeAtomGeometry.accepted.lean` 是 regular member，10771 bytes，包含该相同源字节。`.current-C.lean` 副本也完全相同；没有新增或删除末尾换行。

原 source 路径：

```text
/workspace/c-f086-w-geometry-20261207/src/ImbalancedChen/P5OriginalWWholeAtomGeometry.lean
```

C6 冻结证据路径：

```text
/workspace/c-f086-w-physical-family-W-20261207/evidence/geometry-donor/P5OriginalWWholeAtomGeometry.accepted.lean
```

实际 object 路径：

```text
/workspace/c-f086-w-geometry-20261207/lib/ImbalancedChen/P5OriginalWWholeAtomGeometry.olean
```

完整历史 resolver receipt：

`work8/c6/downloaded/objects/round/evidence/geometry-donor/resolver-binding.json`

- bytes：7825；SHA-256：`ef053bcfffec62c8cbe654e6751b34981e472336fdfafcba1d716de40ad91484`。
- historical source/object 和当时 resolver hashes 相同。
- 历史 compile log 与 kernel log 为空，SHA 为标准空文件 hash；该 receipt 没有冒充新环境 kernel。

后续 C6 对实际刷新环境另行执行过一次必要 kernel 检查：

`work8/c6/downloaded/objects/round/evidence/geometry-current-kernel.json`

- SHA-256：`021633976d042929be33ba0dd41e7ea3c195e25d775dcfc2f11aaa1881f83105`。
- task `7d52a5ff3d894a79aec69a04e75f8a30`。
- command `/opt/lean/bin/leanchecker --verbose ImbalancedChen.P5OriginalWWholeAtomGeometry`。
- exit 0，16.448967695236206 秒。
- unchanged geometry olean SHA 与上表相同。
- 当时 LogPrimeBoxMesh olean SHA：`9e73c5540abaf6fe58d548dd9cbef08ad8d4d1bc4a943bde85a45cbfe8f1153e`。
- log `work8/c6/downloaded/objects/round/logs/P5OriginalWWholeAtomGeometry.current-kernel.log`，54 bytes；本地重算 SHA 为 `f6918b18297bdccf5555f4cdc6c4ea52360be48e6a51ee6855f4d4c2557e2364`，与 receipt 相同。

该最终 C6 binding 已进入：

`work8/c6/downloaded/objects/round/resolved-source-object-manifest.json`

其 SHA-256 为 `8f4659652006b53d97b7fe207e7471cb9ae479c804e0f7a775604d41c9185a33`。相同条目被 C7 的 `binding-receipts/c6-current-bindings.json` 保留。

## 6. 对 C14 finite manifest 的建议

1. 保留原 C13 finite 25 strong source/object bindings 和 3 runtime-only limitations，按当前 resolver 重新核对既有 exact hashes；不把 runtime-only 的 source 证据不足顺手扩大成新全 DAG 找源任务。
2. 新增本轮 actual module 的强绑定。
3. 把以上三个指定 suppliers 加入有限清单，只有在主执行确认当前 resolved bytes 与精确历史身份相同后，才标 `current_resolver_hash_matched: true`。
4. RoughGate 和 Arithmetic 的 source 可由历史 receipt 锁定后取回；不得采用已知不同的 recovery7 源码。WholeAtomGeometry 复用本地 accepted 源即可。
5. 对这三个旧模块记 `REUSED_ACCEPTED`；源字节补收集或 current resolver measurement 是 provenance 工作，不是新的数学闭合。保持旧模块不重新编译，除非实际依赖/对象变化要求重验。

若主执行最终正好新增这三个强绑定和一个新主模块，算术上会从 25 增为 29 strong，runtime-only 仍 3，共 32 named runtime entries；这只是拟定有限清单计数，必须以最终 resolver / manifest 去重后的实际结果为准。

本报告新增原始公式闭合 0，必要数学祖先闭合 0，有限数值覆盖 0。它为当前唯一候选准备了可以逐项验证的旧供应者来源；是否完成同 mesh 的数值条件由主执行的真实 Lean compile/audit/kernel 结果决定。

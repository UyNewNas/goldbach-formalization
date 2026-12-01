# F073 全量数值证书与恢复积分下界：验收记录

验收日期：2026-12-01。最终证据导出时间为北京时间 15:01:02。

## 已完成的精确结论

`ImbalancedChen.F073Auto.Final` 已在固定 Lean 环境中完成严格编译、公理审计和独立 `leanchecker` 重放。冻结编号库的 **98,668 个恢复盒全部覆盖，剩余编号为 0**；49 个生产块均有有效回执。

已验收声明位于命名空间 `ImbalancedChen.P5OriginalRestoreThirdEnvelope`：

```lean
theorem sourceRestoreTotal_bound :
    5900940623085383187303 ≤ sourceRestoreTotal

theorem sourceRestoreIntegral_bound :
    (5900940623085383187303 : ℝ) / 2^80 ≤
      ∑ box ∈ sourceBank,
        ∫ t in m800Region box (qA0 box) (qA1 box),
          restoreKernel (restoreCap box) t
```

第二条结论由第一条经实数转换、除以正数 `2^80`，再复用 `sourceRestoreTotal_sound` 得到。它绑定实际 `sourceBank`、每盒的 `restoreCap`、`qA0`、`qA1` 和 `m800Region`。

`restoreKernel` 保留原定义中的系数 4。证书分子除以 `2^80 = 1208925819614629174706176`，与 `P5OriginalCoefficientArithmetic.slantedRestoration` 的数值常量一致；恢复项在后续 Chen 泛函中仍按原式的 `1/4` 计入一次。本文仅验收上述数值与几何积分结论，不将它替代恢复后实际筛权的算术义务。

## 全量覆盖及严格合并

| 项目 | 验收结果 |
|---|---:|
| 连续 row_id | 1 至 98,668 |
| 唯一物理网格编码 | 98,668 |
| 已覆盖编号 | 98,668 |
| 待验证编号 | 0 |
| 既有旧证书编号 | 640，计入一次 |
| 与旧证书不交的新增编号 | 98,028 |
| 生产块 | 49：48 个 2,048 行块及一个 364 行块 |
| 全局对数参数 | 43,157 / 43,157 |
| 全局 CDF 参数 | 555 / 555，复用 `globalRestoreCDF_check` |
| 共享形状条目 | 11,743 / 11,743，46 个分片 |

冻结稿来源保持为 `chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa` 的 `paper/release-20261106/en/numerical-appendix.tex`，标记 `num:restoration-integral`。98,668 盒对应 789,344 个实际层。原有 sourceBank、mask、cap、clip、floor、分母和归一化均未修改。

编号库和冻结 witness archive 以 SHA-256 绑定。剩余任务按 canonical code 全集减去有效生产块及旧证书的去重并集计算；重叠性能基准不增加覆盖。生产块覆盖连续、不相交的编号区间，Lean 的 `restoreRangeCheck` 与 `RestoreBatch` 组合保证实际编码有序、合法，并保留旧／新贡献的分区证明。

最终 Lean 汇总复用每块的数值与旧编号定理，采用平衡的 `RestoreBatch.append`，然后调用 `RestoreBatch.finish`。没有重新证明单盒分析结构或重新计算整库的对数积分。已验证的两个证书贡献为：

```text
旧 640 盒下界          113139963634326591112
新增分块证书之和      5787800659451056596191
合并下界              5900940623085383187303
```

这里的合并数是已证明的下界，不声明 `sourceRestoreTotal` 与它相等。

## 真实编译与内核证据

最终模块的严格编译退出码为 0，耗时 **25.103 秒**；独立 `leanchecker` 退出码为 0，耗时 **27.530 秒**。Final 的五条审计输出分别对应 `f073FullBatch_value`、`f073FullBatch_old`、`f073OldValue_bound` 及两个最终下界；所有依赖公理均为：

```text
propext
Classical.choice
Quot.sound
```

未新增公理；证明继续禁止 `sorry`、`admit`、`native_decide`、`unsafe`。生成、调度、哈希、集合差集和归档核查均不计作 Lean 证明。独立重放指实际运行的 `leanchecker`；这里不声称重新构建了全仓库 CI，也不声称本轮重放了所有外部导入的完整传递闭包。

独立只读复核还检查了 121 个已接受生成源码：`axiom`、`sorry`、`sorryAx`、`admit`、`native_decide`、`unsafe` 的文本筛查均无命中。这只是源码筛查；数学验收依据仍是上述真实编译、公理审计及独立重放。

| 环境或证据 | 固定值 |
|---|---|
| Lean | 4.33.0-rc1，`62eed1db4d67327ec8120be05f1a1b0847d74561` |
| Mathlib | `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1` |
| 编译参数 | `-j1 -M10000 -DwarningAsError=true` |
| Final 必需依赖闭包 | 119 个模块 |
| 有效回执总数 | 121，含两个额外的已通过基准 |
| 本轮前有效回执 | 44，逐字保持不变 |
| 本轮新增有效回执 | 77：43 个生产块、33 个共享形状分片、Final |
| 本轮新增覆盖 | 85,809：从 12,859 增至 98,668 |

119 个必需模块由 49 个生产块、22 个 Log、46 个 Shape、作为 Block000 依赖的 Bench2048，以及 Final 构成。额外有效回执为 Bench512、Bench1024。Bench4096 未通过的性能测试不属于 Final 的依赖闭包。

关键指纹如下；完整工具、provider、源码、对象和依赖回执指纹见证据 JSON。

```text
baseline:
12f25708eb6244c59e0370fda2f2f927a21f5b8160d72595de5ccb4e20bbed66

Final source SHA-256:
7011bef65039cf7a780e56b582842bf241f90041130422e195146d81d9569a13

Final olean SHA-256:
a51438ad2863a43175832c53e9f733cbfa48462d130d369ac07556f57670c179

Final receipt ID:
db0ab6c5e8ed0d1e5968eb9d40ac4f62ff9d68b0ca91f4406aa874e5ba5af979

完整证据 JSON SHA-256:
cc90c94903bdb93268979ef5e3195e8768df8189079c3d5cd5b8cc5b370c7d79
```

## 分块性能与连续运行

以下为既有真实基准记录，吞吐量包含编译和独立重放；本轮复用这些结果，未重新验证已接受的基准。

| 每块盒数 | 编译秒数 | 重放秒数 | 新盒／秒 | 结果 |
|---:|---:|---:|---:|---|
| 512 | 31.564 | 28.229 | 8.56288 | 通过 |
| 1024 | 55.668 | 52.545 | 9.46282 | 通过 |
| 2048 | 115.080 | 98.517 | 9.58815 | 通过，采用此分块 |
| 4096 | 编译于 540 秒超时 | 未执行 | 无成功样本 | 不计证明回执 |

2048 是已完成测试中吞吐量最高的配置。4096 的超时发生于存在其他验证负载的环境，因此不据此宣称它在所有运行条件下都更慢。状态中的 `chosen_chunk` 按原程序规则仍为 null，因为四个基准尚未全部通过；实际 `production_chunk` 固定为 2048。生产分块没有因性能试验重排，已接受回执没有因此失效。

三个连续数值作业实际均以退出码 0 结束：

| 段 | worker | 墙钟秒数 | 进程合计峰值 GiB | 结束覆盖 | 结束状态 |
|---:|---:|---:|---:|---:|---|
| 1 | 2 | 2824.146 | 18.874 | 43,532 | CHECKPOINT |
| 2 | 3 | 2917.922 | 25.936 | 92,163 | CHECKPOINT |
| 3 | 3 | 342.358 | 27.755 | 98,668 | COMPLETE |

前两段在启动预算耗尽后排空在途工作，下一段从有效回执恢复，未重复已验收模块。段间仅对可回收的 clean 编译文件页执行缓存释放建议，没有删除或改写证明对象。原 `-M10000` 和 receipt baseline 保持不变。此前未启动的资源请求及一次错误导入路径尝试均不计进展；随后正确路径的导入预检和三个数值作业通过。

具体作业 ID、原始执行命令、退出状态和资源记录见 `checkpoints/20261201-fullbank-final-jobs.json`。

## 自动验收与归档完整性

本轮给原 runner 增加了小范围启动验收检查：实际导入 provider 与 baseline resolver 一致；生产区间、行数、数值及共享表统计绑定冻结 archive 和源码；Final 指针、精确声明、类型及全部生产块依赖固定。22 项聚焦回归测试及独立复审通过。正确旧回执的 fingerprint 算法未改变。

归档工具 `export_f073_final.py` 只在 runner 退出后读取证据。它要求真实有效 Final 回执、全量生产区间无交叠、98,668 个编号全部覆盖、pending 文件为空、精确证书分子和共享表数量一致，才写出归档。工具本身不编译、不重放证明。

归档包取回后，已核对压缩与解压哈希、全部 121 个已接受模块的本地重建源码哈希、完整 manifest/plan、六个冻结 provider 源码哈希以及 44 份旧回执。所有检查通过。最终源码和审计日志逐字保存在证据 JSON 中，Final 源码另有独立副本。

主要材料：

- `checkpoints/20261201-fullbank-final.json`：完整机器可读验收证据，306,739 字节。
- `checkpoints/Final.lean`：与已编译源文件哈希一致的最终源码。
- `checkpoints/20261201-fullbank-final-jobs.json`：真实云作业记录。
- `README.md`：固定环境、恢复、性能选择及证据导出用法。
- `INDEPENDENT_OBLIGATIONS_20261201.md`：独立算术义务审计。

## 主线 C 仍独立开放的义务

| 节点 | 状态 | 仍需完成的具体义务 |
|---|---|---|
| F072 W 分支许可 | OPEN | 保持原 W-inclusive policy/baseline，提供实际算术及分布许可；`third_W_le_boxUpper` 仅提供几何上界。 |
| F075 物理系数 | OPEN | 为实际 `restoredStartRetain` 的 retained 路径传播模数与 admissibility，再接实际 rounded physical modulus 和 rounding-loss。旧 `boxedPlan` 定义上是 compactPlan，可以复用既有 compact ceiling。 |
| F043 同 rho 配对 | OPEN | 使用同一个实际取整 compiler rho，闭合对应 `compiledSharpError` 的组合下界；raw `actualLowerSmallRoughRho` 的结论不能直接替代。 |

上述义务没有计为新通过的 Lean 证明。F073 数值及实际几何积分下界的完成不等于整个 hLower 供应链或主线 C 已全部闭合。

## 提交与发布

流水线加固已提交为 `83aedbbca6a770edc228f1043fa11c68bd730b7e`。最终证据及本报告保存在本报告所在的本地提交。基准远端分支为 `mainline-c-20261130`，基准 HEAD 为 `4aee0d25c4350102779fb6bf208fd78670a9db89`。

GitHub 推送被自动审批审核拦截：审核认为本轮未明确授权将这批源码、测试及审计文档发布到该远端。未改用其他通道绕过，等待用户明确授权后才能推送。本地证明验收和证据归档已完成。

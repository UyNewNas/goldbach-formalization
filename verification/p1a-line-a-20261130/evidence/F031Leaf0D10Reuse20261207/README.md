# F031：原 leaf0 复用 D10 完成数值验收

日期：2026-12-07（Asia/Shanghai）。主线 A，Phase I，b = 3/4。基线：
`29bdf519455158901806905b0b0de3d80f4a8a33`。

## 本轮结论

原 `LeafPilot.leaf0 / pieces0` 的实际积分已经证明：

```lean
ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0D10.originalLeaf0_numeric :
  (∫ t in leafRegion leaf0, compactKernel t) ≤ q80 16125661723914382
```

右端为 `16125661723914382 / 2^80 ≈ 1.333883474261041e−8`，
沿用上一轮已经选定的整数端点。新增源码、严格编译、独立内核回放、
实际声明依赖审计及增量恢复回放均通过。

本轮新增 **1 个原 leaf0 数值消费者根**。新增数学区域、细点证书、
coarse 积分区间证书、原 F 公式关闭数与 S1 终端关闭数均为 **0**。
**F031、F037 仍为 OPEN；F029 源码及生产验收状态未变。**
现有整条 F031 路线的候选源码不能因此改写为整体已验收，
优化路线也仍只取得局部原叶子的数值证书。

## 同一证明范围中的复用

原叶子的参数下界给出 `10 ≤ proxyOld ≤ proxyNew`。已有
`thirdTailLowerFactor_difference` 与实际筛函数 gap 的反单调性
把真实代理差控制在已经验收的 `actual_d10_le` 之下：

```text
d10 = 668681894992131129186433 / 2^112
    ≤ 1053377669279429 / 2^80
```

上述比较使用精确有理数，换为共同分母后的整数裕量为
`3855540744899720311367551`。随后复用原来的物理质量、
对角半盒因子和两层向上取整，内层整数仍为 `38630362268565331`。

原 `compactKernel`、实际区域、`basePlane`、`dx/x dy/y dz/z²`
质量及原分片完全保留。没有新加稿外数学输入，没有更换要证明的积分。
已有 F033/D10 只是供应者复用，不重复记为新增关闭。

旧 `Leaf0TailNumeric` 未改动，仍属于旧点表绑定路径的
`SOURCE_ONLY / BLOCKED_IMPORT_CLOSURE`。这里没有证明它的
`tailPoint_values`、`tailGap_exact` 或旧表值接线。
新的实际函数证明独立给出同一个最终 leaf0 数值结论。

## 验收与源码绑定

固定 Lean 为 `v4.33.0-rc1`，Mathlib 与 goldbach 依赖版本见
[BASELINES.json](BASELINES.json)。所有严格编译启用
`warningAsError=true`。最终任务：
`e5d16ad15ff34e1fa543e61a953d0c63`。

| 对象 | 严格编译 | 独立内核回放 | 结果 |
|---|---:|---:|---|
| 原 D10 供应者 | 26.332 s | 10.019 s | exit 0 |
| 新 Leaf0D10 数值根 | 3.195 s | 5.574 s | exit 0 |
| 原 leaf0 身份及根验收 | 2.532 s | 5.501 s | exit 0 |

发现环境缓存中的 D10 对象与历史验收对象哈希不同后，只在隔离目录
对精确的原 CRLF 源码作了一次有界重编译。结果重新生成历史对象
`9bf6dae68ea4a55a95a7cba6b7b5609436c4a8f3d84f431f87a0ca6df47caa7a`。
共享 G19 缓存未修改。

新源码 SHA256：
`0ab4d0486e2b52f9ba538ef7af5ad2e73f22ade65e21c1228d89f6d35f42dcad`。

新对象 SHA256：
`11b2e6dcc7aa0f60b8814f364bc479703ab33b139643368f871a661c1c75853e`。

声明 type/value 依赖 DAG 包含 **590 个项目声明**，项目公理为零；
根只依赖允许的 `propext`、`Classical.choice`、`Quot.sound`。
11 个必须经过的供应者节点均实际可达。DAG 不消费旧
`sourceTable_196608`、`Fast.tableArray`、`Query.tailPoint`、
`Coarse2048.fastPrefix` 或旧被阻塞的数值根。

[VALIDATION.json](VALIDATION.json) 保留最终原始命令与日志；
[AUDIT.json](AUDIT.json) 保留状态分层、精确增量及 DAG 摘要；
[ATTEMPTS.json](ATTEMPTS.json) 同时保留首次 kernel 对象定位失败、
修正路径后的通过记录以及最终精确源码复验，未隐藏失败尝试。
本轮为固定依赖上的定向验收，未作全分支从零构建。

## 旧 sourceTable_196608 的恢复更新与 P2 历史

当前历史原始回执明确记载 **P1**：
[FULL_TABLE_ACCEPTANCE.md](../F031Q80NumericBlocks/FULL_TABLE_ACCEPTANCE.md)
及 [receipt_full_table.json](../F031Q80NumericBlocks/receipt_full_table.json)，
工作目录为 `/workspace/p1a-f031-q80-numeric-blocks-20261202`。
尚无特定记录确认同一完整 NodeBlocks 闭包曾在 **编译器 P2** 使用；
`P2Original` 模块前缀本身不证明机器身份。

用户随后报告并提供了已上传的末模块：

- [P2OriginalCompactQ80NodeBlocks0624To0639.olean](https://raw.githubusercontent.com/UyNewNas/goldbach-formalization/75f0f836e472cc1dbd97d22ab6907365529bb8a4/P2OriginalCompactQ80NodeBlocks0624To0639.olean)
- 提交 `75f0f836e472cc1dbd97d22ab6907365529bb8a4`，388,200 字节。
- 本轮独立下载核对大小和 SHA256，均与历史验收回执一致：
  `7e406cfae0f888e8c5de6e27c99b3f9b34a9f636f044a15ff112563b12fb0e9a`。
  该提交是无父提交的单对象归档；没有据此推断主线分支或 P2 历史使用。
- 用户报告本地导入和声明检查成功，GitHub 下载与本地原件逐字节一致。
- 另有 34 MiB、234 个项目模块的依赖包，据用户报告已用 P1 固定共享依赖导入，
  整包尚未上传，也尚未在本轮接收环境恢复。
- 用户报告 P1 MCP 本地控制面测试恢复正常；工作区仍为 0 可用字节。
  本轮之前的连接器 HTTP429 只记录为当时观测。

因此，“旧末对象未找到”已被后续恢复报告取代；
“接收环境的完整旧表闭包已恢复”尚不能成立。
详细对象核对与状态区分见 [RECOVERY.json](RECOVERY.json)。
上述上传也不能单独证明 P2 历史使用；应保持“P2 副本未确认”。

本轮 D10 数值根不依赖恢复旧点表。后续只有实际消费者需要点表时才恢复
其固定闭包；原 leaf0 不需要因为末对象重新出现而重复整表验证。
本轮没有启动旧 40 组/640 块链的重建，也没有启动 20,480 区间 primitive 前缀任务。

## 检查点与仍未关闭的工程项

[OBJECTS.tar.gz](OBJECTS.tar.gz) 为 **2,084,841 字节**的增量对象档案，
SHA256 为
`adb13ffa12e025cf09ec0bbc1e1d8b98d21a7bdca80a9edb734e663e6673df98`。

它包含 17 个载荷文件及 MANIFEST，固定 41 个项目对象指纹，
实际带入 6 个对象，并包含精确源码、验收日志及压缩声明 DAG。
这是依赖现有固定共享环境的增量档案，**不是独立完整导入闭包**，
也不是用户所述的 34 MiB 旧 NodeBlocks 依赖包。

在新的隔离目录核对 MANIFEST 后，数值模块及验收模块独立内核回放
分别用时 6.243 s、5.987 s，均 exit 0。
[CHECKPOINT.json](CHECKPOINT.json) 保留恢复证据。
其旧表恢复字段反映检查点制作时状态；后续对象发布更新见 RECOVERY。

档案保存在本次 Git 提交中。GitHub Release 上传门仍为 OPEN：
当前没有可用的 Release 写入工具，且本地 gh 未认证，未宣称 Release 已上传。

下一步只把这个已验收叶子接到现有 compact 分片的必要消费者；
F031 所需完整分片及聚合数值界、F037 实际增益和物理密度组装仍需逐项验收。
任何批量网格任务必须先确认对当前冻结目标是否必要、可复用供应者和剩余总成本。

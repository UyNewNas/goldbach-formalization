# F031：原 leaf0 的尾部捷径及数值接线边界

**状态：原 leaf0 的完整尾部积分界和字面整数运算已通过严格编译、独立内核回放；实际数值端点接线仍为 SOURCE_ONLY / BLOCKED。F031、F037 仍 OPEN。**

日期：2026-12-07（Asia/Shanghai）。本轮仅推进主线 A、Phase I、b = 3/4 中 F031 的必要祖先。基线为 `082a0696b18f42a4f366ab0560a3c566e52845fa`。F029、本轮之外的公式、冻结 TeX/公式锁、B/C/G19、full87 和 all22 均未改动。所有新增文件都在本证据目录中。

## 本轮验收了什么

| 文件 | 源码 | 严格编译 | 独立内核回放 | 结论 |
| --- | --- | --- | --- | --- |
| [Leaf0Tail](P2OriginalCompactPrimitive2DLeaf0Tail.lean) | 完整 | 通过 | 通过 | 同一原物理 leaf0 的积分 ≤ 由实际 tailPoint 定义的 Q80 上界 |
| [Leaf0TailArithmetic](P2OriginalCompactPrimitive2DLeaf0TailArithmetic.lean) | 完整 | 通过 | 通过 | 对数向外取整、候选内层整数和外层整数的字面运算 |
| [Leaf0TailNumeric](P2OriginalCompactPrimitive2DLeaf0TailNumeric.lean) | 完整候选 | 未验收 | 未验收 | 必须接通旧 sourceTable_196608 的导入闭包，才能把候选整数变为真实物理叶端点 |
| [Leaf0TailAcceptance](Leaf0TailAcceptance.lean) | 完整 | 通过 | 通过 | 与原 LeafPilot 的 leaf0 / pieces0 定义相等；实际声明依赖及公理审计 |

已验收的物理根是：

```lean
theorem leaf0_tail_bound :
    (∫ t in leafRegion leaf0, compactKernel t) ≤ q80 tailLeafCharge
```

其中 `tailLeafCharge` 使用现有真实 `tailPoint` 的上下界差、原始 z 积分质量和原外层向上取整来定义。没有增加自由的 hquery、点表假设或替代公理。这是同一原叶子的有效积分上界；尚不是已经验收的字面整数端点。

数值候选根 `originalLeaf0_numeric` 的代码也已写齐，直接引用原有 `sourceTable_196608`，没有占位证明。由于该模块在现有环境中的导入闭包不可用，它仍然不能计入已编译、已内核核验或已验收结果。

## 为什么这一步不需要扩大网格

原 `LeafPilot.leaf0` 的三个坐标区间均为：

```text
[1/100, 1617/102400]
```

原 `pieces0` 是同一个 basePlane 的单片，diag = true；这片属于 fringe。验收文件以两个 `rfl` 检查证明 leaf0 和 pieces0 与原值相同。

在这一个叶子的整个盒上，旧、新代理参数均大于 12。现有 `tailPoint_sound` 因而可以直接给出实际函数的尾部界。继续调用 coarse 原函数查询会迫使计算 `fastPrefix 20480`，但这不是当前叶子的必要工作。

本轮只串接已有供应者：

1. `Query.tailPoint_sound` 给出实际尾部函数界。
2. `Fringe.proxy_arguments` 保证原、新代理参数及其顺序。
3. `FringeOuter.diagonal_half_proxy_sound` 保留原对角半盒因子。
4. `OriginalThirdBoxMomentsSourceOnly.integral_boxWeight` 保留精确的 dx/x、dy/y、dz/z² 质量。
5. `Outer.outer_rounding_sound` 保留原外层向上取整。

没有取消必须保留的区间宽度，也没有把结果宣称为旧 `boxCharge` 或 coarse `boxCharge` 的相等式。本轮不证明 cross2048 的真实叶精度或全域预算。

实际声明依赖审计遍历了 **721 个项目声明**。上述五个供应者全部可达；`Coarse2048.fastPrefix` 和 `Fast.fastPrimitive` 均未被已验收根消费。未验收的 Numeric 根和旧数值节点定理也没有混入已验收根。项目公理为空；根的公理仅为 `propext`、`Classical.choice`、`Quot.sound`。详见 [ACCEPTANCE.json](ACCEPTANCE.json)，完整 DAG 在对象包中。

## 数值边界：哪些已核验，哪条边仍缺失

字面算术已核验：

```text
logWidth.lo = 552305079500840328640998
logWidth.hi = 552305079500840328641063
candidate tailGap   = 1053377669279429
candidate tailInner = 38630362268565331
candidate outer     = 16125661723914382
```

候选最终上界为 `16125661723914382 / 2^80 ≈ 1.333883474261041e-8`。**这个字面端点尚未作为实际物理 leaf0 的数值界验收。**

缺失的是以下具体接线：

```text
既有 sourceTable_196608 的可加载导入闭包
→ tailPoint_values
→ tailGap_exact / tailInner_exact / tailLeafCharge_exact
→ originalLeaf0_numeric
```

旧节点四个字段按 ll、lh、hl、hh 排列。tailPoint 必须使用 ll/12 和 hh/12 的向外取整：

```text
ll = 4072577189591136134353447
lh = 4072577200158305708266192
hl = 4072577193963467001384096
hh = 4072577202231668165706581

tailPoint.lo = 339381432465928011196120
tailPoint.hi = 339381433519305680475549
```

旧末模块为 `P2OriginalCompactQ80NodeBlocks0624To0639`，历史 olean 为 388200 字节，SHA256：

```text
7e406cfae0f888e8c5de6e27c99b3f9b34a9f636f044a15ff112563b12fb0e9a
```

该模块导入前一组 NodeBlocks；单独得到末模块文件仍不足以构成可加载闭包。其历史完整验收回执、Slava fallback 记录和 Assembly 恢复记录均列在 [BASELINES.json](BASELINES.json)。旧回执能证明历史验收，不等于当前已恢复编译缓存；已有 Assembly 恢复包也不能充当这个对象闭包。

本轮对 P1/P2/P3/P4 各做一次可用性检查，均得到 HTTP 429。Slava 的指定历史路径及已检查缓存目录未找到所需对象。额外全盘精确文件名搜索在 30 秒预算后超时，不能据此断言全局不存在。GitHub 只检查了现有 release 名单/资产名及 Actions artifact 前三页，不宣称穷尽所有资产。

针对这个已有末节点进行了一次 60 秒、8 GiB 内存上限的直接内核重验探针，内部退出码 124，用时 60.062 秒，未获得验收对象。没有提高预算重试，也没有启动 40 组 / 640 个旧点块或 20480 个 coarse 原函数区间的重建。失败、超时和前置取消记录均保存在 [FAILED_ATTEMPTS.json](FAILED_ATTEMPTS.json)。

## 验证记录和可恢复对象

| 模块 | 严格编译 | 独立内核回放 |
| --- | ---: | ---: |
| Leaf0Tail | 4.155 秒，exit 0 | 15.143 秒，exit 0 |
| Leaf0TailArithmetic | 2.328 秒，exit 0 | 4.835 秒，exit 0 |
| Leaf0TailAcceptance | 4.202 秒，exit 0 | 4.872 秒，exit 0 |

严格编译启用 `warningAsError=true`。以上是在固定工具链、匹配的已有导入缓存上进行的有界验收，没有宣称全仓全新构建。原始命令、源码/对象哈希及日志见 [VALIDATION.json](VALIDATION.json) 和 [ACCEPTANCE.json](ACCEPTANCE.json)。

回执中的 `maxrss_kib` 来自 `resource.getrusage(RUSAGE_CHILDREN).ru_maxrss`，是该作业内已经结束子进程的累计最大值，不能解释为各阶段独立测得的内存峰值。

[OBJECTS.tar.gz](OBJECTS.tar.gz) 为真实新增对象和证明源码的增量包：

- 大小：307826 字节。
- SHA256：`c60816023ed1a5594cc3abd839646f013c3b2397078180f6808c24bee14e8a73`。
- 包含两个新模块对象、验收对象、对应精确源码、原始验收回执、压缩 DAG 和 MANIFEST。
- MANIFEST 列出 48 个项目对象的依赖指纹；旧依赖对象不全部包含在增量包内。
- 不包含未验收 Numeric 模块的对象。
- 在新隔离目录中验证清单，复用指纹匹配的旧依赖缓存，两个新模块再次独立内核回放通过，分别为 4.781 秒和 4.690 秒。

这是**匹配旧依赖缓存上的增量恢复验证**，不是空环境下的独立全依赖备份。当前连接未暴露 GitHub Release 资产上传操作，本机 gh 也没有 GitHub 登录；真实对象包通过授权 A 分支保存，**Release 备份门仍 OPEN**。完整恢复回执见 [CHECKPOINT.json](CHECKPOINT.json)。

## 计数和下一步

| 项目 | 本轮增量 |
| --- | ---: |
| 已核验的原物理叶必要上界 | 1 |
| 已核验的字面算术模块 | 1 |
| 完整数值验收的物理叶 | 0 |
| 新唯一精细点证书 | 0 |
| 新 coarse 积分区间证书 | 0 |
| 原 F 公式关闭数 | 0 |
| S1 终端公式关闭数 | 0 |

下一步仅恢复与固定 Lean/Mathlib、源码和历史对象哈希匹配的旧 NodeBlocks 导入闭包；随后对本目录中**精确字节**的 Numeric 源码做严格编译、独立内核回放、公理及声明依赖审计。通过之后才能把这一原叶子的数值验收计为 1。

如果旧缓存仍不可用，继续保留此明确阻塞；任何重建批次都要先重新论证当前终端需要和成本，不默认启动整张网格或整套点表。F031/F037 的全域覆盖、预算及最终闭合并未由本补丁解决。

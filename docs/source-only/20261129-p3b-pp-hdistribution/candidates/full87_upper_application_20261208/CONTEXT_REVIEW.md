# B 联合上下文：定点准入与未确定差集

日期：2026-12-08（Asia/Shanghai）。状态：**SOURCE_REVIEW_ONLY / PREFLIGHT_NOT_RUN**。
本次未调用编译队列、未编译 Lean、未更改任何现有对象或 Git ref。

## 结论

当前证据不足以认定“全部 B 消费者链都必须重编”。B 分支源码与 A 分支源码的
基础模块布局确实不同，但现有 B 验收记录没有列出当前 B 缓存中这两个基础对象
的哈希。B 实际缓存可能曾借入另一上下文，这一点仍为 **UNKNOWN**，不能由
分支源码布局替代对象核验。下一步应先做八个小对象的定点核验，再尝试联合
导入与两个匿名接口例子；失败时才按实际缺失或不兼容的进口边界评估迁移。

这个 preflight 不是完整 B 应用验收，也不增加已验证公式、数值覆盖或生产声明。
即使它通过，也仍需真实应用候选的编译、独立 kernel 检查和闭包审计；若使用的
传递导入上下文发生变化，相关既有证明的验收边界必须另行确认。

## 固定来源

- B：`11dc833d50abdf7b967ba0cadfcc86f7a823d093`。
- A：`f81c00e9b5d2ae48b67c81802724eae1afbd554b`。
- 原 A 已验收 pin：`ffa1886656a1bd9f47dde64fdddccabf60fbe898`。
- Lean：4.33.0-rc1，commit `62eed1db4d67327ec8120be05f1a1b0847d74561`。
- Mathlib：`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。

| 源文件 | B blob | A blob |
|---|---|---|
| `ImbalancedChen/FrozenRosserPolicy.lean` | `94034e7c11f4abf4d888926459d1717ace8d294f` | `5543882ed9471af3c484327c53951edfcf598eb6` |
| `ImbalancedChen/FinitePrimeGeometryCore.lean` | `da9f4ec34abc7865153d363a5098eb74e7581823` | `fe7756f82e10c5ddf2f163535d35f0cb17d688dd` |
| `ImbalancedChen/HistoricalUnorderedThirdGeometry.lean` | `2b53c5afbabfaa146a3b044333005a203251703c` | 同一 blob |

B 的 `FinitePrimeGeometryCore` 导入 `FrozenRosserPolicy`；A 的 `FrozenRosserPolicy`
反向导入 `FinitePrimeGeometryCore`，三项核心定义在 A 的后者。B Core 另有旧
进口：OrdinaryRosserFirstExitPolicy、PrimeHistoryLogCoordinates、
FirstExitHistoricalLevels、ActualPrimeBoxMass、ActualPrimeBoxTestFunctions。
因此不能仅把同名声明视为可交换的二进制对象，也不能把“只搬了三个定义”
当成完整的依赖布局差异描述。

两条新前缀供应者已经在 A 上下文验收；其证据在：
`docs/source-only/20261129-p3b-pp-hdistribution/evidence/full87_first_prefix_20261207/`。
B 原 upper 的证据在同一 evidence 根下的 `f045_tagged_above_upper_20261207/`。
本次复核 upper 的 setup、borrowed object match、same-rho bindings 和 subhalf
manifest；它们未提供当前 B 的 Frozen/Core 对象哈希，故此处不猜测。

## 八对象 preflight

`preflight_existing_context.py` 只读取下面八个已存在 `.olean`；哈希总读取量为
**2,554,456 字节**。若文件大小不符则不读取该文件内容，更不递归扫描目录。

| 对象 | 对应验收身份 | 字节数 |
|---|---|---:|
| `FrozenRosserPolicy` | 原 A 对象 `d6605b7b…` | 352608 |
| `FinitePrimeGeometryCore` | 原 A 对象 `0cb79ff0…` | 509912 |
| `P1Full87ActualCompilerReads` | 原 A 对象 `b3d4eaac…` | 845576 |
| `P1Full87ActualFiniteEighth` | CompilerReads 的直接进口 | 187520 |
| `P4ACommonPolicyTaggedCompiler` | CompilerReads 的直接进口 | 129864 |
| `P3BOriginalFull87HistoricalFirst` | 已验收新对象 `c0f109bf…` | 43472 |
| `P3BOriginalFull87TagPreservesFirst` | 已验收新对象 `af578e9d…` | 80568 |
| `P3BTaggedHighConductorUpperTerminal` | 已验收 B 对象 `1a6fbd89…` | 404936 |

完整 SHA256 硬编码在脚本中，并分别来自已提交的前缀 object inventory/validation
和 upper `source-object-manifest.json`（blob `44dcdf22d40b9b984f11f9a3cf6af97046afc6cf`）。
CompilerReads 的源 blob 为 `468d5233ed8bd6c1af22008c8654e529956372de`，其两个直接
进口已重新读取确认。

脚本不恢复缓存、不创建链接、不编译传递依赖，也不产生新的 `.olean`。
它要求调用者通过既有缓存工作流准备一个完整的 `ImbalancedChen` 包目录；
这个目录必须是所给 LEAN_PATH 中第一个含该包的目录，避免首包遮蔽导致假缺失。
八个身份全部匹配才执行一次 `JointFirstPrefixPreflight.lean`，其中：

1. 联合导入两个新前缀模块与现有 B upper。
2. 用两条已验收供应者，直接 `exact` 两个 B 原谓词的匿名例子。
3. `#check` 原 upper 声明。

匿名例子保持原历史 `d.m` 和独立 fallback `m`；没有新数学假设或生产 API。
脚本返回的 joint PASS 只表示这些导入和例子实际通过，**不表示完整 upper
应用、全依赖 kernel replay 或整个 B 新鲜构建通过**。

示例命令（占位路径必须由恢复后的实际路径替换；本次未运行）：

```bash
python3 preflight_existing_context.py \
  --project-lib /workspace/EXISTING_COMPLETE_CONTEXT/lib \
  --lean-path-file /workspace/EXISTING_COMPLETE_CONTEXT/lean-path.txt \
  --lean /workspace/toolchains/lean-4.33.0-rc1-linux/bin/lean \
  --source JointFirstPrefixPreflight.lean \
  --output /tmp/b-joint-firstprefix-preflight-20261208.json
```

P1 的 `/tmp` 仅在当前任务内存在。调用方应在同一任务结束前取回 stdout 或该
小型 receipt；无需为此创建新缓存归档系统。

## 已读的消费者入口与有限源码边界

现有 upper blob `ef0ad20eba2f4692f6fb284e31c8e33adbd9b17a` 的直接进口是：

- `P3BSameRhoSmoothUpperTerminal`；
- `P3BTaggedSmoothOuterCoprime`；
- `P3BActualTaggedHighConductorSubhalfRemainder`。

其旧 B setup 记录 1057 个 base 模块，再借入 29 个已验收 same-rho 模块，并新增
upper 自身。这里的 **1087 是历史 B 缓存规模，不是待重编差集**。

就原 B 两谓词所在的 `P3BActualTaggedRankTwo`，本次只展开必要的前两层源码进口：

| 已读模块 | Git blob | 直接项目进口 |
|---|---|---|
| `P3BActualTaggedRankTwo` | `71b938a0a74ae4474431e022d9fa4b654c4ff2e1` | TaggedShortMedium、CompactRankTwoMedium、CompactWordMediumReturn、HistoricalUnorderedThirdGeometry |
| `P3BActualTaggedShortMedium` | `e0af06d0369fe90445864d8ebeafceeca46398b1` | CompactShortMedium、P4AUpperTaggedBetaAttachment |
| `P3BActualCompactRankTwoMedium` | `e10b04e7d2ff6067d0c509bee8b39ac8a84493fe` | CompactRankTwo、CompactShortMedium、P3BMarkedMediumSquarefreeReturn |
| `P3BActualCompactWordMediumReturn` | `242f818c3b961cfc0ac320c7d15e534fbe8d7ffb` | CompactWeightedSlots、CompactShortMedium |
| `P3BActualCompactRankTwo` | `11e781e08745473378849fbc11d4dd507baf9fac` | P3BActualAttachedCoarseCap、ActualExtendedThirdDyadicCoverage |

短名前缀为 `P3BActual`，除表内已写出完整前缀的例外。
这张表不是完整可执行重编清单。CompactShortMedium、UpperTaggedBetaAttachment、
MarkedMediumSquarefreeReturn、CompactWeightedSlots、AttachedCoarseCap、
ActualExtendedThirdDyadicCoverage 与 HistoricalUnorderedThirdGeometry 构成下一层
明确边界；其恢复后对象是否已有、身份是否兼容必须按点查证。不得把上面五个
曾缺失的 B 模块误称为全部迁移差集。

## 成本决策

| 路线 | 当前已知与代价 | 本轮决策 |
|---|---|---|
| 原有 B cache 已实际使用 A 基础上下文 | 两个基础对象身份尚未知；定点核验仅八对象约 2.44 MiB，再做一次联合例子 | 优先 preflight；通过后才定实际应用验收 |
| 原 A 环境补必要 B 消费者 | 原 A 与新前缀成本已支付，但 B 实际对象缺失/不兼容差集未查明 | 按 preflight 的具体错误限定差集；不先重编整个 B |
| 旧 B 基础环境重建 A frontier | 旧 A 首前缀闭包 62 个项目对象合计 847033208 字节，其中 SavedSixthArchive 单件 591578344 字节 | 不作为默认路线；优先保留已验收 A 对象，避免已付 payload 重建 |
| 再复制 B 谓词、改写框架或另造 S1 链 | 不消去 actual Above/density 等真义务，且制造重复接口 | 不采用 |

62 个对象的总字节数只是已有声明闭包 inventory 的统计，既不是完整 A import
环境大小，也不是必须重新下载或重新编译的数量。完整 A 环境仍应沿既有工具
恢复；已有 stronger/original 供应者不重新证明。

# 恢复本轮全纯 oldspace 增量

归档为 `f041-holomorphic-oldspace-20261209.zip`。它包含九个选定模块的
源码以及十八个真实 `.olean` / `.ilean` 对象，角色如下：

| 角色 | 模块数 | 对象数 | 含义 |
| --- | ---: | ---: | --- |
| `unchanged_source_restoration` | 7 | 14 | 原样恢复现有源码，源 SHA256 与 Git blob 均对照已登记字节 |
| `new_production` | 1 | 2 | `ImbalancedChen.Part3ActualHolomorphicOldspacePacket` |
| `new_private_acceptance_only` | 1 | 2 | `HolomorphicOldspaceApplicationCheck` |

七个恢复模块为 `Part3NativeHolomorphicFourierNormalization`、
`Part3OriginalHolomorphicCuspFrames`、`Part3OriginalHolomorphicFiniteDimension`、
`Part3Gamma0QuotientContinuousFaithfulness`、
`Part3OriginalHolomorphicPeterssonSpace`、`Part3OriginalPeterssonFourierFactors`
和 `Part3OriginalPeterssonPretrace`，均在 `ImbalancedChen` 命名空间下。
这七项是恢复与验证成本，不记为新增数学。已缓存的
`Part3NativePeriod64Reconstruction` 只列入复用绑定，不增加归档对象。
其他依赖由已接受父缓存提供；本包不复制或重建父缓存、Mathlib 或完整祖先树。

## 范围与输入

新增结论是原实际 `Forms N (j+1)` 上一个正全纯 oldspace 的有限
Cauchy–Parseval 比较。验收应用保持原 printed Fourier 归一化、cusp-one
去相位、同一任意有限 `J` 与系数 `b`、权重 `1/(2*pi)` 以及原
`k-1` 高度截断（`k=2*j+2`）。单位范数、oldspace 展开、Hecke 因子界
与原逐频率 ABL 关系仍是显式输入。

本包不关闭全谱识别、全局统一界、完整 `hDiscretePacket`、S03 或 F041。
`TERMINAL_DELTA.json` 记录本轮准确终端变化；实际数学与未付输入边界还见
`ADMISSION.md`、`MATHEMATICAL_REVIEW.md` 和 `ROOT_CONSUMPTION.json`。

## 固定环境与父绑定

Lean 固定为 `4.33.0-rc1`，commit
`62eed1db4d67327ec8120be05f1a1b0847d74561`；Mathlib 固定为
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。

本轮源码基线是 `c79d26d39a0b73715012d394761365549ebc8a7f`。
父缓存来自 commit `65b04d3f9cbd0ac8997a727aa02c3b760a91864b` 的已接受
`f041-continuous-packet-20261208.zip`，SHA256 为
`302c11e50b2543385c7c51eeaf72e47e5c3d726c597db37753493f15fdd01eab`。
同一固定环境中的父目录为
`/workspace/b-f041-continuous-packet-20261208-r1`，本轮工作目录为
`/workspace/b-f041-holomorphic-oldspace-20261209-r1`。

归档前，协调者必须实测父目录 `lean-path.txt` 的 SHA256，并写入
`setup-record.json` 的 `parent_lean_path_sha256`。脚本没有默认值；归档和
恢复均对实际文件字节复核该值。`base_commit` 与父代 `accepted_commit`
分别记录，不能互换。父 archive SHA 记录接受链身份；执行本地恢复还要求
这些原父缓存目录已经存在。

## 归档与隔离恢复

严格编译、独立 kernel 检查、应用 type/value 闭包审计及消费／源绑定记录
完成后，在本轮工作目录运行：

```sh
python3 archive_increment.py /workspace/b-f041-holomorphic-oldspace-20261209-r1
```

脚本只收集指定九个模块，核对七个恢复源的原 SHA256 与 Git blob，以及
九个严格编译和独立 kernel 记录。所有 `.olean` / `.ilean` 必须是实际
文件。它同时保存审计、消费记录、`TERMINAL_DELTA.json`、源绑定、日志、
脚本和说明，生成逐文件 SHA256 清单，并自动在新目录执行恢复导入。

要单独恢复，先把脚本和归档放入同一固定父缓存可访问的环境，再指定一个
尚不存在的解压目录：

```sh
python3 restore_increment.py \
  f041-holomorphic-oldspace-20261209.zip \
  /absolute/path/new-extraction \
  /workspace/b-f041-continuous-packet-20261208-r1/lean-path.txt
```

可选第四参数是同一固定版本的 Lean 可执行文件，默认 `/opt/lean/bin/lean`。
脚本校验 zip 完整性、路径安全、全 payload SHA256、准确模块与角色数量、
父 `lean-path.txt` 身份，以及十八个真实解压对象。它按父缓存原优先级链接
其余 imports，将解压 `lib` 放在 `LEAN_PATH` 首位，并排除原本轮对象目录。
随后以 `-DElab.async=false -DwarningAsError=true` 运行 `RestoreCheck.lean`，
读取实际公开比较及私有原高度／权重应用，输出它们的公理集。

`restore-record.json` 保存实测结果，`restore-import.log` 保存原输出。
归档脚本还生成 `archive-summary.json` 与 `source-object-manifest.json`。
恢复成功只证明此增量可在所绑定父缓存上重新消费；它不改变上述显式输入
或剩余谱论问题，也不增加新的数学完成项。

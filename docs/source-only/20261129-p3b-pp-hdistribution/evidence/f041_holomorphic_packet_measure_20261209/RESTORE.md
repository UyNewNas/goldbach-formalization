# 恢复本轮原 H 原子截断积分增量

归档为 `f041-holomorphic-measure-20261209.zip`。它包含两个新模块的源码
以及四个真实 `.olean` / `.ilean` 对象，角色如下：

| 角色 | 模块数 | 对象数 | 含义 |
| --- | ---: | ---: | --- |
| `new_production` | 1 | 2 | `ImbalancedChen.Part3ActualHolomorphicPacketMeasure` |
| `new_private_acceptance_only` | 1 | 2 | `HolomorphicMeasureApplicationCheck` |

本轮旧依赖重编为零，选定旧源恢复对象为零。上一轮实际 Forms、完整
`formsBasis`、printed `packetMap` 和固定权完整基比较直接由已接受父缓存
提供，不重复归档其对象，也不记作新增数学。本包不复制或重建 Mathlib、
父缓存或完整祖先树。

## 范围与输入

新增结论连接原 canonical H 原子测度、字面 `|k-1|≤V` cutoff 与所有保留权
的完整 `formsBasis` 有限能量和。局部可积性和积分等式在内部证明；实际
printed 行接到旧 `packetMap`，再复用上一轮固定权完整基比较，得到同一损失
`Xi^2 * d(N)^3 * d(A)^2` 的截断 H 正号比较。原 H 行的负号分支及其积分
同时证明为零。

私有实际应用保持原 `Index`、`regularHeight`、`signedRow`、`dephase`，
同一个任意有限 `J` 和系数 `b`，以及原 `1/(2*pi)` 原子权。有限 carrier
不放大原 cutoff，也不产生权数或支撑长度因子。同一个 `Xi` 在所有权和
packet 之前给定。实际 oldspace 几何、单位 dilations、展开、原低层系数／
基数／Hecke 界与逐频率 ABL 事实仍为显式输入；没有可积性、积分身份或
packet 能量界输入。

完整 H 经典实例、trace 全谱绑定、Maass、最终统一 CR、原
`hDiscretePacket`、S03/F041 和 S1 继续开放。准确范围和剩余输入见
`ADMISSION.md`、`ADMISSION_REVIEW.md`、`H_BINDING_REUSE_REVIEW.md`、
`H_BINDING_SOURCE_METADATA.json`、`MEASURE_REUSE_REVIEW.md`、
`MATHEMATICAL_REVIEW.md`、`ROOT_CONSUMPTION.json` 和 `TERMINAL_DELTA.json`。
这些审查与收据，以及限定 API 的实测 `API_PROBE.txt`，均为归档必需文件。

## 固定环境与父绑定

Lean 固定为 `4.33.0-rc1`，commit
`62eed1db4d67327ec8120be05f1a1b0847d74561`；Mathlib 固定为
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。

本轮源码基线是 `664bea4ff50795021dd9a25bc450833a406ba07b`。
父接受提交同为 `664bea4ff50795021dd9a25bc450833a406ba07b`，记录上一轮
已接受的 `f041-holomorphic-assembly-20261209.zip`，SHA256 为
`a2463bbc0948811d8879478669391684e44b965870f204993b2c77574bbd348d`。
同一固定环境中的父目录为
`/workspace/b-f041-holomorphic-assembly-20261209-r1`，本轮工作目录为
`/workspace/b-f041-holomorphic-measure-20261209-r1`。

归档前，协调者必须实测父目录 `lean-path.txt` 的 SHA256，并写入
`setup-record.json` 的 `parent_lean_path_sha256`。脚本没有默认值；归档和
恢复均对实际文件字节复核该值。父 archive 名与 SHA 固定已接受增量的身份；
执行恢复还要求这些原父缓存目录已经存在。

## 归档与隔离恢复

严格编译、独立 kernel 检查、应用 type/value 闭包审计及消费／源绑定记录
完成后，在本轮工作目录运行：

```sh
python3 archive_increment.py /workspace/b-f041-holomorphic-measure-20261209-r1
```

脚本只收集指定两个模块，核对源 SHA256 与严格编译记录、独立 kernel
成功记录，以及每个实际对象的 SHA256。四个 `.olean` / `.ilean` 都必须
是实际文件。必需 payload 还包括 `AuditHolomorphicMeasure.lean`、闭包与
项目依赖边、`ROOT_CONSUMPTION.json`、`REUSE_SOURCE_BINDINGS.json`、
`reuse-source-metadata.json`、`TERMINAL_DELTA.json`、`API_PROBE.txt`、
全部上述审查、身份元数据与准入、
README、恢复说明及沿用的编译／验收／消费脚本。日志和候选编译记录一并
保留，失败尝试不计作最终验收成功。

脚本生成逐文件 SHA256 清单，写入
`f041-holomorphic-measure-20261209.zip`，再自动在新目录中恢复并导入。

要单独恢复，先把脚本和归档放入同一固定父缓存可访问的环境，再指定一个
尚不存在的解压目录：

```sh
python3 restore_increment.py \
  f041-holomorphic-measure-20261209.zip \
  /absolute/path/new-extraction \
  /workspace/b-f041-holomorphic-assembly-20261209-r1/lean-path.txt
```

可选第四参数是同一固定版本的 Lean 可执行文件，默认 `/opt/lean/bin/lean`。
脚本校验 zip 完整性、路径安全、全 payload SHA256、准确模块与角色数量、
父 `lean-path.txt` 身份，以及四个真实解压对象。它按父缓存原优先级链接
其余 imports，将解压 `lib` 放在 `LEAN_PATH` 首位，并排除原本轮对象目录。
随后以 `-DElab.async=false -DwarningAsError=true` 运行 `RestoreCheck.lean`，
该文件检查六个生产证明根：`holomorphic_cut_integral`、
`holomorphic_row_positive`、`holomorphic_positive_packet`、
`holomorphic_negative_packet`、`holomorphic_negative_integral`、
`holomorphic_packet_integral_le`，以及私有实际应用
`checked_original_holomorphic_measure_packet`，并输出七者的公理集。

`restore-record.json` 保存实测结果，`restore-import.log` 保存原输出。
归档脚本还生成 `archive-summary.json` 与 `source-object-manifest.json`。
恢复成功只证明此增量可在所绑定父缓存上重新消费；它不改变上述显式输入
或剩余谱论问题，也不增加新的数学完成项。

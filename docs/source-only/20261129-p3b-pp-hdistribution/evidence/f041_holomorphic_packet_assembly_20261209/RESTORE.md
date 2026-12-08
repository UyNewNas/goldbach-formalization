# 恢复本轮同权完整全纯基增量

归档为 `f041-holomorphic-assembly-20261209.zip`。它包含两个新模块的源码
以及四个真实 `.olean` / `.ilean` 对象，角色如下：

| 角色 | 模块数 | 对象数 | 含义 |
| --- | ---: | ---: | --- |
| `new_production` | 1 | 2 | `ImbalancedChen.Part3ActualHolomorphicPacketAssembly` |
| `new_private_acceptance_only` | 1 | 2 | `HolomorphicAssemblyApplicationCheck` |

本轮旧依赖重编为零，选定旧源恢复对象为零。上一轮实际 Forms、完整
`formsBasis`、printed `packetMap` 和单个 oldspace 比较直接由已接受父缓存
提供，不重复归档其对象，也不记作新增数学。本包不复制或重建 Mathlib、
父缓存或完整祖先树。

## 范围与输入

新增结论是固定原 level `N`、固定全纯权 `k=2*j+2` 时，在两侧同一个既有
完整 `formsBasis N (j+1)` 上的正号 packet 比较，损失为
`Xi^2 * d(N)^3 * d(A)^2`。证明包括实际线性泛函的基不变性、有限 oldspace
分块等式与原标量损失计算；逐块 Cauchy–Parseval 比较复用上一轮公开定理。

私有实际应用保持原 printed Fourier 归一化、cusp-one 去相位、同一个任意
有限 `J` 和系数 `b`、权重 `1/(2*pi)` 以及原 `|k-1|≤V` 高度截断。
拼接实际向量族的正交性和完备性、单位范数 dilations、展开、原低层系数／
基数／Hecke 界以及逐频率 ABL 关系仍为显式输入；没有 packet 能量界输入。

本包不识别完整原 `H` 测度和标签族，不完成全权重汇总或 Maass 部分，
不关闭 `hDiscretePacket`、S03、F041 或 S1。准确范围和剩余输入见
`ADMISSION.md`、`ADMISSION_REVIEW.md`、`BASIS_REUSE_REVIEW.md`、
`H_CONSUMER_REVIEW.md`、`MATHEMATICAL_REVIEW.md`、`ROOT_CONSUMPTION.json`
和 `TERMINAL_DELTA.json`。
这些审查和收据均为归档必需文件。

## 固定环境与父绑定

Lean 固定为 `4.33.0-rc1`，commit
`62eed1db4d67327ec8120be05f1a1b0847d74561`；Mathlib 固定为
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。

本轮源码基线是 `7398c536b088551d4242dcf77ff7e2ffcfbae1e5`。
父接受提交同为 `7398c536b088551d4242dcf77ff7e2ffcfbae1e5`，记录上一轮
已接受的 `f041-holomorphic-oldspace-20261209.zip`，SHA256 为
`54841cd95c6162be0a6625b7c43dd762a04ba1ea23f06a4caca427e05cc4ea1a`。
同一固定环境中的父目录为
`/workspace/b-f041-holomorphic-oldspace-20261209-r1`，本轮工作目录为
`/workspace/b-f041-holomorphic-assembly-20261209-r1`。

归档前，协调者必须实测父目录 `lean-path.txt` 的 SHA256，并写入
`setup-record.json` 的 `parent_lean_path_sha256`。脚本没有默认值；归档和
恢复均对实际文件字节复核该值。父 archive 名与 SHA 固定已接受增量的身份；
执行恢复还要求这些原父缓存目录已经存在。

## 归档与隔离恢复

严格编译、独立 kernel 检查、应用 type/value 闭包审计及消费／源绑定记录
完成后，在本轮工作目录运行：

```sh
python3 archive_increment.py /workspace/b-f041-holomorphic-assembly-20261209-r1
```

脚本只收集指定两个模块，核对源 SHA256 与严格编译记录、独立 kernel
成功记录，以及每个实际对象的 SHA256。四个 `.olean` / `.ilean` 都必须
是实际文件。必需 payload 还包括 `AuditHolomorphicAssembly.lean`、闭包与
项目依赖边、`ROOT_CONSUMPTION.json`、`REUSE_SOURCE_BINDINGS.json`、
`reuse-source-metadata.json`、`TERMINAL_DELTA.json`、全部上述审查与准入、
README、恢复说明及沿用的编译／验收／消费脚本。日志和候选编译记录一并
保留，失败尝试不计作最终验收成功。

脚本生成逐文件 SHA256 清单，写入
`f041-holomorphic-assembly-20261209.zip`，再自动在新目录中恢复并导入。

要单独恢复，先把脚本和归档放入同一固定父缓存可访问的环境，再指定一个
尚不存在的解压目录：

```sh
python3 restore_increment.py \
  f041-holomorphic-assembly-20261209.zip \
  /absolute/path/new-extraction \
  /workspace/b-f041-holomorphic-oldspace-20261209-r1/lean-path.txt
```

可选第四参数是同一固定版本的 Lean 可执行文件，默认 `/opt/lean/bin/lean`。
脚本校验 zip 完整性、路径安全、全 payload SHA256、准确模块与角色数量、
父 `lean-path.txt` 身份，以及四个真实解压对象。它按父缓存原优先级链接
其余 imports，将解压 `lib` 放在 `LEAN_PATH` 首位，并排除原本轮对象目录。
随后以 `-DElab.async=false -DwarningAsError=true` 运行 `RestoreCheck.lean`，
该文件检查四个新 helper：`forms_linearMap_basis_energy_eq`、
`formsBasis_packet_eq_sum_oldspaces`、`oldspace_divisor_loss`、
`holomorphic_formsBasis_packet_le`，以及私有实际应用
`checked_original_holomorphic_formsBasis_cut`，并输出五者的公理集。

`restore-record.json` 保存实测结果，`restore-import.log` 保存原输出。
归档脚本还生成 `archive-summary.json` 与 `source-object-manifest.json`。
恢复成功只证明此增量可在所绑定父缓存上重新消费；它不改变上述显式输入
或剩余谱论问题，也不增加新的数学完成项。

# 恢复本轮连续 packet 增量

归档为 `f041-continuous-packet-20261208.zip`，含三个生产模块、一个私有
F041 验收应用和八个真实 `.olean/.ilean` 对象。它是增量包，复用已接受
父缓存；不包含、不重建 Mathlib 或全部祖先对象。

固定 Lean `4.33.0-rc1` / commit
`62eed1db4d67327ec8120be05f1a1b0847d74561`，Mathlib
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。

父代为 `204210cad5f256f7e8d53716c1608901e85a700b` 已验收的
`f041-trace-convergence-20261208.zip`，SHA256
`e715871932fc436c21402e8beb737de752aef8c63e4c920a92c221efb732c18c`。
同一编译环境中的父目录为
`/workspace/b-f041-trace-convergence-20261208-r1`。

在已有父缓存的环境中，使用一个不存在的新目录：

```sh
python3 restore_increment.py \
  f041-continuous-packet-20261208.zip \
  /absolute/path/new-extraction \
  /workspace/b-f041-trace-convergence-20261208-r1/lean-path.txt
```

脚本校验 zip 完整性、路径安全、所有 payload SHA256、角色数量和全部
八个真实对象；按父缓存原优先级链接未改 imports；把解压目录放在
`LEAN_PATH` 首位，并排除原新对象目录。随后严格运行 `RestoreCheck.lean`，
读取原 F041 私有应用并输出公开供应者及应用的公理集。

`restore-record.json` 保存实际结果，`restore-import.log` 保存原输出。
恢复验证证明归档可在同一固定父缓存上被重新消费，不计作新增数学证明。

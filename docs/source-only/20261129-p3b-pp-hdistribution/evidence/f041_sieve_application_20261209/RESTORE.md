# 恢复本轮 S05 应用增量

本包只保存两个新生产模块及一个私有实际消费者的六个真实 olean/ilean
对象。需要已验收父缓存，父增量提交
`7ef42e11f8095830c225e2c8d6f2f2815baeb7fd`，父归档
`f041-regular-packet-20261209.zip`，SHA-256
`e5d05f809102be30f4aa8d27ee168098bb09d6bf422488dce30cbaa926964160`。
父缓存自身的依赖链按原交付记录恢复，不能仅凭本包恢复整个项目。

固定环境为 Lean 4.33.0-rc1、Mathlib
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。
父 lean-path.txt 的精确 SHA-256：
`e923e6ebf96526e5d9f8157c7e48e83a10d2e1a6cc201a39ba6024dc97efd80b`。
迁移时保持已登记父路径，避免用不匹配对象替代原导入。

在空的新目录恢复，例如：

```bash
python3 restore_increment.py \
  f041-sieve-application-20261209.zip \
  /workspace/s05-restored/extracted \
  /workspace/b-f041-regular-packet-20261209-r1/lean-path.txt
```

脚本验证 zip、全部 payload 哈希、源码/对象/编译/内核/审计回执、17 条
实际 proof-value 路径、11 条有序消费链和 13 项复用对象身份。
新目录的六个对象均来自解压文件；其余导入只链接到已匹配父缓存。
脚本将新目录放在 LEAN_PATH 首位，运行严格 `RestoreCheck.lean` 导入。
它不重编新生产模块或父依赖，也不把恢复算作新数学成果。

每次恢复的实际退出码、耗时、对象数和使用路径写入新目录的
`restore-record.json`，导入输出写入 `restore-import.log`。
本轮已执行的恢复结果由交付目录的同名回执给出。
源码和内核验收仅证明已登记输入之下的完整稿内应用；raw 定理本体、
实际谱族构造及完整 S05/F041/F043/S1 状态仍按 `TERMINAL_DELTA.json` 开放。

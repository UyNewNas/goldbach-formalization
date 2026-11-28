# P2.6 Cell06 e0001：独立验收前缀 1651

本批 8 个新模块各完成一次 normal、官方 stock leanchecker 和 full-owned，共 24 个成功模式。独立验收为 0 Critical / 0 Important / 0 Minor，前缀由 1643 增至 1651。新增 228 个 canonical 声明、0 shared occurrences；自前缀 1512 起累计 18442。当前固定核心图尚余 182 个模块，另有 17 个 postfinite 模块。Cell06 积分、全局 P2.6 和原始完整快照核验均未完成。

实际任务 `0ee4a992a198498f9d610e59aa1265e3` 用时 724.045337931 秒、CPU 650.73 秒，峰值 7448940544 字节。完整 PRE 与 POST 分别实际读取 159285 个文件、22110878782 字节，均命中 `5695a7d03d4ba688f694b89c19ae8b0330cf6667767130e91f97338da19fce69`。独立核验最终 D 的 439 个原始文件、256762834 字节，摘要 `3ce0b94569ccd54f75a5cfa06eaeb808efdec34644286062829c170a59e59fd3`。所有完整类型、环境/序列化 inventory、完整前缀导入和 fresh-alias 检查均保留；允许的 axiom 仅 propext、Classical.choice、Quot.sound。

封印为 `12d87cb0f94d5644115cfb3ea8b9b1d1a9bc757bda31515dff9816d74dbec5e2`。八份上下文对应前缀 1644…1651，仅最后的 `ec563b47d591f6f48c5f5dbb6d57ea00b511530826bf5883e5a4bd837df9b419` 可授权后继批次。成功模式禁止重跑；原始 PENDING 的未整批封存标记是捕获时状态，原字节保持不变。

归档由四个顺序分片保存：

```sh
cat RAW_E0001_1651.zip.part01 RAW_E0001_1651.zip.part02 RAW_E0001_1651.zip.part03 RAW_E0001_1651.zip.part04 > RAW_E0001_1651.zip
sha256sum RAW_E0001_1651.zip
# d824e2ddf81e78e264c66c746fecf047358823a45765ace378f63222563dfeaf
```

归档包括 2360 份原字节材料（448522088 字节）及内置 MANIFEST，共 2361 个条目；包含全部本批原始树、439 个 D 文件、当前固定的 1833 份项目源码、两份原始输入副本、家族控制、独立报告和操作记录。1833 份源码中有 182 个仍仅为待证明源码；源码存在不构成验收。继承的编译对象/native/restore 大副本和完整 22GB G payload 保留为精确引用，未全部归档。本目录不是原始完整环境或完整原始快照的声明。

工具链为 leanprover/lean4:v4.33.0-rc1，Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1及其锁定依赖。controller 子目录是已审查环境的源码快照；服务与隧道部署独立于该工作区。MCP 单作业、合作式独占写入及资源/采样限制见源码与报告。P2.4 仍缺 170 份原始对象及 518 份 native 核验 JSON；本批未改变该恢复边界。

Raw archive independent byte verification: PASS, 2360/2360 payloads; see RAW_BACKUP_REPORT.md and RAW_BACKUP_READBACK.json. The producer CAPSULE pending status is historical and unchanged.

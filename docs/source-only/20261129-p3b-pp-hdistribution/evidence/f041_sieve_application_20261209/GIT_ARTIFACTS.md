# Git 与对象包中的验收资料

本目录保存本轮精确源码、数学复核、编译/内核/依赖回执与恢复脚本。
六个实际编译对象及完整未压缩依赖图在已校验的对象包中，交付身份、哈希
及恢复结果见 ARTIFACT_DELIVERY.json、archive-summary.json 和 restore-record.json。

Git 中的完整项目依赖边采用 gzip 保存，以避免重复提交 12.45 MB 的展开文本。
这是原审计输出的无损压缩，解压后 SHA-256 必须为
`f0bf857d6daafc2b562357fafe65dc2fd88a3a1948cc7e715dac2f6f8cff2ac9`。

```bash
gzip -dc src/sieve-application-project-edges.json.gz > src/sieve-application-project-edges.json
```

对象包中直接包含同一未压缩文件，不需要以上额外步骤。
source-object-manifest.json 描述对象包的精确 payload；本说明、压缩副本和
归档后产生的交付/恢复回执为 Git 的补充资料，不反向改变已验收对象包。
完整 raw 外部输入、实际谱族构造及终端 OPEN 状态仍按 TERMINAL_DELTA.json。

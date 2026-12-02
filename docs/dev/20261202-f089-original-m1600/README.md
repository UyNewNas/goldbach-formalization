# F089 原 M1600 输入与源审计

本目录保存冻结 2026-11-06 数值补充包中与原 I3(a_s)、I3(h_s) 接入有关的八份原始文本成员。原始换行与字节均保留；按 release MANIFEST 核对 SHA256。`f089-source/f089-selected-map.json` 是从完整 certificate-map 提取的相关条目，不冒充完整原成员。

## 不可变来源

- 论文仓库：[冻结 release README](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/README.md)。
- 原散列清单：[SHA256SUMS.txt](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/SHA256SUMS.txt)。
- [完整补充包](https://zenodo.org/records/23755453/files/Theorem%20%281%2B1.75%29%20on%20the%20Goldbach%20Conjecture%20-%20Numerical%20Supplement%20-%2020261106.zip?download=1)。
- ZIP：225,601,793 bytes；SHA256 `dcdd96cddfc28400995275385f75692d6ccfe594fc5b601e6df46e7f30fc5f5b`；728 个成员，展开总字节 704,204,433。

实际 ZIP 成员的路径前缀是 `numerical-supplement/`。每个保存文件的原包路径、字节数和散列见 [成员核验](f089-source-manifest-check.json)。十个成员已核验，其中八份小文件保存于本目录；完整 certificate-map 和 witness-inventory 的身份也已核对。

| 文件 | 在本次 F089 接入口中的作用 |
| --- | --- |
| `f089-source/generator-0781.py` | 固定 M1600 的完整历史几何、两条 core、ordering strip 与 directed floor 累加 |
| `f089-source/generator-0593.py` | 本入口实际使用的 160-bit interval/log 算术 |
| `f089-source/generator-0580.py` | 本入口实际使用的 128-bit chord stream |
| `f089-source/record-0780.json` | 原第二实现的完整 limit=0 输出 |
| `f089-source/record-0776.json` | 原 h_s M1600 保存下界与元数据 |
| `f089-source/record-0777.json` | 原 a_s M1600 保存下界与元数据 |
| `f089-source/record-0778.json` | 原 h/4+3a/4 组合与历史原文件散列 |
| `f089-source/record-0572.json` | 原最终选值与 lower-functional 审查字段 |

## 实际完成的检查

[结构化审计](f089-source-audit.json) 保存两条 core/strip 的共同正支撑、原端点与第二实现输出的精确有理差、权重、diagonal/strip 非重复计数，以及缺失旧 witness 的边界。

[纯几何复现脚本](f089_geometry_audit.py) 从原 producer 的 AST 提取 `NU` 与 `histories`，检查原 depth=8，再复现固定的有理几何。它不导入 producer、不构造 sieve table、不运行求积。执行：

```bash
python f089_geometry_audit.py --output f089-geometry-audit.json
```

[实际输出](f089-geometry-audit.json) 复现 h_s 29,652 框、a_s 8,911 框，并核对严格历史门、端点、排序和完整输出的几何统计。

## 验收边界

这些结果是固定原输入的源与数据一致性审计，**不是 Lean 数值积分证书**。新增内核认证的 I3 行/格覆盖数仍为 0。

两个旧 gzip witness 不在该 ZIP 中，其原 SHA256 也不在完整 MANIFEST 中。canonical 0776/0777 缺原 run() 所需的 `witness_sha256` 字段，producer 仍含旧动态文件名。因此本次没有重放旧行集，没有把 record-0780 中的外部匹配标志视作本次已证明的命题。

原第二实现的数值流程由上述三份源码和固定参数生成 floors，不以旧行数值作为新下界。后续应对真实 directed interval/log、chord/query 与实际积分比较给出 Lean 验收，保持原选值和原预算；不得用新的 Python 总和或浮点近似替代原基线。

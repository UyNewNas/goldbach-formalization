# 主线 A：原 G16 cell00 的 8 行有限算术验收

日期：2026-12-03（北京时间）。源码基线：`4449681891f57b910991e79e55c356a65e6a301d`。
分支：`codex/p1a-line-a-20261130`。

本轮完成原 cell00 的 8 行 literal 数值检查、独立内核复核及外部逐字段来源审计。到现有 parsed archive 对象的核内绑定仍为 OPEN；原实际积分下界和完整 G16 端点也仍为 OPEN。新闭合原冻结 F 公式 0，新闭合 S1 公式 0。

## 原目标及范围

完整原 G16 目标保持为：

```lean
(1222997719565324892497827 : ℝ) / (2 : ℝ)^96 ≤
  ∫ t in P2OriginalSaving16FourteenPhysicalAtlas.region,
    P2OriginalAscendingEighthCapDictionary.sourceDensity t
```

真实消费者仍是原 `P2OriginalSaving16OwnedIntegral.historical_endpoint_le_source_integral` 及其到 Full87 的已验收积分身份。它属于 F032／实际 upper-density 组装的必要数值供应者。原十四个 source IDs、系数 4、gap／十个因子、逐行 Q96 floor 及完整总和均保持原要求。本轮不改校准后的 F 关系、参数、预算或误差支付。

冻结来源是 `chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa` 的数值附录和 `proof-library/source/eighth-prefix-family-20261009.tex`。完整原数据有 39,741 行；首批仅处理 source cell00 的全部 8 行，原行号 0–7。

## 实际通过的声明

命名空间：`ImbalancedChen.P2OriginalSaving16Cell00Numerics`。

- `original_lu_checked`：8 个实际有理边矩阵的 LU 证书。
- `original_volume_binding`：经转置／行列式身份，将已有 LU 供应者的列边约定接回原 G16 的行边体积。
- `literal_simplex_operations`：8 行均满足原 `simplexValid` 的全部 11 项检查。
- `literal_q96_aggregate`：8 个原 Jensen/Q96 floor 的精确合计。

```lean
theorem literal_simplex_operations :
  ∀ s : Fin literalCell.simplices.size, simplexValid literalCell s

theorem literal_q96_aggregate :
  (∑ s : Fin literalCell.simplices.size,
    q96Floor (jensenQ
      (simplexVertices literalCell literalCell.simplices[s]))) =
    13236428172062120
```

原 checker 验证行号、九个顶点及索引、正体积、正 gap、原体积／meanGap、十个 gap-weighted means、Jensen 值和逐行 floor。取整顺序保持逐行 floor 后求和。

复用 `P2OriginalSaving19RowCertificate.lu_sound` 的范围只有矩阵、行列式和体积；没有调用 G19 的密度或积分端点。原记录中的 factorMaxima、maxBound、maxFloor 被忠实保留并外部对照，但原 simplexValid 本来不认证它们的数值性质。

## 数据来源审计

原 witness：

```text
eighth-prefix-family-20261009-cell-00.witness.json
53,305 bytes
SHA256 360a9ef6bbe76fe38fc8146a16e821f43ade93e9e41911bc3a2dfd8b49067ee6
```

独立脚本反读实际编译的 Lean literal 源码，使用受限 AST 和精确有理数，与原 JSON 比较全部 128 个顶点坐标、8 行各 10 个字段及全部数组顺序。原 JSON 与 Lean 数据的规范化 payload SHA256 同为：

```text
93bfa7bb2878b1f84e68f30ea1a46f14a3275d688de38fd92ba5ba3aa7e60779
```

见 `LITERAL_SOURCE_AUDIT.json`。这是外部来源核对；它不替代关于 parsed archive 的 Lean 等式。

## 最终实际编译及依赖审计

固定 Lean 为 4.33.0-rc1，commit `62eed1db4d67327ec8120be05f1a1b0847d74561`。
Mathlib commit 为 `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。

| 模块／作用 | 普通编译 | 独立内核 |
|---|---:|---:|
| ArchiveData：原定义分离 | 6.870 秒，退出 0 | 22.728 秒，退出 0 |
| Cell00Numerics：8 行有限算术 | 16.344 秒，退出 0 | 29.613 秒，退出 0 |
| JensenFloor：原验收源码的缺失缓存恢复 | 11.555 秒，退出 0 | 33.594 秒，退出 0 |
| SourceJson：固定原源码的对象来源补证 | 2.081 秒，退出 0 | 20.272 秒，退出 0 |

前两项最终记录为 `NUMERIC_ATTEMPT8.json`、`NUMERIC_ATTEMPT9.json`。后两项属于恢复／验证工作，不计为新数学。SourceJson 模块通过只证明其定义被正常编译和回放；没有证明任何完整原 JSON 文件解析成功。

实际三个根的类型与证明体依赖图共 102 个项目声明、7 个模块。五项关键公理报告均只含 `propext`、`Classical.choice`、`Quot.sound`。新验收源码没有新增 axiom、sorry、admit、native_decide 或 unsafe。

初始 collector 使用的旧 donor 清单不包含四个所需模块，因此其 PARTIAL 报告保留。最终 `FINAL_SOURCE_BINDING.json` 用已固定的原 G19 依赖上下文、已有 LU 的 normal/kernel 收据，以及新验收的 SourceJson 对象补齐这些对应；七个实际模块均已匹配，未对应模块数 0。

旧 SourceJson 缓存与固定源码新编译对象的完整哈希不同，因此仅在本轮隔离 overlay 中换入了新核验对象，并重新检查受影响的 ArchiveData、Cell00Numerics 和声明图。其他历史缓存未改动。本轮没有整仓库 fresh build。

| 最终源码 | SHA256 |
|---|---|
| P2OriginalSaving16ArchiveData.lean | 01f3d9832f0ee771aaeec5d24b5b17d300571e52b1b71de6d3b5485fc0bf4446 |
| P2OriginalSaving16Cell00Numerics.lean | 98b84a3252fd1716cffa6be5b5c38a0fccb2156db161b41ed43315d4415e42d7 |

## 原对象接入的未完成边界

完整原 53 KB JSON 的核内归约先后触及 12,000 MiB 和 21,000 MiB 任务限额，均以 -9 结束。24,000 MiB 请求未获调度，未执行。失败源码、日志和任务记录均保存；没有把这些尝试算为通过。

`P2OriginalSaving16Cell00ParsedBinding.lean` 保留为 SOURCE_ONLY。它仍要求原解析结果与 literal 数据相等，没有把原对象静默改成 literal，也没有添加假设代替来源证明。

核内 JSON 解析是原未验候选采用的数据连接方法，手稿数学结论本身不要求某种序列化算法。当前依赖 parsed archive 的 Lean 消费者仍须补这座桥，或以完整的真实几何推导使用同一批原 literal 数据。两种对象的验收状态不得混写。

| 任务 | 状态 |
|---|---|
| 原 cell00 literal 数值检查 | 8/8 行，normal/kernel/axiom 审计通过 |
| 原 witness 外部逐字段对应 | 8/8 行通过 |
| 当前 parsed archive 核内接入 | 0/8，OPEN |
| 原 96-row cell 的顶点归属及单形不重计 | OPEN |
| 本轮实际积分下界行 | 0 |
| 完整 G16 原端点 | OPEN |
| 新闭合原 F／S1 公式 | 0／0 |

39,733 是尚未完成同类 literal 算术核验的其他行数；现有完整 Archive 的端到端覆盖仍不能据此减去 8。

## 源码分离与后续复用

`ArchiveData` 移出原 decoder、记录、QPoint、Jensen 运算和 simplexValid，并保留原 qualified namespace。仅将原未编译源码中的 `8.factorial` 写为 `(8 : Nat).factorial`，修复固定 Lean 版本的解析错误，数学定义不变。相应 OriginalArchive 候选仅改 import 和移除重复定义；原有限 guards、总数、完整端点与证明要求保留。它仍未整体编译。

后续继续服务同一 G16 目标，复用本次 8 行算术和已有 `original_simplex_q96`；补实际单形映射、原区域归属与不重计等必要输入，再接入积分。无需重跑已验算术或新建通用积分框架。

执行目录为 `/workspace/p1a-g16-cell00-20261203`。已验收对象保留在该目录的 lib，精确源码在 src。证据包含源码、原 witness、审计脚本、成功及失败记录；不含完整依赖缓存。重现需要相同的 Lean／Mathlib 与已验收项目依赖上下文。


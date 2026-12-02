# 八个依赖源码差异审查

日期：2026-12-02。比较本目录 `cache/` 中提供的缓存相邻源码与 `current/` 中的 A 分支 `99ce63914c95eed5e6713c0d19049bcbeb4b84bf` 源码。仅做源码 diff 与声明头核对；未运行 Lean/P1、Git，也未改动任何 Lean 文件。

## 结论

**未发现明确改变字节编码、真实 owner 筛选规则、积分域边界、数值常量或共有公开定理陈述文本的变化。不能因此把完整旧 consumer 标成当前分支的 `DEP_AUDITED`。** 八对文件的 225 个共有公开定理声明头均一致；这是源码文本结论，不替代 elaborated type/value 的来源一致性。

主要边界有两处：`TypedArchiveRange` 的声明供应位置和导入闭包不同；`AdoptedOwnerBank` 的 `Label5` 名称解析环境不同。其余差异均局限在证明写法或证明中的 API/名称引用。

| 文件 | 差异性质 | 对真实定义/陈述的判断 |
|---|---|---|
| `P1ActualVariableFifthTailPointwise.lean` | 最后一个 `simpa only` 去掉两个 level 定义的展开 | 纯证明写法；4 个公开陈述不变。 |
| `P1FifthMiddleNormalizedPointwise.lean` | `Real.pow_div_factorial_le_exp` 参数写法、simp 列表及局部类型标注变化 | API/证明兼容差异；7 个公开陈述不变。 |
| `P1HistoricalFifthOriginalByteLiteral.lean` | `prependBytes_length` 的 block 分支从 simp 换成显式等式传递 | 纯证明写法；5 个公开陈述不变；编码器和 elaborator 未改。 |
| `P1HistoricalFifthTypedArchiveShape.lean` | 抽象数组 fold 私有引理改为直接证明 `rows_toList_order`；prefix/长度证明写法变化 | 162 个公开陈述不变；真实 block 顺序、行数及 frame 常量未改。可能影响展开成本，不能据源码断言当前版本已重编通过。 |
| `P1HistoricalFifthTypedArchiveRange.lean` | 缓存版导入分块供应者；当前版在文件内定义谓词/instance 和 143 个 `decide` 证明 | 供应者来源/导入结构差异，不能只作无关文本修复处理；下述 7 个公共末端声明及证明正文按统一换行后的源码文本相同。 |
| `P1OriginalFifthAdoptedOwnerBank.lean` | 当前版取消 `open ... hiding Label5`；积分 norm 界改为另一证明写法 | owner、遗漏域和质量定义文本及 19 个公开陈述不变；未限定 `Label5` 的实际常量解析仍需限定来源。 |
| `P1OriginalFifthMovingScaleLimit.lean` | 常数乘极限改 `convert/ring`，ceil 比较改显式传递，exp 恒等式改 simp | 纯证明写法；9 个公开陈述与 moving 参数不变。 |
| `P5OriginalFifthPhysicalRange.lean` | 去掉局部 `change`，证明内 `extendedDistributionCap` 改为未限定名，缩小 simp 集合 | 证明内 API/名称引用差异；12 个公开陈述不变，未修改真实 policy/range 定义。 |

## 三个重点与 Range 供应来源

**OriginalByteLiteral：** `ByteLiteral` 三个构造器、`prependBytes`/`bytes`/`byteLength` 定义，以及整个 `include_original_bytes%` elaborator 均按统一换行后的源码文本相同。最多 256 字节的 little-endian packing、文件次序和 `23410768` 长度检查未改。该差异没有替换原始载荷；本次也没有额外认证任何实际 NPY 文件的真实性。

**TypedArchiveShape：** 实际 typed hub 仍是 143 块、292633 行；`142 × 2048 + 1817`、payload `23410640` 和 frame `23410768` 的结论不变。`rows_toList_order` 从“抽象数组引理再实例化”改为“直接展开真实 rows 后证明”，属于证明构造/计算成本差异。两版仍明确区分 typed 编码 frame 的 roundtrip 与原归档 `cells.npy` 的真实性。

**AdoptedOwnerBank：** `decodedLabels`、`adoptedOwners`、`fixedParent`、`adoptedDomain`、`omittedParent`、四个积分/质量定义文本均未改。仍对同一 decoder 的 labels 做零参数与 buffered 参数两次 selected 测试，再保留两次 firstStop；真实遗漏部分仍为 `fixedParent \ adoptedDomain ... 0`。没有发现删掉遗漏域、修改符号或少付 trim 的改动。

但是缓存版隐藏 `P1OriginalVariableFifthContinuation.Label5`，当前版不隐藏，而 `decodedLabels`、`adoptedOwners` 及多个定理签名都使用未限定 `Label5`。本目录没有提供两处 Label5 定义与当前 elaborated 名称解析结果；本次不能证明这些同文本签名绑定同一常量或定义相等的别名。**这是来源绑定待核点，不是已经发现 owner 数学对象改变。**

**TypedArchiveRange：** 缓存版有 16 个直接 Range block imports，依赖 root 清单所列共 17 个生成 helper；当前版不导入它们，而在同一命名空间中给出 `TypedValid`、可判定 instance 和恰好 `block000_typed_valid` 至 `block142_typed_valid` 的 143 个有界 `decide`。当前 `TypedValid` 明确要求 grid=400、mask 非负及十列 signed64 范围。缓存导入版本的谓词和各 block 声明来源不在这八对文件中，不能仅凭相同名称认定当前内联证明已通过。

两版从 `rows_typed_valid` 起至文件末尾按统一换行后的源码文本相同，包含 `rows_grid_eq400`、`rows_mask_nonnegative`、`rows_grid_mask_valid`、`rows_signed64_range`、`typed_encoded_payload_roundtrip`、`typed_encoded_frame_roundtrip`。这里没有发现终端谓词的文字弱化，但其被解析到的供应者仍须有对应来源记录。

## 可报告的验收层级

- 完整旧 tagged consumer：保留 root 实际取得的 **COMPILED + 独立 kernel / SOURCE_CORRESPONDENCE_PARTIAL** 回执，范围是其实际加载的缓存/overlay 对象；不据此写成“完整当前分支源码闭包已审计”。
- root 最终来源清单为 `470 = 386 current-main + 48 verification + 2 new + 8 cache-variant + 17 unindexed-generated + 8 source-unavailable + 1 nonadjacent-object-binding-pending`。完整 bridge 的 468 个模块中有 34 个尚未对齐：8 份源码变体、17 个未登记生成 helper、8 个缺失源码和 1 个非相邻对象的来源绑定待确认。本次独立审查仅处理其中 8 对源码；这些全局计数由 root 提供，没有扩大到整个合并清单逐一重审。
- 只有源码文本/声明头一致，不能证明旧 `.olean` 对应当前 `.lean`，也不能证明未限定名字的 elaborated 绑定一致。kernel 接受的是实际加载的声明，不会自动回读并核对工作树源码。
- 新的无假设实际积分 root 的 23-module 小闭包及 F036-S1 的 2-module 小闭包，按 root 已核对的来源匹配证据可分别接受；不因旧 consumer 大闭包问题自动降级或要求整分支重建。
- 后续仅在完整 consumer 确实进入 S1 必要 cut 时补齐其必要来源映射/缺失源码和对应声明绑定。本审查不提出新的编译任务或泛化重建要求，不新增公式闭合数。

## 本次比较的 SHA-256

| 文件 | cache | current |
|---|---|---|
| `P1ActualVariableFifthTailPointwise.lean` | `68223ac06605fefec19c6dd09f2bb7ad9200b6deedaf14e023a0785ac1601850` | `5dd6ac0ad57c1aae25fef3abfc7b5446e2e853550f2a1280e14fbcdb8be30630` |
| `P1FifthMiddleNormalizedPointwise.lean` | `e0380f3919070120a384a0c8573db74305a5bc7a6399a25687599c445c1c8168` | `f33d6d5a02d1e23d66d7fa325c783db2ed877d612b9e94c3f5b950b20a6539b6` |
| `P1HistoricalFifthOriginalByteLiteral.lean` | `f174d1bae4a05d130cf5baa2c68379180ead59cfb890ebb6352ce16974c88dff` | `500830a7da65ba0b0288cc33b3c956575ac1c9ea98b4f690bb957e1d499717e2` |
| `P1HistoricalFifthTypedArchiveShape.lean` | `8e13f914299d71a288833cb751b60e437d0cdc61e6183865cc0ba6a9de01fd7c` | `9f9830bfa9ee2f2e6344fbb59833343edd823e3d7c8e4dffd5705d5c18b40cbf` |
| `P1HistoricalFifthTypedArchiveRange.lean` | `609ba2dce8e12ef50a7cb086e2eed3056dbfa6ace237757131bd9d2ed220151e` | `79445fb1e15973a37c76bbbf35ab12d59b4be2a811685247df773b4c6fc3fabe` |
| `P1OriginalFifthAdoptedOwnerBank.lean` | `3d326d98699f1d6b99290e20fbd50bdfbd08de0bda20a8a64dd1bab8ff6eec69` | `a52ecf8fd672136f3e2e22289914356094483698020512dd18de6bcde7bf00e4` |
| `P1OriginalFifthMovingScaleLimit.lean` | `1e255b070d813e25e2736ee2ab3d3bf67b620f0b5d535dfdc8f4efadac87f27c` | `9250a1b58ec8fe077bed80028ef070987f214b42aafa777fe466819bd7985989` |
| `P5OriginalFifthPhysicalRange.lean` | `a1644178a8a00aa109780731e19f3c93a6d1e4bedb6bbfcd4b27866e39e1f6a7` | `3ded44b43b03d4bc1ff407cc8682180712680871fd2680b19f9ed74082a0913e` |

字节身份补充：root 随后按原始字节重新导出这八份缓存源码，保留原换行，并逐一核对到运行记录中的 source SHA-256；当前八份源码也逐一核对到固定 Git blob。上文 diff/声明头比较采用统一换行的文本，末表及 `cache-source-variants.json.gz` 使用原始文件字节。此补充不提升完整 consumer 的来源验收状态。

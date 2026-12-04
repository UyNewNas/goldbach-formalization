# F031 Assembly270867 独立只读审查

- 审查角色：audit_a_scope；未启动编译任务、未修改仓库、未提交或推送。
- 固定证据：UyNewNas/goldbach-formalization @ c46bc4d028cb5d8694135a6b4b50e0695ad83b44 的 F031-root08-accepted-sources.tar.gz。
- 下载后 SHA-256：242515692734339eba1837e7ef4e7762d64ffee891a24c70db0b2750fe01a534，与 checkpoint 相同。
- 编译源码基线：3a0b412c5a78d270207c5464e266c2a2c047460c；Lean 4.33.0-rc1；Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1。

## 独立计数与边界

既有验收收据 new_original_leaf_ranges_inclusive 与初始 768 叶证据的并集为：

| 区间（双闭） |
| --- |
| 0–141156 |
| 767269–835295 |
| 1932449–1932451 |
| 1971561–2000020 |

总数恰为 237647。本轮原稿路径 RLRRLLRLL 的目标区间为 141157–148072，共 6916 叶，与以上并集无交集。若完整子树积分通过，唯一覆盖累计恰为 244563。

从归档 F031_ROOT08_BUNDLED_PLAN.json 独立筛选该区间，得到 72 个完整子树；相邻范围连续，无跨边界子树，叶数 6916，upper 字段的整数和为 315087593307136077056。与本轮目标相同。

- Bundle226 已验收，目标内复用区间 141157–141281，共 125 叶。
- Bundle227–238 为 12 个新数值批次，共 7124 叶，覆盖 141282–148405。
- 其中 141282–148072 为本积分新增数值叶，共 6791。
- Bundle238 的 148073–148405 共 333 叶超出本积分，仅可记数值验证。
- 125 + 7124 − 333 = 6916。
- 批次数通过后为 239/1270；积分成功后仍 19/21 完整根；F031 新闭合公式数为 0。

## 终端语义审查

已读取上一 P2OriginalCompactForestRoot08BundledRLRRLLLRIntegral.lean 完整源码、其验收收据与 prepare_f031_original_path.py：

1. 初始盒为 initialSeeds[8]；逐步 sourceLeft/sourceRight 明确实际原稿路径。
2. 每步盒坐标由 Lean 的函数相等证明核对，Geometry 从 geometry_mem_initialSeeds 沿 geometry_sourceLeft/Right 传播，原 width guard 在内核中检查。
3. source_tree_upper_at_original_path 直接消费原 Assembly 的 SourceTree enclose originalBox 见证及整数上界。
4. 积分端点复用 tree_root_integral_upper tree geometry、val_mono hUpper，最后以 val/scale 归一到 2^80；没有新增积分/几何假设或改变 kernel。
5. 既有 SourceTree 类型强制原 originalAxis/originalMidpoint 与 literal 两子盒；treeEntries 保留零/空叶。最终 full forest_integral_enclosure 的根类型固定为 SourceForest enclose initialSeeds，完整 21 根仍是全局 F031 必需。
6. 根积分通用模块 P2OriginalCompactQ80RootIntegral.lean 不在该增量归档中；未独立读取其完整类型或进行 fresh replay。上一收据确实记录 terminal → tree_root_integral_upper 的实际依赖，且终端公理并集仅 Classical.choice / Quot.sound / propext。主代理待 P4 队列空闲后读取既有完整类型即可，不应重证。

原 frozen topology SHA-256 为 bf122bfdf9ea6d9116478cfcdc0246084c82fd26e36210617e4795406a3858fd；bounds stream 为 71a82db6e0cd40c8957d224a4d502f4b76fb0ffda82f66fec3cc1b10eb2c2a64。新 slice SHA-256 dc8ac2ba847e38e402601fff399647568e0e7ca7957edd63245cae29acfcef1d 来自主代理本轮冻结输入读取；本子代理没有原完整 bounds payload，未声称独立重算该 slice hash。

## 审查结论

此目标是既有 F031 原树内的必要有限证书和积分实例化，未发现需要扩大数学范围的理由。计数、分子汇总、旧覆盖差集和批次边界均独立吻合。接受仍以本轮实际 normal build、独立 leanchecker、终端依赖审计和源码/对象绑定为准；本审查不替代编译验收。编译对象的 GitHub Release 归档仍由主代理如实记录访问能力阻塞，不作完成声明。

# 主线 A：原 G16 cell00 的八行实际积分验收

日期：2026-12-03（北京时间）。仓库：`UyNewNas/goldbach-formalization`。
分支：`codex/p1a-line-a-20261130`。输入基线：`0c94835618aecfa8d8027aea80e55459ed07830e`。

**本轮完成原 cell00 的 8 条实际单形积分下界，并将它们合法汇总到原 cell00 和原 G16 region。两个新模块通过普通编译和独立内核回放，30 个实际依赖模块均完成源码／对象来源对应。原 parsed archive 核内绑定、完整 G16 数值端点及主线 A 终端仍为 OPEN；新增闭合原冻结 F 公式为 0。**

## 1. 精确结果与范围

所有数学对象沿用原 G16：原 16 个有理顶点、原 cell00 的 8 个单形、原 gap、十个因子、逐行 Q96 floor、系数及原十四区域。没有修改校准后的 F 关系、参数、预算或误差支付。

设 `sourceCell = .inl 0`，`sourceDensity` 为 `P2OriginalAscendingEighthCapDictionary.sourceDensity`。本轮已验证：

\[
\frac{13236428172062120}{2^{96}}
\le \sum_{s=0}^{7}\int_{\Delta_s}\mathrm{sourceDensity}
\le \int_{\mathrm{cell00}}\mathrm{sourceDensity}
\le \int_{\mathrm{original\ region}}\mathrm{sourceDensity}.
\]

最终两个声明位于 `ImbalancedChen.P2OriginalSaving16Cell00OwnedIntegral`，无需新增外部数学假设：

```lean
theorem cell00_floor_le_cell_integral :
    (13236428172062120 : ℝ) / (2 : ℝ)^96 ≤
      ∫ x in cell sourceCell, sourceDensity x

theorem cell00_floor_le_source_integral :
    (13236428172062120 : ℝ) / (2 : ℝ)^96 ≤
      ∫ x in P2OriginalSaving16FourteenPhysicalAtlas.region,
        P2OriginalAscendingEighthCapDictionary.sourceDensity x
```

完整原 G16 目标仍保持以下端点，本轮没有达到该数值：

```lean
(1222997719565324892497827 : ℝ) / (2 : ℝ)^96 ≤
  ∫ t in P2OriginalSaving16FourteenPhysicalAtlas.region,
    P2OriginalAscendingEighthCapDictionary.sourceDensity t
```

原总数据为 39,741 行、十四个 source IDs：0、1、2、3、4、5、6、8、9、10、11、12、13、14。本轮只接通 cell00 原行号 0–7。其他 39,733 行未在本轮新增实际积分覆盖；不得据此声称完整 parsed archive 已有 8 行端到端接入。

原完整结果的消费者仍是 `P2OriginalSaving16OwnedIntegral.historical_endpoint_le_source_integral` 及到 Full87 的既有积分身份，服务于 F032／实际 upper-density 组装。本轮产物是该原目标的一个必要积分供应者，尚未替代完整端点、尚未关闭 F032、F034、hUpper 或主线 A 终端。

## 2. 本轮补齐的数学链

1. **原 cell 的归属。** 用第一个原单形九个顶点的平均值作为严格内部点，核验全部 96 条严格不等式；对原 16 个顶点核验全部 16×96＝1,536 条弱不等式。复用原 `closedRows_mem_closure`，得到顶点及单形支撑落在原 cell 的闭包。
2. **从原算术到实际单形积分。** 复用上轮已验收的 8 行 LU、`simplexValid` 和 Q96 求和，补齐实际可逆仿射映射、行边／列边转置身份、有理数到实数的对应。再实例化原 G16 `original_simplex_q96`，逐行得到真实 `sourceDensity` 的积分下界。
3. **不重计。** 七个有理仿射切割逐一分离前后两组原单形。Lean 核验 7×8×9＝504 个顶点符号条件和 7 个非零线性系数。对任意 `s < t` 选切割 `s`，因而覆盖全部 28 对单形。重心插值把顶点条件传到支撑；交集落在真仿射超平面上，复用已验收零测度定理。
4. **汇总。** 去除零测度的 cell 边界及两两交叠集合，得到可测、互不相交、与原支撑几乎处处相等的 owned supports。有限积分可加性及原密度非负性给出上述求和链。下界只需要这些原单形的内并集，不需要另证它们覆盖完整 cell。

七个切割由外部精确计算提出，最终符号证书由 Lean 的 `decide +kernel` 验证；外部生成器不承担证明可信性。生成脚本和原有理系数随包保存。

## 3. 复用与成本边界

原 G16 Jensen／moment 供应者、已有原 cell 几何和八行 LU 数值证书均直接复用。`P2OriginalSaving19DirectRowIntegral` 只提供中性的有理点转实数、仿射映射、基点和行列式身份；相关旧 G19 命名模块中的通用记录／矩阵／单形积分引理保留既有来源。实际密度、gap、十个因子及 floor 始终来自原 G16。本轮没有证明新的 G19 命题。

上轮完整 JSON 的核内 parse＋decode＋comparison 尝试已触及 12,000 MiB 和 21,000 MiB 任务限额；不能把该观察进一步归因于未单独测量的某个阶段。本轮只做了有限的已有解析供应者检索，没有重复整段归约，也没有新增通用 JSON 证明框架。原 parsed 对象未被重新定义为 literal。

这次补丁直接接通手稿需要的真实积分。已有 literal／原 JSON 的外部逐字段来源核对继续保留；它与尚未完成的 Lean parsed 等式分别记账。

冻结手稿来源为 `UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`，本轮读取 `paper/release-20261106/en/numerical-appendix.tex` 的相关原 G16 数值附录。原 witness 与前轮来源核对见 `reference/prior-cell00/`；本轮未重新计算或改写这些原数据。

## 4. 严格验收

固定环境：Lean 4.33.0-rc1，commit `62eed1db4d67327ec8120be05f1a1b0847d74561`；Mathlib commit `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。精确命令、工作目录、源码及对象哈希见各阶段 JSON 收据。

| 新模块 | 普通编译 | 独立内核回放 | 最终收据 |
|---|---:|---:|---|
| `P2OriginalSaving16Cell00Integral` | 18.133 秒，退出 0 | 44.324 秒，退出 0 | `evidence/VALIDATION_ATTEMPT2.json` |
| `P2OriginalSaving16Cell00OwnedIntegral` | 9.832 秒，退出 0 | 28.573 秒，退出 0 | `evidence/VALIDATION_ATTEMPT5.json` |

最终源码 SHA256：

| 文件 | SHA256 |
|---|---|
| `P2OriginalSaving16Cell00Integral.lean` | `b3d68598ae7062638e4325ed59570265278805837248ca7bf8dc42fb204565b8` |
| `P2OriginalSaving16Cell00OwnedIntegral.lean` | `4571dbaca87d59f3548f401d06a31c837af239e7064690f6edc6574c2da3bba7` |

五个实际证明根的类型与证明体依赖图覆盖 2,586 个项目声明、30 个模块。项目成员以**声明所在模块**识别，包含在项目模块内定义、但使用 `Certificates` 命名空间的声明。五个根的公理报告均只有 `propext`、`Classical.choice`、`Quot.sound`；项目可达声明中没有新增公理。两个最终源码没有 `sorry`、`admit`、`native_decide` 或 `unsafe`。

`evidence/SOURCE_OBJECT_AUDIT.json` 的最终状态为 `ALL_ACTUAL_ROOT_SOURCES_MATCHED`：30/30 模块源码和实际选中对象匹配，未对应模块 0。28 个旧源码逐一与固定 Git 基线比对；两个新源码以编译／内核收据绑定，并在本次提交发布。

初始来源报告缺少六个旧 moment／Jensen 模块对应，保留在 `SOURCE_OBJECT_AUDIT.initial.json.gz`。最终从原 Jensen 的 `INPUT_CONTEXT.json.gz` 找到六对完全匹配的源码／对象 pins，原压缩快照 SHA256 为 `b180613f8a36ea6a5237382f1b3d234e3fa87d82b91fb0c2c22002056a350549`。这六项为历史固定上下文的复用，**不声称本轮重新编译六个旧模块或完成整仓库 fresh build**。

独立代码审阅检查了原密度身份、行列式转置、体积归一化、全部单形对的分离和去零集汇总；未发现实质性数学问题。该人工审阅不替代上述 Lean 验收。

## 5. 状态增量

| 任务 | 状态 |
|---|---|
| 原 cell00 literal 算术 | 既有 8/8；本轮新增算术行 0 |
| 原 witness 外部逐字段来源核对 | 既有 8/8；与核内 parsed 绑定分开 |
| 原 96-row cell 顶点归属 | 本轮完成 16/16 顶点的全部 96 条约束 |
| 原 cell00 单形实际积分 | 本轮完成 8/8 |
| 单形不重计及原 cell／region 汇总 | 本轮完成；全 28 对交叠零测度 |
| 两个新模块普通编译／独立内核 | 均通过 |
| 实际声明依赖源码／对象对应 | 30/30，未对应 0 |
| 原 parsed archive 核内绑定 | 0/8，OPEN |
| 完整原 G16 数值端点 | OPEN |
| 新闭合原冻结 F／S1 公式 | 0／0 |
| F032、F034、hUpper、主线 A 终端 | OPEN |

## 6. 文件与重现

`src/ImbalancedChen/` 保存两个新模块；`dependencies/sources/` 保存本轮实际依赖的 28 个原源码快照；`evidence/` 保存最终与失败收据、原始日志、压缩声明图及来源审计。`reference/` 保存历史来源收据、原 Jensen 输入快照和固定仓库比对记录。`analysis/` 保存七个分离切割的生成器及精确系数。

失败尝试 1、3、4 与 6,000 MiB 导入探针均保留，未计为通过。失败编译日志中的临时错误／`sorryAx` 不属于最终验收结果；有效结果只取 attempt2、attempt5 及最终五根声明审计。初始导入路径问题通过本轮隔离 overlay 的逐文件链接修正，未覆盖共享源码或共享编译对象。

实际执行目录为 `/workspace/p1a-g16-cell00-integral-20261203`。`CONTEXT.json` 固定工具链与 LEAN_PATH，`validate_one.py` 是本轮使用的验证驱动，`DeclarationDagAudit.lean` 和 `collect_integral_evidence.py` 是实际审计程序。它们包含原执行环境路径；在另一环境重现时须提供同版本 Lean／Mathlib 及对应项目依赖，并重建隔离输出目录。完整依赖缓存和 `.olean` 文件不放入归档；不能将这个证据包视为独立完整项目分发。

`artifact-manifest.json` 与 `SHA256SUMS` 覆盖归档内文件。每个数学验收结论均可追到精确源、成功阶段日志、所选对象和来源依据。后续仍沿原 G16 的既定范围逐批接通其余必要贡献，不改变原 F 目标。

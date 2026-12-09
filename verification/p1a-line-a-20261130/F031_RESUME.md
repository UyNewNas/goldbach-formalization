# 主线 A / F031 恢复入口

GitHub 内容检查点：[`9239115d44d4034d5d95ad2101dd9ffba7069631`](https://github.com/UyNewNas/goldbach-formalization/commit/9239115d44d4034d5d95ad2101dd9ffba7069631)。远端提交已独立读回，文件树与本地接受来源提交 `f21596bc78475ec4e18253a0f8759fecc03ea4c4` 完全一致。

最新检查点为 [F031OriginalFiniteEndpointCertificate20261209](evidence/F031OriginalFiniteEndpointCertificate20261209/README.md)，分支 `codex/p1a-line-a-20261130`。八轮提交映射保存在 [F031_PUBLICATION.json](F031_PUBLICATION.json)。历史回执中的本地提交号保留为来源标识；本文件所在文档提交跟随上列内容提交。

## 当前完成的主线

**Python ORIGINAL 冻结证书 → 通用 Lean 验收 → 原实际 compact 积分 → 原四项成本 `U0` → 原 ordinary-root 精确身份 → 实际有限正成本接口** 已完成条件接线。

当前根为 `ImbalancedChen.P4AOriginalCertificateFiniteEndpoint.exists_original_certificate_finite_positive_endpoint`。在原四项证书前提下，存在同一组 `0 < e0 ≤ 1/384`、`m0 : ℕ`，对全部 `0 ≤ e ≤ e0` 和 `m0 ≤ m` 同时有：

\[
\operatorname{finiteThird}(e,m)\leq
\operatorname{originalCompactThirdCorrection}+T_{\mathrm{new}}+u/4,
\]

\[
\operatorname{originalOrdinaryRoot}+\operatorname{finiteThird}(e,m)
\leq \sum_i\operatorname{currentUpperEighteenPositive}(i)+u/4.
\]

同一统一近似 witness 支付同一个原 density reserve 的 `u/4`；两个 conjunct 不相加。完整尾项只计一次，compiler reserve 未消耗。原四槽和仍为

\[
\frac{5285728388805867881866768249097336653}
{776248380350956730465309201218404352}<6.80932614173843.
\]

本轮为 **1 个新数学消费者、1 个定义抽取模块、1 个旧精确身份的 import 适配重验、1 个诊断模块**。8 个 strict/kernel 接受阶段共 **100.822 秒**，全部通过；两次失败共 33.134 秒，单列保留。151 个旧缓存对象核对哈希后复用，旧依赖重编数为 0。实际项目导入为 154，诊断对象另列。

实际 DAG 为 **2188 个项目声明、5 个验收根、0 项目公理、0 禁用入口**。4 个新普通对象已归档，实际新目录恢复后的对象哈希与有限根导入通过。增量包依赖锁定的 151 个借用对象及相同工具链，不是完整独立环境。

## 先读四份文件

1. [README.md](evidence/F031OriginalFiniteEndpointCertificate20261209/README.md)：完整有限接口、四项前提与 reserve 记账。
2. [VALIDATION.json](evidence/F031OriginalFiniteEndpointCertificate20261209/VALIDATION.json)：最终源码/对象身份、实际 strict/kernel 与依赖审计。
3. [CHECKPOINT.json](evidence/F031OriginalFiniteEndpointCertificate20261209/CHECKPOINT.json)：对象归档、新目录恢复和实际有限根导入。
4. [NEXT_ACTION.md](evidence/F031OriginalFiniteEndpointCertificate20261209/NEXT_ACTION.md)：同政策 parent-six/G3 与 retained gains 的必要下一步。

## 接受边界

**具体 Lean `rows` 未实例化，`hSource / hGeometry / hNumeric / hSum` 四项有限前提均未解除。** 当前类别为 `LEAN_CONDITIONAL_CERTIFICATE`；`LEAN_CONDITIONAL_NUMERIC` 分类保留全部四项具名前提。实际无条件 prefix 仍为 **18**，原余积分仍 **11290**，新增无条件数值覆盖 **0**。F031/F037 保持 **OPEN/OPEN**，新增冻结 F / S1 主根闭合 **0/0**。

原 Python 证书仍为 11290 行、91161 个原 z 分段。本轮仅重验冻结载荷哈希，未重新导出或重算 box。较强混合 Q80 端点仍为 `144431295236735014372135 / 2^80`；旧 producer 的 `0.11947` 内部目标不能标为已满足。完整 Lean 大表按用户指示留待 S2。

`originalOrdinaryRoot` 已精确迁入 `P4AOriginalOrdinaryRootCore`，名称、类型、定义体不变，旧积分身份全部证明体不变。canonical `P4ACompactBaselineLimit` 仅作对应源码兼容修改，**本轮未编译**；它不在接受依赖图内。后续确需导入该旧模块时，必须在新 core owner 环境下按需重建，不能混入旧 owner 对象。

## 下一步

优先对齐同一 `rho`、同一政策下的 parent-six 与 G3 第五层 union 收益。原普通 `sourceData` 不含 `P4AOriginalNewFifthUnion.data` 的 `J5/rows5` 扩展，因此不能直接在它的 parent-six 上扣完整 G1–G14。先复用现成任意 `OriginalData` 的实际收益及 archive-preservation 供应者，再核对 retained/ascending 下界、finite/compiler 误差与物理 majorant。G16 的分解恒等式和实际数值下界分别追踪。

本有限接口与原联合 schedule 所需 `hthird` 的结论及量词一致，但整个 schedule、parent-six 和 F037 尚未集成。old3 直接导入恢复仅作有界静态扫描后暂停，本轮没有编译；扫描阈值不是最小依赖闭包下界。不要默认重开 All22、整条 old3 或整项目构建。

只推进主线 A。原域、核系数 4、Q80、Theta/rho/delta、符号、完整尾项、两个独立 reserves、S1/S2 与稿内/稿外边界均冻结。

[上一轮原四成本检查点](evidence/F031OriginalFourCostCertificate20261209/README.md) 保留真实第一积分与完整尾项的验收；[原证书检查点](evidence/F031OriginalPythonCertificateAcceptance20261209/README.md) 保留 Python 冻结载荷与通用 Lean 验收。未验收的历史 Local256、block443 或 old3 候选不能作为已接受数值端点。

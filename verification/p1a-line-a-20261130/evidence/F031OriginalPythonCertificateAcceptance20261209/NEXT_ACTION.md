# 主线 A / F031：本检查点之后

## S1 的下一步

继续使用本轮 **ORIGINAL Python 冻结证书 + 已验收的条件 Lean 消费者**。下一步先审查现有供应者的精确类型、对象身份和接受状态，再把原 compact 条件端点与 **F031 其余实际成本消费者**衔接。优先复用已接受的数学和数值定理，不重建已有积分 soundness，也不从新的候选表重新开始。

当前可调用的条件端点为：

`ImbalancedChen.P4AOriginalCompactCertificateConsumer.originalCompactThird_le_frozen_compact_upper`

其结论是原始 `originalCompactThirdCorrection ≤ 11960259849166 / 10^14`，条件仍完整包含 `rows` 以及 `hSource / hGeometry / hNumeric / hSum`。衔接实际成本时必须继续显示这些前提，不能把它们藏进一个已经完成的数值供应者。

本文件只记录后续入口，不在本轮新增数学工作。

## 恢复时先确认

1. 读 [README.md](README.md)、[VALIDATION.json](VALIDATION.json)、[CHECKPOINT.json](CHECKPOINT.json)。2 个数学模块与 1 个诊断模块已 strict/kernel PASS；6 阶段共 42.087 秒，DAG 1992 节点、6 个验收根，无项目公理或禁边。
2. 按 manifest `7f1a84c8d14f5b55f6a79b07141cc9d84f46081fca73bef0fb81a37d6ca824f6` 核对增量归档和借用的 96 个旧对象。3 个新对象的新目录恢复与导入已 PASS；该包不是独立完整环境。
3. 读 [python/](python/) 与 [audit/](audit/)。完整余项为 11290 行、91161 段；当前交付路径有限导出 9.344582 秒（exit 0），历史完整 REPLAY 是复用，未在本轮重跑。
4. 先列清其余 F031 实际成本各自已有的供应者和仍缺的接口，再选择唯一必要的下一步。不把仅有 compact 上界或 Python 筛选结果当作整个 F031/F037 已完成。

## 四项 Lean 前提仍在哪里

- `hSource`：具体证书矩形列表与原始 `(fixedRows.drop 18).map toRect` 的完整六字段、顺序和重数一致；父矩形 `z0=z1=0`。
- `hGeometry`：每个原叶满足原 `leafGuard` 和完整 `chain`，包括 cap/witness、分段覆盖和适用条件。
- `hNumeric`：每行**原始** `boxCharge` 不超过相应 Q80 整数界，不能换成 Local256 数字或实际积分上界假设。
- `hSum`：有限整数和等于 `144428569432343675334761`。

**具体 Lean `rows` 常量未实例化，以上四项均未在 Lean 中解除。** Python 的数据、日志或 PASS 字符串不能直接消去它们。条件定理的内核通过不等于这些具体前提的内核通过。

## 保持两阶段调度

S1 继续沿真实实际消费者接线，使用明确记录、范围匹配的原 Python 数值证据和显式有限前提。不要把 `rows` 全表实例化、完整大表 Lean 重放或全部有限前提内核化自动恢复为 S1 的默认阻塞；小成本且已有匹配证明可直接复用，不降级既有验收。

完整大表及必要有限前提的 Lean 全证留给 S2 后补。届时仍复用冻结数据和已有通用正确性证明，按真实终端需要消去前提。原域、核系数 **4**、Q80、两份独立 reserves、稿内/稿外边界和主线 A 范围保持不变，不扩到 B/C/G19。

## 不变的计数与发布边界

prefix18 的 Q80 分子仍为 `2725804391339037374`；与原余项合成 `144431295236735014372135`，严格低于实际冻结 compact 端点，但未过旧 producer 的 0.11947 内部停止目标。实际余积分仍为 **11290**，无条件新数值覆盖为 **0**，F031/F037 仍 **OPEN/OPEN**，F/S1 主根闭合仍 **0/0**。

最终 VALIDATION/CHECKPOINT、源码和增量归档已收齐，传输与本地归档身份核对通过。GitHub 发布结果和来源提交对应关系见上级 F031_PUBLICATION.json；恢复时使用其中记录的远端内容检查点。

# A/F031 四项成本接线：只读前沿核对

基线：`8eed98af345260b9611eefbd987a2a4b532d1a34`。
状态：仅核对；未编译、未新建仓库内包装、未修改任何 Lean 源码。
本轮主推进另选原 ref4 的前六叶 D10 复用；以下接线保留为明确工程缺口。

## 真实消费者与已有证据

`ImbalancedChen/P4AAll22ActualCompactPositiveBinding.lean` 中
`P4AAll22ActualCompactPositiveBindingSourceOnly.actualPositiveFour_le_certified_costs_add_actual_compact`
无额外假设，结论为

```text
actualPositiveFour ≤
  (2000/299 + 7179974843999672947/2^73 +
   319683857488126290909150567/2^111 : ℝ) + actualCompactThird.
```

`actualCompactThird` 按定义等于
`OriginalThirdFiniteReserveSourceOnly.originalCompactThirdCorrection`。
`actualPositiveFour` 是原四项正成本之和，实际 first integral 与 original tail 均保留。
源码 SHA256 为
`2f6fdd1f42f6892adc7031524cfad2221667848404f0f93c019978cb8bf5874f`，
与 `F031ActualRootSplit/receipt.json` 一致；历史对象 pin 为
`10bf5a44a8c5ec2518aee63c129e2834d766b07c25d647f444d3c85a029ae360`。
历史 strict/kernel/axiom PASS 是既有验收，源码旧 `UNCOMPILED` 注释不能推翻后来的回执。
本轮未 fresh replay。

旧 `F031Leaf0GlobalAssembly20261208/P4AOriginalCompactLeaf0Assembly.lean`
仍是未编译候选；其前三步已由已验收 Split/Concrete 供应。
不应重新编旧候选来重复这三条原积分证明。

## 当前明确的缓存边界

五个包装模块是：

- `P4ACompactBaselineLimit`
- `P4AOrdinaryRootFirstIntegral`
- `P4AOrdinaryRootAll22Dictionary`
- `P4AActualFirstIntegralSelectedK`
- `P4AAll22ActualCompactPositiveBinding`

其非包装直接 imports 共七个，其中 `ActualThirdOriginalLocalCurvature` 和
`Part4ActualThirdFiniteDensityReserve` 已在当前 Concrete 的实际导入闭包。
`RosserContinuousSourceUniformity.olean` 在
`/workspace/g19-runtime/lib/ImbalancedChen/` 存在：180656 字节，SHA256
`b4ecae23a966ccfabea1e27d16f70917a1154cdad5751751ffea9f418e5d7962`。
本轮只读，没有修改 G19 对象或任务。

其余四个直接边界模块，在本轮检查的六个明确缓存目录中未找到：

| 模块 | 当前源码 SHA256 | 已识别的历史对象 pin / 入口 |
|---|---|---|
| `P4ASameRhoCompact` | `005543ffd7d3c4ecc2849b817ae99000bdb7ab662df8cbca87b0d4b84d62013c` | 有 batch10 修复源码、日志；本次未定位可下载实际对象 |
| `P2FirstIntegralSeries` | `e60dfa8e5e76d8c335b09f531b199dea4cb56b1d9b348a6555f3380e5bf5f941` | batch54 `AFTER_KERNEL.json`：405296 字节，`ce37013bbaf046e53325893d093fb896c4470b93073cc6a1ddc7de97e300e325` |
| `P4AAll22AdditionalActualSuppliers` | `a37e856d10f63fbaac5316d59278d39523522907e4a1a517f4f9664564dd6e17` | 本次未定位可下载实际对象 |
| `P2OriginalFirstIntegralEndpoint` | `80e2e221cee1d16a68b6864114fcd57bb186773d91ba4304fe3e1d084470a1ec` | batch86 `AFTER_KERNEL.json`：1907704 字节，`f51b8284da4d6cf872d1e6916466fe4ca9f10c4258cdeaf50c56c39c79ed2d25` |

`/workspace/goldbach-line-a/.lake/build/lib/lean/ImbalancedChen` 当前不存在。
历史 P1 root-split / exact-margin / complete-tail 工作目录在本次 Slava 也不存在。
旧 assembly overlay 只复用到上面三项已存在的边界对象。
这是限定目录的观测，不是整个用户环境无对象的声明。

有界 Git 检索核对了全部文件名索引、当前 A MANIFEST、batch8 preserved-cloud-dependencies
MANIFEST、batch10 p4p5 MANIFEST，以及上述两份 AFTER_KERNEL 对象身份回执。
未识别出这四个模块对应的实际二进制归档入口；有哈希回执不能称为已恢复。
不据此展开全闭包重建。当前 P1 连接不可用由主线程另行记录。

## 未来最小必要证明文本（未编译）

以下仅为待恢复 imports 后的一条接线；不用重建旧 leaf0 集合身份或积分分解。

```lean
import ImbalancedChen.P4AOriginalCompactConcretePartition
import ImbalancedChen.P4AAll22ActualCompactPositiveBinding

namespace ImbalancedChen.P4AOriginalCompactFourCostAssembly
noncomputable section
open Set MeasureTheory
open OriginalThirdCompactPartitionSourceOnly
open P4AOriginalCompactIntegerPartition
open P4AOriginalCompactConcretePartition
open P2OriginalCompactPrimitive2DLeaf
open P2OriginalCompactPrimitive2DSoundness
open P4AAll22ActualCompactPositiveBindingSourceOnly

theorem actualPositiveFour_le_certified_costs_leaf0_fixed_dfs_tail :
    actualPositiveFour ≤
      (2000 / 299 + 7179974843999672947 / 2^73 +
        319683857488126290909150567 / 2^111 : ℝ) +
      q80 16125661723914382 +
      (fixedTailRows.map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  have hc : actualCompactThird ≤ q80 16125661723914382 +
      (fixedTailRows.map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum :=
    originalCompactThird_le_leaf0_add_fixed_dfs_tail
  calc
    actualPositiveFour ≤
        (2000 / 299 + 7179974843999672947 / 2^73 +
          319683857488126290909150567 / 2^111 : ℝ) + actualCompactThird :=
      actualPositiveFour_le_certified_costs_add_actual_compact
    _ ≤ _ := by
      simpa only [add_assoc] using
        (_root_.add_le_add
          (show (2000 / 299 + 7179974843999672947 / 2^73 +
            319683857488126290909150567 / 2^111 : ℝ) ≤
            (2000 / 299 + 7179974843999672947 / 2^73 +
            319683857488126290909150567 / 2^111 : ℝ) from le_rfl) hc)
end
end ImbalancedChen.P4AOriginalCompactFourCostAssembly
```

真正新增数学只是现有两个实数不等式的组合，剩余成本主要在匹配 imports 的恢复及验收。
没有恢复时不将这段文本作为新的已验收祖先。将来 root 的实际 type/value DAG 应同时可达
原四项成本根、新 Concrete 上界、固定树证书和原 D10 leaf0 数值根。

## 本子任务观测

- 只读任务 `333db4a4754e4edcb8e811bbc999b89e`：exit 0，明确路径检查及旧审计文件读取。
- Slava 无 `rg`，第一次目录检索仅报 executable missing；后退到 Python 的宽目录扫描在
  30 秒停止且没有输出。两次均非 Lean 编译，不支持任何对象缺失或证明失败结论。
- 未生成 `.olean`，未新增数值覆盖，未改变 F031/F037 状态。

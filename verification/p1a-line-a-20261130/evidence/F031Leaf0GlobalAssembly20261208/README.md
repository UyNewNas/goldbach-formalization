# F031：将已验收 leaf0 接入完整 compact 积分（未编译候选）

日期：2026-12-08（Asia/Shanghai）。主线 A，默认第一阶段 `b=3/4`。
固定基线：`codex/p1a-line-a-20261130@f81c00e9b5d2ae48b67c81802724eae1afbd554b`。

**状态：SOURCE_ONLY / UNCOMPILED / DEPENDENCY_UNVERIFIED。**
本轮写出一个具体集合身份、一次原闭区间切分以及向真实四项成本消费者的接线。
严格编译、独立内核、公理打印及新根的声明依赖审计尚未运行。
新增验收公式、S1 终端、必要祖先和数值覆盖均为 **0**；F031、F037 保持 OPEN。

## 真实对象与本轮证明内容

冻结稿 `numerical-appendix.tex` 的 “The upper density” 要求
`U0 = 4/Theta + I1 + I3,c + I3,t`；紧区积分必须包含完整边界区域。
固定手稿为 `UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`，
文件 `paper/release-20261106/en/numerical-appendix.tex`，Git blob
`428e5fb4cd92b01b72119d795b8eeb01c67e3ccd`。
F031 原式来自 `short@3d34cbc3cd9982c6664e3666f6edf6299f45a458` 的
`docs/FORMULA_LOCK_1106.md`，blob `58f5cad3f9285cd1b42a6d73b671b435b0ba8af6`。

取 `q = 1617/102400`。原区域本身满足 `1/100 <= z <= y <= x`，因此

```text
leafRegion leaf0 = compactRegion ∩ {t | t 0 <= q}
R = compactRegion ∩ {t | q <= t 0}
actualCompactThird = integral(leaf0) + integral(R)
actualCompactThird <= 16125661723914382 / 2^80 + integral(R)
```

左右区域都保留原 old-cube 门、排序、实际核及 z 截点。
共同闭边界由已存 `compact_integral_closed_split` 内部的零测度证明处理。
整个 `R` 的积分仍保留；没有为它增加一个假设，也没有把它替换成零。

最终源码声明
`ImbalancedChen.P4AOriginalCompactLeaf0Assembly.actualPositiveFour_le_certified_costs_leaf0_remainder`
直接消费原 `actualPositiveFour_le_certified_costs_add_actual_compact`，结论为

```text
actualPositiveFour <=
  2000/299 + 7179974843999672947/2^73
  + 319683857488126290909150567/2^111
  + 16125661723914382/2^80 + integral(R).
```

这只是已验收首片进入整体成本的接线候选，尚不是完整紧区数值上界。
若下一步沿用原 quoted compact 端点，剩余的精确数值义务是
`integral(R) <= 144590653283905069658337/2^80`。
这个数只是原 `144590669409566793572719/2^80` 减去首片上界，未被证明；
它不强制第一阶段采用原精度或任何旧网格。

## 直接复用的供应者

| 供应者 | 本轮用途及证据边界 |
|---|---|
| `P2OriginalCompactPrimitive2DLeaf0D10.originalLeaf0_numeric` | 同一 leaf0、同一 Q80 整数端点；引用 `../F031Leaf0D10Reuse20261207/VALIDATION.json` 的既有验收。本轮不重算该叶。 |
| `OriginalThirdCompactPartitionSourceOnly.compact_integral_closed_split` | 同一真实区域的左右闭切分，复用其积分性与零测度边界证明。 |
| `OriginalThirdCompactEndpointSourceOnly.originalCompactThirdCorrection_eq_literal_closed_compact` | 将既存实际 compact 量绑定到同一闭域积分。 |
| `P4AAll22ActualCompactPositiveBindingSourceOnly.actualPositiveFour_le_certified_costs_add_actual_compact` | 现有真实四项成本消费者；验收见 `../F031ActualRootSplit/receipt.json`。 |

本轮已核对 leaf0 数值源码和四项成本源码的 SHA256，与上述历史回执完全一致。
这属于 `REUSED_ACCEPTED`，不是本轮 fresh replay。
完整指纹、编译连接观测和状态增量保存在 [AUDIT.json](AUDIT.json)。

项目现成供应者已经足够完成这个集合身份和接线，不需要增加 PaperLib 或稿外输入。
`P2OriginalCompactWholeFunctionalEndpoint` 及其未验收整表端点不在新增 import 中。

## 剩余成本决策

| 路线 | 尚需支付的工作 | 本轮决策 |
|---|---|---|
| 重新计算 leaf0 或恢复完整旧表后重验它 | 重复已验收端点；仍缺整体域接线 | 不重复这项已付成本。 |
| 直接消费 D10 leaf0 + 原闭切分 | 1 个候选模块、1 个验收入口；需匹配的依赖对象及定向验收 | 本轮实现；实际编译时长未知。 |
| 续跑旧大量 primitive/全分区任务 | 需证明对真实终端必要，并认证实际余域及充分预算 | 本轮未排队；本接线不为批量路线作可行性背书。 |

本地没有 Lean/Lake/Elan 或完整 Mathlib 对象；Slava/P1 连接返回
`Session terminated`，P2/P3/P4/备用端点返回 MCP HTTP 429。
未提交任何编译任务。既有 leaf0 的 `OBJECTS.tar.gz` 是 6 对象增量包，
不是独立完整导入闭包，不能据此声称本地可验收。
未生成新 `.olean`，所以没有可归档的新编译对象；新增源码不冒充 Release 对象包。

## 定向验收入口（尚未执行）

先恢复与基线一致的共享环境：Lean `v4.33.0-rc1`、Mathlib
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`，以及两个直接 import 的已验收对象闭包。
复用现有缓存工具及历史对象收据；不要从本目录启动全工程或旧整表重建。
`F031_SHARED_LEAN_PATH` 应指向已核对源码/对象指纹的共享路径，不能照抄失效工作区。

在此仓库根目录、已配置固定工具链的 shell 中：

```bash
: "${F031_SHARED_LEAN_PATH:?set verified pinned dependency paths first}"
F031_EVIDENCE="$PWD/verification/p1a-line-a-20261130/evidence/F031Leaf0GlobalAssembly20261208"
F031_WORK="$(mktemp -d /workspace/f031-leaf0-global-20261208.XXXXXX)"
mkdir -p "$F031_WORK/src/ImbalancedChen" "$F031_WORK/lib/ImbalancedChen"
cp "$F031_EVIDENCE/P4AOriginalCompactLeaf0Assembly.lean" "$F031_WORK/src/ImbalancedChen/"
cp "$F031_EVIDENCE/Leaf0GlobalAssemblyAcceptance.lean" "$F031_WORK/src/"
export LEAN_PATH="$F031_WORK/lib:$F031_SHARED_LEAN_PATH"
lean --version
lean -j1 -M8192 --root="$F031_WORK/src" -DwarningAsError=true \
  -o "$F031_WORK/lib/ImbalancedChen/P4AOriginalCompactLeaf0Assembly.olean" \
  "$F031_WORK/src/ImbalancedChen/P4AOriginalCompactLeaf0Assembly.lean"
lean -j1 -M8192 --root="$F031_WORK/src" -DwarningAsError=true \
  -o "$F031_WORK/lib/Leaf0GlobalAssemblyAcceptance.olean" \
  "$F031_WORK/src/Leaf0GlobalAssemblyAcceptance.lean"
cd "$F031_WORK/lib"
leanchecker -v ImbalancedChen.P4AOriginalCompactLeaf0Assembly
leanchecker -v Leaf0GlobalAssemblyAcceptance
```

验收入口打印全部四个新声明的完整类型及公理。
新根的 type/value DAG 应复用
`../F031Leaf0D10Reuse20261207/Leaf0D10Acceptance.lean` 中已有的诊断代码，
仅将 root 换为本轮最终消费者；必须核实首片数值根、原闭切分和四项成本根实际可达。
允许的基础公理仍仅为 `propext`、`Classical.choice`、`Quot.sound`。
本轮没有生成该 DAG，也没有给它填写项目声明数或通过标志。

## 终端增量

| 项目 | 本轮状态 |
|---|---|
| 原目标 | F031 四项成本，服务第一阶段 F037 的真实同系数密度 |
| 源码前置缺口 | 已验收 leaf0 与完整 compact 左切片的身份；向四项实际成本消费链的接线 |
| 本轮源码 | 上述身份、精确分解、首片上界替换及真实消费者已写出，全部未编译 |
| 验收后缺口集 | 与轮前相同；本轮尚无新 Lean 验收 |
| 数学/数值余项 | 完整 `leaf0RemainderRegion` 的充分定向上界；所选真实增益、误差预算及 F037 组装 |
| 新增必要数值覆盖 | 0；首片端点只作旧证据复用 |
| 新闭合原 F / S1 终端 | 0 / 0 |
| 下一必要动作 | 在匹配环境定向验收本模块，再针对该真实余域核对现有供应者和充分预算 |

本轮只增加此证据目录；B/C、G19 生产任务、原 F 状态和两份独立误差没有改动。

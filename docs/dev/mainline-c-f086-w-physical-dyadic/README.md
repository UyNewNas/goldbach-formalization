# F086：同一原 Wsum 的实际半开 dyadic carrier 重组

日期：2026-12-08。续跑基线：`2cf074f26dafbb756cf4fdfc6c3110afc9ccaf01`。仓库 `UyNewNas/goldbach-formalization`，原分支 `codex/mainline-c-f072-20261201`。

**本轮已通过新实际重组模块和必要旧 dyadic 供应者的严格编译、声明/公理审计及独立 Lean 内核核验。** 新增公开成果是：C10 同一实际 atom 的原有符号 `Wsum`，精确等于有限三重 dyadic chart bank 上、按原 `Part3.factorCarrier` 求和的表示。原系数、scalar 和完整 `Fret` 保持不变。

新增实际公开定理 **1**、必要私有辅助 **2**、新定义 **0**、新 caller 假设 **0**。新主模块首次候选通过；所需旧 dyadic 源码仅作四处 proof 修复，其全部公开 statement 和三个定义不变。**本轮关闭一个必要有限表示缺口；新增原冻结公式闭合 0，新增 h1011 / S1 终端闭合 0，新增有限数值覆盖 0。** 已验收旧模块重编译 0。

完整机器可读证据见 [checkpoint.json](checkpoint.json)。本文的 strict/audit/kernel 结果来自已经取得的实际回执；source/object binding、归档、隔离恢复、下载与 Git 交付须分别按最终检查点中的实际证据判定，不能从新模块通过自动推断。

## 1. 本轮唯一实际消费接口

模块：`ImbalancedChen.P5OriginalWPhysicalDyadic`。

公开声明：

```lean
ImbalancedChen.P5Z.OriginalWPhysicalDyadic.actual_W_atom_dyadic_reassembly
```

其左端正是 C10 固定 rank 和 atom 后的原 Wsum：

```lean
∑ a ∈ R1, ∑ b ∈ R2, ∑ q ∈ smallRoughModuli small R3,
  scalar * gamma1 a * gamma2 b * rho3 q * Fret (a * b * q)
```

右端为精确相等的有限分块：

```lean
∑ k1 ∈ indices abc.1, ∑ k2 ∈ indices abc.2.1, ∑ k3 ∈ indices abc.2.2,
  ∑ a ∈ Part3.factorCarrier (length k1),
    ∑ b ∈ Part3.factorCarrier (length k2),
      ∑ q ∈ Part3.factorCarrier (length k3),
        scalar * piece gamma1 k1 a * piece gamma2 k2 b * piece rho3 k3 q *
          Fret (a * b * q)
```

这里的 `length`、`piece`、`indices` 全部来自现有 `UniqueHalfOpenDyadicFactors`。`abc` 是 C11 已使用的原 `betaEndpointFactors`；没有换成两倍 endpoint 或另一份包络。

真实消费者是 `ImbalancedChen.Part3.MediumAtom.signedError` 所规定的三个 `factorCarrier d.Qi` 求和形状。C11 的“非零系数在原 endpoint 以下”尚不等于一个 dyadic carrier；本轮补上从原 product carriers 到所需 dyadic carriers 的完整有限和身份。

本轮没有构造完整 `MediumAtom`，没有把原 `Fret` 换成 `MediumAtom.discrepancy`，也没有证明 signed Medium 或 PP 估计。准确进展是原实际系数表示已达到消费者所需的 carrier 形式；完整解析应用保留其余真实前提。

## 2. 原对象、符号和量词保持

与 C12 公共 statement 比较，以下 **15 个 literal lets 逐字相同**：

```text
P Q out R3 g1 g2 g3 G gamma1 gamma2 gamma3 small betaLevel beta rho3
```

| 实际对象 | 保持的内容 |
| --- | --- |
| `P/Q/out` | 原 slot sets、label sets、同一个 whole-atom allocator 和 occurrence words |
| `g1/g2/g3` | 原 per-label multiplicity 及 factorial normalization |
| `gamma1/gamma2/gamma3` | 原 `smoothWeight` 与原 normalized gamma 的乘积 |
| `small/beta/rho3` | 原 small support、按 `Even r` 选择的 plus/minus beta、只附着第三组的 `smallRoughRho` |
| `R1/R2/R3` | 原三组 slot box 的真实 `List.prod` image |
| `scalar` | 原 `(-1)^r`、重复标签 factorial 分母和三组 factorial 分子；没有改号或取绝对值 |
| `Fret` | `fun q => if Squarefree q then retainedRoughTest N cap w Z L H q else 0` |

`L`、`H` 是原 retained test 的值参数；应用中 L 仍取原 rowD。Beta exponent `ell` 在 C10 实例化时仍取 **`nu * epsilon`**，不能用 C10 另一个同名局部量 `physicalResidual ...` 替代。

该恒等式不需要新 hmesh、Trace、disjointness、Nodup、Squarefree 或解析估计的 caller 假设，也没有重新选择 mesh。因此可直接用于 C10 已选择的同一个 mesh、每个原 rank 和 atom，包含空组和单位因子。

正整数 q 由 `Nat.log2 q` 唯一归入 `[2^k,2^(k+1))`。`factorCarrier` 的闭上边界只作包络；相应 piece 在本块上边界为零，下一块拥有该整数。q=1 留在 k=0；q=0 的项由 C11 原正整数支撑消失。

## 3. 原稿依据和有限 chart bank 的边界

冻结稿为 `chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa` 的 `paper/release-20261106/en/coefficient-appendix.tex`：

- 第 272–281 行规定第三组的小 beta attachment、dyadic subdivision 与实际有限系数族的三因子表示。
- 第 300 行保持完整卷积尺度 `x=UV` 和 residue `N`。
- 第 303 行要求原 normalized group convolutions 分离、一界并保持 residue-coprimality，marked multiplicities 留在外部 scalar。
- 第 304 行保留四个严格 size tests；第 306 行另行要求用更强局部对数精度支付 logarithmically many charts，以及 prime powers、squarefree collision 和 product=N 等独立误差。

**C10 在 N 增长前固定的是原 rank/atom 族及其总 absolute scalar norm。** 本轮 dyadic indices 由随 N 变化的原 endpoints 决定。虽然每个块使用同一个原 scalar，其总 chart 数会变化；有限精确重组不证明展开后 chart bank 的总 scalar norm 仍是 N 前固定常数。

现有 `block_bank_card` 只给三索引 bank 的精确有限基数。对数 chart 数与局部误差的最终支付仍 OPEN。本轮不据有限恒等式删除或合并任何原误差预算。

## 4. 最小证明和复用

新主模块只有两个必要私有辅助。

| 私有声明 | 消费的真实事实及必要作用 |
| --- | --- |
| `actual_group_gamma_mem_carrier` | 复用原 `occurrence_set_eq`、`slotBox_map`、`groupBlocks_word`、`raw_coefficient_perm`；从原 gamma 非零取得实际 tuple fibre 非空，再给出原产品 carrier membership |
| `sum_actual_carrier_eq_dyadic` | 消费旧 `reconstruct` 和 `piece_support`，以有限交集为共同 carrier 补零，从原 carrier 转到 Part3 carrier；同一步骤复用三次 |

三个系数的正整数 endpoint 支撑直接来自已验收 C11 `actual_W_atom_coefficient_support`。第一、二组的原 gamma 非零由乘积非零得到；第三组的真实 carrier 支撑直接使用旧 `smallRoughRho_eq_zero_of_not_mem`。主证明最后仅作有限和交换与环恒等式重排，保留有符号总和，不用绝对值上界替代等式。

虽然新模块 import C12，主 proof 没有重新证明或直接消费 C12 的 coprime 结论。C12 的互素性与 C10 的一界仍可通过现有 `piece_coprime`、`piece_unit` 传给这些 pieces；不把将来的实例化虚报为本轮已经完成完整 `MediumAdmissible`。

旧 whole-W monomials 和四项 NumericGates 原样复用，没有重证。旧 `numeric_downward` 的核验也不表示同一实际 mesh 上的 geometry/gates 输入已全部输出。

## 5. 必要旧 dyadic 的最小 proof 修复

对相关对象和历史记录进行有界检查后，没有取得可直接复用的既有 dyadic 验收对象。该结论限于已检查的集合，不宣称所有环境或历史档案都不存在对象。

原 `P5UniqueHalfOpenDyadicFactors` 首轮严格编译出现 elaboration 问题。只修复四处 proof：

| 声明 | 修改 |
| --- | --- |
| `piece_one` | 给 simp 明确的 `Nat.log2 1 = 0` |
| `piece_support` | 明确 `Nat.ceil` 下界目标并用 `Nat.ceil_natCast` |
| `active_length_le` | 展开 `length` 后执行原 cast 证明 |
| `length_one_le` | 在 cast 证明前展开 `length` |

全部 **16 个公开声明头（3 个定义、13 个定理）和三个定义的内容不变**；没有改半开边界、reconstruct 结论、NumericGates 或 bank cardinality。旧输入及失败记录保留。

因此该模块最终分类是 **`MINIMAL_EXISTING_PROOF_REPAIR_AND_VERIFICATION`**，更新了初始准入中“若无需改源码则 `VERIFICATION_ONLY`”的判断。不能把这 16 个旧声明核验计为 16 项新数学成果。

## 6. 实际编译、公理和内核结果

新实际模块任务：`7651e092922d43bb892773fc918a0ad1`。

| 核验 | 实际结果 |
| --- | --- |
| 严格编译，warningAsError | **PASS**，exit 0，6.639660 秒 |
| 全新声明的 type/value 直接边及公理审计 | **PASS**，exit 0，5.167037 秒 |
| 独立 Lean kernel | **PASS**，exit 0，22.086551 秒 |
| 实际审计声明 | **4**：公开1、私有2、Lean 自动生成内部 proof1 |
| 实际直接边 | **550**，指上述4个声明的直接边，非完整 production DAG |
| 源码候选轮次 | **1**，首次即通过；通过后源码未改 |
| 已验收旧模块重编译 | **0**；旧 dyadic 接入时直接消费其刚验收对象 |

必要旧供应者任务：`b9d9001cfa3f45fc985f74fed529a14c`。

| 核验 | 实际结果 |
| --- | --- |
| 严格编译，warningAsError | **PASS**，exit 0，28.159046 秒 |
| 声明/公理审计 | **PASS**，exit 0，5.533829 秒 |
| 独立 Lean kernel | **PASS**，exit 0，28.485522 秒 |
| 实际审计声明与直接边 | **16** 个声明，**893** 条直接边 |
| 源码轮次 | **2**：原输入失败一次，四处 proof 修复后通过 |
| 分类 | 必要旧证明修复与验证，不计新增原公式或新的完整四 gates 证明 |

两模块全部审计声明仅使用既有基础公理 `propext`、`Classical.choice`、`Quot.sound` 或其子集。自动生成内部 proof 已纳入主模块审计。无新增 axiom、sorry、admit、native_decide 或 unsafe。

工具链保持 Lean `v4.33.0-rc1`，Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`；实际命令及日志哈希见检查点关联 receipts。这里没有把局部定向验收称为整个生产根的 clean build。

| 文件 | SHA-256 |
| --- | --- |
| `P5OriginalWPhysicalDyadic.lean` | `29a09c8282bdf251fbfc35ffdbf61689f01d47f1c87ca81fca91756011f89b19` |
| `P5OriginalWPhysicalDyadic.olean` | `c5f23d44023dfb4d623610d84df37e9b480a1845f941ae3ec6ea61ea4446d515` |
| `P5OriginalWPhysicalDyadic.ilean` | `d2f75d782909b25c55695471ac95d3db0cadda33b8dca5cfa71c987f419a2ce0` |
| 修复后的 `P5UniqueHalfOpenDyadicFactors.lean` | `d28a24f92b0704a85313805ac89ab2368b207d9a7fec42f38cd10a531f3b6312` |
| `P5UniqueHalfOpenDyadicFactors.olean` | `fb67eeb0760f2fe3f2af57f5dfedaac15fa86324f1a1116d54425430612058c7` |
| `P5UniqueHalfOpenDyadicFactors.ilean` | `16a146da8314d52387adeb7a16bc1575b033228da79f79c7f43ae1b87aba99ae` |

## 7. 来源绑定、归档与交付的独立状态

本轮已逐项核对的有限来源记录为 **25 组 source/object binding**：C12 已验收的22组、两个本轮实际对象和新增明确列举的旧 `P5ZU1011OriginalFifteenMediumNumericGates`。另有 **3 个 runtime-only 对象**：`ActualSmallRosser`、`SmallRoughAttachment`、`Part3DistributionTargets`。实际绑定报告为 PASS_WITH_EXPLICIT_SOURCE_PROVENANCE_LIMITS；逐项哈希与来源证据见 [checkpoint.json](checkpoint.json) 及其 manifest/report。

NumericGates 找到精确历史 compiled source 与实际 olean 的绑定；采用修复后 compiled blob `2f1d3adac0361c0fbebaa57605ade4ee341e414a`，不采用编译前 blob。`Part3DistributionTargets` 本轮实际对象 SHA 为 `55af2133b4f6910088f909d5642f354c367a6cc6d9e5d7814a547550b41ab907`，但有界历史检查未取得其编译输入来源；当前同名源码不因此被反向认证。

3 个 runtime-only 项的实际对象及其现有证据可以核对，历史 compile-source provenance 缺口仍须明示。有限 named binding、上述两个模块的直接边审计和独立 kernel，均不表示完整 production transitive DAG 的源码认证。

归档已包含两个本轮真实 `.olean/.ilean`、精确源码、失败旧输入、审计与回放证据；仍是依赖既有固定环境与 donor 的增量包。隔离恢复后，两模块的审计与独立内核日志均与首次验收逐字一致；下载校验逐项核对了全部 63 个清单条目的大小与 SHA-256，增量包实际为 435,572 bytes，已完成保存。Archive SHA-256 为 `8add1aa698914dcc721c41803e979bc5659745c679086b699740cb1b4a4e1174`，manifest SHA-256 为 `cd1e1612e1b0af71571f3e39ce26be1cff5aaba062e60d30a111210946fa3613`。各项实际回执由检查点分别记录，Git 身份由本文件所在的实际提交历史确定。

**Release 本轮未尝试。** 沿用既有 checkpoint 的上传能力/网络及此前审批阻断记录，没有新增 Release probe、登录或上传动作；不把历史检查写成当前轮的新检查，也不把归档保存或 Git 提交混称为 Release 已发布。

## 8. 剩余成本比较和终端增量

本轮直接复用 C10/C11/C12 原系数链及旧 whole-W gates，修复并验证已存在的 dyadic proof，只增加一个实际 carrier 消费接口。完整同 mesh geometry/gates 连接需要处理旧存在结论的信息输出；重新构造 dyadic、重证 monomials 或建立更弱系数族没有当前净收益。全解析消费者的剩余成本仍未知，不能用本轮局部编译秒数推算整个 F086 完成时间。

| 项目 | 本轮状态 |
| --- | --- |
| C10 原物理身份、一界和固定 atom scalar norm | 复用已验收结果 |
| C11 实际正整数 endpoint 支撑 | 直接消费已验收原证明 |
| C12 同实际三系数对 N 互素 | 保留；不虚报为本轮主 proof 直接边或完整 Medium 实例 |
| 旧 half-open dyadic 供应者 | 四处 proof 修复后 strict / audit / kernel PASS |
| 原 Wsum → 实际三块 `factorCarrier` 精确 signed 身份 | **本轮关闭的1个必要祖先，首次 strict / audit / kernel PASS** |
| 同 C10 witness 的 geometry / four-gates 信息接线 | OPEN；本轮未另选 mesh 或添加调用者假设 |
| 完整 scale/residue/U/V/alpha/beta、UniformAuxiliarySW | OPEN |
| 对数 chart bank 成本、原 selector / wall / collision 支付 | OPEN |
| 实际 signed Medium / PP、density、原 h1011 | OPEN |
| F086 与 S1 终端 | OPEN；新增根闭合0 |
| 新增必要有限数值覆盖 | 0 |

终端增量为：**S1 / F086 → 原实际 W 的三因子表示 → 本轮解除从原 product carriers 到 Part3 dyadic carriers 的有限表示缺口 → 原同族 Medium / PP / h1011 消费链。** 其余几何、解析和独立误差前提没有被隐去。下一步仍应从同族消费者的真实未支付前提选择最小必要工作，并优先复用当前已验收的有限表示。

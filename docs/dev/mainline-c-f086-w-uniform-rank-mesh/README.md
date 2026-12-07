# 主线 C7：原 W 行在 N 前固定 rank 与 mesh

**状态：SOURCE_ONLY / UNCOMPILED。** 本轮只有源码实现和源码层面的数学/范围复核；没有新的 Lean 编译、公理审计、内核或归档恢复 PASS。C6 已取得的历史验收记录保持不变，C6 对象归档仍为 UNCONFIRMED。

## 本轮解决的源码缺口

冻结 `coefficient-appendix.tex` 第255–257行要求先固定 rough-rank 上界 J，再使 `(J+2)τ` 小于剩余 reserve，最后让 N 变化。C6 已提供固定 rank 的实际 W 家族恒等式，但仍要求调用者交付当前 rank 的 `hmesh`。

本轮只对同一原 selected W row 实现这一参数顺序。新增 `P5OriginalWUniformRankMesh.lean` 一个模块，3个公开声明，0个新定义、0个私有 helper，直接 import 只有 C6。

| 声明（namespace `ImbalancedChen.P5Z.OriginalWUniformRankMesh`） | 源码中的用途 |
|---|---|
| `selected_W_row_retained_rank_le` | 对原 retained rough 支撑证明原 J 足够，不新增 caller rank 假设。 |
| `exists_selected_W_row_uniform_mesh_budget` | 在 N 之前选一个 mesh，为所有 `r≤J` 供应原 `(r+2)*meshStep≤delta`。 |
| `exists_actual_outerSigma_uniform_rank_mesh_W` | 同时返回实际 rank 覆盖，并直接调用 C6 的完整固定-rank W 消费者。 |

这些声明目前均为待 Lean 验收的源码候选。

## 采用的原推导

令 `rho = nu * epsilon^2`，`ell = physicalResidual wPolicy B eta`，`L=N^ell`，使用原定义

\[
J=\operatorname{rankBound}(\nu,\epsilon)
 =\left\lfloor\frac{5/8}{\nu\epsilon^2}\right\rfloor_+.
\]

原 `canonicalSlots_original_upper_gates` 和 `canonicalSlots_prod` 给出同一个 retained d 的严格总积截止 `d<L`。原 `retained_pow_primeFactors_card_le` 给出粗糙素因子的乘积下界。W 行的原 cap、正的 reserve 与 `Tplus≥0` 保证 `ell≤5/8`，于是

\[
N^{\rho\,\omega(d)}\le d<L=N^\ell\le N^{5/8}
\quad\Longrightarrow\quad
\omega(d)\le J,
\qquad \omega(d)=d.\mathrm{primeFactors.card}.
\]

现有 `actual_rough_rank_bound` 要求真实 `t∈tuples`，C6 的加宽 prefix 行并不自动满足它，因此本补丁使用上述原总积条件完成必要适配。没有增加 tuple-membership、full-Dwell 或 caller `hRank` 前提。

由原 `epsilonBudget` 与 `cutoffMin_le_cell` 得 `rho≤zeta`，再使用现有 `tendsto_logPrimeMeshStep` 选择一次

\[
(J+2)\operatorname{meshStep}\le\delta.
\]

meshStep 非负，所以每个 `r≤J` 满足 C6 所需预算。源码的量词顺序明确为 `∃ mesh`，然后才是 `∀ N>1`、rank、prefix、A 和 smooth 参数。

## 保持的范围

第三个声明最后的全部局部 `let`、逐 atom 三项一界和 literal `outerSigma`/W 求和结论，与 C6 在忽略缩进空白后完全一致。原 hsep、endpoint/xi reserves、A 区间、small/prefix/retained 支撑、`(-1)^r`、rank-parity β、smooth 权及 residual/group 阶乘因子都保留。尤其仍有

```lean
Fret q = if Squarefree q then retainedRoughTest N cap w Z L H q else 0
```

`d=1`、rank=0 和 `rho=zeta` 的退化 mesh 没有被排除。本轮不对 rank 求和，不给家族总 scalar norm，不建立全 prefix/policy 覆盖，不消去全局 Squarefree，不证明 wall、SW、PP、density 或 h1011。

## 复用与成本选择

基线：`7b1e17c71f6ba93bd84c31d7493e6a0a621e9e66`，分支 `codex/mainline-c-f072-20261201`。原公式锁 `short@3d34cbc3cd9982c6664e3666f6edf6299f45a458` 和论文 `b09e5791235ea2249ebc100db9d728251b276efa` 不变。

采用 `MINIMAL_ADAPTER / INTEGRATE_OR_REUSE`：复用原 rank 定义、retained 总积支持、素因子乘积下界、mesh 收敛和 C6。没有重证 rank/mesh 理论，没有建立更强的 full-Dwell 接口，也没有把 padded prefix 强行归入真实 tuples。项目既有供应者足够支持这条源级推导，外部 PaperLib 检索在此停止。新模块的编译成本未知；没有重建整工程、重复编译旧模块或新增数值认证批次。

## 验收与阻塞

- 六个编译服务在2026-12-08本轮的有界可用性核查中均不可用：Slava/P1 为 `Session terminated`，其余四个返回429。本地没有 Lean/Lake。
- 新 Lean 模块未编译；新公理/内核/真实 proof-value 依赖审计均未运行。准备的 audit 文件和 replay driver 不是验收结果。
- 已完成源码数学/范围复核、C6结论的空白归一化比较、声明数量/禁止机制筛查；这些仅是静态检查。
- C6 的完整对象归档仍未确认，本轮没有新对象包或 GitHub Release，未改写其历史验收状态。

### 定向验收入口

服务恢复后先检查 C6 工作目录中的 `archive-metadata.json`、`restore-acceptance.json`、`cache-gates.json`；上一轮归档提交未返回任务ID，不能盲目重放或声称失败/成功。保留最后可用对象。

确认原缓存与工具链可用后，以下命令只针对一个新模块；`/path/to/checkout` 应替换为本提交的实际检出目录：

```bash
python3 /path/to/checkout/docs/dev/mainline-c-f086-w-uniform-rank-mesh/replay.py \
  --source-dir /path/to/checkout/docs/source-only/20261208-f086-w-uniform-rank-mesh/src \
  --c6-root /workspace/c-f086-w-physical-family-W-20261207 \
  --project /workspace/goldbach-line-c \
  --output-root /workspace/c-f086-w-uniform-rank-mesh-20261208
```

该入口先核对候选源SHA、C6源/对象SHA、Lean版本和mathlib/goldbach固定revision，再使用新的隔离输出目录做 strict compile、完整类型/公理/实际直接依赖审计与新模块 kernel。任何旧目录存在或前置不匹配都会停止，不自动删除或重建缓存。实际导入对象与源绑定仍须在正式验收时核对；C6历史归档缺口不由本脚本伪填。

通过后继续复用已实现的 `lean_cache.py@aa43d92eeedb77234f4ab1a4be7aad9dab27341e` 归档实际 `.olean/.ilean`、核对checksum并在隔离目录恢复；Release上传及读回另记。这一步未执行，不以日志或manifest替代编译对象。

## Terminal delta

| 项目 | 本轮记录 |
|---|---|
| 活跃目标 | S1 的原 hLower 路径；F086 系数表示的必要祖先。 |
| 直接消费者 | C6 `actual_outerSigma_fixed_rank_mesh_W` 的 `hmesh`。 |
| 前置缺口 | C6行支撑的原rank上界适配，以及在N前选择一次共同mesh。 |
| 源码变化 | 两项候选供应者和一个实际C6调用，保持原物理结论。 |
| 已验证状态变化 | 0个新verified ancestor；待真实编译验收。 |
| 原F／S1终端新增闭合 | 0／0。 |
| 新认证有限覆盖 | 0。 |
| 后继 | 先补C6归档状态并验收本候选；数学仍只沿原F086必要消费者推进。 |

最终 `P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers` 的 `h₁₀₁₁` 仍未实例化。该候选不能作为联合 U10+U11 eventual 上界或完整 F086 闭合。

# 主线 C：F086 实际平滑权重与固定 W 卷积

## 已完成的推进

**本轮三个主声明已通过严格编译、公理审计与独立内核。新增完整原式 F 闭合数为 0，S1 终端闭合数为 0。**

沿用分支 `codex/mainline-c-f072-20261201`，基线
`077b684a52498503ffd67cfc5ee07cd9ad633548`。公式锁、原稿与稿外输入边界保持原样。

| 声明 | 本轮实际结果 |
| --- | --- |
| `smoothWeight_actual_physical_product` | 在原 t/e/d 支撑上，同一个 G 作用于完整物理模数，恰好等于原四个 prefix smooth 因子的乘积。 |
| `actual_outerSigma_eq_smoothWeight_rank_beta_fibres` | 对任意 q，原 outerSigma 等于 G(q) 乘原 rank / common beta 纤维和；原 retained-rough 支撑逐字保留。 |
| `W_whole_atom_smooth_beta_regroup` | 同一个 G 进入原固定 W 三组 gamma，并经真实 smallRoughRho 附着同一 beta；三个新系数仍有绝对值一界。 |

前两条在 `ImbalancedChen.P5Z.OriginalWActualSmoothWeight`；第三条在
`ImbalancedChen.P5Z.OriginalWWholeAtomSmoothConvolution`。
`direct-dependency-graph.json` 分开记录三个声明的 type 与 proof-value 直接常量边。
实际 all-q theorem 消费上轮原 fibre identity；W theorem 消费旧
`W_whole_atom_beta_regroup`，实例化其测试函数为 `G * H`。

## 最小构造与范围

只新增 `primeSmoothWeight`、`smoothWeight` 两个任务专用定义，以及原 prefix 素数集的缩写。
G 按带重数的 `primeFactorsList` 定义，零处取零，故全自然数上完全乘法且介于 0 与 1；
G(1)=1，原 small 支撑上 G(e)=1。
在原 retained-rough 支撑上，粗素因子都低于四个 prefix 下界，也得到 G(d)=1。
因此实际完整模数上的 G 正好保留四个原 smooth 因子。

加权 W 证明只重新实例化旧消费者，没有另建 weighted-word/tensor 框架，也没有重证归一化或排列计数。
原 computed groups、`(-1)^r / M_res`、三个 within-label factorial、按原 rough rank 选定的 beta、
完整模数上的 `Squarefree` 与 H 均保持原位置。beta 为零、rough rank 为零和重复 rough labels 都包括在内。

实际 all-q theorem 比上轮显式新增 prefix 不交前提。新投影桥从原 W alphabet 不交条件供应它，
而既有 W 几何在其原条件下供应 alphabet 不交；这里没有宣称任意重叠 prefix 盒都满足该前提。
W 加权 theorem 本身仍只用旧 `htrace`、`hdis`、`hcut`，不引入新解析假设。

**两条等式的整个物理系数组装仍未完成。** W 的 H 类型是 `ℕ → ℝ`，依赖完整模数。
原 retained-rough selector 的具体编码，以及原 physical fibres 到固定 rank/label W 原子族的对应，
仍须构造并证明。原 `outerCells` 只给 padded 端点条件与固定 W trace，不能据此删掉原 rough selector。
这也是本轮注释与审查明确保留的边界。

## 验收证据

- 两个最终源码通过 `lean -DwarningAsError=true`，源 SHA256、Git blob、olean 与 ilean 逐项绑定。
- 两模块分别通过 `leanchecker --verbose`。
- 三个主声明的传递公理均只有 `propext`、`Classical.choice`、`Quot.sound`。
- 实际 Lean resolver 对两个新对象及三个直接旧依赖逐项测量；旧依赖源码 Git blobs 与当前固定基线一致。
- 继承上轮平滑依赖验收记录；未将旧依赖记成本轮全部重新编译。
- 审计脚本曾因 pp.all 的 universe 后缀触发字符串比较失败；原 Lean 审计命令 exit 0。
  修正名称解析后继续核验，未更改证明。原日志与该过程记录均保留。

工具链仍为 Lean `4.33.0-rc1` / `62eed1db4d67327ec8120be05f1a1b0847d74561`，
mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。
源码沿用既有隔离 `source-only` 路径约定；真实编译、内核与恢复状态见本轮 receipts。
这里不宣称 production 根的全依赖 clean build 或传递 DAG 已验收。

## 对象保存与恢复

复用现成 cache 工具 `aa43d92eeedb77234f4ab1a4be7aad9dab27341e`，未另造备份系统。
增量包实际包含两份新 `.olean/.ilean`、精确源码和审计附件。
它依赖原 C/B 缓存、上轮物理平滑行对象与锁定工具链；不是完整依赖包。

原工具 backup / inspect / restore / byte verify 全部通过；随后在新恢复目录执行实际 resolver、
声明/公理审计和新 W 消费者 kernel replay，全部通过。两个新对象从包中恢复，三个旧依赖沿用已验收对象。
恢复后的审计输出与构建时逐字同 hash。
selected-files 工具报告的 `lean_verified: false` 未被改写，额外 Lean 验证由独立真实命令记录。

归档文件：`f086-w-smooth-convolution-20261207.zip`。
SHA256：`a2c3b48f3a723ba953ccdc5ae2eedfc47f28c797d8d664f48e417d2fc0837456`。
Manifest SHA256：`f5bf8f5b50310b8f825af2d9106a4f6767b3fe6ee09fa9685656fe9642270cb9`。
实际对象包已保存持久副本，编译环境中的可用副本保留。
GitHub Release 仍未发布：现有 connector 无 create/upload 接口，本地 gh 未登录，编译环境无 gh。
这只影响 Release 发布，未将其误报成上传成功。

## 后续仍在原范围内

下一步是原 retained-rough selector 的具体编码与实际固定原子对应，使本轮两条等式真正组成原系数消费者。
随后仍有 crossing/order/rough-wall 的全族覆盖预算，以及同一实际系数的 SW、signed PP、密度预算。
终端消费者为 `ImbalancedChen.P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers`
的参数 `h₁₀₁₁`，再到 `eventual_D12_of_joint_suppliers`；本轮尚未实例化。

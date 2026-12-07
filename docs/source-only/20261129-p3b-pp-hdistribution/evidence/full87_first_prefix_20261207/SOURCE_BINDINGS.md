# 原 Full87 首前缀接口：v2 源码绑定

日期：2026-12-07（Asia/Shanghai）。原 A 上下文两目标验证：**PASS**。
原 B 定义展开检查：**BLOCKED**（Slava `Session terminated`，未执行）。
本文件分别记录本次真实验收和既有供应者，不把历史验收计作新目标验收。

## 固定版本与已验证源码

| 项目 | 固定值 |
|---|---|
| B commit | `18cb8a6d2dae2c885a8be6084e09cfa05480175e` |
| A 当前 commit | `f81c00e9b5d2ae48b67c81802724eae1afbd554b` |
| A 已比较历史 checkpoint | `ffa1886656a1bd9f47dde64fdddccabf60fbe898` |
| Lean | `4.33.0-rc1` |
| Mathlib commit | `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1` |
| Goldbach dependency | `09b97db5764ade1246bfb77206baa1b124760958` |

| 本次已验证源码（相对此目录） | SHA256 |
|---|---|
| `../../ImbalancedChen/P3BOriginalFull87HistoricalFirst.lean` | `55b6b1d56095848abcc60d266547569d805cf92761dd7abdc2c77f7dd23cef7b` |
| `../../ImbalancedChen/P3BOriginalFull87TagPreservesFirst.lean` | `988167ba61a6066598e2078e96719030e099c2341ee23b41626877793f9e71fb` |

本次验证 overlay 同时选择这两份 v2；v1 仅保留为历史成本比较。
公共命名空间均为 `ImbalancedChen.P3BOriginalFull87FirstPrefix`。
下文 `width` 始终是 `P4AOriginalFull87HistoryCore.width`，不是 B 外层上界
终端另行选择的 smooth width；`keep`、`tag` 始终来自
`P1Full87ActualCompilerReads`。

## hfirst：完整展开原定义

```lean
theorem keep_singleton_iff_historicalFirstTests
    (r n : ℕ) (d : P5OriginalCommonRefinedConstructor.OriginalData)
    (m N p : ℕ) :
    P1Full87ActualCompilerReads.keep
      (P4AOriginalFull87HistoryCore.width r) n d m N [p] = true ↔
    ordinaryRosserPrefixAdmissible false
      ((N : ℝ) ^ HistoricalThirdCoarse.initial (d.e : ℝ)) [p] ∧
    HistoricalThirdCoarse.firstStop (d.e : ℝ) d.m N [p]
```

右端逐字采用 B 原 `P3BActualTaggedRankTwo.historicalFirstTests`
定义体，代入 `(d.e : ℝ), d.m, N, p`。原 historical mesh 为 `d.m`，
与 actual finite fallback 的参数 `m` 不同。没有新增替代 predicate。

## htag：完整展开原定义

```lean
theorem tag_preservesFirst
    (r n : ℕ) (d : P5OriginalCommonRefinedConstructor.OriginalData)
    (m N cap : ℕ) (w z : ℝ) :
    ∀ p q p' q' : ℕ, q < p → q' < p' →
      p ∈ roughPrimeUniverse N cap w z → q ∈ roughPrimeUniverse N cap w z →
      p' ∈ roughPrimeUniverse N cap w z → q' ∈ roughPrimeUniverse N cap w z →
      P1Full87ActualCompilerReads.tag
        (P4AOriginalFull87HistoryCore.width r) n d m N (p*q) =
      P1Full87ActualCompilerReads.tag
        (P4AOriginalFull87HistoryCore.width r) n d m N (p'*q') →
      P1Full87ActualCompilerReads.keep
        (P4AOriginalFull87HistoryCore.width r) n d m N [p] =
      P1Full87ActualCompilerReads.keep
        (P4AOriginalFull87HistoryCore.width r) n d m N [p']
```

这正是 B 原 `P3BActualTaggedRankTwo.preservesFirst N cap w z keep tag`
的定义体，代入同一 actual keep/tag。仅把其绑定变量 `r,s` 改名为 `p',q'`，
避免遮蔽实际 family 参数 `r`；次序、membership、tag 等式与 keep 结论均不变。
两处文字展开与原谓词定义体的对应已作源码核对。原 B 环境的单独 `Iff.rfl`
检查因 Slava 返回 `Session terminated` 未执行，状态为 **BLOCKED**。
该检查没有通过结果，不能由下述 A 上下文证明验收代替。

## 已读源码绑定

A overlay 前缀为
`verification/p1a-line-a-20261130/sources/ImbalancedChen/`；A root 前缀为
`ImbalancedChen/`。下列首前缀链的 A 当前 blob 与上述历史 checkpoint 一致。

| 模块 | 路径类别 | Git blob |
|---|---|---|
| `P1Full87ActualCompilerReads` | A overlay | `468d5233ed8bd6c1af22008c8654e529956372de` |
| `P1Full87ActualFiniteEighth` | A overlay | `daec42bdef63d9e2a05556571dec486c9b696f15` |
| `P1HistoricalFifthFiniteFallbackLaterPreservation` | A overlay | `816f890a727911aecc50b4670b1cf85e411727be` |
| `P1HistoricalFifthFiniteFallbackLateLedger` | A overlay | `032e9f7119a0df3648d691ead985750baaeefe17` |
| `P1HistoricalFifthFiniteFallbackSignedTree` | A overlay | `e36d172f5345908cd9da95f3aa294af4bc2f4dfc` |
| `P5OriginalCommonRefinedConstructor` | A root | `3d40981e52c1a6e4e2af91d723adfa556ec8e90a` |
| `P5OriginalCommonRefinedPreservation` | A root | `0e4a39beb69a8b720e50109cc9534ff61ed515fe` |
| `HistoricalThirdCoarsePolicy` | A/B root | `1b84fc59eb4886250e8203ff94722c8229f555b2` |

两个 B 原谓词所在源：
`docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/P3BActualTaggedRankTwo.lean`，
blob `71b938a0a74ae4474431e022d9fa4b654c4ff2e1`。

htag 使用 Mathlib 原 `Nat.perm_primeFactorsList_mul` 与
`Nat.primeFactorsList_prime`。其固定源为
`Mathlib/Data/Nat/Factors.lean`，blob
`292355d305be37499c8415d15b430aa241132c9b`。这是 B 原
`P3BActualCompactRankTwo` 私有 `pair_factors` 的同一 Mathlib 论证；
v2 直接在已有局部排列证明中使用它，不导入该 B 模块，不新增公共 helper。

## 既有对象与本次验证边界

根代理的 P1 定点核验报告以下五个对象均存在，且 SHA256 精确匹配历史验收：

| 对象 | 字节数 | 历史与 P1 当前匹配的 SHA256 |
|---|---:|---|
| `P1Full87ActualCompilerReads.olean` | 845576 | `b3d4eaac086c3fa59e3b658a8df879f741a5379356f5a96bf39a8bbf5d929a9b` |
| `P1Full87ActualFiniteEighth.olean` | 187520 | `e7f65de2d3bfd04e4f781a901e0236434b971c4661ec6cf4121907f91a647936` |
| `P4ACommonPolicyTaggedCompiler.olean` | 129864 | `a06ca0e4e111db5aca63bb0a002b0da70f80c6f4537bf508efabd29efaf0b406` |
| `P4AOriginalFull87FiniteEighthCap.olean` | 464352 | `b26358753c63f87ddc99ed06c7a779dbf78c4b655fef4f6235c23500986ffacf` |
| `P1SavedSixthFirstKeyBinding.olean` | 434624 | `eb5ab3252e80ebaf529ce40fd50c9d26f70be1cfd5a3e7c271ab53e5d58fd607` |

CompilerReads 历史 receipt：
`verification/p1a-line-a-20261130/evidence/P1Full87ActualTaggedCoefficient/VALIDATION_RESULTS.json`，
blob `accff0455d2e86df6355eeeef548a98527110a33`；供应者源 SHA256 为
`5bc576b4b754e834c588964b24c5da7c5e454ad8645c495031b69f99a1935df9`。
历史 normal/kernel 成功是原供应者的验收，不是新 v2 的验收。

v2 的直接 import 为：hfirst → 原 `CompilerReads`；htag → 本次 v2 hfirst。
本次实际证明验证上下文是完整原 A 对象环境。A 的 `rosserAncestor` 等定义在
`FinitePrimeGeometryCore`（blob `fe7756f82e10c5ddf2f163535d35f0cb17d688dd`），
由 `FrozenRosserPolicy`（blob `5543882ed9471af3c484327c53951edfcf598eb6`）导入；
B 旧 `FrozenRosserPolicy` blob 为 `94034e7c11f4abf4d888926459d1717ace8d294f`。
已核定义体一致，但定义模块与 import 布局不同。

因此，已经通过的 A 上下文证明验证不表示 A/B 二进制对象已能混用，也不表示
完整 B 上界 consumer 已与这两份新对象联合编译。B 单独定义展开检查为
**BLOCKED**；完整 B consumer 联合编译未执行。

## 本次真实验收与产物

主结果：`VALIDATION_RESULTS.json`。
任务回执：`P1_TASK_RECEIPT.json`；归档回执：
`ARCHIVE_RECEIPT.json`。
实际 P1 task ID 为 `job_1171df5c267f437aa4a69a53661e6bf9`，状态
`succeeded`，exit code 0。工作目录为
`/tmp/b-firstprefix-v2-20261207-22jb8fyk`。

| 已验证目标 | strict 编译 | 独立目标 kernel replay | 新 olean SHA256 |
|---|---|---|---|
| `P3BOriginalFull87HistoricalFirst` | PASS，25.768 s，exit 0 | PASS，8.641 s，exit 0 | `c0f109bf3dbd1cc12d279886f62ec6ac67351a7c2b24bf01eb7724fb117fc3d7` |
| `P3BOriginalFull87TagPreservesFirst` | PASS，7.197 s，exit 0 | PASS，8.279 s，exit 0 | `af578e9d22c57f210204497cecaf82f153837305f768c51b258da262be81335d` |

两次 strict 编译均使用 `warningAsError=true`，日志为空，直接 import 对象前后
一致。以 `tag_preservesFirst` 为根的实际依赖审计 PASS（22.260 s，exit 0）：
访问 18887 个声明，其中 1184 个项目声明、62 个项目模块；8 条指定旧供应者
全部实际到达，`unresolved=[]`、`source_helpers_absent_from_proof_expr=[]`。
公理仅为 `propext`、`Classical.choice`、`Quot.sound`。

恢复导入检查 PASS（6.336 s，exit 0），恢复后的两个目标为真实文件。
归档 `full87-firstprefix-20261207.zip` 为 834343 字节，SHA256：
`dc197ef6006146ab58ab3aeee282eac5cafc34fa0ac1a6f6cf6e6c425906dae9`。
归档与本地回取的 ZIP 完整性、全部 payload hash 核验均 PASS。
归档不是整个依赖包；本次没有全项目 fresh build，也没有重放全部传递依赖的
kernel，更没有完成完整 B consumer 联合编译。

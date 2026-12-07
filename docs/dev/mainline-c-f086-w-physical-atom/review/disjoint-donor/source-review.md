# ActualPrimeDisjointLabelProducts：实际验收源码复用审查

## 结论

本轮应冻结并继承历史 B 验收源码，而不是把 C HEAD 源码与旧对象配对。实际源码为 `7eb4bfbc5f2d3c01ff43352ba904a87f5a6f12d0520daf442798244de428d508`，Git blob `a52f9a6f6f3f8a88b5060c237fc8ccdd134fa7d8`；其历史 `.olean` 为 `ac9df512db5f382d0d5947aae63a27238242aca543fb37d47dae8d65653e87b8`。原 manifest 在同一模块条目及 compile/audit/kernel 三条检查中绑定了这些源码和对象哈希。

定向取证重新读取了源、对象、三份历史日志和 receipt 列出的两个直接导入对象。全部哈希匹配。只向本轮隔离 evidence 目录写入副本，未运行 lean、leanchecker 或重新编译。

## 与 C HEAD 的具体差异

固定 C HEAD `46b9d1dc0550410d1b4ec434afd106fd4920f35d` 的候选源码 Git blob 是 `601269f214bacbacb4df3fa0f5ea400624927aff`，SHA-256 是 `3ef2bc5c00818f7efa1f6b0eccbb5f7ecc8b687372567ad9dae9b3a5925add58`。两份源码的 imports、公开声明名称与顺序、所有公开声明在 `:=` 前的类型文本，以及全部公开定义均相同。只有三个 theorem 的证明体不同：

- `ImbalancedChen.actualPrimeSlotBox_forall`：把 `rfl` 分支匹配改成显式等式和 `subst r`，并显式指定坐标 `q`。
- `ImbalancedChen.actualPrimeVector_split_product_eq`：局部 filter 辅助式不再额外绑定 `DecidablePred`；对保留/排除两种谓词分别写出四个 filter 等式，再复用同一 `List.Perm.filter`。定理的素数、标签归属、产品相等假设与两个产品相等结论均未变化。
- `ImbalancedChen.actualPrimeLabelBlockProductSum_eq_product_sum`：在副本 `hps'` 上改写 slot membership，显式填写 replicate 参数；末步 `sum_image` 改为 tactic 写法。产品集合、完整产品映射、disjointness 前提及有限和结论均未变化。

这些改动是 Lean 证明兼容处理，没有增加数学假设、更换 selector、阶乘或被计数的产品集合。

## 本轮实际消费的接口

`ImbalancedChen.actualPrimeLabelBlocks_moebius_fibre_disjoint` 的声明和证明体均逐字不变。它仍在原各标签 prime-set 及不同标签互不交的条件下，给出完整 Cartesian 产品纤维的原 block 阶乘归一化：`mu(r*n) * raw / M` 等于产品 image 上的 `mu(r*n)` 指示项。本轮固定 outside 参数为 `1`，因此保留原 rough `mu(d)`，没有把 small beta 的素因子符号混入原 rough rank sign。

其输出没有为原 rough retention、完整模数 squarefree 或完整 atom family coverage 提供替代假设。本轮消费者继续保留这些各自应有的条件。

## 验收文字的准确范围

原 compile 检查 exit 0，compile log 为空；该 compile 命令没有显式 `-DwarningAsError=true`。原 audit 命令带此选项，exit 0，日志为 `OWNED DECLARATIONS AXIOM AUDIT PASS: 15`。原 leanchecker 检查 exit 0。这里只继承这些准确历史记录，不称为本轮重新 strict 编译或新的 kernel replay。当前 C4 消费者的 fresh strict/kernel 验收由根任务另行记录。

原 manifest 的 `parent_commit` 是批次上下文，并没有单独的 compiled-source commit 字段。本审查固定实际源路径、字节、SHA-256 和 Git blob，不将它冒称为 C HEAD 源码或擅自补造源码 commit。

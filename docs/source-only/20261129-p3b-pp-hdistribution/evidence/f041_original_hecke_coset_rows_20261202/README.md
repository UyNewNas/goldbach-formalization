# F041 原全部 cusp 的抛物陪集与整数提升

右乘任意原整 cusp 矩阵后，实际抛物左陪集与满足原整除门的有向 primitive 底行一一对应。符号归并保留中心 \(\{\pm1\}\) 的作用，权二所需零分母行同样进入双射。该行存在当且仅当 \(N\mid g_{10}\)，其唯一底行是 \((0,1)\)。实际无穷 cusp 始终有此行，实际 cusp-one 的此行只在 \(N=1\) 出现。[陪集双射及原对角](../../ImbalancedChen/Part3OriginalHeckeCosetRows.lean)

整数分母使用全部提升 \(D=u+Cj+CN\ell\) 和原整除门。已核验双射覆盖负整数，且门仅依赖原两个有限剩余类。[整数提升及门](../../ImbalancedChen/Part3OriginalHeckeCosetRows.lean)

实编、八个公共根公理审计、两个实际 cusp 的零行实例、负整数提升实例和独立内核回放均通过。五条原定理陈述逐符号核对。[验收回执](compiler/final_verification_receipt.json)

F041 仍为 OPEN，冻结公式新增闭合数为 0。该双射供下一步把原 slash Poincaré 序列按正物理分母分组。

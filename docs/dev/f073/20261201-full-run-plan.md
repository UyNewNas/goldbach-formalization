# F073 全量证书续跑计划（2026-12-01）

执行结果：2026-12-01 已完成 F073 全量数值证书和实际 sourceBank 恢复积分下界。98,668 IDs、pending=0，Final 严格编译和独立内核重放通过。完整结果见 `20261201-full-result.md`；F072/F075/F043 继续独立保持 OPEN。

## 锁定目标与授权

按用户本轮七项要求继续既有 `mainline-c-20261130`，保留原始 sourceBank、mask、cap、clip、floor、2^80 归一化和目标分子 5900940623085383187303。数值验证与 F072 W 许可、F075 物理系数、F043 同 rho 义务分开。禁止新增公理及 sorry / admit / native_decide / unsafe；Python 仅负责生成、调度、归档。

## 现有供应者与运行决策

基准 HEAD：4aee0d25c4350102779fb6bf208fd78670a9db89。复用 RestoreCache、sparseRestoreFloor_le、RestoreBatch.finish、sourceRestoreTotal_sound，以及全部已认证 log/CDF 和有效生产块。P1 现有目录 `/workspace/mainline-c-starts-beta-20261130` 保有源文件、oleans、回执和全部编号库，不重新生成或校验已通过的数值叶。

保留已验证的 2048 行生产块、128 行内部证明、32 叶 shape 子证明。512/1024/2048 已通过基准，4096 编译曾于 540 秒超时；不声称所有配置下的最优。三 worker 请求未启动即因当前内存 headroom 不足被服务拒绝；采用两 worker、21000 MiB 作业限额，单 Lean `-M10000` 保持原回执指纹。每个外层作业最多 3600 秒，内部启动预算 2700 秒，每阶段超时 420 秒，排空 active 后重新恢复差集继续。

## 执行与验收

- [x] live `--state-only` 验证 44 份回执：12,859 distinct IDs，85,809 pending；log 43,157/43,157，CDF 555/555。
- [x] 连续执行 `--target all`，只调度未验收依赖与生产块；每块必须严格编译、公理审计、独立 leanchecker 全部通过。
- [x] 每个作业结束检查实际退出状态与日志；CHECKPOINT exit 0 不代表完成。验证失败先定位原因，不重复无效重跑。
- [x] 完成所有 49 个生产块，并通过 Final：`sourceRestoreTotal_bound` 和 `sourceRestoreIntegral_bound`。要求 pending=0、verified IDs=98,668、Final 有有效回执。
- [x] 归档源码生成器、数据指纹、编译及重放回执、严格总和、已验证最终声明；复核当前 git HEAD 后提交，不覆盖其他会话。
- [x] 将 F072 / F075 / F043 剩余独立义务与本数值结果分别报告，不将数值完成等同于 hLower 完成。

## 主要失效检查

验证旧回执的源码/olean/provider/toolchain/dependency 哈希；拒绝重复编号或 legacy 重复支付；失败/超时不写有效回执；断点恢复用全集减已验证集合；最终比较通过 Lean 定理而非 Python 加总。

运行前恢复：Mathlib package paths 必须在项目 `lib` 之前；2026-12-01 preflight job_92984b0b90a04aab82e4ab7384583116 严格导入成功，四个 external provider 的实际导入 hash 与 baseline resolver 相同。最终有效续跑 job_09bcba0b5cdb401399098098eea88219 使用 21000 MiB。此前未启动资源请求和导入路径错误均不计进展。

后续资源决策：P1 的 admission headroom 包含上一批遗留的 clean `.olean` 文件页缓存。当前数值作业结束并完成新 preflight 后，只以 `posix_fadvise(DONTNEED)` 释放可回收的编译文件页，不删除/重写任何证书或依赖。观察实际剩余内存后允许三 worker、30000 MiB aggregate RSS 的连续验证；单 Lean -M10000 与既有回执不变。该并发是资源实测，不先声称比两 worker 更快；服务会在 headroom 不足时拒绝启动。已排队：新检查部署及缓存回收 job_bce3b15164564e73926fc1f10c06bed1；三 worker 作业的实际状态另记运行回执。

实际完成：三段数值作业分别以 2、3、3 个 worker 运行，结束覆盖为 43,532、92,163、98,668，全部 exit 0；最终段完成 Final。121 个有效回执中，44 个旧回执保持不变，本轮新增 77 个。实际作业命令、时间及资源记录保存在 `checkpoints/20261201-fullbank-final-jobs.json`。最终归档通过独立只读复核，Python 核查仅计档案完整性。GitHub 推送因自动审批要求明确发布授权而暂停，未绕过；本地提交与数学验收已完成。

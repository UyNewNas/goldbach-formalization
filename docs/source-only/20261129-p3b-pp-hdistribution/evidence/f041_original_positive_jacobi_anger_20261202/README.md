# F041 原正谱奇数 Jacobi–Anger 展开

原 `intJ` 直接复用已验收权重模块。两条 Laurent 尾按非负指标重排，零项精确处理，偶指标相消。三个公开定理与存档签名一致。

- `generating` 保留两个 Laurent 尾及系数 `1/2`，对所有 `q : ℝ` 和 `Z ≠ 0` 成立。
- `sin_cosh` 保留 `2 * (-1)^j`、奇指标 `2*j+1` 和复参数 `z`，供原 strip 边界展开使用。
- `sin_sin` 保留实相位、系数 `2` 和相同 `intJ`，供原四分之一轮廓及低余弦项使用。

Lean v4.33.0-rc1 警告视为错误编译，两个直接实例、公理审计及 `leanchecker` 回放通过。图分别记录声明类型和证明值依赖。此轮验收范围为新增模块和指定导入环境。[编译与依赖回执](compiler/final_verification_receipt.json)

F041 保持 OPEN。还需核验实际紧支撑余弦 profile 及原余项投影的后续依赖。

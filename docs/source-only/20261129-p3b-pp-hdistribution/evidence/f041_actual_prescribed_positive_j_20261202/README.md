# F041 原同号 J 的常规与补谱变换

对原 `spectralTest ell Y`，常规项的 Fourier 变换使用原频率 `t/π`，系数为 4，对全部实谱阶数成立。补谱项保留 `0 ≤ a < 1/2`，其双曲余弦剖面的系数为 8。两个原式同时验证其 `dq/q` 积分可积。原常规零阶保留 `-8` 的阶数导数公式，并证明固定测试对所有阶数的 Schwartz 型衰减。

原变量、测试函数及 `heightFrequencyEquiv` 的定义逐字核对。直接测试覆盖字面 Fourier 频率、补谱积分和零阶。编译视警告为错误，核对声明图及公理，并分别内核回放两模块。[编译与依赖回执](compiler/final_verification_receipt.json)

原动态 native 对角接线及完整正谱标量仍待证明。F041 保持 OPEN。新增冻结 F 公式闭合数为 0。

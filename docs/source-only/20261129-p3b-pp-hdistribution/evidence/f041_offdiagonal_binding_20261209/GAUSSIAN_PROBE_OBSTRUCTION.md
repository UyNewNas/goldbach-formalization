# F041 非对角复用候选：原 Gaussian 探针的整段下界障碍

日期：2026-12-09（Asia/Shanghai）。源码基线：fb3d2dd5814c01de2dafbf3f63514830ce0c8639。

**性质：有界路线诊断中的数学推导；未形式化、未获 Lean 验收。** 本文只否定一个候选的统一逐点下界，不否定原 F041、S05、原文献大筛定理或现存几何非对角界。本文也没有证明下述标量权已被识别为 limitEnergy 的完整谱展开。

## 1. 从固定源码读取的对象

全部源码位于基线的 docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/。

- Part3OriginalRegularPreKuznetsovPolar.lean 的 physical，令其正则化参数为 0：
  \[
  \psi_r(y)=\pi y e^{-2\pi y}e^{ir\log(2\pi y)},\qquad y>0.
  \]
- Part3OriginalRegularGaussianWeights.lean 的 weight：
  \[
  w_K(r)=r^2e^{-(r/K)^2},\qquad K>0.
  \]
- Part3ActualOppositeContinuousWeight.lean 的 radial、radialProbe 和 probeWeight：
  \[
  R_t(y)=2\sqrt y\,K_{it}(2\pi y),\qquad
  P_r(t)=\int_0^\infty y^{-2}\overline{\psi_r(y)}R_t(y)\,dy.
  \]
  两个相同探针的归一化权为 \(\cosh(\pi t)|P_r(t)|^2\)。
  原 radial 的因子 **2** 必须保留；去掉它会把平方模缩小到四分之一。
- Part3OriginalRegularCompactSeedProfile.lean 的 compact_profile 给出原紧支撑 seed 等于对数窗口乘以上述物理 seed。该逐点身份不等于已证明完整谱极限或交换积分。
- Part3OriginalRegularGaussianEnergyBound.lean 的 limitEnergy 只定义显式几何对角项加 Kloosterman 尾和。energy_bound 的类型没有 RM、RH、谱族或谱测度。

六份下载源码的 Git blob 按实际 UTF-8 字节独立核对通过；精确身份见 SOURCE_BINDINGS.json。这里没有把源码存在或旧注释当作新的内核验收。

## 2. 精确探针公式

令 \(s=\frac12-ir\)。变量替换 \(x=2\pi y\) 得

\[
P_r(t)=\sqrt{2\pi}\int_0^\infty x^{s-1}e^{-x}K_{it}(x)\,dx
=\pi\,2^{ir}
\frac{\Gamma(\frac12-ir+it)\Gamma(\frac12-ir-it)}
{\Gamma(1-ir)}. \tag{1}
\]

第二个等式可直接推导，而不把它作为新增生产输入：

1. 使用 [DLMF 10.32.9](https://dlmf.nist.gov/10.32.E9) 的
   \(K_{it}(x)=\int_0^\infty e^{-x\cosh u}\cos(tu)\,du\)。
2. 对 \(\Re s>0\)，交换次序的绝对积分由
   \(\Gamma(\Re s)\int_0^\infty(1+\cosh u)^{-\Re s}du<\infty\)
   控制，因此
   \[
   I(s,t)=\Gamma(s)\int_0^\infty(1+\cosh u)^{-s}\cos(tu)\,du.
   \]
3. 令 \(v=u/2\)，再把偶函数余弦积分写成整线 Fourier 积分。代换
   \(q=e^{2v}\) 给出通常的 beta 积分：
   \[
   \int_{\mathbb R}\frac{e^{2itv}}{\cosh^{2s}v}\,dv
   =2^{2s-1}\frac{\Gamma(s+it)\Gamma(s-it)}{\Gamma(2s)}.
   \]
4. 代入 gamma duplication identity，得到
   \(I(s,t)=\sqrt\pi\,2^{-s}\Gamma(s+it)\Gamma(s-it)/\Gamma(s+1/2)\)，
   即 (1)。

原始积分在零端由 \(x^{-1/2}(1+|\log x|)\) 控制，在无穷端指数衰减。
利用 gamma 函数的模恒等式
[DLMF 5.4.3–5.4.4](https://dlmf.nist.gov/5.4)，以及
\(\Gamma(1-ir)=(-ir)\Gamma(-ir)\)，得到

\[
|P_r(t)|^2
=\pi^3\frac{\sinh(\pi r)}
{r\cosh(\pi(r-t))\cosh(\pi(r+t))}. \tag{2}
\]

在 \(r=0\) 取连续值 \(\pi^4/\cosh^2(\pi t)\)。公式 (2) 的右边非负；
它关于 r、t 各自都是偶函数。

## 3. 整段下界失败的精确原因

只从上述原定义构造标量候选权

\[
W_K(t)=\cosh(\pi t)\int_{\mathbb R}
r^2 e^{-(r/K)^2}|P_r(t)|^2\,dr. \tag{3}
\]

因 \(0<e^{-(r/K)^2}\le1\)，

\[
0\le W_K(t)\le W_\infty(t)
=\pi^3 t\coth(\pi t),\qquad
W_\infty(0)=\pi^2. \tag{4}
\]

证明 (4) 的积分恒等式时，对 \(t\ne0\) 使用

\[
\frac{\sinh(\pi r)}
{\cosh(\pi(r-t))\cosh(\pi(r+t))}
=\frac{\operatorname{sech}(\pi(r-t))-
       \operatorname{sech}(\pi(r+t))}
       {2\sinh(\pi t)}.
\]

所有带一次 r 的积分绝对收敛。由于

\[
\int_{\mathbb R}\operatorname{sech}(\pi u)\,du=1,\qquad
\int_{\mathbb R}u\operatorname{sech}(\pi u)\,du=0,
\]

平移后两个一次矩分别为 t 和 -t，立即得到 (4)。
在 \(t=0\) 可独立分部积分：

\[
W_K(0)\le
\pi^3\int_{\mathbb R}
\frac{r\sinh(\pi r)}{\cosh^2(\pi r)}dr
=\pi^2. \tag{5}
\]

因此 \(W_K(0)/K\to0\)。不存在固定 \(c>0\)，使所有 \(K\ge2\)、
所有 \(|t|\le K\) 同时满足 \(W_K(t)\ge cK\)。
更强地，(4) 在每个固定有界 t 区间上给出与 K 无关的统一上界；
整段下界的失败不依赖实际谱中是否恰有 \(t=0\) 的 Maass 标签。

**严格的否定范围：** 用“这个探针在整个累计截断上都有 cK 下界”来支付
\(cK\,\mathfrak Q_z(K;b)\le\text{limitEnergy}\) 的方案不成立。
这没有否定该谱能量比较可能通过其他方式成立；尤其不能从本文推断原 S05 为假。
这里限定的是 **δ=0 的未截断物理探针**。原 compact_profile 的有限窗口、
改变正则化参数、改换探针或附加归一化都需要各自的推导；本文没有一并排除。

## 4. 正确的尺度观察及未付义务

现存几何源码界为

\[
\text{limitEnergy}\le
\left(\frac{\pi\sqrt\pi}{8}K^3+
C_\epsilon K\,\frac{M^{1+\epsilon}}z\right)\|a\|_2^2.
\]

在一个真正证明了 \(W_K(t)\gg K\) 的**谱壳**
\(|t|\asymp K\) 上，除以 K 才有机会得到
\(K^2+M^{1+\epsilon}/z\)。这与注释中的 dyadic probe floor 相容；
本文不否定谱壳方案，也不宣称已证明其下界。

若重建这条路线，还须完成：同一真实谱族的几何/谱身份、正确的低高度段与谱壳、
compact-to-untruncated 的极限与可积性、原 cusp-one 与正负频率、
以及完整 S05 中的 Maass/holomorphic/continuous 三分量。
这些不能由一个条件包装或改名的 raw bound 代付。

S05 在原稿中调用 Drappeau 4.7 / Pascadi H；其证明本体已登记为
OUTSIDE_FORMALIZATION_SCOPE。此处据有界诊断排除重复构建路线，
没有开始重证该外部大筛定理，也没有新增外部生产前提。

## 5. 可复现数值交叉核查

运行：

    python3 probe_check.py --dps 40 --output probe-check.json

此次实际运行以 Python 3.12.16、mpmath 1.3.0、40 位工作精度，对 5 组
原 K-Bessel 积分与 gamma 公式比较，其中包含非零谱高度。
最大探针/平方模绝对差约 \(2.336\times10^{-19}\)。
另对 4 个谱高度的无 Gaussian 权积分检验 (4)。

| K | \(W_K(0)\) | \(W_K(0)/K\) |
| --- | ---: | ---: |
| 2 | 8.380815412479157 | 4.190407706239579 |
| 4 | 9.434675820080232 | 2.358668955020058 |
| 16 | 9.840806549771606 | 0.615050409360725 |
| 64 | 9.867797681978756 | 0.154184338780918 |

**这是数值 sanity check，不是区间证书，不证明全部参数，也不是 Lean 验收。**
排除整段 cK 下界的依据是第 2–3 节的解析推导。数值只检查原因子、相位和公式。

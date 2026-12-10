# F041/F043 原子蓝图复审补充（2026-12-10，设计阶段）

基线 ce77bc20d0ac102a4514afce41e5e0f6e5939538；原蓝图 F041_F043_ATOMIC_PROOF_BLUEPRINT_20261210.md/.json 保留。根为 RestrictedMediumObligation / UniformPrimeProductTarget，不变更 F041、F043，不施工，不编译，不修改既有状态。所有新增细化 ID 是设计索引，非 F 公式。每条均需精确类型、实际输入供应者、局部推导、输出、原子性与输入完备性复审；未核对者禁止派工。

## F041 实际谱族输入逐块绑定

直接从 SameFamilyOldspaceRootCandidate.lean（blob 1b629bbcff6eb253d97d4378763c613e515e3bdf）的原签名及原 JSON 的 exact_input_ledgers 得到以下细化；精确 binder 类型以 JSON 为准，不重新设计类型。注意：存在性/经典输入适用性未支付时，以下节点只是 FRONTIER，不是完成数学推导。

| ID | 输入/原供应者边界 | 输出/原签名 binder |
|---|---|---|
| A10.01 | 正整数 z、原 Gamma0、trivial character | quotient 与 carrierPushforward |
| A10.02 | .01、原零模定义 | allFrameCuspSubspace |
| A10.03 | .02、原谱存在定理的实际供应者（待查） | JMaass |
| A10.04 | .03、可数性供应者 | Countable |
| A10.05 | .03 | MeasurableSpace |
| A10.06 | .05 | MeasurableSingletonClass |
| A10.07 | .03、实际谱分解与代表元供应者 | U |
| A10.08 | .07、carrierPushforward | hU |
| A10.09 | .07、原 cusp 零模性质 | hZero |
| A10.10 | .07,.08、正交归一化 | hMaassOrth |
| A10.11 | .02,.07–.10、谱完备性供应者 | hComplete |
| A10.12 | .07、原正则性 | hu |
| A10.13 | .07、实际特征值 | eigenvalue |
| A10.14 | .12,.13、原 PDE | hPDE |
| A10.15 | .13、原异常谱有限性 | Fintype exceptional |
| A10.16 | .08–.11、原 HilbertBasis 接口 | 同一实际基 |
| A10.17 | .07,.08,.12–.14、actual_maass_basis_fourier_rows_of_quotient | R |
| A14.01–.03 | .03,.07、原 oldspace 分解 | OB、OI、OD（各自一项） |
| A14.04 | OI | obNonempty |
| A14.05 | OB/OI、JMaass | obIdx |
| A14.06 | OB、原块谱值 | obEll |
| A14.07 | obIdx、obEll、eigenvalue | obEigen |
| A14.08 | OB、原 QuotientL2 | obS |
| A14.09 | OI、obS | obE |
| A14.10 | OD、obS | obF |
| A14.11 | obF、原归一化 | obUnit |
| A14.12 | obE、obF | obXi |
| A14.13 | obE、obF、obXi | obExpand |
| A14.14 | obIdx、obE、U、hU | obBasisRep |
| A14.15 | obF、原代表元供应者 | D |
| A14.16 | D、测度 | hDLP |
| A14.17 | obF、D、hDLP | obDilationRep |
| A14.18 | D、原正则性 | hDu |
| A14.19 | D、obEll、hDu | hDPDE |
| A14.20 | D、hDLP、hDu、hDPDE、原 Fourier 提取 | RD |
| A14.21 | OI、level divisor 索引 | _obCardBasis |
| A14.22 | OD、level divisor 索引 | _obCardDilation |
| A14.23 | obXi、原 ABL 统一系数定理 | _obCoeff（特别核对是否实际提供与 z 无关的 XiM） |
| A14.24 | RD、原 Hecke 关系 | obLam |
| A14.25 | obLam、s=±1、A>0、gcd(A,z)=1、原 7/64 界 | _obLamBound |
| A14.26 | RD、obLam、原 cusp-one 相位、s=±1、A,n>0、gcd(A,z)=gcd(A,n)=1 | _obABL：RD(sAn)=obLam(s,A)e(s(A-1)n/z)RD(sn) |
| A19.01–.03 | z,j, Forms、原全纯 oldspace | ν/ιH/τH、S、e,f,ξ,lam（分别核对，不视作一个原子） |
| A19.04 | e、Forms | _hOrth |
| A19.05 | e、Forms | _hSpan |
| A19.06 | f、原归一化 | _hf |
| A19.07 | e,f,ξ | _hExpand |
| A19.08 | ξ、原统一系数界、δ | _hCoeff |
| A19.09 | ιH、level | _hCardBasis |
| A19.10 | τH、level | _hCardDilations |
| A19.11 | lam、A>0、gcd(A,z)=1 | _hLam |
| A19.12 | f、lam、A,n>0、互素、cuspOneMatrix | _hABL |
| A21.01 | z、实际 cusps、scaling | Eisenstein 族 |
| A21.02 | .01、原 Fourier 系数 | 连续谱行 |
| A21.03 | .02、原谱测度 | 测度归一化 |
| A21.04 | .02,.03、原 S05 局部二阶矩 | 局部可积性 |
| A21.05 | .04、S08 原 test 界 | 原积分/级数收敛 |
| A21.06 | .01–.05、原 trace 约定 | 真实连续/残余项匹配 |

A10.03/.07/.11/.12/.14/.15、A14 实际分解及统一系数/Hecke 供给、A19/21 实际存在性皆未获精确供应者认证。若经典定理本体属于原登记边界，只审查实际应用，不在稿内重新证明；若 Lean 无该供给，条件证明和完全 Lean 闭包分开记录。不要引入新 axiom，不得从 packet 结论倒推出 oldspace 数据。

ClassicalInputs 的八个字段必须使用同一个真实族，七常数先固定；B_EXTERNAL_INPUTS.json 为 exact contract。S01 分成几何去相位、正号、负号、Maass 权、holomorphic 权、continuous 权、exceptional 权、finite-level restriction、收敛九类；每类仍须核验具体供应者。S02 由 975/4096≤λ<1/4 得 tau≤7/32（原 tau 定义）；S03/S04 分别聚合 ordinary/exceptional 的同族 block；S05 分量与 MemLp 分开；S06/S07 不把任意子集当作完整区间；S08 低高段、测试支撑与 jet 各自验收。最终只调用既有 f041RestrictedMedium_of_classical_spectral_inputs；不重复对角证明。

## F043 P43：已实现的实际非对角汇总，逐项推导账本

原源码 ReciprocalPhysicalOffdiagAggregate.lean。该声明已有完整候选证明；历史 strict exit124 无诊断。以下是设计审计而非要求重写已有代码。输入（全部参数）：d,N,U,l,u:Nat，k:Int，I:Finset Nat，V,B:Real；hd:d>0,hN:N>0,hk:k≠0,hlu:l<u,hI:I⊆Icc 1 U,hV:0≤V,hB:0≤B；hvar 与 hcost 的原 ∀ n∈I, n'∈I, n≠n' 两个统一界；P41/P42 已验收供应者。固定 L=lcm(dn,dn'), C=Nk(n'/g-n/g), g=gcd(n,n'), Z=gcd(L,|C|)/L。

| ID | 输入 | 唯一局部输出/推导 |
|---|---|---|
| P43.01 | hI,n∈I | 1≤n≤U |
| P43.02 | n'∈I.erase n | n'∈I |
| P43.03 | n'∈I.erase n | n≠n' |
| P43.04 | .01,.02,hI,hd | n,n',d>0，L>0（正性逐项） |
| P43.05 | Z 定义 | Z≥0 |
| P43.06 | .01–.04,hlu,P41 | 单对 norm≤v(n,n')*(b(n,n')+(u-l)Z) |
| P43.07 | .06,hvar,hcost,hV,非负性 | 单对 norm≤V*(B+(u-l)Z) |
| P43.08 | .07、有限和单调性 | 全部非对角对求和界 |
| P43.09 | .05、erase_subset | 内层 Z 和扩张到 Icc 1 U |
| P43.10 | .09、hI、Z 非负 | 外层扩张到 Icc 1 U |
| P43.11 | .10,P42,hd,hN,hk | Z 总和≤U*(τ(N|k|)*(1+log U))² |
| P43.12 | hB,erase_subset | 常数 B 和扩张到 I×I |
| P43.13 | .12、常数有限和 | B 和≤card(I)² B |
| P43.14 | .08、分配律 | V*(B 总和+(u-l)*Z 总和) |
| P43.15 | .11,.13,.14,hV,u≥l | 原精确汇总不等式 |

每一步是有限和的一个独立关系，原 proof 已含对应推导；精确 mathlib helper 名称和对象证据需在复用审查中绑定，故仍未签发施工许可。P43 只需验收现成候选，真正待供给的是 hvar/hcost 的实际统一预算。

## F043 P44–P54：真实尺度预算与中低频返回

只适用于原 occupied/first row：order 0=order 1=0，i.val=0，pair=([dyadic km,dyadic kn],[unit,dyadic kv])；原 selected Möbius、两个 log slot，M=2^km, X=2^kn, Y=2^kv。读 SMOOTHING_ROW_ACTUAL_CONSUMER_HANDOFF_20261210.md 与 PHYSICAL_BOX_SMOOTHING_ALL_MODULI_ROW_PAYMENT_20261210.md。原 owner 固定矩形与 Brun c，q-independent profiles a(m), f(n) norm≤1；d=cm，c=N^o(1)，MXY=O(N) 必须由 occupancy 供应，不能由 relaxed box 假设推出。还需正整数 N,d,n,n'、k≠0、|k|<N^.12、q∈(l,u]、l+1≥N^(.58-o(1))、u≤N^.6、原 rho mask 及 hCap；M、X、Y 指数区间 .119–.121/.319–.321/.559–.561。所有 o(1) 必须展开为 ∀η>0 ∃C,N0 ∀N≥N0 的统一界，不能作自由假设。

| ID | 输入 | 原子输出/推导 |
|---|---|---|
| P44.01 | 原 c,m 界与固定 c | d≤N^(.121+o(1)) |
| P44.02 | 原 n,n' 上界 | nn'≤N^(.642+o(1)) |
| P44.03 | d,n,n'>0 | lcm(dn,dn')=d*lcm(n,n') |
| P44.04 | .03、lcm(n,n')≤nn' | L≤dnn' |
| P44.05 | .01,.02,.04 | L≤N^(.763+o(1)) |
| P45.01 | g=gcd(n,n'), n,n'>0 | L=dnn'/g |
| P45.02 | .01、C=Nk(n'/g-n/g) | C/L=Nk(1/(dn)-1/(dn')) |
| P45.03 | 原 d,n,n' 正下界 | abs(1/(dn)-1/(dn'))≤1/(d min(n,n')) |
| P45.04 | .02,.03、|k|≤N^.12 | abs(C)/L≤N^(.682+o(1)) |
| P46.01 | P45.04,l+1≥N^(.58-o(1)) | 2πabs(C)/(L(l+1))≤N^(.102+o(1)) |
| P46.02 | .01、统一常数 | hvar：选择同一 V≥0 |
| P47.01 | ε>0、固定 k=4、fouvryTau_le_const_rpow | ∃C>0 ∀L>0 fouvryTau 4 L≤C L^ε |
| P47.02 | fouvryTau_two、fouvryTau_sq_le 2 L | τ(L)^2≤fouvryTau 4 L |
| P47.03 | .01,.02、同一个 C | ∃C>0 ∀L>0 τ(L)^2≤C L^ε |
| P48.01 | P47.03、统一 L cap、log subpower | 2τ(L)^2(1+log L)=N^o(1) |
| P48.02 | P44.05 | sqrt L≤N^(.3815+o(1)) |
| P48.03 | .01,.02 | hcost：选择同一 B≥0，B≤N^(.3815+o(1)) |
| P49.01 | N>0,k≠0、|k|≤N^.12 | 1≤N|k|≤N^1.12 |
| P49.02 | .01,P47.03、log U subpower | τ(N|k|)^2(1+log U)^2=N^o(1) |
| P49.03 | .02,U≤N^(.321+o(1)) | U*(τ(N|k|)(1+log U))²≤N^(.321+o(1)) |
| P50.01 | T_q 定义、conj 与有限和 | norm(T_q)^2 的双和 |
| P50.02 | .01、原 unit masks 与 reciprocal pair 等式 | 完全相同 physical pair（含 f(n)conj f(n')） |
| P50.03 | .02、有限和交换、n=n' 判别 | 对角+非对角 |
| P51.01 | norm f≤1、mask 0/1、e 的 norm=1 | 对角单项≤1 |
| P51.02 | .01、card I、card Ioc l u=u-l | 对角≤(u-l)card I |
| P52.01 | P50.03、f(n)conj f(n') norm≤1 且 f 与 q 无关 | 非对角≤P43 左端 |
| P52.02 | P43、P46.02,P48.03,P49.03 | 非对角≤V(card(I)^2 B+(u-l)U*(...)²) |
| P53.01 | card I≤N^(.321+o(1)),P48.03 | card(I)^2 B≤N^(1.0235+o(1)) |
| P53.02 | u≤N^.6,P49.03 | zero term≤N^(.921+o(1)) |
| P53.03 | .01,.02,P46.02 | 非对角≤N^(1.1255+o(1)) |
| P53.04 | P51.02,.03 | 完整二阶矩≤N^(1.1255+o(1)) |
| P54.01 | P53.04、q 计数≤N^.6、Cauchy | ∑q norm T_q≤N^(.86275+o(1)) |
| P54.02 | 原 DFT 1/K、k block ≤O(K)、固定 a(m) norm≤1 | 每 m 的 signed block 保持相同指数 |
| P54.03 | .02、M≤N^(.121+o(1)) | N^(.98375+o(1)) |
| P54.04 | .03、O(log N) blocks、原 subpower cost | 任意固定 A 的 log saving（选择统一余量<.01625） |

P47 的现有 reciprocal_divisor_card_sq_le_const_rpow 类型是 ∀L>0∃C，不能供给 P47.03；原 proof 已调用真正统一 supplier，因此精确修复是把 obtain C 放在 intro L 之前。此处只记录修复设计。P43 strict timeout 不是数学反例。

## F043 其他频段及原 owner 返回

低模数复用原两长 Brun（s+3θ/2=.991）；边界 correction 分非碰撞、碰撞、primitive mean：三元 altered support ≤2MX(H-1)，H=floor N^.54，指数 .121+.321+.54=.982；非碰撞用 τ(|cmnv-N|) 的统一界，碰撞 c|N 时 d3(N/c)≤τ(N)^2，且 q≤N^.6，mean 用原 ∑1/φ。精确卷积 W=1_J*B_H，B_H=1/H on [0,H-1]；正性、≤1、质量=|J|、support、边界差各自核验。周期化 DFT 卷积等式、几何和两因子界、unit/nonunit congruence、零频 primitive mean 各为独立节点。高频 exponent .121+.321+2*.6-.54-.12=.982。零频 exponent .442+o(1)；取所有分支统一正余量，扣原 Brun/Abel/chart costs，才得原 signed owner 的任意 A 界。owner≤13（Row.ownerBank_card）、原 modeScalar、原 rho 均需绑定。前述仅一个真实 slot/scale predicate，严禁外推全 F043。

## F043 P01/P13/P57/P62：覆盖设计门

实际 Row 来自 P3BActualMediumFamily.lean（Row.N,j,order,pair,bank,witness,occupied,i,first,k,dyadic,owner,ps,owns,owner_owns,xi,retained,seed）。实际 remainder 来自 P3BActualTaggedHighConductorAbove.lean 的 modeHighRemainderAbove：原 modeScalar × ownerBank × (highCells \\ physicalEligibleCells)，每个 highCell 由 actualSmallRosserSupport 与原 rough universe 按 label 过滤；保留 >N^.21、∀j ¬unitSlotLegal、D<a*q。最终 hCap 仅对真实 support 且 rho≠0 适用。必须枚举这些实际域的符号分区，不把 dyadic 数值扫描当作对所有 N 的覆盖证明。

P13.01 固定真实 Row bank/occupied，P13.02 划分 firstMedium none/some，P13.03 原 some 的所有 role、owner、key，P13.04 原 physicalEligibleCells 与补集互斥，P13.05 小/rough product 唯一性及 same rho，P13.06 原 q 正性/目标互素/非零系数/cap，P13.07 原 cutoff 与 unit exclusions，P13.08 已付款谓词有精确范围，P13.09 给剩余每格唯一符号谓词，P13.10 对每格证明空或实际 estimate，P13.11 原 signed sum 还原。P13.09–.10 仍是 FRONTIER：未枚举全部实际格，不能宣称不可再拆。

P01/P62：冻结稿允许 actual upper、lower、marked queries、ordinary descendants、positive switched。每一消费端须记录 (consumer decl, fixed rank k, cap,Q,rho,W, policy, mask, exact mean, log quantifier, actual source/object evidence)。已知 P1 singleton/paired、P1 joint upper、All16 小 trim、Full87 no-medium 局部均不能替代完整 census。必须明确哪些实际 moving lower/marked/descendant/switched/unpaired 未被供应，逐条生成目标并证明覆盖，或记 MATH_GAP。不能从 upper 推 lower。

Upper tail 的原量词：∀delta,widthMax>0，∃width∈(0,widthMax]，∃CA≥0，∀ᶠ even N，∀真实 s 且 s.N=N、¬(wideBrunEligible∨oneBrunEligible)，原 active algebraic remainder norm≤CA*N/log^17 N。实际 cut=max(floor N^(191/384),floor sqrt(N)/log(N)^2097177)。在原整行 full projection 已付时，优先直接消费整行，避免旧 raw slice 双计；若走 algebraic remainder 消费者，必须支付 literal slice 并证明精确减法或直接估计差，不从整行界单独推出差界。

## 本轮设计验收状态

未证明 8 个 FRONTIER 的穷尽性，未通过每项 exact supplier/type/value 复核，施工许可仍为 0。未修改 Lean、未提交编译、未扩大范围，不触及 A/C/G19。完整施工蓝图尚未完成；下一设计任务优先完成真实 F043 family/row/support census 及 F041 实际谱输入逐项供应者证据，不能把本补充的候选节点数量当完成率。

# 参考 Lean 证明研读与迁移

## 版本与核验层次

2026-11-25 直接从作者站点下载 14 个分卷，按编号拼接。其中前 13 卷各 18,000,000 字节，末卷 5,275,554 字节。总计 239,275,554 字节，逐卷及合并 SHA-256 见 original-parts.json。合并值为 9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc，与独立下载的 CocoSgt release 及 MIT 页面公布值相同。作者的四页公告已读取。[公告](https://alpo.ge/remark.pdf)

CocoSgt 镜像固定在 7cbf7a0c32fca1badf05931879a37c3f8a2b03b4，备用镜像在 ecd09ff9b4aaf6c08f2b5ef17dc49ca9648a77de。两个 src 子树的 Git tree 均为 b41b516b1f7baee4d83ced235ecc71fd43c97695。对原始压缩包中所有 175,190 个文件重算 Git blob 并逐个与第一镜像比对，比较了完整源码文件集合。另从两镜像单独下载顶层两个 Lean 文件及三个构建文件，逐一核对 SHA-256。两仓均未在仓根标注代码许可证，项目保存来源、摘要与派生索引。上游固定 Lean 4.33.1、Mathlib 0df444a360eaa60ab8c11dca51a86af692955474。独立于它的素数项目固定 Lean 4.19.0。[主镜像](https://github.com/CocoSgt/riemann-hypothesis-lean/tree/7cbf7a0c32fca1badf05931879a37c3f8a2b03b4) · [备用镜像](https://github.com/jsmorph/rh/tree/ecd09ff9b4aaf6c08f2b5ef17dc49ca9648a77de)

原始材料的完整 import 图有 175,187 个项目模块、17,374,215 行；从 Main 递归展开可达全部项目模块。rh-imports.jsonl.gz 按模块列出其直接 import，rh-declarations.jsonl.gz 是源文本声明名索引，含 1,053,226 个行首显式声明。该计数口径不含展开后自动生成的声明、实例和别名。模块的可达性是形式化依赖的上界，某个定理的证明项有更细的依赖关系。实际细读范围列在下表，其他模块已索引。路线图固定在 e481c74135c4f0c20980f2371badbd0276ae8829，本轮对照了 Roadmap.lean、英文阅读指南第 2、4、5 步，及 outline-proofs、simplification-notes。该路线图的“由三个输入推出 RH”定理单独使用时有三个前提。[路线图](https://github.com/rh-lean-roadmap/rh-lean-roadmap/tree/e481c74135c4f0c20980f2371badbd0276ae8829)

## 五个最终命题

Main.lean 第 4、6、8、10、12 行直接给出五个证明项。Statements.lean 只 import Mathlib。前两个结论是 Mathlib 的 RH 和展开的相同命题，即 zeta 的零点除负偶数、且排除赋值约定处 1，实部为 1/2。第三个量化所有正模数、全部 Dirichlet 特征及所有 Re(s)>1/2 的 s，结论为 L 函数非零，平凡特征在 s=1 除外。第四、第五个把零点实部等于 1/2 限于 0<Re(s)<1，分别量化全部特征及本原特征。不含一般 Hecke 或自守 L 函数。四个显式谓词与 SHA 见 sources.json。[Main](https://github.com/CocoSgt/riemann-hypothesis-lean/blob/7cbf7a0c32fca1badf05931879a37c3f8a2b03b4/src/Main.lean) · [Statements](https://github.com/CocoSgt/riemann-hypothesis-lean/blob/7cbf7a0c32fca1badf05931879a37c3f8a2b03b4/src/Statements.lean)

MIT 页面标注更新至 2026-11-24 05:25 UTC。逐项对照其 SHA256SUMS 后，audit.log 所列五个顶层定理各自的传递公理都是 propext、Classical.choice、Quot.sound。环境中另有 sorryAx 等常量，五个证明的公理列表不含这些常量。报告记录了隔离重建、导出逐字节一致、nanoda、con-leche、Lean 默认及 paranoid 内核、Lean4Lean 和 4.33 比对结果；页面当时仍把 4.36 的主 Comparator 标作进行中。我们核对了源码、构建配置和上述报告所链接的审计/比较日志的哈希。上游完整导出解压后 61,570,595,788 字节，报告给出的重放规格约 70 GB 磁盘、100 GB 内存；本机整盘约 7.9 GiB，cgroup 内存 8 GiB。故本轮没有在本机重建全部 RH 源码或重放导出。这与本项目自身的本地构建分开记账。[MIT 核验](https://math.mit.edu/~drew/grh/) · [逐定理公理](https://math.mit.edu/~drew/grh/audit.log)

## 数学方法与定理卡

下列位置相对主镜像 src/。每张卡的字节哈希都在 sources.json。

| 源码与行号 | 准确命题或输入输出 | 数学机制、依赖与本题用途 |
|---|---|---|
| Supplements/Kernels/MainTheorems.lean 7–17，Development/AutomorphicArithmetic/CharacterBoxes/MainConclusion.lean 7–14 | everyCharacter_of_row 用强局部–整体行数据分别构造文献假设组与 VWin，再由 galoisLocalGlobalStrong_recParameter 消去该前提得到 everyCharacter。rhOfAll 由 allChi 得到。 | 追踪从条件接口到实际见证的那一行。本题的有限吸引性用具体行证书闭合；“每条坏轨道必出现足够余因子积”仍无见证。 |
| Development/AutomorphicArithmetic/CharacterBoxes/ClaimStrip.lean 7–73 | factor_ne_zero 需要 Re(s)>0 及 p 素；prim_zero 通过升层 Euler 因子把零点传到本原特征；prim_reflect 用函数方程把 s 的零点传到逆特征的 1−s。 | 对每个被消去的因子，先用特征值模长 ≤1 和 p 的负幂严格小于 1 证明非零。对本题，在约分或取最大因子前逐一证明余因子界；将同类原理落实为 T_le_of_factorization 和上升边判别。傅里叶反射没有给 T 提供反向函数。 |
| Formalism/GammaFactorNonvanishing/CritLine.lean 11–32，ThetaPairLifts/ThirdPlaceSeries/TopPlug.lean 11–18（在 Development/AutomorphicArithmetic/ThetaCorrespondence 下） | 对本原特征，EveryCharacter 加函数方程推出临界带零点在中线上；模 1 平凡特征给 RH。TopPlug 的 zero_free_all_of_green_v_win 以 Green、VWin、Nonempty HypsAlt 为输入。 | 源码固定窗口指数 3/2，从整段窗口的界传至无零；证明需要实际供应每个特征的窗口。轨道密度界缺少从稀有轨道到整段区间的传播机制。 |
| Formalism/SharpRestriction/GrowthBounds/MultisetValuation/YEPEComm.lean 131–186 | main_ind 以分式域、p 非零、整性、交换/逐层增益条件和地点表 Nodup 为前提，对任意获准层数与整向量给出累计赋值下界。 | 归纳步把地点按谓词划开，用交换性移过已有算子，保持整性，再加上本层界。T 的时间顺序不能这样换；式 (1) 中的正实数乘积可以交换。无界轨道不重复，于是能按大小重排这些因子，推出论文定理“互异状态的乘积界”。 |
| Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean 380–389 | mu_diff 在格变更 NprimeDef、各行列式为单位、格有限生成且非零时，把斜率差精确写为有限个地点上带对数权重的赋值下取整之和。 | 先把分式理想的范数写入同一格的斜率差，再展开范数为当地因子。对本题保留每个真实余因子并使用精确恒等式 M_n p_n=10^n p+C_n，使余项的符号可追踪。没有把格斜率套用到轨道。 |
| Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean 50–65、105–160；相邻 QuotientSlopeBoundsWith.lean 34–54 | key_identity5 在正性条件下精确拆出 Main；s_lower5 与 Ga_bound5 在斜率、整除及显式预算假设下对同一量比较；ErrX5at 明列各项损失。 | 逐项计算损失后才可比较。本文在首次过界以前得到 10 C_n ≤ 9n10^n；比较 (M_n−10^n)p 与 C_n 得到可在 Lean 核验的不等式。粗略移除 C_n 在 p=17 即失败。 |
| Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/ChTop.lean 11–16、37–46 | 指定有限集等价和 IdentU 后，ch_top_main_eq 精确识别两边的主项；ch_top 再使用误差窗等四组输入约束点态差。 | 此方法要求被估计量完全相同。本题给定初值首次下降与连续增长段的计数是不同量，不能相互替换。 |

## 本项目固定的 Mathlib 源码

在 c44e0c8ee63ca166450922a373c7409c5d26b00b 上，Nat/Factors.lean 51–78、135–171 从分解递归证明每个成员的素性、分解乘积、成员等价于素因子及给定素分解的排列唯一性。Nat/PrimeFin.lean 30–49、65–76 以有限集合包装这些结果并判定非空。我们用其非空性取最大值，以排列唯一性把外部因子列变成内部边等式。Nat/Prime/Defs.lean 127 起把素性化为平方根内无因子，迁移为证书试除校验器。Logic/Function/Iterate.lean 60–72、163 起给出迭代方向与拼接顺序，供强归纳使用。[Factors](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Data/Nat/Factors.lean) · [Iterate](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Logic/Function/Iterate.lean)

## 重建索引

从作者站点合并的 lean.tar.gz 或指定镜像 release 输入 index_archive.py。传入 git -c core.quotepath=false ls-tree -r HEAD 的输出，以核对含 Unicode 的完整路径。程序先检验归档 SHA-256，再读取每个文件。可选 --declaration-index 生成完整词法声明索引。参数 --extract 指定临时目录，保存少量选读文件。闭包只统计项目内模块，外部 import 在 rh-index.json 单列。

## 首次下降窗口的再次对照

在同一固定源码上复读 ChTop.lean 第 11–68 行，ch_top_main_eq 用等价和有限求和换元识别同一个主项，ch_top 随后才把每个单位的误差估计用于该量。本轮对应的具体问题是，连续上升集合 Aᵣ 与真正的 r 步未跌破种子的集合 Sᵣ 不同。我们重新构造 Sᵣ 的余因子词和 CRT 类，得到适用于该集合的上界，再在真实轨道的分块中对同一个 Sᵣ 求和。LevelOfCongruence.lean 第 50–65、105–126 行中主项与可用误差逐项比较的做法，也用于区分短期首次下降的整数余量与 Cⱼ；这里只迁移证明结构，本项目的新不等式从 D(p) 的定义推出。[ChTop.lean](https://github.com/CocoSgt/riemann-hypothesis-lean/blob/7cbf7a0c32fca1badf05931879a37c3f8a2b03b4/src/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/ChTop.lean)

再次从镜像的固定 Git 对象读取并逐字节对照选读件。ChTop.lean 的 SHA-256 为 9be04f7335746cae6bbdf52a813ae6713a90bf2a555eefc56f538bfd96af954f，ChainSlopeWindows/LevelOfCongruence.lean 为 b28d36820d558a77dd1b3d15fa0d8f13b130081b82f9439cc61bc676a137efd4。

## 2026-11-26　有限素因子支撑与对数乘积

在已固定的镜像提交 7cbf7a0c32fca1badf05931879a37c3f8a2b03b4 上，从 LogFactorialIndices/StatementNorm.lean 第 41 行的量词追至 SignedSubspaceIndex/LogProductFormula.lean 第 10–72 行。定理对数域中的每个非零元素量化，先把其主分式理想分解到有限个非零赋值处，再用绝对范数和嵌入之积求对数；每次把乘积的对数展开前都证明相应因子非零。复读 SumLogPrimeFactorsLe.lean 中 log_absNorm_Iu 的有限支撑对数展开后，本题只取正有理数 m_b/10^t 的精确素因子支撑。有限段的乘积、正整数超额和 Matveev 的常数对同一实际分解使用；逐段变化的支撑不作统一固定集处理。上游数域定理及 RH/GRH 均未作为本题前提。所读核心证明的 SHA-256 为 92c6d4e2c228f903c9854c434e66b3ab247be7a3ed12d173b7e90ab818aa5e76。[LogProductFormula.lean](https://github.com/CocoSgt/riemann-hypothesis-lean/blob/7cbf7a0c32fca1badf05931879a37c3f8a2b03b4/src/Formalism/LogFactorialIndices/SignedSubspaceIndex/LogProductFormula.lean)

## 2026-11-27　沿同一路径保留端点项

重新从主镜像固定提交 7cbf7a0c32fca1badf05931879a37c3f8a2b03b4 读取 ChainSlopeWindows/LevelOfCongruence.lean，与先前选读件逐字节相同，SHA-256 为 b28d36820d558a77dd1b3d15fa0d8f13b130081b82f9439cc61bc676a137efd4。s_lower5 固定同一 u₀ 和 u，分别取得整除、计数与斜率不等式，通过权重非负性合并为同一个量的下界；key_identity5 把相同的对数主项重写为精确等式。对应本题，T8 只把同一段首末位的局部不等式相加。Z3 的两个有界端点函数分别控制同一返回的物理步数与余因子积，先验证每条允许的边，再沿相容路径消去中间项。端点函数及所有常数由本题模 10、模 13 的计算得到；没有用到参考项目的任何数论结论。[选读源码](https://github.com/CocoSgt/riemann-hypothesis-lean/blob/7cbf7a0c32fca1badf05931879a37c3f8a2b03b4/src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean)

## 2026-12-02　相容剩余类与完备性的使用位置

从主镜像提交 7cbf7a0c32fca1badf05931879a37c3f8a2b03b4 直接读取 Development/AbelianVarietyTheory/Proofs/DivisorProofs/CotangentInverseLimitCompatible.lean。其 Git 对象内容的 SHA-256 为 f0b739daf64708f3ae629d23a1a252d3dfd2583ba2f7e547022cece7c1fe102b。第 18–75 行的 exists_of_compat 假设系数环对 (p) 预完备、模有限生成，各层投影满射，核被相应的 pⁿ 倍子模控制，pⁿ 杀掉第 n 层。证明先把相邻层的修正写成 pⁿ 倍，归纳得到任意两层兼容。第 69 行才调用 IsPrecomplete.prec' 从系数序列取得共同的提升。

Z4 中对应的相邻修正可直接从返回词的精确仿射式求出，反向经过一个词使终点的差多一个 21 或 441 因子，于是每个无限形式词确定唯一相容剩余族。普通正整数不具有上述完备性。固定词 (3,7) 的相容值 −97/79 具体展示了二者的距离。Z4′ 仅用有限 CRT 给每个允许的有限词找一个整数，再对同一普通初值可占的剩余类计数。全部定理对上游的数域、形式群与 RH/GRH 都没有依赖。[固定版本的选读源码](https://github.com/CocoSgt/riemann-hypothesis-lean/blob/7cbf7a0c32fca1badf05931879a37c3f8a2b03b4/src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CotangentInverseLimitCompatible.lean#L18-L75)

## 2026-12-02　从单个异常零点到可以检验的量

上述 11 月 24 日的验证页面快照记录的是当时状态。本次读取的 Sutherland 原版、短版两份页面均标注更新至 11 月 27 日 17:27 UTC。原版用规范挑战导出的 4.36.0 Comparator 已于 11 月 25 日 21:49 UTC 退出 0，比对五个命题及公理，并由 paranoid、nanoda、默认内核接受。Sutherland 对可读版和紧凑版固定提交 72fead102f663d5c7a407964a13dc0cf9d977207 的 4.35.0 Comparator paranoid 检查均报告通过。可读版在大内存机器完成。其紧凑版还导出了对所有实数 $x\ge73.2$ 的 Schoenfeld 不等式 $|\psi(x)-x|<\sqrt{x}\log^2x/(8\pi)$。这些是独立验证者报告的结果。本项目复算作者原始包及公告 SHA-256、读固定源码并核对选定文件，未在本地重放两套完整导出。[原版报告及逐项日志](https://math.mit.edu/~drew/grh/) · [短版报告及导出](https://math.mit.edu/~drew/shortgrh/)

1. **原版怎样消去存在性前提。** 两镜像共同源码树已有完整内容比对。再次追踪 Main、Statements、CharacterBoxes/MainConclusion（7–14）、DenseThresholdCases/VwinOfRow（4–5）、ThetaPairLifts/ThirdPlaceSeries/TopPlug（11–17）。原版将实际的 galoisLocalGlobalStrong_recParameter 交给 everyCharacter_of_row；同一组行数据给出窗口，在固定指数 3/2 的 zeroFreeAll_of_topG 中对每个本原特征供应对应证据。作者公告第 1 页把直观起点归于 Stepanov 的重数方法，并以长度约 $\sqrt X$ 的一串 theta 提升建立代价对比。此前核对的 LevelOfCongruence 要在同一个参数上比较主项和误差，YEPEComm 的累积需要整性、交换性与地点无重复。本题没有证明可打乱时间顺序的交换律。[原版最终接合](https://github.com/CocoSgt/riemann-hypothesis-lean/blob/7cbf7a0c32fca1badf05931879a37c3f8a2b03b4/src/Development/AutomorphicArithmetic/CharacterBoxes/MainConclusion.lean#L7-L14) · [原版窗口输入](https://github.com/CocoSgt/riemann-hypothesis-lean/blob/7cbf7a0c32fca1badf05931879a37c3f8a2b03b4/src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/TopPlug.lean#L11-L17) · [作者公告](https://alpo.ge/remark.pdf)
2. **可读短版的主不等式。** MainInequality 先取短整形式的像中的线性无关族 $y$，并保证 $n=\#y\ge(1-4/b^2)\dim$。对这族 $y$ 给余体积和指数上界，integral_forms_long 反向约束同一批形式。扣掉共同主项，得 $n(m\,\mathrm{totalRemainder})\le\dim\cdot\mathrm{err}$，再由 $0<\dim\le2n$ 得 $m\,\mathrm{totalRemainder}\le f a(\log b)^5$。诚实的轨道类比要求覆盖、下界和误差都回到同一组真实首降端点。T13 的单步损失、端点乘积、几何高度界正按这项要求选取。[主不等式](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L87-L154)
3. **选尺度的量词。** Data/Existence 对每个充分大的整数 $x$ 和固定 $0<\epsilon<1/100$ 的参数构造数据，$m$ 为至少 $\sqrt{x}$ 的最小二次幂，故 $\sqrt{x}\le m<2\sqrt{x}$。这里阈值可依赖固定参数与 $\epsilon$。OneSidedBound 结合大截点 $x_1$ 上的素数定理误差与该主不等式，随后由整数推广至实数。具体地，对 $18480\mid q_0,\ q_0>0$，素数 $d\equiv q_0/2-1\bmod q_0$，每个 $\epsilon>0$ 下最终所有 $y$ 均有 $R_{d,q_0}(y)\le y^{-1/2+\epsilon}$。此处 $R$ 的权为 $n\equiv1\bmod q_0$ 上的 $\Lambda(n)(1-(n/d))(1/n-1/y)$，减去 $(\log y)/\varphi(q_0)$ 和依赖于 $d,q_0$ 的常数。固定 $d$ 后才取足够大的 $y$。[存在性](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Existence.lean#L898-L920) · [单边界](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean#L197-L264)
4. **单个零点为何无法隐藏。** 固定一个 $\rho\ne1$、$\Re\rho>1/2$，取 $\beta$ 严格介于两者之间，对模 $q$ 的特征取辅助模数 $18480q$。Zeros/Criterion 选一个属于指定算术级数的素数 $d$，使所需矩形内所有相关二次扭曲均无零。由此变换在 $\rho$ 的留数为 $n(\rho)/(\varphi(q_0)\rho(1-\rho))$，其中 $n(\rho)$ 是各非扭曲整函数零点重数之和。实轴上所需留数非负，Landau 引理与单边界迫使 $\rho$ 处留数为零。重数均非负，故目标特征对应项也为零。升层处理和函数方程接上原来的结论。若试图把同一结构应用到轨道，最缺的是从给定的一个反例推出同量上的必然贡献。D2 给通常加权素数和的尺度比较，本项目的 T13、Z5、Z6、C8 独立于 RH/GRH。[零点判据](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/Criterion.lean#L31-L85)

原版 SHA-256 重算覆盖七项选定源码。可读版逐项对照提交的 Git 树，并计算 12 份所取文件的 SHA-256，其中十份为 Lean 源码，两份为阅读说明。两版 Statements.lean 逐字节相同，两版 Main.lean 各自接入自己的依赖。本项目保留精读文件、原始包和两份报告的哈希索引。短版的可读性帮助定位了以上四个接口，本文的核验范围没有扩展到重新审查其全部内部数学证明。[文件哈希与源树](method-sources.json) · [本轮迁移结果](../METHOD_REVIEW.md)

## 2026-12-03　同一有限族的局部整除和取整误差

逐字节取自可读版提交 72fead102f663d5c7a407964a13dc0cf9d977207 的 ShortAndEnough.lean，SHA-256 为 d80420854c84f3916c4f580e1b374f53c5e898e2eb46b3f3fa27b714d606c59c。第 49–88 行对同一份数据 D 取得每个位置的整除误差、对任意有限 U 的统一加权误差，以及在该误差容许内的局部增益和余长度。第 93–151 行在指定的同一有限素数族上写乘积、取对数，整数下取整造成的每处单位损失计入同一族的对数和。本文对应的可迁移步骤是先选同一条确定性轨道的真实低点，再比较其整除量、高度下降和进位的误差。T14 在相邻被选低点之间只收费一次，T16 将端点的进位显式保留到最后取整。该参考文件中的局部结构、数论存在性及 RH/GRH 均不作为本题假设。[固定源码](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L49-L151)

## 2026-12-06 至 12-10　同一份数据的两侧误差

重取原版固定提交 7cbf7a0c32fca1badf05931879a37c3f8a2b03b4 中 LevelOfCongruence.lean，SHA-256 为 b28d36820d558a77dd1b3d15fa0d8f13b130081b82f9439cc61bc676a137efd4。第 68–79 行的 Vvar_bound5 在同一数据纤维内选取两个索引，将一个指数的上界、另一指数的下界与共同的局部计数差结合；第 105 行起的 key_identity5 在固定数据上清除共有项。本轮对应的是先证明前后端点来自同一轨道、共享同一有理数，再消除它。T23 中强迫整数余数为零及两次约分分类来自本题的十进仿射恒等式，并不调用该文件的解析估计或 RH/GRH。[固定源码](https://github.com/CocoSgt/riemann-hypothesis-lean/blob/7cbf7a0c32fca1badf05931879a37c3f8a2b03b4/src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean#L68-L114)

## 2026-12-12　乘积估计中要逐项保留的整数误差

复核 [ShortAndEnough.lean 第 92–165 行](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L92-L165) 的固定选读件。Git 对象为 5cdf6a9a61c20ad5f69e7bd8109d307027833383，SHA-256 为 d80420854c84f3916c4f580e1b374f53c5e898e2eb46b3f3fa27b714d606c59c，与 method-sources.json 一致。log_invGainFactor_le 在同一素数集合上给出每项取整损失，再统一支付总和。norm_invGainFactor 在给定素数处把其余互素因子的范数归为 1。本题前缀之间大量共享素因子，因此没有逐素数互素的输入。T25 对每个真实切点只用整除和正性得到 $P_i\le F_i$，再把所剩十进指数逐个相加。Z8 保留了每次放大时的分母损失 $(h+1)u$。T26–T27 直接在相同的全段积上取余，没有把近似等式当成整除关系。未调用参考项目的 RH/GRH 结论或假设。

## 2026-12-12　同一个选择的适用范围

继续读 [ShortAndEnough.lean 第 212–282 行](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L212-L282)。沿用前条同一提交和 SHA-256。exists_lowerChain_poincare_eq 先固定扭曲参数，再取得对所有源形式都适用的同一个 Ψ。span_short_integralRamified_eq_top 的 h_chain 对给定的群元素使用同一等式及其大小界。正有理缩放对范数平方的贡献在 normSqAt_normalizedPoincare 中单独写出。

本题须辨明哪些选择可以随指标变化。T28 中首尾共同整除的是同一整段积，不能分开给两边选择不相容的重数。T32 的同一个前缀内必须把每个切点指数放进同一小立方体比较，以取得共同分母。T33 在换到下一个前缀时可重新选择逼近精度，上一前缀的系数大小必须计入新行列式。实际消元、不可约性及次数增长下界均由本题独立推导。没有使用任何 RH 或 GRH 结论。

# Notes on Li–Liu positive spectral multiplicity

These notes build on *A Conditional Proof of the Goldbach Conjecture* by Jiamin Li and Jianya Liu. We explore how many positive eigenvalues of the arithmetic residual operator on the Hardy space in their paper lie strictly above a given threshold, counted with multiplicity. [Original paper](https://mrc.sdu.edu.cn/english/info/1018/1514.htm)

**Work in progress.** We are sharing these notes for others working on the problem. We used AI assistance, including OpenAI Codex, to explore proof ideas, work on the Lean code, run checks and draft the exposition. The original problem remains unresolved in these notes. Our interpretation of the paper, the way we translated its definitions into Lean, or the arguments presented here may contain errors. Before relying on a result, please compare its assumptions and Lean statement with the original paper.

## Original problem

[L-goldbach-li-liu-miss-positive-rank](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/64c19718e1db6294b3c8b8565066e76b1379b12c/research/problems/goldbach/routes/li-liu-spectral/tasks/L-goldbach-li-liu-miss-positive-rank.json)

Let $\sigma(N)$ denote the Goldbach singular series. The local generalized Riemann hypothesis (GRH) means that for every $d\mid N$, all zeros in the critical strip of the $L$-function of each primitive Dirichlet character modulo $d$ have real part $1/2$. Set $\rho(u)=\exp(-1/(u(1-u)))$ for $0<u<1$ and zero elsewhere, including the endpoints. Both integrals below are over the real line.

$$
k=\max\{1,\lfloor(\log N)^2\rfloor\},\qquad
A=\int_{\mathbb R}\rho^2,\qquad E=\int_{\mathbb R}(\rho')^2,\qquad
U_m=\frac{e^2}{2\pi}\left(1+256m^2\frac EA\right).
$$

The small central mass condition is the following inequality, where $\theta(n)$ is $\log n$ at primes and zero elsewhere.

$$
\frac{1}{N}\sum_{\substack{1\le n<N\\3/8\le n/N\le5/8}}
\theta(n)\theta(N-n)\ \le\ \frac{A\sigma(N)}{32k}.
$$

**Prove** that for every sufficiently large even $N$ satisfying local GRH and the central mass bound above, the Li–Liu Hardy operator has at least $k$ positive eigenvalues strictly greater than $\sigma(N)/(4\sqrt{U_k})$, counted with multiplicity. [Full Lean statement](lean/FrozenReduction.lean#L84)

## Partial results in Lean

Under the assumptions above, the Lean statements linked below give a lower bound of $k$ at a lower threshold and $\lfloor319\sqrt{k}/250\rfloor$ at the original threshold. We have yet to prove the count of $k$ at the original threshold.

| Threshold $t$ | Number of eigenvalues strictly above $t$ (with multiplicity) | Lean theorem |
|---|---|---|
| $\sigma(N)/(4\sqrt{U_k})$ (original) | At least $\lfloor319\sqrt{k}/250\rfloor$ | [frozen_319_over_250_rank](lean/SepticFrozenRank.lean) |
| $67\sigma(N)/(2U_k)$ | At least $k$ | [full_rank_sixty_seven_halves](lean/FrozenFlatHeight.lean) |
| $\sigma(N)/(3U_m)$ | At least $m$ for every positive integer $m$, with infinitely many positive indices in one eigenbasis. | [all_positive_ranks](lean/FrozenInfinitePositiveSpectrum.lean) |

The proof pairs smooth test functions by reflection in the central interval, uses the small mass condition to bound the arithmetic loss, and turns the dimension of the test space into a spectral count. The constant in the first row uses the energy bound $E\ge45A/2$. [Original statement](lean/FrozenReduction.lean) · [Reflected test functions](lean/FlatMirrorFamily.lean) · [Energy bound](lean/MirrorFrozenSepticEnergy.lean)

## Minor arcs and the open step

Let $L=\log N$, $H=\lfloor N/L^{12}\rfloor$ and $e(t)=\exp(2\pi i t)$. On the short central interval chosen in the proof, write $S(t)=\sum_p(\log p)e(pt)$, summing only over primes in that interval, and let $\mathfrak m$ denote its minor arcs. Under the small central mass condition, for every sufficiently large even $N$ there is a single positive integer step $d$ with $kd\le H$ such that the following holds for every $z\in\mathbb C^k$. [Minor-arc integral bound](lean/BulkMinorPolynomial.lean)

$$
-\operatorname{Re}\int_{\mathfrak m} S(t)^2 e(-Nt)
\left|\sum_{i=0}^{k-1}z_i e(2idt)\right|^2\,dt
\ \ge\ \frac{N}{147456}\sum_{i=0}^{k-1}|z_i|^2 .
$$

Transferring this $k$-dimensional estimate to the original threshold still requires control of the major-arc contribution, the sample diagonal, the continuous model and the Hardy norm. For the constant test, the real part of the major-arc contribution is at least $N/73728$. On the same interval, the unnormalized diagonal sum over prime powers coprime to $N$ is at least $N\log N/512$. For real-valued smooth tests supported in the central interval, there are at most $C\sqrt{k}$ strictly positive directions at the original threshold. [Major arcs](lean/BulkMinorOddEnergy.lean) · [Diagonal](lean/BulkActualDiagonal.lean) · [Dimension bound](lean/LiLiuSignedGrid.lean)

## Further results

| Result | Statement |
|---|---|
| [Exceptional set](lean/BulkFrozenExceptions.lean) | For sufficiently large $X$, at most $CX/(\log X)^{21}$ even integers in $[X,2X)$ satisfy the small central mass condition. |
| [Nearby indices](lean/BulkRamanujanProgression.lean) | Set $x=\lfloor9N/10\rfloor$ and let $R(n)$ be the log-weighted sum over ordered prime pairs in $[x/2,2x/3]$ with sum $n$. For each sufficiently large exceptional even $N$, if $Y!\le L^4$, one can choose $d>0$ with $Y!\mid d$ and $kd\le H$. For every $1\le j\le k$, both shifts satisfy $R(N\pm2jd)>R(N)+N/147456$, and the Ramanujan coefficients for every positive denominator $q\le Y$ agree with those at $N$. |
| [Finite matrices](lean/KernelPositiveIndex.lean) | The original claim is equivalent to constructing, for each sufficiently large $N$ satisfying the hypotheses, a finite kernel matrix such that subtracting the original threshold times the Hardy Gram matrix gives a strictly positive definite form on a $k$-dimensional subspace. The construction remains open. |
| [Perron truncation](lean/UniformCutoffOperator.lean) | For sufficiently large even $N$, local GRH gives an operator-norm error bound of $Ce^{-m}(\log N)^3$ on the entire Hardy space for $m\ge1$. Taking $m=\lceil6\log\log N\rceil$ gives $C/(\log N)^3$, with a constant independent of the test-space dimension. |
| [Character support](lean/RemoteFullCharacterSupport.lean) | Under local GRH and the theorem’s shell hypotheses, if at least $k$ orthogonal character directions each reach the energy floor with coefficient $a>0$, their common support $s$ of nonprincipal characters must satisfy $aN<C(\log N)^3\#s$. |

## Sources and dependencies

These Lean sources were checked with Lean 4.36.0, the Mathlib revision linked below, and upstream modules adapted for compatibility. Recompilation requires the corresponding external modules, including the upstream GRH library for the Perron results. [Lean sources](lean/)

- @subfish-zhou · [Conditional Goldbach](https://github.com/subfish-zhou/conditional-goldbach-lean/tree/c55db645f3b4aed00374fe4aa1fcee2428c88c4b) · [Goldbach Lean](https://github.com/subfish-zhou/goldbach-lean/tree/24490c2ab7787238f816d771c9176411dcbda503)
- @RaymondVoldemortFu · [Integer-dilation identity](https://github.com/RaymondVoldemortFu/li-liu-spectral-hypotheses-lean/blob/56090686f4dcc16147ea74548d52184b2cfa89cb/Analytic435/FiniteDiscrepancy.lean)
- @lsernau · [GRH library](https://github.com/lsernau/grh-lean/commit/72fead102f663d5c7a407964a13dc0cf9d977207)
- @CGandGameEngineLearner · [Problem statement](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/64c19718e1db6294b3c8b8565066e76b1379b12c/research/problems/goldbach/routes/li-liu-spectral/tasks/L-goldbach-li-liu-miss-positive-rank.json) · [Perron modules](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/d58f6d5a062001ea8878cb5fe39f46394613d789/lean/Conjectures/Goldbach) · [GRH library used here](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/d58f6d5a062001ea8878cb5fe39f46394613d789/lean/Migrated/lsernau/grh-lean/grh_show_term)
- @leanprover-community · [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)

---

# Li–Liu 正谱重数笔记

本笔记以李嘉旻（Jiamin Li）和刘建亚（Jianya Liu）的论文《哥德巴赫猜想的假设性证明》为基础。我们探讨文中 Hardy 空间上的算术余项算子有多少个正特征值严格超过给定阈值，按重数计。[原论文](https://mrc.sdu.edu.cn/info/1018/2193.htm)

**这是一份未完成的研究笔记，供研究这一问题的读者参考。** 我们使用了包括 OpenAI Codex 在内的 AI 工具，协助探索证明思路、编写和检查 Lean 代码，以及起草说明。我们尚未解决原题。对原论文的理解、从论文定义到 Lean 表述的转换，以及笔记中的论证，都可能有误。若要引用或使用某项结果，请先对照原论文核查相应的假设和 Lean 命题。

## 原题

[L-goldbach-li-liu-miss-positive-rank](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/64c19718e1db6294b3c8b8565066e76b1379b12c/research/problems/goldbach/routes/li-liu-spectral/tasks/L-goldbach-li-liu-miss-positive-rank.json)

令 $\sigma(N)$ 表示哥德巴赫奇异级数。局部广义黎曼假设（GRH）指对每个 $d\mid N$，模 $d$ 的本原狄利克雷特征标的 $L$ 函数在临界带内的零点均有实部 $1/2$。取 $\rho(u)=\exp(-1/(u(1-u)))$ 于 $0<u<1$，区间以外及端点取零。下式中的积分均取遍实轴。

$$
k=\max\{1,\lfloor(\log N)^2\rfloor\},\qquad
A=\int_{\mathbb R}\rho^2,\qquad E=\int_{\mathbb R}(\rho')^2,\qquad
U_m=\frac{e^2}{2\pi}\left(1+256m^2\frac EA\right).
$$

中央小质量条件如下，$\theta(n)$ 在素数处取 $\log n$，其余处取零。

$$
\frac{1}{N}\sum_{\substack{1\le n<N\\3/8\le n/N\le5/8}}
\theta(n)\theta(N-n)\ \le\ \frac{A\sigma(N)}{32k}.
$$

**求证：** 对每个充分大、满足局部 GRH 及上述中央质量上界的偶数 $N$，Li–Liu Hardy 算子至少有 $k$ 个正特征值严格大于 $\sigma(N)/(4\sqrt{U_k})$，按重数计。[完整 Lean 命题](lean/FrozenReduction.lean#L84)

## Lean 中的阶段性结果

在上述假设下，下表所列 Lean 命题给出的数量下界，在较低阈值下为 $k$，在原题阈值下为 $\lfloor319\sqrt{k}/250\rfloor$。我们尚未证明原题阈值下的数量能达到 $k$。

| 门槛 $t$ | 严格大于 $t$ 的特征值个数（按重数计） | Lean 定理 |
|---|---|---|
| $\sigma(N)/(4\sqrt{U_k})$（原题） | 至少 $\lfloor319\sqrt{k}/250\rfloor$ | [frozen_319_over_250_rank](lean/SepticFrozenRank.lean) |
| $67\sigma(N)/(2U_k)$ | 至少 $k$ | [full_rank_sixty_seven_halves](lean/FrozenFlatHeight.lean) |
| $\sigma(N)/(3U_m)$ | 对每个正整数 $m$ 至少有 $m$ 个，同一个特征基中有无穷多个正谱指标。 | [all_positive_ranks](lean/FrozenInfinitePositiveSpectrum.lean) |

证明在中央区间内选取成对反射的光滑测试函数，用小质量条件控制算术损失，再将测试空间的维数转为谱重数。第一行的常数用到能量下界 $E\ge45A/2$。 [原命题](lean/FrozenReduction.lean) · [镜像测试族](lean/FlatMirrorFamily.lean) · [能量下界](lean/MirrorFrozenSepticEnergy.lean)

## 小弧估计与开放步骤

令 $L=\log N$、$H=\lfloor N/L^{12}\rfloor$、$e(t)=\exp(2\pi i t)$。在证明选取的中央短区间上，写 $S(t)=\sum_p(\log p)e(pt)$，其中只对该区间内的素数求和，$\mathfrak m$ 为相应的小弧。在中央小质量条件下，对每个充分大的偶数 $N$，存在同一个正整数步长 $d$，满足 $kd\le H$，使下式对每个 $z\in\mathbb C^k$ 成立。 [小弧积分下界](lean/BulkMinorPolynomial.lean)

$$
-\operatorname{Re}\int_{\mathfrak m} S(t)^2 e(-Nt)
\left|\sum_{i=0}^{k-1}z_i e(2idt)\right|^2\,dt
\ \ge\ \frac{N}{147456}\sum_{i=0}^{k-1}|z_i|^2 .
$$

把这个 $k$ 维估计转到原题门槛，还要控制主弧补偿、样本对角项、连续模型和 Hardy 范数。常数测试的主弧贡献实部至少为 $N/73728$。在同一短区间内，对与 $N$ 互素的素数幂求和，所得未归一化对角项至少为 $N\log N/512$。若只用支撑在中央区间的实值光滑测试函数，原门槛上的严格正方向至多有 $C\sqrt{k}$ 个。 [主弧](lean/BulkMinorOddEnergy.lean) · [对角项](lean/BulkActualDiagonal.lean) · [维数上界](lean/LiLiuSignedGrid.lean)

## 其他结果

| 结果 | 结论 |
|---|---|
| [例外集](lean/BulkFrozenExceptions.lean) | 对充分大的 $X$，区间 $[X,2X)$ 内满足中央小质量条件的偶数至多有 $CX/(\log X)^{21}$ 个。 |
| [邻近指标](lean/BulkRamanujanProgression.lean) | 取 $x=\lfloor9N/10\rfloor$，令 $R(n)$ 为 $[x/2,2x/3]$ 中和为 $n$ 的有序素数对的对数加权和。对每个充分大的例外偶数 $N$，若 $Y!\le L^4$，可选 $d>0$ 满足 $Y!\mid d$、$kd\le H$。对所有 $1\le j\le k$，同时有 $R(N\pm2jd)>R(N)+N/147456$，且各正分母 $q\le Y$ 的拉马努金系数与指标 $N$ 处相同。 |
| [有限矩阵](lean/KernelPositiveIndex.lean) | 原命题等价于对每个充分大且满足假设的 $N$ 构造有限核矩阵，使核矩阵减去原门槛乘以 Hardy Gram 矩阵后，在一个 $k$ 维子空间上严格正定。构造仍待完成。 |
| [Perron 截断](lean/UniformCutoffOperator.lean) | 对充分大的偶数 $N$，局部 GRH 给出整个 Hardy 空间上的算子范数误差上界 $Ce^{-m}(\log N)^3$，其中 $m\ge1$。取 $m=\lceil6\log\log N\rceil$ 得 $C/(\log N)^3$，常数与测试空间的维数无关。 |
| [特征标支撑](lean/RemoteFullCharacterSupport.lean) | 在局部 GRH 及该定理的壳层假设下，若至少 $k$ 个正交特征标方向都达到系数为 $a>0$ 的能量下界，则其共同的非主特征标支撑 $s$ 必须满足 $aN<C(\log N)^3\#s$。 |

## 源码与依赖

这些 Lean 源码在 Lean 4.36.0、下列 Mathlib 版本和经兼容性调整的上游模块环境中核验。重新编译需要相应的外部模块，Perron 部分还需要上游的 GRH 库。 [Lean 源码](lean/)

- @subfish-zhou · [Conditional Goldbach](https://github.com/subfish-zhou/conditional-goldbach-lean/tree/c55db645f3b4aed00374fe4aa1fcee2428c88c4b) · [Goldbach Lean](https://github.com/subfish-zhou/goldbach-lean/tree/24490c2ab7787238f816d771c9176411dcbda503)
- @RaymondVoldemortFu · [整数膨胀恒等式](https://github.com/RaymondVoldemortFu/li-liu-spectral-hypotheses-lean/blob/56090686f4dcc16147ea74548d52184b2cfa89cb/Analytic435/FiniteDiscrepancy.lean)
- @lsernau · [GRH 库](https://github.com/lsernau/grh-lean/commit/72fead102f663d5c7a407964a13dc0cf9d977207)
- @CGandGameEngineLearner · [题面](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/64c19718e1db6294b3c8b8565066e76b1379b12c/research/problems/goldbach/routes/li-liu-spectral/tasks/L-goldbach-li-liu-miss-positive-rank.json) · [Perron 模块](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/d58f6d5a062001ea8878cb5fe39f46394613d789/lean/Conjectures/Goldbach) · [本笔记所用的 GRH 库](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/d58f6d5a062001ea8878cb5fe39f46394613d789/lean/Migrated/lsernau/grh-lean/grh_show_term)
- @leanprover-community · [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)

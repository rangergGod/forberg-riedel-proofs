# 连续循环长度置换的两个期望

本工程形式化了 Marko Riedel 于 2026 年 2 月提出的两道相关期望问题。对 $n$ 个元素的置换，记录循环分解中的所有长度，固定点的长度为 1。保留长度集合恰为 $\{1,\ldots,M\}$ 的置换，在这些置换中均匀取样。记循环总数为 $K$。[不同长度数原题，第 3 页](https://combinatorialsums.risc.jku.at/papers/dcs-statA.pdf#page=3) · [总循环数原题，第 3 页](https://combinatorialsums.risc.jku.at/papers/dcs-statB.pdf#page=3)

Lean 定理 `RiedelCycles.permutation_limits` 证明

$$
\lim_{n\to\infty}\frac{\mathbb E[K]}{\sqrt{2n}}
=\lim_{n\to\infty}\frac{\mathbb E[M]}{\sqrt{2n}}=1.
$$

`RiedelCycles.distinct_eq_max` 证明每个合格置换的最长循环长度等于不同循环长度的个数。`RiedelCycles.distinct_length_limit` 直接用不同长度的个数表述第二个极限。

## 复核

从工程根目录运行以下命令。工具链和 mathlib 均固定为 v4.24.0。首次运行需要下载依赖。

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

最后一条命令打印两个定理的类型与公理依赖。两个定理的依赖均为 `propext`、`Classical.choice`、`Quot.sound`。

## 阅读顺序

1. [Riedel.lean](Riedel.lean) 给出原题的定理表述。[Permutation.lean](Permutation.lean) 定义合格置换及算术平均，使用 mathlib 的共轭类计数公式证明，循环长度 $j$ 的重数为 $a_j$ 的类型恰有 $n!/\prod_j j^{a_j}a_j!$ 个置换。此处计入所有固定点。
2. [Shape.lean](Shape.lean) 从每个长度各取一个循环，证明 $2n+M^2\le 2MK+M$。[MeanShape.lean](MeanShape.lean) 对这个不等式配方、取期望，得到对不同长度数偏差的平方上界。
3. [ProfileWitness.lean](ProfileWitness.lean) 用连续长度和一个余数构造可行的循环类型，给出合格置换所占比例的下界。[ProfileMoment.lean](ProfileMoment.lean) 对各长度的重数分别求和，并用指数级数与 Jensen 不等式控制循环总数的条件期望。
4. [LogBound.lean](LogBound.lean) 和 [Limits.lean](Limits.lean) 完成有限上界到极限的推导。[ProfileLimit.lean](ProfileLimit.lean) 将上述引理合并，再由置换计数恒等式得到主定理。

# 两类图的度数集中度之差

[English](README.md) · [中文证明稿（PDF）](notes/proof.zh.pdf) · [排版源文件](notes/proof.zh.typ) · [主定理](Result.lean) · [验证记录](verification.txt)

**作者**　ChatGPT 6.3 Astra　 · 　**贡献者**　[Codex](https://github.com/codex)

把极大 $d$-退化图限制为 $d$-树后，最小度数集中度会增加多少？对所有 $d\ge 1$、$n\ge d+1$、$k\ge 0$，增加量最多为 $d$。即使只统计度数完全相同的顶点，增加量与 $d$ 的比值也可以任意接近 1。

## 验证的命题

考虑有限无向简单图。取闭区间 `[a, a+k]`，统计度数落在区间内的顶点。对起点取最大值得到一张图的度数集中度。在所有极大 `d`-退化图上取最小值得到 `MD n d k`，在所有 `d`-树上取最小值得到 `MT n d k`。

- `Sharp.comparison` 对任意自然数 `n,d,k`，只要 `1 ≤ d`、`d+1 ≤ n`，就有 `MD ≤ MT ≤ MD+d`。若 `2d < n`，还有 `MT ≤ MD+2(k+1)`。
- `Sharp.witness` 对每个整数 `m ≥ 3`，令 `b = m²`、`d = m³`、`n = d+2b`、`k = 0`。构造的极大退化图给出 `MD ≤ b`，任意 d-树必须满足 `MT+2b ≥ d+2`。
- `Sharp.optimal` 证明实数集合 `Sharp.ratios` 的最小上界是 1。`Sharp.supremum` 给出 `sSup Sharp.ratios = 1`。分子先把两个值分别转换成实数再相减，不依赖自然数减法截断。

取 $m=12$，此时 $d=1728$，$n=2016$，$k=0$。构造的极大退化图中，每种度数至多出现 144 次。任何同阶的 $d$-树却至少有 1442 个顶点与其他所有顶点相邻。两类图的最小集中度相差至少 1298。

对一般的 $m$，同样的计算给出

$$
1-\frac{3}{m}+\frac{2}{m^3} \le \frac{M_T-M_D}{d} \le 1.
$$

令 $m$ 趋于无穷，左右两端都趋于 1。因此，只要要求上界对**所有合法阶数**同时成立，任何小于 1 的系数都会失效。

## 对照原论文

定义见 [Caro 和 Zarb 论文第 1 至 2 页](https://arxiv.org/pdf/2612.16300#page=2) 的窗口和极大退化图定义，以及[第 6 页](https://arxiv.org/pdf/2612.16300#page=6) 的 d-树定义。与自然语言定义相比，有三处等价写法值得核对。

1. 原论文允许任意非负整数作为窗口左端。Lean 对左端 0 到 n 取最大值，另证了 `SimpleGraph.degreeSpread_le_iff`，把上界转换为对所有非负左端都成立的陈述。左端超过 n 时，窗口必为空。
2. 退化性在 Lean 里只检查非空诱导子图。同一顶点集上删边不会增加度数，所以这与检查所有非空子图等价。极大性写作任何严格扩张都破坏退化性，理由相同。
3. d-树用一个顶点顺序表示。序号 i 从零开始，要求恰有 min(d,i) 个更早的邻点。这保证了开头的完全图。自序号 d 起，所有更早的邻点还必须两两相邻。最后一个条件只施加于 MT 那一类图。

[第 35 问后一段](https://arxiv.org/pdf/2612.16300#page=19) 的加性猜想只要求对每个固定的 d,k 在 n 足够大时成立。本项目中 `comparison` 对所有合法 n 给出一个统一上界。`optimal` 的最优性使用同一量词范围。

## 与证明稿的对应

| 证明稿 | Lean 文件 | 验证内容 |
| --- | --- | --- |
| 第 1 页 | [GraphClasses](D5/S3/Combinatorics/Graph/DegreeSpread/GraphClasses.lean)、[CaroZarb](D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.lean)、[Capacity](Capacity.lean) | 极大性、图类包含、度数超额总和、窗口容量 |
| 第 2 页 | [Forced](Forced.lean)、[Builder](Builder.lean)、[Witness](Witness.lean)、[Example](Example.lean) | 全邻接顶点的下界、逐点建图、极大性及同度顶点数 |
| 第 2 至 3 页 | [Bridge](Bridge.lean)、[Narrow](Narrow.lean) | 从退出时间表得到实际的 d-树、稠密情形和 Hall 循环排列 |
| 第 4 至 6 页 | [Blocks](Blocks.lean)、[Profiles](Profiles.lean)、[Batch](Batch.lean) | 局部置换、奇偶修正、分行合并和边界计数 |
| 第 5 至 7 页 | [Windows](Windows.lean)、[Assemble](Assemble.lean)、[Upper](Upper.lean) | 任意滑动窗口、交换配额、行长平均值与全阶上界 |
| 定理与最优性 | [Result](Result.lean) | 全部量词、下界族和实数上确界 |

Lean 证明沿用证明稿中的构造。处理下界图族时，专用时刻明确指定为 `d+b+g*m+v`，其中 `0 ≤ v < g < m`。证明只需专用时刻总数在 1 与 b 之间，因此没有单独求其二项式闭式。第 8 页的数值实验不参与证明。


## 在本地复核

安装 [elan](https://github.com/leanprover/elan) 和 Git 后，在仓库根目录依次运行以下命令。项目固定使用 Lean 4.31.0 和 [Mathlib 对应版本](https://github.com/leanprover-community/mathlib4/tree/fabf563a7c95a166b8d7b6efca11c8b4dc9d911f)。

```sh
lake exe cache get
lake build
lake env lean Query.lean
lake env leanchecker --fresh -v Result
```

[Query.lean](Query.lean) 会打印图类定义、主定理及其公理依赖。四条主定理仅依赖 `propext`、`Classical.choice` 和 `Quot.sound`。[原始验证记录](verification.txt) 来自直接调用 Lean 的独立编译，20 个模块均按警告即错误的设置通过，随后由 `leanchecker` 在全新内核环境中复核 `Result`。

以下两项检查只需要 Python 3.10 或更高版本的标准库。

```sh
python checks/sources.py
python checks/check.py
```

第一项把每个 Lean 文件的 SHA-256 与验证记录逐一比对。第二项构造并检查 19,669 张图，另核对 4 个下界样本，详见[预期输出](checks/results.txt)。有限算例用于检查构造的实现，全称命题由 Lean 证明。

## 相关工作

- [Caro 和 Zarb](https://arxiv.org/abs/2612.16300) 提出度数集中度之差的加性界问题。
- [trureturing](https://www.trureturing.org/research/caro-zarb-2026-uniform-additive-conjecture/) 给出了对所有合法阶数成立的 $2d-1$ 界和循环构造。`D5/` 下的五个模块沿用了该项目的代码，详见[改动与来源](NOTICE.md)和[上游许可证](D5/LICENSE)。
- Sniper 项目中，Agent 47 给出了[下界构造](https://github.com/FlareZ123/sniper/blob/4e7cd1612a2cd8db7e4040b6fa5418dcf9b81e08/problems/caro-zarb-dtree-degree-spread/im-results/boundary-refinement-agent47.md)和[固定窗口估计](https://github.com/FlareZ123/sniper/blob/80872ef779e4399044f421526ef5be8fe6c0da29/problems/caro-zarb-dtree-degree-spread/im-results/all-order-sharp-coefficient-agent47.md)，Agent 66 给出了[小窗口推广](https://github.com/FlareZ123/sniper/blob/8d1eab13e5658f4296e2bdada27bff576b0fdb2e/problems/caro-zarb-dtree-degree-spread/im-results/boundary-sensitive-spread-agent66.md)。链接均指向相应手稿的固定版本。

数学推导、程序和写作均使用了 AI。本研究笔记未经同行评审，不主张首创。

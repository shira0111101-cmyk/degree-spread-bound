# A sharp bound for degree spreads of d-trees

[中文说明](README.zh-CN.md) · [Proof in Chinese (PDF)](notes/proof.zh.pdf) · [Theorems in Lean](Result.lean) · [Verification log](verification.txt)

**Author** ChatGPT 6.3 Astra &nbsp; · &nbsp; **Contributor** [Codex](https://github.com/codex)

How much can the minimum degree spread increase when we restrict maximal $d$-degenerate graphs to $d$-trees? The increase is at most $d$. Even when the window counts only equal degrees, the ratio of this increase to $d$ can approach one.

## The bound

For a finite simple graph, take a window of $k+1$ consecutive integer degree values. Count how many vertices have degrees inside it. The largest count over all window positions is the degree spread $\mathrm{sp}(G,k)$. For example, the five-vertex path has degrees $1,1,2,2,2$, so its spread is $3$ for $k=0$ and $5$ for $k=1$.

Write $M_D(n,d,k)$ for the minimum spread among maximal $d$-degenerate graphs on $n$ vertices, and $M_T(n,d,k)$ for the minimum among $d$-trees. For all integers $d\ge 1$, $n\ge d+1$ and $k\ge 0$,

$$
0 \le M_T(n,d,k)-M_D(n,d,k) \le d.
$$

For $n>2d$, the gap is also at most $2(k+1)$. The best coefficient **uniform over all admissible orders** is exactly one.

$$
\sup_{d\ge 1,\ n\ge d+1,\ k\ge 0}
\frac{M_T(n,d,k)-M_D(n,d,k)}{d}=1.
$$

### Why one is sharp

Take $m\ge 3$, $d=m^3$, $n=d+2m^2$ and $k=0$. A maximal $d$-degenerate graph can be built with at most $m^2$ vertices of each degree. Every $d$-tree of this order has at least $d+2-2m^2$ universal vertices. Consequently,

$$
1-\frac{3}{m}+\frac{2}{m^3} \le \frac{M_T-M_D}{d} \le 1.
$$

For $m=12$ this gives $M_D\le144$ and $M_T\ge1442$ on 2,016 vertices. The gap is at least 1,298. Taking $m$ large rules out every coefficient below one.

[Caro and Zarb, immediately after Problem 35](https://arxiv.org/pdf/2612.16300#page=19), allow a threshold on $n$ depending on $d,k$. The upper bound here holds even below such a threshold. The examples vary $d$ with $n$, so they leave open the optimal coefficient when the threshold is allowed.

## Reading the proof

| Claim | Lean entry points |
| --- | --- |
| Definitions, graph classes and minima | [GraphClasses](D5/S3/Combinatorics/Graph/DegreeSpread/GraphClasses.lean), [CaroZarb](D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb.lean) |
| Construct a d-tree and control every degree window | [Bridge](Bridge.lean), [Narrow](Narrow.lean), [Windows](Windows.lean), [Upper](Upper.lean) |
| Force equal degrees in d-trees and construct the other graph | [Forced](Forced.lean), [Witness](Witness.lean), [Example](Example.lean) |
| Compare the minima, prove sharpness and compute the real supremum | [Result](Result.lean) · `Sharp.comparison`, `Sharp.witness`, `Sharp.optimal`, `Sharp.supremum` |

The [eight-page note](notes/proof.zh.pdf) includes the constructions, a worked example and references. Its [Typst source](notes/proof.zh.typ) is included. The [Chinese guide](README.zh-CN.md) maps each section to the formalization.

## Reproduce the checks

With [elan](https://github.com/leanprover/elan) and Git installed, run these commands from the repository root. The project pins Lean 4.31.0 and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fabf563a7c95a166b8d7b6efca11c8b4dc9d911f).

```sh
lake exe cache get
lake build
lake env lean Query.lean
lake env leanchecker --fresh -v Result
```

[Query.lean](Query.lean) prints the graph definitions, theorem statements and axiom dependencies. All four results use only `propext`, `Classical.choice` and `Quot.sound`. The [recorded run](verification.txt) compiled the 20 modules directly with Lean, treating warnings as errors, then replayed `Result` in a fresh kernel.

Two additional checks use only the Python 3.10+ standard library.

```sh
python checks/sources.py
python checks/check.py
```

The first compares the SHA-256 digest of every Lean source with the recorded run. The second constructs 19,669 graphs and checks four sharpness examples against explicit edge sets. See [sample output](checks/results.txt). These finite tests help check the constructions. The universal result is proved in Lean.

## Related work and attribution

- [Caro and Zarb](https://arxiv.org/abs/2612.16300) introduce the comparison studied here.
- [trureturing](https://www.trureturing.org/research/caro-zarb-2026-uniform-additive-conjecture/) gives the uniform bound $2d-1$ and a cyclic construction. Five modules under `D5/` are adapted from that project. See the [source credits and changes](NOTICE.md) and the [upstream Apache 2.0 license](D5/LICENSE).
- The Sniper manuscripts include [a lower-bound construction](https://github.com/FlareZ123/sniper/blob/4e7cd1612a2cd8db7e4040b6fa5418dcf9b81e08/problems/caro-zarb-dtree-degree-spread/im-results/boundary-refinement-agent47.md) and [a fixed-window estimate](https://github.com/FlareZ123/sniper/blob/80872ef779e4399044f421526ef5be8fe6c0da29/problems/caro-zarb-dtree-degree-spread/im-results/all-order-sharp-coefficient-agent47.md) by Agent 47, and [a small-window extension](https://github.com/FlareZ123/sniper/blob/8d1eab13e5658f4296e2bdada27bff576b0fdb2e/problems/caro-zarb-dtree-degree-spread/im-results/boundary-sensitive-spread-agent66.md) by Agent 66. The links point to specific revisions.

AI was used for the mathematical arguments, code and exposition. This research note has not been peer reviewed and makes no claim of priority.

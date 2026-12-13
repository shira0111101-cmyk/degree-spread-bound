# Source attribution

The five modules under `D5/` are derived from the [trureturing project](https://github.com/the-omega-institute/trureturing/tree/ed2c3c6f54ae3e4adf6c5ac08af82245008a021f/D5/S3) by the upstream contributors, commit `ed2c3c6f54ae3e4adf6c5ac08af82245008a021f`. The upstream Apache License 2.0 is reproduced in [D5/LICENSE](D5/LICENSE). The local changes below support Lean 4.31.0.

- `FiniteGroups/Hall/PrescribedDifferences.lean` supplies the finite abelian group prescribed-differences theorem. Imports were narrowed, some names were adapted and the existence of points outside a range was proved by cardinality.
- `Combinatorics/Graph/DeletionResilientCliques/ColorableInducedSubgraph.lean` supplies the earlier-neighbours definition. The upstream code was retained.
- `Combinatorics/Graph/DegreeSpread/GraphClasses.lean` supplies the graph predicates, the equivalence between maximal degeneracy and saturated orders, and the excess sum. Rewrites for decidability instances and conditional branches were adapted.
- `Combinatorics/Graph/DegreeSpread/CliqueSchedule.lean` supplies cyclic orderings, active cliques, and degree identities. Private declarations used by the new proof are exposed.
- `Combinatorics/Graph/DegreeSpread/CaroZarb.lean` retains the finite definitions and lemmas up to and including `md_le_mt`. The later comparison and limit arguments and their analysis imports have been omitted. Private declarations are exposed.

The proofs of the sharp uniform bound and optimality are in the top-level Lean modules, namespace `Sharp`. They use the cyclic scheduling idea of the [earlier uniform comparison](https://www.trureturing.org/research/caro-zarb-2026-uniform-additive-conjecture/). The formal statement here concerns the sharp coefficient for all legal finite orders. The source question appears after Problem 35 of [Y. Caro and C. Zarb, Spreads of degrees in maximal d-degenerate graphs](https://arxiv.org/pdf/2612.16300#page=19).

The Lean toolchain and Mathlib are external dependencies and are excluded from the source archive.

# Decision card: Conjecture 9 (`conj:deg`) source conventions

- **Source:** I. Kaygorodov, A. Khudoyberdiyev, R. Yusupov, arXiv:2612.38449v1, Conjecture 9 (lines 2474-2479); multiplicative basis lines 821-827; degeneration lines 1266-1270.
- **Reading 1 (set closure):** for every $n \ge 3$, the closure of the set of algebras of dimension $n$ with a multiplicative basis is contained in the set of algebras with a quasi-multiplicative basis. Refuted in every dimension $n \ge 3$ by Part 2.
- **Reading 2 (single-orbit):** no algebra of dimension at least $3$ without a quasi-multiplicative basis is a degeneration (limit of a $\mathrm{GL}_n(\mathbb{C})$ orbit) of an algebra with a multiplicative basis. Refuted at $n = 3$ by Part 1.
- **Multiplicative basis:** basis $\{b_i\}$ with every $b_i b_j$ a scalar multiple of a single basis vector (zero allowed).
- **Quasi-multiplicative basis:** $A = V \oplus W$, $W \ne 0$, basis $\{e_i\}$ of $W$ satisfying (1) products $e_i e_j \in \mathbb{C} e_k$ or in $V$; (2) for each $i$ there are $j, j'$ with $e_i V \subseteq \mathbb{C} e_j$ and $V e_i \subseteq \mathbb{C} e_{j'}$; (3) $VV \subseteq \mathbb{C} e_k$ or $VV \subseteq V$.
- **Degeneration convention:** structure constants are computed in a basis $f_j = \sum_a P_{a j}(t) e_a$ via $A_{ijm}(t) = \sum_{a,b,k} P_{a i}(t) P_{b j}(t) C_{abk} (P(t)^{-1})_{m k}$; all entries are required to be polynomials (no poles at $t = 0$) and the value at $t = 0$ is the limit. Columns of $P(t)^{-1}$ are the transported multiplicative basis.
- **Dimension-3 reduction:** if a quasi-multiplicative basis has $\dim V \le 1$, Conditions (1)-(3) directly yield a multiplicative basis; hence excluding a multiplicative basis leaves only $\dim V = 2$, $\dim W = 1$.
- **All claims:** exact arithmetic over $\mathbb{Q}$ and $\mathbb{Q}(t)$ and exact Gröbner bases over $\mathbb{Q}$ only; zero floating point.

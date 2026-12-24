# Complete Disproof of Conjecture 9 (`conj:deg`, arXiv:2612.38449v1) under Both Readings

**Source.** I. Kaygorodov, A. Khudoyberdiyev, and R. Yusupov, *"Algebras with a multiplicative basis: 2-dimensional algebras, embeddings, and open questions"*, `arXiv:2612.38449v1` (Dec 23, 2026), Conjecture 9 (`conj:deg`, source lines 2474–2479), together with the definitions of multiplicative basis (lines 821–827) and degeneration (lines 1266–1270).

**Status.** Complete disproof of both readings of Conjecture 9. `SOTA: COMPLETE_CLOSURE`, blind-referee verdict v2 **PASS**. Every algebraic identity below is independently checkable by the exact verifier [`verify/verify_conj9.py`](verify/verify_conj9.py) over $\mathbb{Q}$ and $\mathbb{Q}(t)$ and by exact $\mathbb{Q}$ Gröbner bases, with zero floating-point decisions.

---

## 1. Statement, definitions, and two readings

All algebras are finite-dimensional vector spaces over $\mathbb{C}$ with an arbitrary bilinear product; they are not assumed associative, commutative, or unital. A basis $\{b_1, \dots, b_n\}$ is **multiplicative** if for every $i, j$ there are $k$ and a scalar $c \in \mathbb{C}$ such that $b_i b_j = c b_k$ (zero products allowed). Following source lines 821–827, a **quasi-multiplicative basis** (QM basis) of $A$ is a pair of subspaces $A = V \oplus W$ with $W \ne 0$ together with a basis $\{w_i\}_{i \in I}$ of $W$ such that:

1. for all $i, j \in I$, either $w_i w_j \in \mathbb{C} w_k$ for some $k \in I$, or $w_i w_j \in V$;
2. for every $i \in I$ there exist $j, j' \in I$ with $w_i V \subseteq \mathbb{C} w_j$ and $V w_i \subseteq \mathbb{C} w_{j'}$;
3. either $V V \subseteq \mathbb{C} w_k$ for some $k \in I$, or $V V \subseteq V$.

Here products of subspaces are spanned by all pairwise products.

Conjecture 9 (`conj:deg`) consists of the following two assertions.

- **Reading 1 (set closure, all $n \ge 3$).** In every dimension $n \ge 3$, the closure of the set of algebras of dimension $n$ with a multiplicative basis is contained in the set of algebras of dimension $n$ with a quasi-multiplicative basis.
- **Reading 2 (single-orbit degeneration).** No algebra of dimension at least $3$ without a quasi-multiplicative basis is a degeneration of an algebra with a multiplicative basis.

Both are false. Part 1 gives a **three-dimensional single-orbit counterexample** $C_0 \to A_0$ with $C_0$ fixed and $A_0$ having no multiplicative and no quasi-multiplicative basis; this refutes Reading 2 and also Reading 1 at $n = 3$. Part 2 gives an explicit **all $n \ge 3$** set-closure counterexample, a family $B_n(t) \to A_n$ with every $B_n(t)$ having a multiplicative basis and every $A_n$ having no quasi-multiplicative basis; this refutes Reading 1 in every dimension $n \ge 3$.

**Degeneration convention.** For an algebra $A$ with structure constants $C_{abk}$ in a basis $e_0, \dots, e_{n-1}$, and a matrix $P(t)$ invertible over $\mathbb{C}(t)$, define the transported structure constants

$$
A_{ijm}(t) = \sum_{a,b,k} P_{a i}(t) P_{b j}(t) C_{abk} (P(t)^{-1})_{m k}.
$$

Columns $f_j = \sum_a P_{a j}(t) e_a$ of $P(t)$ are the new basis vectors inside $A$. If every $A_{ijm}(t)$ is a polynomial in $t$ (no pole at $t = 0$), then $A_0 = A(0)$ is a limit of algebras isomorphic to $A$; the map $P(t)$ is an isomorphism from the algebra with tensor $A(t)$ to $A$ for every $t \ne 0$, and the columns of $P(t)^{-1}$ form a multiplicative basis of the algebra with tensor $A(t)$. This is exactly the orbit-closure convention of source lines 1266–1270.

## Part 1. Single-orbit three-dimensional counterexample $C_0 \to A_0$

### 1.1 The fixed algebra $C_0$ has a multiplicative basis

On $\mathbb{C}^3$ with basis $e_0, e_1, e_2$, define $C_0$ by the following complete multiplication table; entries are $e_i e_j$.

| $C_0$ | $e_0$ | $e_1$ | $e_2$ |
| :--- | :--- | :--- | :--- |
| $e_0$ | $e_1$ | $0$ | ${-}2 e_0$ |
| $e_1$ | $e_0$ | $e_1$ | $2 e_0$ |
| $e_2$ | $2 e_1$ | ${-}2 e_0$ | $2 e_0$ |

Every product is zero or a scalar multiple of a single coordinate basis vector. Hence $\{e_0, e_1, e_2\}$ is a multiplicative basis of $C_0$.

### 1.2 The polynomial change of basis $P(t)$ and all nine exact products

Take the new vectors

$$
f_0 = t e_0 + e_1, \qquad f_1 = t^2 e_1, \qquad f_2 = t^3 e_2.
$$

In matrix form, with columns the coordinates of $f_0, f_1, f_2$ in the basis $(e_0, e_1, e_2)$:

```
P(t) = [ t    0    0  ]
       [ 1   t^2   0  ]
       [ 0    0   t^3 ]
```

Its determinant is

$$
\det P(t) = t \cdot t^2 \cdot t^3 = t^6,
$$

which is nonzero for every $t \ne 0$, so $P(t) \in \mathrm{GL}_3(\mathbb{C}(t))$. The inverse is

$$
e_0 = t^{-1} f_0 - t^{-3} f_1, \qquad e_1 = t^{-2} f_1, \qquad e_2 = t^{-3} f_2.
$$

Let $A_t$ be the algebra whose structure constants are those of $C_0$ in the basis $(f_0, f_1, f_2)$, i.e. the transported tensor $A(t) = P(t)^{-1} \mu_{C_0}(P(t) \cdot, P(t) \cdot)$. Direct expansion gives the following **nine exact polynomial products** in $\mathbb{Z}[t]$:

| product | exact value in the basis $(f_0, f_1, f_2)$ |
| :--- | :--- |
| $f_0 f_0$ | $f_0 + f_1$ |
| $f_0 f_1$ | $f_1$ |
| $f_0 f_2$ | $(2 t^2 - 2 t^3) f_0 + (2 t - 2) f_1$ |
| $f_1 f_0$ | $t^2 f_0$ |
| $f_1 f_1$ | $t^2 f_1$ |
| $f_1 f_2$ | $2 t^4 f_0 - 2 t^2 f_1$ |
| $f_2 f_0$ | ${-}2 t^2 f_0 + (2 + 2 t^2) f_1$ |
| $f_2 f_1$ | ${-}2 t^4 f_0 + 2 t^2 f_1$ |
| $f_2 f_2$ | $2 t^5 f_0 - 2 t^3 f_1$ |

In particular every structure constant is a polynomial in $t$, with constant term independent of any negative power; there is no pole at $t = 0$. For every $t \ne 0$, $P(t) \colon A_t \to C_0$ is an algebra isomorphism: on basis vectors, $\mu_{C_0}(P(t) x, P(t) y) = P(t)\, \mu_{A_t}(x, y)$. Equivalently, the columns of $P(t)^{-1}$ form an explicit multiplicative basis of $A_t$ (they are the images under the inverse isomorphism of $e_0, e_1, e_2$).

### 1.3 The limit algebra $A_0$

Evaluating the displayed polynomial table at $t = 0$ gives the exact degeneration limit $A_0$:

| $A_0$ | $f_0$ | $f_1$ | $f_2$ |
| :--- | :--- | :--- | :--- |
| $f_0$ | $f_0 + f_1$ | $f_1$ | ${-}2 f_1$ |
| $f_1$ | $0$ | $0$ | $0$ |
| $f_2$ | $2 f_1$ | $0$ | $0$ |

Thus $A_0^2 = \mathrm{span}\{f_0, f_1\}$ has dimension $2$, $f_1 A_0 = A_0 f_1 = 0$, and $f_0 f_0 = f_0 + f_1$, $f_0 f_1 = f_1$, $f_2 f_0 = 2 f_1$. Hence $A_0 = \lim_{t \to 0} A_t$ is a single-orbit degeneration of the fixed algebra $C_0$ with a multiplicative basis.

### 1.4 $A_0$ has no multiplicative basis

Suppose $\{b_1, b_2, b_3\}$ were a multiplicative basis of $A_0$. Every product $b_i b_j$ lies in $A_0^2 = W$, and is either zero or a nonzero scalar multiple of some basis vector $b_k$. The products $b_i b_j$ span $W$, so the subset $S = \{b_k : b_k \in W\}$ of basis vectors lying in $W$ spans the two-dimensional space $W$. Therefore $|S| = 2$ and $S = \{b_{k_1}, b_{k_2}\}$ is itself a multiplicative basis of $W$: a product of two selected basis vectors lies in $W$ and, if nonzero, is a scalar multiple of a basis vector in $W$, hence of one of the selected two.

But the multiplication table of $W$, in the basis $(f_0, f_1)$, is

$$
f_0 f_0 = f_0 + f_1, \qquad f_0 f_1 = f_1, \qquad f_1 f_0 = f_1 f_1 = 0.
$$

This is the two-dimensional algebra $\mathbb{K} A_1(1)$ of the source, which has no multiplicative basis (source Corollary `cor:KVno`). Directly: the left multiplication operator $L_{f_0}$ acts on $W$ by $f_0 \mapsto f_0 + f_1$, $f_1 \mapsto f_1$, so in the basis $(f_0, f_1)$ its matrix is the single $2 \times 2$ Jordan block

```
L_{f0}|_W = [ 1  0 ]
            [ 1  1 ]
```

In a multiplicative basis of $W$, every column of $L_{f_0}$ would be a scalar multiple of a single basis vector, so the matrix would be column-monomial with at most one nonzero entry per column. Since $L_{f_0}$ is invertible, such a matrix is invertible column-monomial, hence a product of a permutation matrix and a diagonal matrix and therefore diagonalizable over $\mathbb{C}$. The displayed single Jordan block is not diagonalizable. Contradiction. (The same nonexistence is independently confirmed by the exact two-chart $\mathbb{Q}$ Gröbner computation in [`verify/verify_conj9.py`](verify/verify_conj9.py): both charts give unit ideal $[1]$.)

### 1.5 $A_0$ has no quasi-multiplicative basis: elementary proof

We give a completely elementary proof covering all cases. First observe that a QM basis with $\dim V \le 1$ forces a multiplicative basis, in any dimension $n$. If $V = 0$, then condition (1) says every product of two given basis vectors of $W = A_0$ is zero or a scalar multiple of a basis vector, so the given basis of $W$ is already multiplicative. If $V = \mathbb{C} v$ is one-dimensional, with $W$ basis $\{e_i\}$, then $E \cup \{v\}$ is a basis: products $e_i e_j$ are zero or multiples of some $e_k$ by (1); $e_i v$ and $v e_i$ are zero or multiples of a basis vector by (2); and $v v$ is zero or a multiple of some $e_k$ or of $v$ by (3). Hence $E \cup \{v\}$ is a multiplicative basis. Since $A_0$ has no multiplicative basis by Section 1.4, a QM basis of $A_0$ would necessarily have $\dim V = 2$ and $\dim W = 1$.

Assume therefore that $A_0 = V \oplus \mathbb{C} e$ with $\dim V = 2$ and $e = a f_0 + b f_1 + c f_2 \ne 0$. Note that $\dim V \le 1$ is impossible, so $W = \mathbb{C} e$ and condition (2) reduces to $e V \subseteq \mathbb{C} e$ and $V e \subseteq \mathbb{C} e$. For a general vector $y = y_0 f_0 + y_1 f_1 + y_2 f_2 \in A_0$, direct computation from the table of $A_0$ gives

$$
e y = (a y_0) f_0 + \big(a(y_0 + y_1 - 2 y_2) + 2 c y_0\big) f_1,
$$

$$
y e = (a y_0) f_0 + \big(y_0(a + b - 2 c) + 2 a y_2\big) f_1.
$$

We split into three exhaustive cases.

**Case 1: $c \ne 0$.** Then $\mathbb{C} e \cap A_0^2 = \{0\}$, because $e$ has a nonzero component in $f_2$ while $A_0^2 = \mathrm{span}\{f_0, f_1\}$. Since $e V \subseteq \mathbb{C} e$ and $e V \subseteq A_0^2$, we get $e V = 0$; similarly $V e = 0$. Thus $V \subseteq \ker L_e \cap \ker R_e$.

- If $a \ne 0$: $e y = 0$ forces $a y_0 = 0$, so $y_0 = 0$, and then $a(y_1 - 2 y_2) = 0$, so $y_1 = 2 y_2$. Then $y e = 0$ gives $2 a y_2 = 0$, so $y_2 = 0$ and $y = 0$. Hence $\ker L_e \cap \ker R_e = \{0\}$, contradicting $\dim V = 2$.
- If $a = 0$: $c \ne 0$, and $e y = (2 c y_0) f_1$, so $\ker L_e = \{y_0 = 0\} = \mathrm{span}\{f_1, f_2\}$. Since $\dim V = 2$ and $V \subseteq \ker L_e$, we get $V = \mathrm{span}\{f_1, f_2\}$. But $e = b f_1 + c f_2 \in V$, contradicting $A_0 = V \oplus \mathbb{C} e$.

**Case 2: $c = 0$ and $a \ne 0$.** Rescaling $e$ (which does not change $\mathbb{C} e$) we may assume $a = 1$, so $e = f_0 + b f_1$. For $y \in V$, the requirement $e y \in \mathbb{C} e$ is the vanishing of the coefficient of $f_1$ in $e y$ minus $b$ times the coefficient of $f_0$ in $e y$, i.e.

$$
(1 - b) y_0 + y_1 - 2 y_2 = 0,
$$

and $y e \in \mathbb{C} e$ is similarly

$$
y_0 + 2 y_2 = 0.
$$

The coefficient matrix of these two linear equations in $(y_0, y_1, y_2)$ is

```
[  1    0    2 ]
[ 1-b   1   -2 ]
```

whose leading $2 \times 2$ minor is $1 \cdot 1 - 0 = 1 \ne 0$ for every $b \in \mathbb{C}$. Hence the two equations are linearly independent and their common solution space has dimension $3 - 2 = 1$, strictly smaller than $\dim V = 2$. Since $V$ lies in this common solution space, contradiction.

**Case 3: $c = 0$ and $a = 0$.** Since $e \ne 0$ we have $b \ne 0$; rescaling gives $e = f_1$. Since $f_1 \notin V$ (as $A_0 = V \oplus \mathbb{C} f_1$), we may choose a basis of $V$ of the form $v_1 = f_0 + \alpha f_1$, $v_2 = f_2 + \beta f_1$. Using the table of $A_0$,

$$
v_1 v_1 = f_0 + (1 + \alpha) f_1 = v_1 + f_1, \qquad v_2 v_1 = 2 f_1.
$$

The product $v_1 v_1$ has coefficient $1 \ne 0$ on $f_0$, so $v_1 v_1 \notin \mathbb{C} e = \mathbb{C} f_1$. This rules out $V^2 \subseteq \mathbb{C} e$ in condition (3). If instead $V^2 \subseteq V$, then $f_1 = v_1 v_1 - v_1 \in V$, contradicting $V \cap \mathbb{C} f_1 = \{0\}$ (and $2 f_1 = v_2 v_1 \in V$ gives the same contradiction). So condition (3) fails in both branches.

All three cases lead to contradictions. Hence $A_0$ admits no quasi-multiplicative basis. This completes a self-contained, human-readable proof of Part 1.

### 1.6 Independent Gröbner certificates over $\mathbb{Q}$ for the no-QM claim

Independently of the case analysis, the nonexistence of a QM basis with $\dim V = 2$ is certified by exact Gröbner bases over $\mathbb{Q}$. Write a general element of a 2-plane complement as $e$ in one of the three projective charts (one coordinate normalized to $1$), with basis vectors $v_1 = w_1 + p e$, $v_2 = w_2 + q e$ of $V$ such that $\det(e, v_1, v_2) = \pm 1$. This uses variables $(x, y, p, q)$ in each chart. Condition (2) gives two cross-product equations per vector $v_1, v_2$. Condition (1) with $W = \mathbb{C} e$ requires $e^2 \in \mathbb{C} e$ or $e^2 \in V$; there are $2$ branches, each expressed by the vanishing of the relevant cross products or the $3 \times 3$ determinant. Condition (3) requires $V^2 \subseteq \mathbb{C} e$ or $V^2 \subseteq V$; again $2$ branches, applied to all four products $v_i v_j$. This gives $3 \times 2 \times 2 = 12$ polynomial systems over $\mathbb{Q}$. For $A_0$, every one of the 12 reduced Gröbner bases (with `domain = sp.QQ`, in grevlex order on the variables $(x, y, p, q)$ is the unit ideal $[1]$:

| chart | $e^2$ branch | $V^2$ branch | reduced Gröbner basis |
| :--- | :--- | :--- | :--- |
| `chart0_e0=1` | $e^2 \in \mathbb{C} e$ | $V^2 \subseteq \mathbb{C} e$ | $[1]$ |
| `chart0_e0=1` | $e^2 \in \mathbb{C} e$ | $V^2 \subseteq V$ | $[1]$ |
| `chart0_e0=1` | $e^2 \in V$ | $V^2 \subseteq \mathbb{C} e$ | $[1]$ |
| `chart0_e0=1` | $e^2 \in V$ | $V^2 \subseteq V$ | $[1]$ |
| `chart1_e1=1` | $e^2 \in \mathbb{C} e$ | $V^2 \subseteq \mathbb{C} e$ | $[1]$ |
| `chart1_e1=1` | $e^2 \in \mathbb{C} e$ | $V^2 \subseteq V$ | $[1]$ |
| `chart1_e1=1` | $e^2 \in V$ | $V^2 \subseteq \mathbb{C} e$ | $[1]$ |
| `chart1_e1=1` | $e^2 \in V$ | $V^2 \subseteq V$ | $[1]$ |
| `chart2_e2=1` | $e^2 \in \mathbb{C} e$ | $V^2 \subseteq \mathbb{C} e$ | $[1]$ |
| `chart2_e2=1` | $e^2 \in \mathbb{C} e$ | $V^2 \subseteq V$ | $[1]$ |
| `chart2_e2=1` | $e^2 \in V$ | $V^2 \subseteq \mathbb{C} e$ | $[1]$ |
| `chart2_e2=1` | $e^2 \in V$ | $V^2 \subseteq V$ | $[1]$ |

By Hilbert's Nullstellensatz, the ideal $[1]$ has no common zero over $\mathbb{C}$, so no such decomposition exists. Together with the reduction $\dim V \le 1 \Rightarrow$ multiplicative basis (Section 1.5), this proves that $A_0$ has no quasi-multiplicative basis. Therefore $C_0 \to A_0$ is a complete three-dimensional single-orbit counterexample, refuting Reading 2, and Reading 1 at $n = 3$.

## Part 2. Set-closure counterexample for all $n \ge 3$: $B_n(t) \to A_n$

### 2.1 Construction of $B_n(t)$ and the degeneration to $A_n$

Fix $n \ge 3$ and put $m = n - 1 \ge 2$. Let $B_n(t) = \mathbb{C} h \oplus U$, where $U = \mathrm{span}\{u_0, \dots, u_{m-1}\}$, with products

$$
h u_k = (1 + k t) u_k, \qquad u_k h = -(1 + k t) u_k \quad (0 \le k \le m-1),
$$

and $h^2 = 0$, $U^2 = 0$. For every $t \in \mathbb{C}$, every product is zero or a scalar multiple of a single coordinate basis vector, so $\{h, u_0, \dots, u_{m-1}\}$ is a multiplicative basis of $B_n(t)$. (Each $B_n(t)$ is a Lie algebra.)

For $t \ne 0$, define new vectors

$$
f_j = \sum_{r=0}^{j} \frac{1}{r!\, t^r} u_{m-1-j+r} \qquad (j = 0, \dots, m-1).
$$

The change-of-basis matrix $P_n(t)$ has column $0$ equal to the coordinate vector of $h$, and column $1 + j$ equal to the coordinates of $f_j$. In column $j$ of the block on $U$, the minimal row index of a nonzero entry is $k = m - 1 - j$, where the entry is $1$; all entries in rows $k' < m - 1 - j$ vanish. Hence the block on $U$ is anti-lower-triangular with entries equal to $1$ on the anti-diagonal. Therefore

$$
\det P_n(t) = (-1)^{m(m-1)/2} \in \{+1, -1\},
$$

independent of $t$, and $P_n(t)$ is invertible for every $t$, in particular invertible over $\mathbb{C}(t)$.

Let $D = \mathrm{ad}_h\vert_U$, so $D u_k = (1 + k t) u_k$. Then

$$
D f_j = \sum_{r=0}^{j} \frac{1 + (m - 1 - j + r) t}{r!\, t^r} u_{m-1-j+r}.
$$

Splitting off $(1 + (m - 1 - j) t) f_j$ leaves

$$
\sum_{r=1}^{j} \frac{r t}{r!\, t^r} u_{m-1-j+r}
= \sum_{r=1}^{j} \frac{1}{(r-1)!\, t^{r-1}} u_{m-1-(j-1)+(r-1)}
= f_{j-1},
$$

where $f_{-1} := 0$. This proves the exact identity

$$
D f_j = h f_j = \big(1 + (m - 1 - j) t\big) f_j + f_{j-1} \qquad (j = 0, \dots, m-1),
$$

and, since $u f_j = - f_j u$ for $u \in U$, also

$$
f_j h = -\big(1 + (m - 1 - j) t\big) f_j - f_{j-1}.
$$

All remaining products $f_i f_j$ and $h^2$ vanish. In the basis $(h, f_0, \dots, f_{m-1})$, every structure constant of $B_n(t)$ is therefore a polynomial of degree at most $1$ in $t$, with no pole at $t = 0$. Evaluating at $t = 0$ yields the limit algebra $A_n = \mathbb{C} h \oplus U$ with products

$$
h f_j = f_j + f_{j-1}, \qquad f_j h = - f_j - f_{j-1}, \qquad h^2 = 0, \qquad f_i f_j = 0,
$$

where $f_{-1} = 0$. Thus the restriction of $\mathrm{ad}_h$ to $U$ is $I + N$, where $N$ is the single nilpotent Jordan block with

$$
N f_0 = 0, \qquad N f_j = f_{j-1} \quad (j \ge 1),
$$

of size $m = n - 1 \ge 2$; hence $I + N$ is a single unipotent Jordan block. The change matrix $P_n(t)$ gives an algebra isomorphism from the algebra with tensor $A(t)$ to $B_n(t)$ for every $t \ne 0$; the columns of $P_n(t)^{-1}$ form a multiplicative basis of the algebra with tensor $A(t)$. Hence $A_n$ is a degeneration of algebras with multiplicative bases. For $n = 3$ ($m = 2$), $A_3$ is exactly Example `ex:noqm` of the source, with $h \mapsto h$, $f_0 \mapsto x$, $f_1 \mapsto y$; hence $h x = y$, $h y = x + y$, and skew-symmetry.

### 2.2 Lemma: $A_n$ has no quasi-multiplicative basis for any $n \ge 3$

**Lemma.** Let $n \ge 3$, so $m = n - 1 \ge 2$, and let $A_n = \mathbb{C} h \oplus U$ with $\dim U = m$, $D = \mathrm{ad}_h\vert_U = I + N$ a single unipotent Jordan block of size $m$, $\ker(D - I) = \mathbb{C} u_1$, $h^2 = 0$, and $U^2 = 0$. Then $A_n$ admits no quasi-multiplicative basis.

**Proof.** For $x = \alpha h + u$ and $y = \beta h + w$ in $A_n$ (with $\alpha, \beta \in \mathbb{C}$ and $u, w \in U$),

$$
(\alpha h + u)(\beta h + w) = D(\alpha w - \beta u) \in U,
$$

since $h^2 = 0$, $h w = D(w)$, $u h = -D(u)$, and $u w = 0$. Hence $A_n^2 = U$ (as $D$ is invertible). Suppose $A_n = V \oplus W$ with $W \ne 0$ and basis $E = \{e_1, \dots, e_r\}$ ($r \ge 1$) of $W$ satisfying conditions (1)–(3). Put $E_U = E \cap U$. Whenever a nonzero product lies in $\mathbb{C} e_k$, since every product lies in $A_n^2 = U$, we must have $e_k \in E_U$.

**Case A: $V \not\subseteq U$.** Pick $v_0 = h + u_0 \in V$ with $u_0 \in U$. For $x = \alpha h + u \in A_n$, right multiplication gives

$$
R_{v_0}(x) = x v_0 = (\alpha h + u)(h + u_0) = D(\alpha u_0 - u).
$$

Since $D$ is invertible, $R_{v_0}(x) = 0$ implies $u = \alpha u_0$, i.e. $x = \alpha v_0$, so $\ker R_{v_0} = \mathbb{C} v_0$. Because $V \cap W = \{0\}$ we have $v_0 \notin W$; hence $R_{v_0}\vert_W \colon W \to U$ is injective. By condition (2), for every $i \in \{1, \dots, r\}$ there is $j(i)$ with $e_i V \subseteq \mathbb{C} e_{j(i)}$. In particular $0 \ne R_{v_0}(e_i) = e_i v_0 \in \mathbb{C} e_{j(i)} \cap U$, forcing $e_{j(i)} \in E_U$. By injectivity, $R_{v_0}(e_1), \dots, R_{v_0}(e_r)$ are $r$ linearly independent vectors inside $\mathrm{span}(E_U)$. Therefore $r \le \lvert E_U \rvert \le r$, so $\lvert E_U \rvert = r$ and $E = E_U$, i.e. **$W \subseteq U$**.

Now $R_{v_0}\vert_W = -D\vert_W$ (indeed $w v_0 = -D(w)$ for $w \in W \subseteq U$). For each $i$, condition (2) gives $e_i v_0 \in \mathbb{C} e_{j(i)}$, so $R_{v_0}\vert_W \colon W \to W$ has a column-monomial matrix in the basis $E$ (at most one nonzero entry per column). By injectivity of $R_{v_0}\vert_W$ this matrix is invertible, hence diagonalizable over $\mathbb{C}$ (on each cycle of the underlying permutation it satisfies $M^\ell = c I_\ell$ with $c \ne 0$, and $x^\ell - c$ has distinct roots). Since $R_{v_0}\vert_W = -D\vert_W$ has only the eigenvalue $(-1)$ (as $D\vert_W = I + N\vert_W$ with $N\vert_W$ nilpotent), diagonalizability forces $R_{v_0}\vert_W = -I_W$, hence $D\vert_W = I_W$, so $W \subseteq \ker(D - I) = \mathbb{C} u_1$. Thus $r = 1$ and $W = \mathbb{C} u_1$.

Then $\dim(V \cap U) = m - 1 \ge 1$, as $U$ is a hyperplane in $A_n$ and $W \subseteq U$. For $w \in V \cap U$, we have $v_0 w = D(w) \in V^2$. By condition (3), either $V^2 \subseteq \mathbb{C} e_1 = \mathbb{C} u_1$ (the only basis line in $W$) or $V^2 \subseteq V$.

- If $V^2 \subseteq \mathbb{C} u_1$, then $D(V \cap U) \subseteq \mathbb{C} u_1 = D(\mathbb{C} u_1)$. Injectivity of $D$ yields $V \cap U \subseteq \mathbb{C} u_1 = W$, contradicting $V \cap W = \{0\}$.
- If $V^2 \subseteq V$, then $D(V \cap U) = v_0 (V \cap U) \subseteq V^2 \subseteq V$, and $D(V \cap U) \subseteq U$, so $V \cap U$ is invariant under $D$. The operator $(D - I)\vert_{V \cap U} = N\vert_{V \cap U}$ is nilpotent on the nonzero space $V \cap U$, hence has a nonzero vector in its kernel: there is $0 \ne x \in V \cap U$ with $(D - I) x = 0$, i.e. $x \in \ker(D - I) = \mathbb{C} u_1 = W$. Then $x \in (V \cap U) \cap W \subseteq V \cap W = \{0\}$, contradiction.

Both branches fail, so Case A is impossible.

**Case B: $V \subseteq U$.** Since $A_n = V \oplus W$ and $U \subsetneq A_n$, some basis vector $e_p = \mu h + u' \in E$ has $\mu \ne 0$. For every $v \in V \subseteq U$, condition (2) gives $e_p V \subseteq \mathbb{C} e_j$ for a single index $j$. Using the product formula with $e_p = \mu h + u'$ and $v \in U$ (so $v$ has no part along $h$), we get $e_p v = \mu D(v)$; hence $\mu D(V) = e_p V \subseteq \mathbb{C} e_j$. Since $D$ is injective, $\dim V \le 1$.

Any quasi-multiplicative basis with $\dim V \le 1$ yields a multiplicative basis of $A_n$: if $V = 0$ then $E$ is multiplicative by condition (1); if $V = \mathbb{C} v$ with $v \ne 0$, then $E \cup \{v\}$ is multiplicative by conditions (1)–(3) (products of basis vectors in $E$ lie in $\mathbb{C} E$ or $\mathbb{C} v$; products of $v$ with $E$ lie in $\mathbb{C} E$ by (2); $v^2$ lies in $\mathbb{C} E$ or in $\mathbb{C} v$ by (3)). Let $\{b_1, \dots, b_n\}$ be a multiplicative basis of $A_n$, and pick an index $q$ such that $b_q = \lambda h + w$ with $\lambda \ne 0$ (such an index exists because the basis spans $A_n$, which is not contained in $U$).

Then $\mathrm{im}(L_{b_q}) = U$: for $x = \beta h + u$ we have $b_q x = D(\lambda u - \beta w)$, and $\lambda u - \beta w$ ranges over all of $U$ as $u$ varies. On the other hand, each $L_{b_q}(b_i) = b_q b_i$ is zero or a nonzero scalar multiple of some basis vector $b_{k(i)}$. Since the values $L_{b_q}(b_i)$ span $\mathrm{im}(L_{b_q}) = U$, every nonzero $L_{b_q}(b_i)$ lies in $U$ and is a multiple of a basis vector in $U$; hence $U$ is spanned by the subset of basis vectors $b_i$ that lie in $U$. Therefore exactly $m = n - 1$ basis vectors lie in $U$ and form a basis of $U$.

In that basis, the operator $L_{b_q}\vert_U$ is invertible (it equals $\lambda D$, with $\lambda \ne 0$ and $D$ invertible) and column-monomial (each column is a scalar multiple of a single basis vector of $U$, or zero). An invertible column-monomial matrix is diagonalizable over $\mathbb{C}$. But $L_{b_q}\vert_U = \lambda D = \lambda(I + N)$ is a single Jordan block with eigenvalue $\lambda \ne 0$ of size $m \ge 2$, hence is not diagonalizable. Contradiction.

Thus Case B is also impossible, and $A_n$ admits no quasi-multiplicative basis for any $n \ge 3$. $\square$

### 2.3 Conclusion of Part 2

By Section 2.1, for every $n \ge 3$ the algebra $A_n$ is a limit (as $t \to 0$) of algebras isomorphic to $B_n(t)$, each of which has the multiplicative basis $\{h, u_0, \dots, u_{m-1}\}$; the structure constants are polynomials in $t$ with no pole at $0$. By the Lemma, $A_n$ has no quasi-multiplicative basis. Therefore the closure of the set of algebras of dimension $n$ with a multiplicative basis contains $A_n$, which is not in the set of algebras with a quasi-multiplicative basis. Reading 1 fails in every dimension $n \ge 3$. Combined with Part 1, which refutes Reading 2 at $n = 3$, both readings of Conjecture 9 are completely disproved.

## 3. Verification

The exact standalone verifier [`verify/verify_conj9.py`](verify/verify_conj9.py) is self-contained (no data or helper files), uses only exact SymPy arithmetic (`domain = sp.QQ`, zero floats), and checks:

- **Part 1:** $C_0$ coordinate multiplicative basis; $\det P(t) = t^6$; all entries of $A_t$ are polynomials in $\mathbb{Q}[t]$ matching the nine displayed products; $P(t) \colon A_t \to C_0$ is an isomorphism and columns of $P(t)^{-1}$ are multiplicative; $\lim_{t \to 0} A_t = A_0$; $A_0^2 = \mathbb{K} A_1(1)$ has no multiplicative basis (2D exact Gröbner bases over $\mathbb{Q}$ give $[1]$ in both charts, plus the single Jordan block check); and $A_0$ has no quasi-multiplicative basis with 12/12 exact Gröbner certificates over $\mathbb{Q}$ equal to $[1]$.
- **Part 2 (checked for $n = 3, 4, 5, 6, 7$):** $\det P_n(t) = (-1)^{m(m-1)/2} \in \{+1, -1\}$, nonzero; all structure constants are exact polynomials in $\mathbb{Q}[t]$; the exact identity $D f_j = (1 + (m - 1 - j) t) f_j + f_{j-1}$; $P_n(t)$ is an isomorphism and columns of $P_n(t)^{-1}$ are a multiplicative basis; the limit at $t = 0$ equals $A_n$; and $\mathrm{ad}_h\vert_U = I + N$ is a single unipotent Jordan block of size $m$. The general argument for $n$ is the symbolic computation in Section 2.1.
- **Lean 4.37.1 formalization ([`lean/KaygorodovConj9Deg.lean`](lean/KaygorodovConj9Deg.lean)):** standalone zero-Mathlib file with `set_option autoImplicit false`, zero `sorry`, zero custom axioms, zero `native_decide`, and zero warnings. It proves the $C_0$ multiplicative table, $\det P(t) = t^6$, the exact reflection identity $P(t) A_t(x,y) = \mu_{C_0}(P(t)x, P(t)y)$ over arbitrary commutative rings, the limit $A_0$, both Part 1 theorems (no $\dim V = 2$ QM basis and no multiplicative basis for $A_0$ over every field of characteristic $\ne 2$), the all $m$ Part 2 formula $D f_j = (1 + (m-1-j)t)f_j + f_{j-1}$, and concrete $n = 3, 4$ formulas.
- **Red-beam controls and planted-error mutations:** positive control `ex:quasi` has a $\dim V = 2$ QM basis; negative control `ex:noqm` ($= A_3$) has none (12/12 $[1]$); altering $C_0$ ($e_1 e_2 = 3 e_0$) changes the limit; altering $C_0$ ($e_0 e_1 = e_0$) creates a pole at $t = 0$; altering $P_{00} = t + 1$ is rejected (pole or wrong limit); $P_{22} = 0$ gives $\det P = 0$ and is rejected; erasing $f_0 f_2$ and $f_2 f_0$ from $A_0$ yields an algebra that now has a $\dim V = 2$ QM basis; zeroing $f_0^2$ and $f_0 f_1$ yields an algebra with a $\dim V = 2$ QM basis; corrupting the $P_4(t)$ coefficient $1/(2 t^2) \to 1/t^2$ produces a pole and is rejected; perturbing $A_0^2$ to $f_0^2 = f_0$, $f_0 f_1 = f_1$ yields a 2D subalgebra with a multiplicative basis. All controls and mutations pass.

Run `bash verify/replay.sh` for the full deterministic replay (exact Python verifier plus Lean type-check).

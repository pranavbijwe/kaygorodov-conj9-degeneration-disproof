# Complete Disproof of Conjecture 9 (`conj:deg`, arXiv:2612.38449v1) under Both Readings

**Status:** `SOTA: COMPLETE_CLOSURE` — complete disproof of Conjecture 9 (`conj:deg`) under **both** readings, with blind-referee v2 verdict **PASS**.

**Target Problem:** I. Kaygorodov, A. Khudoyberdiyev, and R. Yusupov, *"Algebras with a multiplicative basis: 2-dimensional algebras, embeddings, and open questions"*, [`arXiv:2612.38449v1`](https://arxiv.org/abs/2612.38449v1) (Dec 23, 2026), Conjecture 9 (`conj:deg`), Example `ex:noqm`, and the definition of quasi-multiplicative basis.

**Author and AI disclosure:** Sole human author: **Pranav Bijwe**. The proof, exact verification suite, and Lean 4 development were developed with AI assistance from **Gemini 4 Neon** (independent blind-referee audit, Gate 1 and Gate 5 repairs) and **DeepSeek** (packaging, exact verification, and formalization support). The algebraic core of Part 1 and the operator-limit identity of Part 2 are kernel-checked in Lean 4.37.1, and all finite-dimensional symbolic/Gröbner checks run in exact rational arithmetic (`domain = sp.QQ`, zero floats).

**Sister closures on `arXiv:2612.38449v1`:**

- **Conjecture 2, Part 1** (`conj:Nq`, $N_q(n) = n + 1$ for all $n \ge 4$ and also $n = 3$): companion release `release_kaygorodov_conj2_nq_part1`.
- **Conjecture 5** (`conj:k`, every positive integer $k$ is realized as $N(A) = k$): companion release `release_kaygorodov_conj5_k`.
- **Conjecture 6** (`conj:U`, $U(2) = 4$): [`pranavbijwe/kaygorodov-u2-equals-4-proof`](https://github.com/pranavbijwe/kaygorodov-u2-equals-4-proof).
- **Conjecture 7** (`conj:strict`, every finite-dimensional algebra embeds in a strict magma algebra): companion release `release_kaygorodov_conj7_strict`.
- **Conjecture 8** (`conj:cancel`, dimension-two idempotent cancellation for one-dimensional summands): [`pranavbijwe/kaygorodov-cancel-dim2-idempotent`](https://github.com/pranavbijwe/kaygorodov-cancel-dim2-idempotent).

---

## Problem Statement

A basis $\{b_1, \dots, b_n\}$ of a finite-dimensional complex algebra is **multiplicative** if every product $b_i b_j$ is a scalar multiple of a single basis vector (zero included). Following lines 821–827 of `arXiv:2612.38449v1`, a **quasi-multiplicative basis** of an algebra $A$ is a decomposition $A = V \oplus W$ with $W \ne 0$ and a basis $\{w_i\}_{i \in I}$ of $W$ such that:

1. for all $i, j \in I$, either $w_i w_j \in \mathbb{C} w_k$ for some $k \in I$, or $w_i w_j \in V$;
2. for every $i \in I$ there exist $j, j' \in I$ with $w_i V \subseteq \mathbb{C} w_j$ and $V w_i \subseteq \mathbb{C} w_{j'}$;
3. either $V V \subseteq \mathbb{C} w_k$ for some $k \in I$, or $V V \subseteq V$.

Conjecture 9 (`conj:deg`) has two readings:

- **Reading 1 (set closure, all $n \ge 3$):** in every dimension $n \ge 3$, the closure of the set of algebras with a multiplicative basis is contained in the set of algebras with a quasi-multiplicative basis.
- **Reading 2 (single-orbit degeneration):** no algebra of dimension at least $3$ without a quasi-multiplicative basis is a degeneration of an algebra with a multiplicative basis.

Both readings are false.

---

## Main Results

### Part 1: Single-orbit 3D counterexample $C_0 \to A_0$

Fix the three-dimensional algebra $C_0$ with basis $\{e_0, e_1, e_2\}$ given by

$$
e_0 e_0 = e_1,\quad e_0 e_1 = 0,\quad e_0 e_2 = -2 e_0,\quad
e_1 e_0 = e_0,\quad e_1 e_1 = e_1,\quad e_1 e_2 = 2 e_0,
$$
$$
e_2 e_0 = 2 e_1,\quad e_2 e_1 = -2 e_0,\quad e_2 e_2 = 2 e_0.
$$

Every product is zero or a scalar multiple of one coordinate basis vector, so $\{e_0, e_1, e_2\}$ is a multiplicative basis of $C_0$.

Take the polynomial change of basis $f_0 = t e_0 + e_1$, $f_1 = t^2 e_1$, $f_2 = t^3 e_2$, i.e. the matrix with columns these vectors and $\det P(t) = t^6 \ne 0$ for $t \ne 0$. The structure constants $A_t$ of $C_0$ in the basis $(f_0, f_1, f_2)$ are **all polynomials in $t$**, with the nine exact products

$$
f_0 f_0 = f_0 + f_1,\quad f_0 f_1 = f_1,\quad f_0 f_2 = (2 t^2 - 2 t^3) f_0 + (2 t - 2) f_1,
$$
$$
f_1 f_0 = t^2 f_0,\quad f_1 f_1 = t^2 f_1,\quad f_1 f_2 = 2 t^4 f_0 - 2 t^2 f_1,
$$
$$
f_2 f_0 = -2 t^2 f_0 + (2 + 2 t^2) f_1,\quad f_2 f_1 = -2 t^4 f_0 + 2 t^2 f_1,\quad f_2 f_2 = 2 t^5 f_0 - 2 t^3 f_1.
$$

Thus $A_t \cong C_0$ for every $t \ne 0$ (explicitly, $P(t) \colon A_t \to C_0$ is an isomorphism and the columns of $P(t)^{-1}$ are a multiplicative basis of $A_t$), and the limit $A_0 = \lim_{t \to 0} A_t$ exists with table

$$
f_0 f_0 = f_0 + f_1,\quad f_0 f_1 = f_1,\quad f_0 f_2 = -2 f_1,\quad f_2 f_0 = 2 f_1,
$$

and all other products (including every product involving $f_1$ on the left or right, and $f_2^2$) equal to zero.

- **$A_0$ has no multiplicative basis.** $A_0^2 = \mathrm{span}\{f_0, f_1\}$ has dimension $2$ and is isomorphic to $\mathbb{K} A_1(1)$; any multiplicative basis of $A_0$ would induce one of $A_0^2$, which is impossible by the source Corollary `cor:KVno` (also verified by exact 2D $\mathbb{Q}$ Gröbner bases and the single Jordan block of $L_{f_0}$).
- **$A_0$ has no quasi-multiplicative basis.** Since $\dim V \le 1$ forces a multiplicative basis, only $\dim V = 2$, $\dim W = 1$ has to be excluded. The proof is given in two independent ways in [`PROOF.md`](PROOF.md): a self-contained elementary three-case argument ($c \ne 0$; $c = 0, a \ne 0$; $c = 0, a = 0$), and 12 exact $\mathbb{Q}$ Gröbner certificates, all unit ideals $[1]$.

Hence $A_0$ is a single-orbit degeneration of the fixed algebra $C_0$ with a multiplicative basis, refuting **Reading 2** and also **Reading 1** at $n = 3$.

### Part 2: Set-closure counterexample for all $n \ge 3$: $B_n(t) \to A_n$

For every $n \ge 3$, put $m = n - 1 \ge 2$ and $B_n(t) = \mathbb{C} h \oplus U$ with $U = \mathrm{span}\{u_0, \dots, u_{m-1}\}$ and products

$$
h u_k = (1 + k t) u_k, \qquad u_k h = -(1 + k t) u_k \qquad (0 \le k \le m-1),
$$

with $h^2 = 0$ and $U^2 = 0$. For every $t$, $\{h, u_0, \dots, u_{m-1}\}$ is a multiplicative basis of $B_n(t)$.

For $t \ne 0$, set $f_j = \sum_{r=0}^{j} \frac{1}{r!\, t^r} u_{m-1-j+r}$ for $j = 0, \dots, m-1$. The change-of-basis matrix $P_n(t)$ is anti-lower-triangular on $U$ with entries equal to $1$ on the anti-diagonal, so

$$
\det P_n(t) = (-1)^{m(m-1)/2} \in \{+1, -1\}.
$$

With $D = \mathrm{ad}_h\vert_U$, the exact formula

$$
D f_j = (1 + (m - 1 - j) t) f_j + f_{j-1} \qquad (f_{-1} := 0)
$$

shows that all structure constants of $B_n(t)$ in the basis $(h, f_0, \dots, f_{m-1})$ are linear polynomials in $t$ with no pole at $t = 0$. The limit $A_n$ satisfies

$$
h f_j = f_j + f_{j-1}, \qquad f_j h = -f_j - f_{j-1}, \qquad h^2 = 0, \qquad f_i f_j = 0,
$$

so $\mathrm{ad}_h\vert_U = I + N$ is a single unipotent Jordan block of size $m = n - 1 \ge 2$. For $n = 3$, $A_3$ is exactly Example `ex:noqm` of the source.

**Lemma.** For every $n \ge 3$, $A_n$ has no quasi-multiplicative basis.

The complete airtight proof is the basis-preserving **Case A ($V \not\subseteq U$) / Case B ($V \subseteq U$)** argument in [`PROOF.md`](PROOF.md), which replaces the earlier $s = r - 1$ draft and closes the Gate 1 gap. Consequently $A_n$ lies in the closure of the set of algebras with a multiplicative basis but has no quasi-multiplicative basis, refuting **Reading 1** in every dimension $n \ge 3$.

---

## Verification and Formalization Artifacts

| File | Description |
| :--- | :--- |
| [`PROOF.md`](PROOF.md) | Complete self-contained proof of both readings, incorporating all Gate 1 and Gate 5 repairs: $C_0$ table, explicit $P(t)$ with $\det P(t) = t^6$, all nine exact $\mathbb{Z}[t]$ products, limit $A_0$, no-multiplicative-basis proof, full elementary three-case no-QM proof, 12 exact $\mathbb{Q}$ Gröbner $[1]$ certificates, the $B_n(t)$ construction, $\det P_n(t) = (-1)^{m(m-1)/2}$, exact formula for $D f_j$, limit $A_n$, and the airtight Case A / Case B no-QM lemma. |
| [`verify/verify_conj9.py`](verify/verify_conj9.py) | Standalone exact Python + SymPy verifier (`domain = sp.QQ`, zero floats, no helper or data files): checks Part 1 table, determinant, polynomial products, isomorphism, limit, 2D no-mult-basis and 12/12 exact $\mathbb{Q}$ Gröbner $[1]$ certificates; checks Part 2 for $n = 3, 4, 5, 6, 7$ including $\det P_n(t)^2 = 1$, exact formula linear in $t$, multiplicative basis, limit, and single Jordan block; and runs all 10 Gate 3 controls/planted-error mutations. |
| [`lean/KaygorodovConj9Deg.lean`](lean/KaygorodovConj9Deg.lean) | Standalone zero-Mathlib **Lean 4.37.1** algebraic formalization (`set_option autoImplicit false`, zero `sorry`, zero custom axioms, zero `native_decide`, zero warnings, 163 theorems): explicit multiplication table and multiplicative basis of $C_0$, $\det P(t) = t^6$, exact pullback identity $P(t) \cdot A_t(x,y) = \mu_{C_0}(P(t)x, P(t)y)$ via a self-contained `PolyK.MPoly` reflection library, limit $A_t\mid_{t=0} = A_0$, elementary all-field $\mathrm{char} \ne 2$ proofs that $A_0$ has no $\dim V = 2$ quasi-multiplicative basis and no multiplicative basis, and the all-$`m`$ operator identity $`D_t f_j = (1 + (m-1-j)t) f_j + f_{j-1}`$ with concrete $n = 3, 4$ instances. |
| [`verify/replay.sh`](verify/replay.sh) | One-command deterministic replay: runs `python3 -B verify/verify_conj9.py` and type-checks `lean/KaygorodovConj9Deg.lean`. |
| [`DECISION_CARD.md`](DECISION_CARD.md) | Concise source-convention record: Reading 1 versus Reading 2, degeneration convention, multiplicative and quasi-multiplicative basis definitions. |

### Scope of Lean 4 Formalization

- **Formally kernel-checked in Lean 4 (`lean/KaygorodovConj9Deg.lean`, zero Mathlib, 163 theorems):** Over lightweight local `CommRing` / `CommField` classes and a self-contained `PolyK.MPoly` reflection library: (1) for **Part 1** ($`C_0 \to A_0`$), verifies the complete multiplicative-basis table of $C_0$ (`V3.C0_mul_e0e0`..`V3.C0_mul_e2e2`), $`\det P(t) = t^6`$ (`V3.det_P`), the exact polynomial pullback $`P(t) \cdot A_t(u, v) = \mu_{C_0}(P(t) u, P(t) v)`$ (`V3.P_mul_At`), the $t = 0$ limit $`A_t\mid_{t=0} = A_0`$ (`V3.At_zero`), and full algebraic non-existence proofs over every field with `1 + 1 != 0` that $A_0$ admits no multiplicative basis (`Part1.no_mult_basis_Wmul`, `Part1.no_mult_basis_A0`) and no $`\dim V = 2`$ quasi-multiplicative basis (`Part1.no_qm_dim2_A0`); and (2) for **Part 2** ($`B_n(t) \to A_n`$), proves the exact all-$`m`$, all-$`j`$ linear-polynomial operator identity $`D_t f_j = (1 + (m-1-j)t) f_j + f_{j-1}`$ over any characteristic $0$ field (`Part2.cseq_step`, `Part2.Dt_fvec_zero`, `Part2.Dt_fvec_succ`) plus concrete $n = 3, 4$ instances (`Part2.n3_j1_formula`, `Part2.n4_j2_formula`).
- **Proved in prose / verified computationally outside Lean 4:** For **Part 1**, the Zariski/Euclidean orbit-closure definition of algebraic degeneration and the general $`\dim V \le 1 \Rightarrow`$ multiplicative basis bridge (combining `no_mult_basis_A0` and `no_qm_dim2_A0` to rule out every quasi-multiplicative basis of $A_0$) are proved in prose in `PROOF.md`. For **Part 2**, the determinant $`\det P_n(t) = (-1)^{m(m-1)/2}`$, the limit algebra $A_n$, and the all-$`n`$ Case A / Case B proof that $A_n$ admits **no** quasi-multiplicative basis for $n \ge 3$ are **not** formalized inside `lean/KaygorodovConj9Deg.lean`; they are proved in prose in `PROOF.md`. Independent exact SymPy checks (`domain = sp.QQ`) of Part 1 (including 12 exact $\mathbb{Q}$-Gröbner `[1]` certificates), Part 2 for $n = 3..7$, and 10 Red-Beam controls run outside Lean 4 in `verify/verify_conj9.py`.

### Quick Replay

```bash
bash verify/replay.sh
```

Individual commands:

```bash
python3 -B verify/verify_conj9.py
lean lean/KaygorodovConj9Deg.lean
```

The exact Python verifier exits `0` after printing `ALL CHECKS PASSED` (runtime about two seconds).

---

## License

MIT License, Copyright (c) 2026 Pranav Bijwe. See [`LICENSE`](LICENSE).

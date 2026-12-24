#!/usr/bin/env python3
"""
Standalone exact verifier for the disproof of Conjecture 9 (conj:deg,
arXiv:2612.38449v1) under BOTH readings.

All arithmetic is exact over Q, Q(t), and Q-Groebner (domain=sp.QQ);
zero floating point. No external helper files or data files are read.

Part 1: explicit 3D single-orbit degeneration C0 -> A0
  - C0 has coordinate multiplicative basis {e0,e1,e2}.
  - P(t) = [[t,0,0],[1,t^2,0],[0,0,t^3]], det P(t) = t^6.
  - A_t = P(t)^{-1} mu_{C0}(P.,P.) has 9 explicit Z[t] polynomial products,
    P(t): A_t -> C0 is an algebra isomorphism, columns of P(t)^{-1} form a
    multiplicative basis of A_t, and lim_{t->0} A_t = A0.
  - A0 has No multiplicative basis (A0^2 = K A1(1), 2D exact Groebner).
  - A0 has no dim V = 2 quasi-multiplicative basis:
      12/12 exact Q-Groebner unit-ideal [1] certificates.

Part 2: all n >= 3 set-closure counterexample B_n(t) -> A_n (checked n=3..7)
  - det P_n(t) = (-1)^(m(m-1)/2) in {+1,-1}, m = n-1.
  - exact structure constants in the f-basis (linear in t),
    exact formula D f_j = (1+(m-1-j)t) f_j + f_{j-1}.
  - columns of P_n(t)^{-1} form a multiplicative basis.
  - limit A_n has ad_h|_U = I + N a single unipotent Jordan block of size m.

Gate 3 red-beam calibration: 2 controls + 9 planted-error mutations.
"""

import sys
import sympy as sp

T = sp.Symbol("t")


def die(msg):
    print("FAIL:", msg)
    sys.exit(1)


def ok(msg):
    print("  PASS:", msg)


# ----------------------------------------------------------------------
# Exact linear-algebra / tensor helpers
# ----------------------------------------------------------------------

def zero_tensor(n):
    return [[[sp.Integer(0) for _ in range(n)] for _ in range(n)] for _ in range(n)]


def is_zero_vec(v):
    return all(sp.simplify(x) == 0 for x in v)


def is_collinear(u, v):
    """Exact check u = c*v over Q or Q(t) (c possibly 0), no floats."""
    if is_zero_vec(u):
        return True
    if is_zero_vec(v):
        return False
    c = None
    for ui, vi in zip(u, v):
        ui_s, vi_s = sp.simplify(ui), sp.simplify(vi)
        if vi_s == 0:
            if ui_s != 0:
                return False
        else:
            ratio = sp.cancel(ui_s / vi_s)
            if c is None:
                c = ratio
            elif sp.simplify(ratio - c) != 0:
                return False
    return True


def transform_tensor(C, P):
    """
    C[i][j][k] are structure constants e_i e_j = sum_k C[i][j][k] e_k.
    Columns of P are the new basis f_j = sum_a P[a,j] e_a.
    Returns structure constants A of C in basis (f_0,...,f_{n-1}):
      A[i][j][m] = sum_{a,b,k} P[a,i] P[b,j] C[a][b][k] (P^{-1})[m,k],
    together with P^{-1}.
    """
    n = P.rows
    Pinv = P.inv()
    A = zero_tensor(n)
    for i in range(n):
        for j in range(n):
            prod_old = [sp.Integer(0) for _ in range(n)]
            for a in range(n):
                if P[a, i] == 0:
                    continue
                for b in range(n):
                    if P[b, j] == 0:
                        continue
                    coef = P[a, i] * P[b, j]
                    for k in range(n):
                        if C[a][b][k] != 0:
                            prod_old[k] += coef * C[a][b][k]
            vec_new = Pinv * sp.Matrix(prod_old)
            for m in range(n):
                A[i][j][m] = sp.cancel(vec_new[m])
    return A, Pinv


def is_polynomial_in_t(expr):
    """Exact check that expr in Q(t) has no denominator depending on t."""
    num, den = sp.fraction(sp.cancel(expr))
    return den != 0 and T not in den.free_symbols


def verify_isomorphism_and_mult_basis(C, P, A, Pinv):
    """Check mu_C(P x, P y) = P mu_A(x,y) on bases and Pinv columns multiplicative."""
    n = P.rows
    for i in range(n):
        for j in range(n):
            lhs = [sp.Integer(0) for _ in range(n)]
            for a in range(n):
                for b in range(n):
                    if P[a, i] == 0 or P[b, j] == 0:
                        continue
                    for k in range(n):
                        if C[a][b][k] != 0:
                            lhs[k] += P[a, i] * P[b, j] * C[a][b][k]
            rhs = [sum(P[k, m] * A[i][j][m] for m in range(n)) for k in range(n)]
            for k in range(n):
                if sp.simplify(lhs[k] - rhs[k]) != 0:
                    return False, f"isomorphism fails at ({i},{j},{k})"
    cols = [[Pinv[r, c] for r in range(n)] for c in range(n)]
    for i in range(n):
        for j in range(n):
            u, v = cols[i], cols[j]
            prod = [sp.Integer(0) for _ in range(n)]
            for a in range(n):
                if u[a] == 0:
                    continue
                for b in range(n):
                    if v[b] == 0:
                        continue
                    for m in range(n):
                        if A[a][b][m] != 0:
                            prod[m] += u[a] * v[b] * A[a][b][m]
            prod = [sp.cancel(x) for x in prod]
            if not any(is_collinear(prod, cols[k]) for k in range(n)):
                return False, f"columns of P^-1 not multiplicative at ({i},{j})"
    return True, "OK"


# ----------------------------------------------------------------------
# Exact Q-Groebner tests (no floats, domain=sp.QQ)
# ----------------------------------------------------------------------

def has_mult_basis_2d_exact(C2):
    """
    Exact Q-Groebner test for a multiplicative basis of a 2D algebra C2.
    Covers all ordered pairs of distinct lines in P^1:
      Chart A: b1=(1,u), b2=(1,v), u != v (via s*(u-v)-1=0),
      Chart B: b1=(1,u), b2=(0,1).
    Returns (exists_bool, info).
    """
    u, v, s = sp.symbols("u v s")

    def prod2(x, y):
        return [
            sp.expand(sum(C2[i][j][k] * x[i] * y[j] for i in range(2) for j in range(2)))
            for k in range(2)
        ]

    def det2(x, y):
        return sp.expand(x[0] * y[1] - x[1] * y[0])

    b1, b2 = [sp.Integer(1), u], [sp.Integer(1), v]
    eqs_a = [
        sp.expand(det2(prod2(p, q), b1) * det2(prod2(p, q), b2))
        for p in (b1, b2)
        for q in (b1, b2)
    ]
    eqs_a.append(s * (u - v) - 1)
    eqs_a = [e for e in eqs_a if e != 0]
    G_a = sp.groebner(eqs_a, u, v, s, order="grevlex", domain=sp.QQ)
    if list(G_a) != [sp.Integer(1)]:
        return True, ("ChartA", list(G_a))

    b1, b2 = [sp.Integer(1), u], [sp.Integer(0), sp.Integer(1)]
    eqs_b = [
        sp.expand(det2(prod2(p, q), b1) * det2(prod2(p, q), b2))
        for p in (b1, b2)
        for q in (b1, b2)
    ]
    eqs_b = [e for e in eqs_b if e != 0]
    if not eqs_b:
        return True, ("ChartB", [])
    G_b = sp.groebner(eqs_b, u, order="grevlex", domain=sp.QQ)
    if list(G_b) != [sp.Integer(1)]:
        return True, ("ChartB", list(G_b))
    return False, (list(G_a), list(G_b))


def has_qm_dim2_3d_exact(A3):
    """
    Exact Q-Groebner test for A3 = V (+) C e with dim V = 2.
    3 projective charts for e (one coordinate 1) x 2 branches for e^2
    (in Ce or in V) x 2 branches for V^2 (in Ce or in V) = 12 systems
    in variables (x, y, p, q), each over domain=sp.QQ.
    Returns (exists_bool, certificates).
    """
    x, y, p, q = sp.symbols("x y p q")

    def mul3(u, v):
        return [
            sp.expand(sum(A3[i][j][k] * u[i] * v[j] for i in range(3) for j in range(3)))
            for k in range(3)
        ]

    def cross3(u, v):
        return [
            sp.expand(u[1] * v[2] - u[2] * v[1]),
            sp.expand(u[2] * v[0] - u[0] * v[2]),
            sp.expand(u[0] * v[1] - u[1] * v[0]),
        ]

    def det3(u, v, w):
        return sp.expand(
            u[0] * (v[1] * w[2] - v[2] * w[1])
            - u[1] * (v[0] * w[2] - v[2] * w[0])
            + u[2] * (v[0] * w[1] - v[1] * w[0])
        )

    charts = [
        ("chart0_e0=1", [sp.Integer(1), x, y], ([0, 1, 0], [0, 0, 1])),
        ("chart1_e1=1", [x, sp.Integer(1), y], ([1, 0, 0], [0, 0, 1])),
        ("chart2_e2=1", [x, y, sp.Integer(1)], ([1, 0, 0], [0, 1, 0])),
    ]

    certs = []
    for cname, e, (w1, w2) in charts:
        v1 = [sp.expand(sp.Integer(w1[k]) + p * e[k]) for k in range(3)]
        v2 = [sp.expand(sp.Integer(w2[k]) + q * e[k]) for k in range(3)]
        d = det3(e, v1, v2)
        if d not in (sp.Integer(1), sp.Integer(-1)):
            die(f"unexpected chart determinant {d}")
        cond2 = []
        for v in (v1, v2):
            cond2.extend(cross3(mul3(e, v), e))
            cond2.extend(cross3(mul3(v, e), e))
        ee = mul3(e, e)
        vprods = [mul3(v1, v1), mul3(v1, v2), mul3(v2, v1), mul3(v2, v2)]
        e_branches = [
            ("e2_in_Ce", cross3(ee, e)),
            ("e2_in_V", [det3(ee, v1, v2)]),
        ]
        v_branches = [
            ("V2_in_Ce", [c for pr in vprods for c in cross3(pr, e)]),
            ("V2_in_V", [det3(pr, v1, v2) for pr in vprods]),
        ]
        for ename, eeqs in e_branches:
            for vname, veqs in v_branches:
                eqs = [sp.expand(g) for g in (cond2 + eeqs + veqs) if sp.expand(g) != 0]
                if not eqs:
                    certs.append((cname, ename, vname, "PROPER_EMPTY"))
                    return True, certs
                G = sp.groebner(eqs, x, y, p, q, order="grevlex", domain=sp.QQ)
                if list(G) == [sp.Integer(1)]:
                    certs.append((cname, ename, vname, "[1]"))
                else:
                    certs.append((cname, ename, vname, f"PROPER(len={len(G)})"))
                    return True, certs
    return False, certs


# ----------------------------------------------------------------------
# Part 1 data: fixed algebra C0 and limit A0
# ----------------------------------------------------------------------

def build_C0():
    C0 = zero_tensor(3)
    C0[0][0][1] = sp.Integer(1)    # e0 e0 = e1
    C0[0][2][0] = sp.Integer(-2)   # e0 e2 = -2 e0
    C0[1][0][0] = sp.Integer(1)    # e1 e0 = e0
    C0[1][1][1] = sp.Integer(1)    # e1 e1 = e1
    C0[1][2][0] = sp.Integer(2)    # e1 e2 = 2 e0
    C0[2][0][1] = sp.Integer(2)    # e2 e0 = 2 e1
    C0[2][1][0] = sp.Integer(-2)   # e2 e1 = -2 e0
    C0[2][2][0] = sp.Integer(2)    # e2 e2 = 2 e0
    return C0


def build_A0():
    A0 = zero_tensor(3)
    A0[0][0][0] = sp.Integer(1)
    A0[0][0][1] = sp.Integer(1)    # f0 f0 = f0 + f1
    A0[0][1][1] = sp.Integer(1)    # f0 f1 = f1
    A0[0][2][1] = sp.Integer(-2)   # f0 f2 = -2 f1
    A0[2][0][1] = sp.Integer(2)    # f2 f0 = 2 f1
    return A0


def build_ex_quasi():
    """v1^2 = v1+v2, v1 v2 = v2, e^2 = v1; HAS dim V=2 QM basis."""
    A = zero_tensor(3)
    A[0][0][0] = sp.Integer(1)
    A[0][0][1] = sp.Integer(1)
    A[0][1][1] = sp.Integer(1)
    A[2][2][0] = sp.Integer(1)
    return A


def build_ex_noqm():
    """h x = y, x h = -y, h y = x+y, y h = -x-y; NO dim V=2 QM basis."""
    A = zero_tensor(3)
    A[0][1] = [sp.Integer(0), sp.Integer(1), sp.Integer(0)]
    A[1][0] = [sp.Integer(0), sp.Integer(-1), sp.Integer(0)]
    A[0][2] = [sp.Integer(0), sp.Integer(1), sp.Integer(1)]
    A[2][0] = [sp.Integer(0), sp.Integer(-1), sp.Integer(-1)]
    return A


# ----------------------------------------------------------------------
# Main
# ----------------------------------------------------------------------

def main():
    print("=== PART 1: 3D single-orbit counterexample C0 -> A0 ===")
    C0 = build_C0()
    A0 = build_A0()

    # 1. C0 has coordinate multiplicative basis
    if not all(sum(1 for k in range(3) if C0[i][j][k] != 0) <= 1
               for i in range(3) for j in range(3)):
        die("C0 not multiplicative")
    ok("C0 has coordinate multiplicative basis {e0,e1,e2}")

    # 2. P(t), det = t^6, exact A_t table, iso, mult basis, limit
    P = sp.Matrix([[T, 0, 0], [1, T**2, 0], [0, 0, T**3]])
    detP = sp.factor(P.det())
    if sp.simplify(detP - T**6) != 0:
        die(f"det P(t) = {detP}, expected t^6")
    ok("det P(t) = t^6 != 0, so P(t) in GL_3(Q(t))")

    At, Pinv = transform_tensor(C0, P)
    if not all(is_polynomial_in_t(At[i][j][m])
               for i in range(3) for j in range(3) for m in range(3)):
        die("A_t has a pole at t=0")
    ok("all 27 entries of A_t are exact polynomials in Q[t]")

    expected_At = zero_tensor(3)
    expected_At[0][0] = [sp.Integer(1), sp.Integer(1), sp.Integer(0)]
    expected_At[0][1] = [sp.Integer(0), sp.Integer(1), sp.Integer(0)]
    expected_At[0][2] = [2*T**2 - 2*T**3, -2 + 2*T, sp.Integer(0)]
    expected_At[1][0] = [T**2, sp.Integer(0), sp.Integer(0)]
    expected_At[1][1] = [sp.Integer(0), T**2, sp.Integer(0)]
    expected_At[1][2] = [2*T**4, -2*T**2, sp.Integer(0)]
    expected_At[2][0] = [-2*T**2, 2 + 2*T**2, sp.Integer(0)]
    expected_At[2][1] = [-2*T**4, 2*T**2, sp.Integer(0)]
    expected_At[2][2] = [2*T**5, -2*T**3, sp.Integer(0)]
    for i in range(3):
        for j in range(3):
            for m in range(3):
                if sp.expand(At[i][j][m] - expected_At[i][j][m]) != 0:
                    die(f"A_t mismatch at ({i},{j},{m})")
    ok("all 9 explicit Z[t] polynomial products f_i f_j verified")

    good, msg = verify_isomorphism_and_mult_basis(C0, P, At, Pinv)
    if not good:
        die(msg)
    ok("P(t): A_t -> C0 is an algebra isomorphism; columns of P(t)^{-1} form a multiplicative basis of A_t")

    A0lim = [[[sp.expand(At[i][j][m]).subs(T, 0) for m in range(3)]
              for j in range(3)] for i in range(3)]
    if A0lim != A0:
        die("limit of A_t != A0")
    ok("lim_{t->0} A_t = A0 exactly (matches recorded table)")

    # 3. A0 has no multiplicative basis: A0^2 = K A1(1) 2D, no 2D mult basis
    prod_vecs = sp.Matrix([[A0[i][j][k] for k in range(3)]
                           for i in range(3) for j in range(3)])
    if prod_vecs.rank() != 2:
        die(f"dim(A0^2) = {prod_vecs.rank()} != 2")
    if not all(A0[i][j][2] == 0 for i in range(3) for j in range(3)):
        die("A0^2 is not span(f0,f1)")
    W2 = [[[A0[i][j][k] for k in range(2)] for j in range(2)] for i in range(2)]
    has_m2, info_m2 = has_mult_basis_2d_exact(W2)
    if has_m2:
        die(f"A0^2 unexpectedly has a multiplicative basis: {info_m2}")
    ok("dim A0^2 = 2 and A0^2 = K A1(1) has NO multiplicative basis (Q-Groebner [1])")
    # also explicitly: L_u on A0^2 is a single 2x2 Jordan block, not diagonalizable
    L_u = sp.Matrix([[A0[0][0][0], A0[0][0][1]], [A0[0][1][0], A0[0][1][1]]])
    if not (L_u == sp.Matrix([[1, 1], [0, 1]]) and len(L_u.eigenvects()) == 1):
        die("L_u on A0^2 is not a single 2x2 Jordan block")
    ok("L_{f0}|_{A0^2} = [[1,1],[0,1]] is a single Jordan block (not diagonalizable)")

    # 4. no dim V=2 QM basis: 12/12 Q-Groebner [1]
    has_qm, certs = has_qm_dim2_3d_exact(A0)
    if has_qm or len(certs) != 12 or any(c[-1] != "[1]" for c in certs):
        die(f"A0 QM test failed: has_qm={has_qm}, certs={certs}")
    ok("A0 has NO dim V=2 quasi-multiplicative basis (12/12 Q-Groebner certificates = [1])")
    ok("A0 has NO multiplicative basis and NO quasi-multiplicative basis; A0 = lim A_t")

    print("=== PART 2: all-n set-closure counterexample B_n(t) -> A_n (n=3..7) ===")

    def build_Bn(n):
        m = n - 1
        Bn = zero_tensor(n)
        for k in range(m):
            Bn[0][1 + k][1 + k] = 1 + k * T
            Bn[1 + k][0][1 + k] = -(1 + k * T)
        return Bn

    def build_Pn(n):
        m = n - 1
        Pn = sp.zeros(n, n)
        Pn[0, 0] = sp.Integer(1)
        for j in range(m):
            for r in range(j + 1):
                Pn[1 + (m - 1 - j + r), 1 + j] = sp.Integer(1) / (sp.factorial(r) * T**r)
        return Pn

    def expected_Ct(n):
        m = n - 1
        E = zero_tensor(n)
        for j in range(m):
            E[0][1 + j][1 + j] = 1 + (m - 1 - j) * T
            E[1 + j][0][1 + j] = -(1 + (m - 1 - j) * T)
            if j > 0:
                E[0][1 + j][1 + j - 1] = sp.Integer(1)
                E[1 + j][0][1 + j - 1] = sp.Integer(-1)
        return E

    def expected_An(n):
        m = n - 1
        E = zero_tensor(n)
        for j in range(m):
            E[0][1 + j][1 + j] = sp.Integer(1)
            E[1 + j][0][1 + j] = sp.Integer(-1)
            if j > 0:
                E[0][1 + j][1 + j - 1] = sp.Integer(1)
                E[1 + j][0][1 + j - 1] = sp.Integer(-1)
        return E

    Cs = {}
    for n in [3, 4, 5, 6, 7]:
        m = n - 1
        Bn = build_Bn(n)
        if not all(sum(1 for z in range(n) if Bn[i][j][z] != 0) <= 1
                   for i in range(n) for j in range(n)):
            die(f"n={n}: B_n(t) coordinate basis not multiplicative")
        Pn = build_Pn(n)
        detp = sp.simplify(Pn.det())
        if sp.simplify(detp) == 0:
            die(f"n={n}: det P_n(t) = 0")
        if sp.simplify(detp**2 - 1) != 0:
            die(f"n={n}: det P_n(t)^2 = {sp.simplify(detp**2)} != 1")
        exp_det = (-1) ** (m * (m - 1) // 2)
        if detp != exp_det:
            die(f"n={n}: det P_n(t) = {detp} != (-1)^(m(m-1)/2) = {exp_det}")

        Ct, Pninv = transform_tensor(Bn, Pn)
        if not all(is_polynomial_in_t(Ct[i][j][k])
                   for i in range(n) for j in range(n) for k in range(n)):
            die(f"n={n}: transformed structure constants have a pole at t=0")
        EC = expected_Ct(n)
        for i in range(n):
            for j in range(n):
                for k in range(n):
                    if sp.expand(Ct[i][j][k] - EC[i][j][k]) != 0:
                        die(f"n={n}: formula D f_j mismatch at ({i},{j},{k})")
        good, msg = verify_isomorphism_and_mult_basis(Bn, Pn, Ct, Pninv)
        if not good:
            die(f"n={n}: {msg}")
        An_lim = [[[sp.expand(Ct[i][j][k]).subs(T, 0) for k in range(n)]
                   for j in range(n)] for i in range(n)]
        En = expected_An(n)
        if An_lim != En:
            die(f"n={n}: limit != A_n")
        # D = ad_h|_U = I + N single unipotent Jordan block of size m
        Dmat = sp.Matrix(m, m, lambda r, c: En[0][1 + c][1 + r])
        Nmat = Dmat - sp.eye(m)
        if not (Nmat**m == sp.zeros(m, m) and Nmat**(m - 1) != sp.zeros(m, m)
                and len(Nmat.nullspace()) == 1):
            die(f"n={n}: ad_h|_U is not a single Jordan block I+N")
        Cs[n] = (En, Pn, detp)
        ok(f"n={n}: det P_n(t) = {detp} = (-1)^(m(m-1)/2); exact linear-in-t formula D f_j = (1+(m-1-j)t) f_j + f_{{j-1}}; P_n(t)^{-1} mult basis; limit A_n; ad_h|_U = I+N single Jordan block ({m}x{m})")

    if Cs[3][0] != build_ex_noqm():
        die("A_3 != ex:noqm")
    ok("A_3 equals source Example ex:noqm (h x = y, h y = x+y, skew)")

    print("=== GATE 3: red-beam controls and planted-error mutations ===")

    # Control 1 (positive): ex:quasi HAS dim V=2 QM
    qm_q, info_q = has_qm_dim2_3d_exact(build_ex_quasi())
    if not qm_q:
        die("positive control ex:quasi not detected as having QM")
    ok(f"Control 1 (positive): ex:quasi HAS dim V=2 QM basis (accepted, {info_q[-1]})")

    # Control 2 (negative): ex:noqm NO dim V=2 QM, 12/12 [1]
    qm_n, certs_n = has_qm_dim2_3d_exact(build_ex_noqm())
    if qm_n or len(certs_n) != 12 or any(c[-1] != "[1]" for c in certs_n):
        die("negative control ex:noqm failed")
    ok("Control 2 (negative): ex:noqm has NO dim V=2 QM basis (12/12 Q-Groebner [1])")

    # Mutation 1a: C0 e1 e2 = 3 e0 (was 2 e0) -> limit != A0
    C0_m1a = build_C0()
    C0_m1a[1][2][0] = sp.Integer(3)
    At_m1a, _ = transform_tensor(C0_m1a, P)
    lim_m1a = [[[sp.expand(At_m1a[i][j][m]).subs(T, 0) for m in range(3)]
                for j in range(3)] for i in range(3)]
    if lim_m1a == A0:
        die("Mutation 1a not detected")
    ok("Mutation 1a (C0 e1 e2 = 3 e0): limit != A0 (rejected)")

    # Mutation 1b: C0 e0 e1 = e0 (was 0) -> pole at t=0
    C0_m1b = build_C0()
    C0_m1b[0][1][0] = sp.Integer(1)
    At_m1b, _ = transform_tensor(C0_m1b, P)
    if all(is_polynomial_in_t(At_m1b[i][j][m])
           for i in range(3) for j in range(3) for m in range(3)):
        die("Mutation 1b pole not detected")
    ok("Mutation 1b (C0 e0 e1 = e0): pole at t=0 detected (rejected)")

    # Mutation 2: P00 = t+1 -> rejected (pole or limit != A0)
    P_m2 = sp.Matrix([[T + 1, 0, 0], [1, T**2, 0], [0, 0, T**3]])
    At_m2, _ = transform_tensor(C0, P_m2)
    bad_m2 = any(not is_polynomial_in_t(At_m2[i][j][m])
                 for i in range(3) for j in range(3) for m in range(3))
    if not bad_m2:
        lim_m2 = [[[sp.expand(At_m2[i][j][m]).subs(T, 0) for m in range(3)]
                   for j in range(3)] for i in range(3)]
        bad_m2 = (lim_m2 != A0)
    if not bad_m2:
        die("Mutation 2 not detected")
    ok("Mutation 2 (P00 = t+1): rejected (pole or limit != A0)")

    # Mutation 3: P22 = 0 -> det 0 rejected
    P_m3 = sp.Matrix([[T, 0, 0], [1, T**2, 0], [0, 0, 0]])
    if sp.simplify(P_m3.det()) != 0:
        die("Mutation 3 singular det not detected")
    ok("Mutation 3 (P22 = 0): det P = 0 rejected")

    # Mutation 4: erase f0 f2 and f2 f0 from A0 -> HAS QM (W = C f2)
    A0_m4 = build_A0()
    A0_m4[0][2][1] = sp.Integer(0)
    A0_m4[2][0][1] = sp.Integer(0)
    qm_m4, info_m4 = has_qm_dim2_3d_exact(A0_m4)
    if not qm_m4:
        die("Mutation 4 QM not detected")
    ok(f"Mutation 4 (erase f0 f2, f2 f0): HAS dim V=2 QM basis (accepted, {info_m4[-1]})")

    # Mutation 5: zero f0^2 and f0 f1 in A0 -> HAS QM (W = C f1)
    A0_m5 = build_A0()
    A0_m5[0][0] = [sp.Integer(0), sp.Integer(0), sp.Integer(0)]
    A0_m5[0][1] = [sp.Integer(0), sp.Integer(0), sp.Integer(0)]
    qm_m5, info_m5 = has_qm_dim2_3d_exact(A0_m5)
    if not qm_m5:
        die("Mutation 5 QM not detected")
    ok(f"Mutation 5 (zero f0^2, f0 f1): HAS dim V=2 QM basis (accepted, {info_m5[-1]})")

    # Mutation 6: corrupt P_4(t): 1/(2t^2) -> 1/t^2 -> pole at t=0
    n = 4
    B4 = build_Bn(4)
    P4_bad = build_Pn(4)
    P4_bad[1 + 2, 1 + 2] = sp.Integer(1) / T**2  # was 1/(2! t^2)
    Ct4_bad, _ = transform_tensor(B4, P4_bad)
    if all(is_polynomial_in_t(Ct4_bad[i][j][k])
           for i in range(4) for j in range(4) for k in range(4)):
        die("Mutation 6 pole not detected")
    ok("Mutation 6 (P_4 coeff 1/(2t^2) -> 1/t^2): pole at t=0 detected (rejected)")

    # Mutation 7: perturb A0^2 to f0^2 = f0, f0 f1 = f1 -> HAS 2D mult basis
    W2_m7 = [[[sp.Integer(1), sp.Integer(0)], [sp.Integer(0), sp.Integer(1)]],
             [[sp.Integer(0), sp.Integer(0)], [sp.Integer(0), sp.Integer(0)]]]
    has_m_m7, info_m7 = has_mult_basis_2d_exact(W2_m7)
    if not has_m_m7:
        die("Mutation 7 2D mult basis not detected")
    ok(f"Mutation 7 (f0^2 = f0, f0 f1 = f1): HAS 2D multiplicative basis (accepted, {info_m7[0]})")

    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()

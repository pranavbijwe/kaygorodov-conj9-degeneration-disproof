/-
  KaygorodovConj9Deg.lean
  Standalone zero-Mathlib Lean 4.37.1 formalization accompanying the
  complete disproof of Conjecture 9 (`conj:deg`) of
  I. Kaygorodov, A. Khudoyberdiyev and R. Yusupov,
  "Algebras with a multiplicative basis: 2-dimensional algebras, embeddings,
  and open questions", arXiv:2612.38449v1 (Dec 23, 2026):

  1. Part 1 (3D single-orbit counterexample C0 -> A0):
     - coordinate multiplicative basis of C0 (`V3.C0_mul_e0e0` ... `C0_mul_e2e2`);
     - det P(t) = t^6 (`V3.det_P`) and reflection identity
       P(t) * A_t(x,y) = mu_{C0}(P(t)x, P(t)y) identically (`V3.P_mul_At`)
       via the self-contained MPoly reflection library at the top of the file;
     - A_t|_{t=0} = A0 (`V3.At_zero`);
     - elementary all-fields char != 2 proofs that A0 has no dim V = 2
       quasi-multiplicative basis (`Part1.no_qm_dim2_A0`) and no multiplicative
       basis (`Part1.no_mult_basis_A0`), including the K A1(1) column-monomial
       obstruction (`Part1.no_mult_basis_Wmul`).
  2. Part 2 (all n >= 3 set-closure counterexample B_n(t) -> A_n):
     - exact all-m, all-j formula D f_j = (1 + (m-1-j)t) f_j + f_{j-1}
       (`Part2.Dt_fvec_zero`, `Part2.Dt_fvec_succ`, with a = m-1-j);
     - concrete n = 3 and n = 4 formulas (`Part2.n3_j1_formula`,
       `Part2.n4_j2_formula`).

  Zero external dependencies, zero sorry, zero custom axioms, zero native_decide.
-/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

class CommRing (K : Type) extends Add K, Mul K, Neg K, Zero K, One K, Sub K where
  add_assoc : ∀ a b c : K, a + b + c = a + (b + c)
  add_comm : ∀ a b : K, a + b = b + a
  add_zero : ∀ a : K, a + 0 = a
  zero_add : ∀ a : K, 0 + a = a
  add_left_neg : ∀ a : K, -a + a = 0
  mul_assoc : ∀ a b c : K, a * b * c = a * (b * c)
  mul_comm : ∀ a b : K, a * b = b * a
  mul_one : ∀ a : K, a * 1 = a
  one_mul : ∀ a : K, 1 * a = a
  mul_add : ∀ a b c : K, a * (b + c) = a * b + a * c
  add_mul : ∀ a b c : K, (a + b) * c = a * c + b * c
  sub_eq_add_neg : ∀ a b : K, a - b = a + -b
  zero_mul : ∀ a : K, 0 * a = 0
  mul_zero : ∀ a : K, a * 0 = 0
  zero_ne_one : (0 : K) ≠ 1

namespace CR
variable {K : Type} [CommRing K]

theorem add_left_comm (a b c : K) : a + (b + c) = b + (a + c) := by
  rw [← CommRing.add_assoc, CommRing.add_comm a b, CommRing.add_assoc]

theorem mul_left_comm (a b c : K) : a * (b * c) = b * (a * c) := by
  rw [← CommRing.mul_assoc, CommRing.mul_comm a b, CommRing.mul_assoc]

theorem add_right_cancel {a b c : K} (h : a + c = b + c) : a = b := by
  have h1 : a + c + -c = b + c + -c := by rw [h]
  rw [CommRing.add_assoc a c (-c), CommRing.add_assoc b c (-c)] at h1
  have h2 : c + -c = 0 := by rw [CommRing.add_comm]; exact CommRing.add_left_neg c
  rw [h2, CommRing.add_zero, CommRing.add_zero] at h1
  exact h1

theorem add_left_cancel {a b c : K} (h : a + b = a + c) : b = c := by
  rw [CommRing.add_comm a b, CommRing.add_comm a c] at h
  exact add_right_cancel h

theorem eq_neg_of_add_eq_zero {a b : K} (h : a + b = 0) : a = -b := by
  have h1 : a + b + -b = 0 + -b := by rw [h]
  rw [CommRing.add_assoc a b (-b)] at h1
  have hb : b + -b = 0 := by rw [CommRing.add_comm]; exact CommRing.add_left_neg b
  rw [hb, CommRing.add_zero, CommRing.zero_add] at h1
  exact h1

theorem add_neg_cancel (a : K) : a + -a = 0 := by
  rw [CommRing.add_comm]; exact CommRing.add_left_neg a

theorem neg_zero : -(0 : K) = 0 := by
  have h : (0 : K) + -(0 : K) = 0 := add_neg_cancel 0
  rw [CommRing.zero_add] at h
  exact h

theorem add4 (a b c d : K) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [← CommRing.add_assoc (a + b) c d]
  rw [CommRing.add_assoc a b c]
  rw [CommRing.add_comm b c]
  rw [← CommRing.add_assoc a c b]
  rw [CommRing.add_assoc (a + c) b d]

theorem neg_neg (a : K) : -(-a) = a :=
  (eq_neg_of_add_eq_zero (add_neg_cancel a)).symm

theorem neg_add (a b : K) : -(a + b) = -a + -b := by
  have h : (-a + -b) + (a + b) = 0 := by
    rw [add4, CommRing.add_left_neg, CommRing.add_left_neg, CommRing.add_zero]
  exact (eq_neg_of_add_eq_zero (a := (-a + -b)) (b := (a + b)) h).symm

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = 0 := by
    rw [← CommRing.add_mul, CommRing.add_left_neg, CommRing.zero_mul]
  exact eq_neg_of_add_eq_zero h

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  have h : a * (-b) + a * b = 0 := by
    rw [← CommRing.mul_add, CommRing.add_left_neg, CommRing.mul_zero]
  exact eq_neg_of_add_eq_zero h

theorem neg_one_mul (a : K) : (-1) * a = -a := by
  rw [neg_mul, CommRing.one_mul]

theorem mul_neg_one (a : K) : a * (-1) = -a := by
  rw [mul_neg, CommRing.mul_one]

theorem sub_self (a : K) : a - a = 0 := by
  rw [CommRing.sub_eq_add_neg]
  exact add_neg_cancel a

theorem sub_zero (a : K) : a - 0 = a := by
  rw [CommRing.sub_eq_add_neg, neg_zero, CommRing.add_zero]

theorem zero_sub (a : K) : 0 - a = -a := by
  rw [CommRing.sub_eq_add_neg, CommRing.zero_add]

theorem neg_sub (a b : K) : -(a - b) = -a + b := by
  rw [CommRing.sub_eq_add_neg, neg_add, neg_neg, CommRing.add_comm]

theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [CommRing.sub_eq_add_neg, CommRing.add_mul, neg_mul, CommRing.sub_eq_add_neg]

theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [CommRing.sub_eq_add_neg, CommRing.mul_add, mul_neg, CommRing.sub_eq_add_neg]

theorem add_sub_cancel_right (a b : K) : a + (b - a) = b := by
  rw [CommRing.sub_eq_add_neg]
  have : a + (b + -a) = (a + -a) + b := by
    simp only [CommRing.add_assoc, CommRing.add_comm, add_left_comm]
  rw [this, add_neg_cancel, CommRing.zero_add]

theorem sub_add_eq_add_sub (a b c : K) : (a - b) + c = a + (c - b) := by
  simp only [CommRing.sub_eq_add_neg, CommRing.add_assoc, CommRing.add_comm,
    add_left_comm]

theorem add_right_neg (a : K) : a + -a = 0 := add_neg_cancel a

end CR

macro "cr_ring" : tactic =>
  `(tactic| simp only [CommRing.mul_add, CommRing.add_mul, CommRing.mul_assoc, CommRing.mul_comm,
    CR.mul_left_comm, CommRing.add_assoc, CommRing.add_comm, CR.add_left_comm,
    CommRing.mul_zero, CommRing.zero_mul, CommRing.mul_one, CommRing.one_mul,
    CommRing.add_zero, CommRing.zero_add, CommRing.sub_eq_add_neg, CR.neg_add,
    CR.neg_neg, CR.neg_mul, CR.mul_neg, CR.neg_one_mul, CR.mul_neg_one,
    CR.neg_zero, CommRing.add_left_neg, CR.add_right_neg])

theorem test1 {K : Type} [CommRing K] (t x y a b c : K) :
    (t + x) * (t + y) + -(a * b) + (a + b) * c = t*t + t*y + x*t + x*y + -(a*b) + a*c + b*c := by
  cr_ring

theorem test2 {K : Type} [CommRing K] (t x : K) :
    (t - (1+1)) * x = t*x - x - x := by
  cr_ring


set_option linter.unusedVariables false

namespace PolyK
variable {K : Type} [CommRing K]

def natToK : Nat -> K
  | 0 => (0 : K)
  | n+1 => natToK n + (1 : K)

theorem natToK_zero : natToK 0 = (0 : K) := rfl
theorem natToK_succ (n : Nat) : natToK (n+1) = natToK n + (1 : K) := rfl

theorem natToK_add (m n : Nat) : (natToK (m+n) : K) = (natToK m : K) + (natToK n : K) := by
  induction n with
  | zero => rw [Nat.add_zero, natToK_zero, CommRing.add_zero]
  | succ n ih =>
      rw [Nat.add_succ, natToK_succ, ih, natToK_succ]
      rw [CommRing.add_assoc]

theorem natToK_mul (m n : Nat) : (natToK (m*n) : K) = (natToK m : K) * (natToK n : K) := by
  induction n with
  | zero => rw [Nat.mul_zero, natToK_zero, CommRing.mul_zero]
  | succ n ih =>
      rw [Nat.mul_succ, natToK_add, ih, natToK_succ, CommRing.mul_add, CommRing.mul_one]

abbrev Coeff := Nat × Nat

def ceval (c : Coeff) : K := natToK c.1 - natToK c.2

def czero : Coeff := ((0:Nat),0)
def cone : Coeff := ((1:Nat),0)
def cadd (c d : Coeff) : Coeff := (c.1 + d.1, c.2 + d.2)
def cneg (c : Coeff) : Coeff := (c.2, c.1)
def cmul (c d : Coeff) : Coeff := (c.1*d.1 + c.2*d.2, c.1*d.2 + c.2*d.1)

def cnorm (c : Coeff) : Coeff :=
  if c.1 ≤ c.2 then (0, c.2 - c.1) else (c.1 - c.2, 0)

theorem ceval_czero : ceval czero = (0 : K) := by
  simp only [ceval, czero, natToK_zero]
  cr_ring

theorem natToK_one : natToK 1 = (1 : K) := by
  rw [natToK_succ, natToK_zero, CommRing.zero_add]

theorem ceval_cone : ceval cone = (1 : K) := by
  simp only [ceval, cone, natToK_one, natToK_zero]
  cr_ring

theorem ceval_cadd (c d : Coeff) : (ceval (cadd c d) : K) = (ceval c : K) + (ceval d : K) := by
  simp only [ceval, cadd]
  rw [natToK_add, natToK_add]
  cr_ring

theorem ceval_cneg (c : Coeff) : (ceval (cneg c) : K) = - (ceval c : K) := by
  simp only [ceval, cneg]
  cr_ring

theorem ceval_cmul (c d : Coeff) : (ceval (cmul c d) : K) = (ceval c : K) * (ceval d : K) := by
  simp only [ceval, cmul]
  rw [natToK_add, natToK_add, natToK_mul, natToK_mul, natToK_mul, natToK_mul]
  cr_ring

theorem ceval_cnorm (c : Coeff) : (ceval (cnorm c) : K) = (ceval c : K) := by
  unfold cnorm
  split
  · rename_i h
    have h2 : (natToK c.2 : K) = natToK (c.1 + (c.2 - c.1)) := by rw [Nat.add_sub_of_le h]
    simp only [ceval, natToK_zero]
    rw [h2, natToK_add]
    cr_ring
    rw [← CommRing.add_assoc, CR.add_right_neg, CommRing.zero_add]
  · rename_i h
    have hlt : c.2 ≤ c.1 := Nat.le_of_not_le h
    have h1 : (natToK c.1 : K) = natToK (c.2 + (c.1 - c.2)) := by rw [Nat.add_sub_of_le hlt]
    simp only [ceval, natToK_zero]
    rw [h1, natToK_add]
    cr_ring
    rw [← CommRing.add_assoc, CR.add_right_neg, CommRing.zero_add]

structure Mono where
  e0 : Nat
  e1 : Nat
  e2 : Nat
  e3 : Nat
  e4 : Nat
  e5 : Nat
  e6 : Nat
  deriving DecidableEq, Ord, Repr

namespace Mono
def add (m n : Mono) : Mono :=
  ⟨m.e0+n.e0, m.e1+n.e1, m.e2+n.e2, m.e3+n.e3, m.e4+n.e4, m.e5+n.e5, m.e6+n.e6⟩

def pow (a : K) : Nat -> K
  | 0 => (1 : K)
  | n+1 => pow a n * a

theorem pow_add (a : K) (m n : Nat) : pow a (m+n) = pow a m * pow a n := by
  induction n with
  | zero => rw [Nat.add_zero, pow, CommRing.mul_one]
  | succ n ih =>
      rw [Nat.add_succ, pow, pow, ih]
      rw [CommRing.mul_assoc]

def eval (a0 a1 a2 a3 a4 a5 a6 : K) (m : Mono) : K :=
  pow a0 m.e0 * pow a1 m.e1 * pow a2 m.e2 * pow a3 m.e3
    * pow a4 m.e4 * pow a5 m.e5 * pow a6 m.e6

end Mono

theorem mono_eval_add (a0 a1 a2 a3 a4 a5 a6 : K) (m n : Mono) :
    Mono.eval a0 a1 a2 a3 a4 a5 a6 (Mono.add m n) =
      Mono.eval a0 a1 a2 a3 a4 a5 a6 m * Mono.eval a0 a1 a2 a3 a4 a5 a6 n := by
  simp only [Mono.eval, Mono.add]
  rw [Mono.pow_add, Mono.pow_add, Mono.pow_add, Mono.pow_add, Mono.pow_add, Mono.pow_add, Mono.pow_add]
  cr_ring


-- ===== multivariate polynomials over Z represented with canonical integer coefficients =====
abbrev MPoly := List (Mono × Coeff)

def zeroMono : Mono := ⟨0,0,0,0,0,0,0⟩

def monoLt (a b : Mono) : Bool :=
  if h0 : a.e0 = b.e0 then
    if h1 : a.e1 = b.e1 then
      if h2 : a.e2 = b.e2 then
        if h3 : a.e3 = b.e3 then
          if h4 : a.e4 = b.e4 then
            if h5 : a.e5 = b.e5 then
              decide (a.e6 < b.e6)
            else decide (a.e5 < b.e5)
          else decide (a.e4 < b.e4)
        else decide (a.e3 < b.e3)
      else decide (a.e2 < b.e2)
    else decide (a.e1 < b.e1)
  else decide (a.e0 < b.e0)

def insertTerm (mc : Mono × Coeff) (p : MPoly) : MPoly :=
  let c := cnorm mc.2
  match p with
  | [] => if c = czero then [] else [(mc.1, c)]
  | (m', c') :: rest =>
      if _hm : mc.1 = m' then
        let c'' := cnorm (cadd c' c)
        if c'' = czero then rest else (m', c'') :: rest
      else if monoLt mc.1 m' then
        if c = czero then (m', c') :: rest else (mc.1, c) :: (m', c') :: rest
      else
        (m', c') :: insertTerm mc rest

def collect (l : MPoly) : MPoly :=
  List.foldl (fun acc mc => insertTerm mc acc) [] l

def padd (p q : MPoly) : MPoly := collect (p ++ q)

def pneg : MPoly -> MPoly
  | [] => []
  | (m, c) :: rest => (m, cneg c) :: pneg rest

def psub (p q : MPoly) : MPoly := padd p (pneg q)

def pscale (c : Coeff) : MPoly -> MPoly
  | [] => []
  | (m, d) :: rest => (m, cmul c d) :: pscale c rest

def pmul (p q : MPoly) : MPoly :=
  collect (p.flatMap (fun mc =>
    q.map (fun nd => (Mono.add mc.1 nd.1, cmul mc.2 nd.2))))

def pconst (c : Coeff) : MPoly :=
  let cc := cnorm c
  if cc = czero then [] else [(zeroMono, cc)]

def varMono : Nat -> Mono
  | 0 => ⟨1,0,0,0,0,0,0⟩
  | 1 => ⟨0,1,0,0,0,0,0⟩
  | 2 => ⟨0,0,1,0,0,0,0⟩
  | 3 => ⟨0,0,0,1,0,0,0⟩
  | 4 => ⟨0,0,0,0,1,0,0⟩
  | 5 => ⟨0,0,0,0,0,1,0⟩
  | 6 => ⟨0,0,0,0,0,0,1⟩
  | _ => zeroMono

def pvar (i : Nat) : MPoly := [(varMono i, cone)]

def evalMP (a0 a1 a2 a3 a4 a5 a6 : K) : MPoly -> K
  | [] => (0 : K)
  | (m, c) :: rest =>
      ceval c * Mono.eval a0 a1 a2 a3 a4 a5 a6 m
        + evalMP a0 a1 a2 a3 a4 a5 a6 rest

theorem evalMP_congr (a0 a1 a2 a3 a4 a5 a6 : K) {p q : MPoly} (h : p = q) :
    evalMP a0 a1 a2 a3 a4 a5 a6 p = evalMP a0 a1 a2 a3 a4 a5 a6 q := by rw [h]

theorem evalMP_append (a0 a1 a2 a3 a4 a5 a6 : K) (p q : MPoly) :
    evalMP a0 a1 a2 a3 a4 a5 a6 (p ++ q)
      = evalMP a0 a1 a2 a3 a4 a5 a6 p + evalMP a0 a1 a2 a3 a4 a5 a6 q := by
  induction p with
  | nil => simp only [List.nil_append, evalMP]; cr_ring
  | cons mc rest ih =>
      simp only [List.cons_append, evalMP, ih]
      -- (a + rest) + q = a + (rest + q)
      rw [CommRing.add_assoc]


theorem ceval_eq_zero_of_cnorm_zero (c : Coeff) (h : cnorm c = czero) :
    (ceval c : K) = 0 := by
  rw [← ceval_cnorm c, h, ceval_czero]

theorem evalMP_insertTerm (a0 a1 a2 a3 a4 a5 a6 : K) (mc : Mono × Coeff) (p : MPoly) :
    evalMP a0 a1 a2 a3 a4 a5 a6 (insertTerm mc p)
      = ceval mc.2 * Mono.eval a0 a1 a2 a3 a4 a5 a6 mc.1
        + evalMP a0 a1 a2 a3 a4 a5 a6 p := by
  induction p with
  | nil =>
      simp only [insertTerm]
      by_cases hc : cnorm mc.2 = czero
      · rw [ite_eq_left hc]
        have hz : (ceval mc.2 : K) = 0 := ceval_eq_zero_of_cnorm_zero mc.2 hc
        simp only [evalMP]
        rw [hz]
        cr_ring
      · rw [ite_eq_right hc]
        simp only [evalMP]
        rw [ceval_cnorm mc.2]
  | cons mc' rest ih =>
      rcases mc' with ⟨m', c'⟩
      simp only [insertTerm]
      by_cases hm : mc.1 = m'
      · subst hm
        rw [dite_eq_left rfl]
        by_cases hcc : cnorm (cadd c' (cnorm mc.2)) = czero
        · rw [ite_eq_left hcc]
          have hsum : (ceval mc.2 : K) + ceval c' = 0 := by
            have h0 : (ceval (cadd c' (cnorm mc.2)) : K) = 0 :=
              ceval_eq_zero_of_cnorm_zero (cadd c' (cnorm mc.2)) hcc
            rw [ceval_cadd, ceval_cnorm] at h0
            rw [CommRing.add_comm] at h0
            exact h0
          simp only [evalMP]
          have hmul : (ceval mc.2 : K) * Mono.eval a0 a1 a2 a3 a4 a5 a6 mc.1
              + (ceval c' : K) * Mono.eval a0 a1 a2 a3 a4 a5 a6 mc.1 = 0 := by
            rw [← CommRing.add_mul, hsum, CommRing.zero_mul]
          calc evalMP a0 a1 a2 a3 a4 a5 a6 rest
              = 0 + evalMP a0 a1 a2 a3 a4 a5 a6 rest := by rw [CommRing.zero_add]
            _ = ((ceval mc.2 : K) * Mono.eval a0 a1 a2 a3 a4 a5 a6 mc.1
                  + (ceval c' : K) * Mono.eval a0 a1 a2 a3 a4 a5 a6 mc.1)
                  + evalMP a0 a1 a2 a3 a4 a5 a6 rest := by rw [hmul]
            _ = (ceval mc.2 : K) * Mono.eval a0 a1 a2 a3 a4 a5 a6 mc.1
                  + ((ceval c' : K) * Mono.eval a0 a1 a2 a3 a4 a5 a6 mc.1
                    + evalMP a0 a1 a2 a3 a4 a5 a6 rest) := by
                  rw [CommRing.add_assoc]
        · rw [ite_eq_right hcc]
          have hccval : (ceval (cnorm (cadd c' (cnorm mc.2))) : K)
              = ceval c' + ceval mc.2 := by
            rw [ceval_cnorm, ceval_cadd, ceval_cnorm]
          simp only [evalMP]
          rw [hccval, CommRing.add_mul]
          cr_ring
      · rw [dite_eq_right hm]
        by_cases hlt : monoLt mc.1 m' = true
        · rw [ite_eq_left hlt]
          by_cases hc : cnorm mc.2 = czero
          · rw [ite_eq_left hc]
            have hz : (ceval mc.2 : K) = 0 := ceval_eq_zero_of_cnorm_zero mc.2 hc
            simp only [evalMP]
            rw [hz]
            cr_ring
          · rw [ite_eq_right hc]
            simp only [evalMP]
            rw [ceval_cnorm mc.2]
        · rw [ite_eq_right hlt]
          simp only [evalMP, ih]
          cr_ring



theorem evalMP_foldl_insert (a0 a1 a2 a3 a4 a5 a6 : K) (l acc : MPoly) :
    evalMP a0 a1 a2 a3 a4 a5 a6 (List.foldl (fun acc mc => insertTerm mc acc) acc l)
      = evalMP a0 a1 a2 a3 a4 a5 a6 acc + evalMP a0 a1 a2 a3 a4 a5 a6 l := by
  induction l generalizing acc with
  | nil =>
      simp only [List.foldl, evalMP]
      rw [CommRing.add_zero]
  | cons mc rest ih =>
      simp only [List.foldl]
      rw [ih (insertTerm mc acc), evalMP_insertTerm]
      simp only [evalMP]
      cr_ring

theorem evalMP_collect (a0 a1 a2 a3 a4 a5 a6 : K) (l : MPoly) :
    evalMP a0 a1 a2 a3 a4 a5 a6 (collect l) = evalMP a0 a1 a2 a3 a4 a5 a6 l := by
  unfold collect
  rw [evalMP_foldl_insert]
  simp only [evalMP]
  rw [CommRing.zero_add]

theorem evalMP_padd (a0 a1 a2 a3 a4 a5 a6 : K) (p q : MPoly) :
    evalMP a0 a1 a2 a3 a4 a5 a6 (padd p q)
      = evalMP a0 a1 a2 a3 a4 a5 a6 p + evalMP a0 a1 a2 a3 a4 a5 a6 q := by
  unfold padd
  rw [evalMP_collect, evalMP_append]

theorem evalMP_pneg (a0 a1 a2 a3 a4 a5 a6 : K) (p : MPoly) :
    evalMP a0 a1 a2 a3 a4 a5 a6 (pneg p) = - evalMP a0 a1 a2 a3 a4 a5 a6 p := by
  induction p with
  | nil => simp only [pneg, evalMP]; cr_ring
  | cons mc rest ih =>
      rcases mc with ⟨m, c⟩
      simp only [pneg, evalMP]
      rw [ceval_cneg, ih, CR.neg_add]
      cr_ring

theorem evalMP_psub (a0 a1 a2 a3 a4 a5 a6 : K) (p q : MPoly) :
    evalMP a0 a1 a2 a3 a4 a5 a6 (psub p q)
      = evalMP a0 a1 a2 a3 a4 a5 a6 p - evalMP a0 a1 a2 a3 a4 a5 a6 q := by
  unfold psub
  rw [evalMP_padd, evalMP_pneg, CommRing.sub_eq_add_neg]

theorem evalMP_pscale (a0 a1 a2 a3 a4 a5 a6 : K) (c : Coeff) (p : MPoly) :
    evalMP a0 a1 a2 a3 a4 a5 a6 (pscale c p)
      = ceval c * evalMP a0 a1 a2 a3 a4 a5 a6 p := by
  induction p with
  | nil => simp only [pscale, evalMP]; cr_ring
  | cons mc rest ih =>
      rcases mc with ⟨m, d⟩
      simp only [pscale, evalMP]
      rw [ceval_cmul, ih]
      rw [CommRing.mul_add, CommRing.mul_assoc]

theorem foldl_add_init {α : Type} (g : α -> K) (init : K) (l : List α) :
    List.foldl (fun s x => s + g x) init l
      = init + List.foldl (fun s x => s + g x) (0 : K) l := by
  induction l generalizing init with
  | nil => simp only [List.foldl]; rw [CommRing.add_zero]
  | cons x rest ih =>
      simp only [List.foldl]
      rw [ih (init + g x), ih (0 + g x), CommRing.zero_add, CommRing.add_assoc]

theorem evalMP_map_flat (a0 a1 a2 a3 a4 a5 a6 : K) {α : Type} (f : α -> MPoly) (l : List α) :
    evalMP a0 a1 a2 a3 a4 a5 a6 (l.flatMap f)
      = List.foldl (fun s x => s + evalMP a0 a1 a2 a3 a4 a5 a6 (f x)) (0 : K) l := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.flatMap_cons]
      rw [evalMP_append, ih]
      simp only [List.foldl, CommRing.zero_add]
      rw [← foldl_add_init (fun x => evalMP a0 a1 a2 a3 a4 a5 a6 (f x))
        (evalMP a0 a1 a2 a3 a4 a5 a6 (f x)) rest]


theorem evalMP_map_mul (a0 a1 a2 a3 a4 a5 a6 : K) (m : Mono) (c : Coeff) (q : MPoly) :
    evalMP a0 a1 a2 a3 a4 a5 a6
        (q.map (fun nd => (Mono.add m nd.1, cmul c nd.2)))
      = (ceval c * Mono.eval a0 a1 a2 a3 a4 a5 a6 m)
        * evalMP a0 a1 a2 a3 a4 a5 a6 q := by
  induction q with
  | nil => simp only [List.map_nil, evalMP]; cr_ring
  | cons nd rest ih =>
      rcases nd with ⟨n, d⟩
      simp only [List.map_cons, evalMP]
      rw [ceval_cmul, mono_eval_add, ih]
      rw [CommRing.mul_add, CommRing.mul_assoc, CommRing.mul_assoc]
      -- need reorder (c*d)*(m*n) to (c*m)*(d*n)
      cr_ring

theorem evalMP_pmul_raw (a0 a1 a2 a3 a4 a5 a6 : K) (p q : MPoly) :
    evalMP a0 a1 a2 a3 a4 a5 a6
        (p.flatMap (fun mc =>
          q.map (fun nd => (Mono.add mc.1 nd.1, cmul mc.2 nd.2))))
      = evalMP a0 a1 a2 a3 a4 a5 a6 p * evalMP a0 a1 a2 a3 a4 a5 a6 q := by
  induction p with
  | nil => simp only [List.flatMap_nil, evalMP]; cr_ring
  | cons mc rest ih =>
      rcases mc with ⟨m, c⟩
      simp only [List.flatMap_cons]
      rw [evalMP_append, evalMP_map_mul, ih]
      simp only [evalMP]
      rw [← CommRing.add_mul]

theorem evalMP_pmul (a0 a1 a2 a3 a4 a5 a6 : K) (p q : MPoly) :
    evalMP a0 a1 a2 a3 a4 a5 a6 (pmul p q)
      = evalMP a0 a1 a2 a3 a4 a5 a6 p * evalMP a0 a1 a2 a3 a4 a5 a6 q := by
  unfold pmul
  rw [evalMP_collect, evalMP_pmul_raw]

theorem mono_eval_zero (a0 a1 a2 a3 a4 a5 a6 : K) :
    Mono.eval a0 a1 a2 a3 a4 a5 a6 zeroMono = (1 : K) := by
  simp only [Mono.eval, zeroMono, Mono.pow]
  cr_ring

theorem evalMP_pconst (a0 a1 a2 a3 a4 a5 a6 : K) (c : Coeff) :
    evalMP a0 a1 a2 a3 a4 a5 a6 (pconst c) = ceval c := by
  unfold pconst
  by_cases hc : cnorm c = czero
  · rw [ite_eq_left hc]
    simp only [evalMP]
    exact (ceval_eq_zero_of_cnorm_zero c hc).symm
  · rw [ite_eq_right hc]
    simp only [evalMP, mono_eval_zero]
    rw [ceval_cnorm c]
    cr_ring

theorem evalMP_pvar0 (a0 a1 a2 a3 a4 a5 a6 : K) :
    evalMP a0 a1 a2 a3 a4 a5 a6 (pvar 0) = a0 := by
  simp only [pvar, varMono, evalMP, Mono.eval, Mono.pow, cone, ceval, natToK_one, natToK_zero]
  cr_ring

theorem evalMP_pvar1 (a0 a1 a2 a3 a4 a5 a6 : K) :
    evalMP a0 a1 a2 a3 a4 a5 a6 (pvar 1) = a1 := by
  simp only [pvar, varMono, evalMP, Mono.eval, Mono.pow, cone, ceval, natToK_one, natToK_zero]
  cr_ring

theorem evalMP_pvar2 (a0 a1 a2 a3 a4 a5 a6 : K) :
    evalMP a0 a1 a2 a3 a4 a5 a6 (pvar 2) = a2 := by
  simp only [pvar, varMono, evalMP, Mono.eval, Mono.pow, cone, ceval, natToK_one, natToK_zero]
  cr_ring

theorem evalMP_pvar3 (a0 a1 a2 a3 a4 a5 a6 : K) :
    evalMP a0 a1 a2 a3 a4 a5 a6 (pvar 3) = a3 := by
  simp only [pvar, varMono, evalMP, Mono.eval, Mono.pow, cone, ceval, natToK_one, natToK_zero]
  cr_ring

theorem evalMP_pvar4 (a0 a1 a2 a3 a4 a5 a6 : K) :
    evalMP a0 a1 a2 a3 a4 a5 a6 (pvar 4) = a4 := by
  simp only [pvar, varMono, evalMP, Mono.eval, Mono.pow, cone, ceval, natToK_one, natToK_zero]
  cr_ring

theorem evalMP_pvar5 (a0 a1 a2 a3 a4 a5 a6 : K) :
    evalMP a0 a1 a2 a3 a4 a5 a6 (pvar 5) = a5 := by
  simp only [pvar, varMono, evalMP, Mono.eval, Mono.pow, cone, ceval, natToK_one, natToK_zero]
  cr_ring

theorem evalMP_pvar6 (a0 a1 a2 a3 a4 a5 a6 : K) :
    evalMP a0 a1 a2 a3 a4 a5 a6 (pvar 6) = a6 := by
  simp only [pvar, varMono, evalMP, Mono.eval, Mono.pow, cone, ceval, natToK_one, natToK_zero]
  cr_ring


theorem zero_eq_evalMP (a0 a1 a2 a3 a4 a5 a6 : K) :
    (0 : K) = evalMP a0 a1 a2 a3 a4 a5 a6 (pconst czero) := by
  rw [evalMP_pconst, ceval_czero]

theorem one_eq_evalMP (a0 a1 a2 a3 a4 a5 a6 : K) :
    (1 : K) = evalMP a0 a1 a2 a3 a4 a5 a6 (pconst cone) := by
  rw [evalMP_pconst, ceval_cone]

end PolyK

structure V3 (K : Type) where
  x0 : K
  x1 : K
  x2 : K

namespace V3
variable {K : Type} [CommRing K]

theorem ext {u v : V3 K} (h0 : u.x0 = v.x0) (h1 : u.x1 = v.x1) (h2 : u.x2 = v.x2) : u = v := by
  cases u; cases v; simp_all

noncomputable def Atmul (t : K) (u v : V3 K) : V3 K :=
  let t2 := t * t
  let t3 := t2 * t
  let t4 := t2 * t2
  let t5 := t4 * t
  ⟨ u.x0 * v.x0
      + ( (1+1) * t2 + -((1+1) * t3) ) * (u.x0 * v.x2)
      + t2 * (u.x1 * v.x0)
      + (1+1) * t4 * (u.x1 * v.x2)
      + -((1+1) * t2) * (u.x2 * v.x0)
      + -((1+1) * t4) * (u.x2 * v.x1)
      + (1+1) * t5 * (u.x2 * v.x2),
    u.x0 * v.x0 + u.x0 * v.x1 + ((1+1) * t + -((1+1) * 1)) * (u.x0 * v.x2)
      + t2 * (u.x1 * v.x1)
      + -((1+1) * t2) * (u.x1 * v.x2)
      + ((1+1) * 1 + (1+1) * t2) * (u.x2 * v.x0)
      + (1+1) * t2 * (u.x2 * v.x1)
      + -((1+1) * t3) * (u.x2 * v.x2),
    (0 : K) ⟩

def Pmat (t : K) (u : V3 K) : V3 K :=
  ⟨ t * u.x0, u.x0 + (t * t) * u.x1, ((t * t) * t) * u.x2 ⟩

def C0mul (u v : V3 K) : V3 K :=
  ⟨ u.x1 * v.x0 + -( (1+1) * (u.x0 * v.x2)) + (1+1) * (u.x1 * v.x2)
      + -((1+1) * (u.x2 * v.x1)) + (1+1) * (u.x2 * v.x2),
    u.x0 * v.x0 + u.x1 * v.x1 + (1+1) * (u.x2 * v.x0),
    (0 : K) ⟩

def A0mul (u v : V3 K) : V3 K :=
  ⟨ u.x0 * v.x0,
    u.x0 * (v.x0 + v.x1 + -((1+1) * v.x2)) + (1+1) * (u.x2 * v.x0),
    (0 : K) ⟩

open PolyK

theorem P_mul_At_x0 (t : K) (u v : V3 K) :
    (Pmat t (Atmul t u v)).x0 = (C0mul (Pmat t u) (Pmat t v)).x0 := by
  simp only [Pmat, C0mul, Atmul]
  obtain ⟨X0, hX0⟩ : ∃ x : K, x = t := ⟨t, rfl⟩
  obtain ⟨X1, hX1⟩ : ∃ x : K, x = u.x0 := ⟨u.x0, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ x : K, x = u.x1 := ⟨u.x1, rfl⟩
  obtain ⟨X3, hX3⟩ : ∃ x : K, x = u.x2 := ⟨u.x2, rfl⟩
  obtain ⟨X4, hX4⟩ : ∃ x : K, x = v.x0 := ⟨v.x0, rfl⟩
  obtain ⟨X5, hX5⟩ : ∃ x : K, x = v.x1 := ⟨v.x1, rfl⟩
  obtain ⟨X6, hX6⟩ : ∃ x : K, x = v.x2 := ⟨v.x2, rfl⟩
  have h0 : t = evalMP X0 X1 X2 X3 X4 X5 X6 (pvar 0) := by
    rw [← hX0]; exact (evalMP_pvar0 X0 X1 X2 X3 X4 X5 X6).symm
  have h1 : u.x0 = evalMP X0 X1 X2 X3 X4 X5 X6 (pvar 1) := by
    rw [← hX1]; exact (evalMP_pvar1 X0 X1 X2 X3 X4 X5 X6).symm
  have h2 : u.x1 = evalMP X0 X1 X2 X3 X4 X5 X6 (pvar 2) := by
    rw [← hX2]; exact (evalMP_pvar2 X0 X1 X2 X3 X4 X5 X6).symm
  have h3 : u.x2 = evalMP X0 X1 X2 X3 X4 X5 X6 (pvar 3) := by
    rw [← hX3]; exact (evalMP_pvar3 X0 X1 X2 X3 X4 X5 X6).symm
  have h4 : v.x0 = evalMP X0 X1 X2 X3 X4 X5 X6 (pvar 4) := by
    rw [← hX4]; exact (evalMP_pvar4 X0 X1 X2 X3 X4 X5 X6).symm
  have h5 : v.x1 = evalMP X0 X1 X2 X3 X4 X5 X6 (pvar 5) := by
    rw [← hX5]; exact (evalMP_pvar5 X0 X1 X2 X3 X4 X5 X6).symm
  have h6 : v.x2 = evalMP X0 X1 X2 X3 X4 X5 X6 (pvar 6) := by
    rw [← hX6]; exact (evalMP_pvar6 X0 X1 X2 X3 X4 X5 X6).symm
  simp only [zero_eq_evalMP X0 X1 X2 X3 X4 X5 X6,
    one_eq_evalMP X0 X1 X2 X3 X4 X5 X6,
    h0, h1, h2, h3, h4, h5, h6,
    ← evalMP_padd, ← evalMP_pmul, ← evalMP_pneg, ← evalMP_psub]
  rfl


theorem P_mul_At_x1 (t : K) (u v : V3 K) :
    (Pmat t (Atmul t u v)).x1 = (C0mul (Pmat t u) (Pmat t v)).x1 := by
  simp only [Pmat, C0mul, Atmul]
  obtain ⟨X0, hX0⟩ : ∃ x : K, x = t := ⟨t, rfl⟩
  obtain ⟨X1, hX1⟩ : ∃ x : K, x = u.x0 := ⟨u.x0, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ x : K, x = u.x1 := ⟨u.x1, rfl⟩
  obtain ⟨X3, hX3⟩ : ∃ x : K, x = u.x2 := ⟨u.x2, rfl⟩
  obtain ⟨X4, hX4⟩ : ∃ x : K, x = v.x0 := ⟨v.x0, rfl⟩
  obtain ⟨X5, hX5⟩ : ∃ x : K, x = v.x1 := ⟨v.x1, rfl⟩
  obtain ⟨X6, hX6⟩ : ∃ x : K, x = v.x2 := ⟨v.x2, rfl⟩
  have h0 : t = evalMP X0 X1 X2 X3 X4 X5 X6 (pvar 0) := by
    rw [← hX0]; exact (evalMP_pvar0 X0 X1 X2 X3 X4 X5 X6).symm
  have h1 : u.x0 = evalMP X0 X1 X2 X3 X4 X5 X6 (pvar 1) := by
    rw [← hX1]; exact (evalMP_pvar1 X0 X1 X2 X3 X4 X5 X6).symm
  have h2 : u.x1 = evalMP X0 X1 X2 X3 X4 X5 X6 (pvar 2) := by
    rw [← hX2]; exact (evalMP_pvar2 X0 X1 X2 X3 X4 X5 X6).symm
  have h3 : u.x2 = evalMP X0 X1 X2 X3 X4 X5 X6 (pvar 3) := by
    rw [← hX3]; exact (evalMP_pvar3 X0 X1 X2 X3 X4 X5 X6).symm
  have h4 : v.x0 = evalMP X0 X1 X2 X3 X4 X5 X6 (pvar 4) := by
    rw [← hX4]; exact (evalMP_pvar4 X0 X1 X2 X3 X4 X5 X6).symm
  have h5 : v.x1 = evalMP X0 X1 X2 X3 X4 X5 X6 (pvar 5) := by
    rw [← hX5]; exact (evalMP_pvar5 X0 X1 X2 X3 X4 X5 X6).symm
  have h6 : v.x2 = evalMP X0 X1 X2 X3 X4 X5 X6 (pvar 6) := by
    rw [← hX6]; exact (evalMP_pvar6 X0 X1 X2 X3 X4 X5 X6).symm
  simp only [zero_eq_evalMP X0 X1 X2 X3 X4 X5 X6,
    one_eq_evalMP X0 X1 X2 X3 X4 X5 X6,
    h0, h1, h2, h3, h4, h5, h6,
    ← evalMP_padd, ← evalMP_pmul, ← evalMP_pneg, ← evalMP_psub]
  rfl

theorem P_mul_At_x2 (t : K) (u v : V3 K) :
    (Pmat t (Atmul t u v)).x2 = (C0mul (Pmat t u) (Pmat t v)).x2 := by
  simp only [Pmat, C0mul, Atmul]
  obtain ⟨X0, hX0⟩ : ∃ x : K, x = t := ⟨t, rfl⟩
  obtain ⟨X1, hX1⟩ : ∃ x : K, x = u.x0 := ⟨u.x0, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ x : K, x = u.x1 := ⟨u.x1, rfl⟩
  obtain ⟨X3, hX3⟩ : ∃ x : K, x = u.x2 := ⟨u.x2, rfl⟩
  obtain ⟨X4, hX4⟩ : ∃ x : K, x = v.x0 := ⟨v.x0, rfl⟩
  obtain ⟨X5, hX5⟩ : ∃ x : K, x = v.x1 := ⟨v.x1, rfl⟩
  obtain ⟨X6, hX6⟩ : ∃ x : K, x = v.x2 := ⟨v.x2, rfl⟩
  have h0 : t = evalMP X0 X1 X2 X3 X4 X5 X6 (pvar 0) := by
    rw [← hX0]; exact (evalMP_pvar0 X0 X1 X2 X3 X4 X5 X6).symm
  have h1 : u.x0 = evalMP X0 X1 X2 X3 X4 X5 X6 (pvar 1) := by
    rw [← hX1]; exact (evalMP_pvar1 X0 X1 X2 X3 X4 X5 X6).symm
  have h2 : u.x1 = evalMP X0 X1 X2 X3 X4 X5 X6 (pvar 2) := by
    rw [← hX2]; exact (evalMP_pvar2 X0 X1 X2 X3 X4 X5 X6).symm
  have h3 : u.x2 = evalMP X0 X1 X2 X3 X4 X5 X6 (pvar 3) := by
    rw [← hX3]; exact (evalMP_pvar3 X0 X1 X2 X3 X4 X5 X6).symm
  have h4 : v.x0 = evalMP X0 X1 X2 X3 X4 X5 X6 (pvar 4) := by
    rw [← hX4]; exact (evalMP_pvar4 X0 X1 X2 X3 X4 X5 X6).symm
  have h5 : v.x1 = evalMP X0 X1 X2 X3 X4 X5 X6 (pvar 5) := by
    rw [← hX5]; exact (evalMP_pvar5 X0 X1 X2 X3 X4 X5 X6).symm
  have h6 : v.x2 = evalMP X0 X1 X2 X3 X4 X5 X6 (pvar 6) := by
    rw [← hX6]; exact (evalMP_pvar6 X0 X1 X2 X3 X4 X5 X6).symm
  simp only [zero_eq_evalMP X0 X1 X2 X3 X4 X5 X6,
    one_eq_evalMP X0 X1 X2 X3 X4 X5 X6,
    h0, h1, h2, h3, h4, h5, h6,
    ← evalMP_padd, ← evalMP_pmul, ← evalMP_pneg, ← evalMP_psub]
  rfl
end V3


class CommField (K : Type) extends CommRing K where
  inv : K -> K
  mul_inv_cancel : ∀ a : K, a ≠ 0 → a * inv a = (1 : K)

namespace CRF
variable {K : Type} [CommField K]

theorem inv_mul_cancel {a : K} (h : a ≠ 0) : CommField.inv a * a = (1 : K) := by
  rw [CommRing.mul_comm]; exact CommField.mul_inv_cancel a h

theorem eq_zero_or_eq_zero_of_mul_eq_zero {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 : CommField.inv a * (a * b) = 0 := by rw [h, CommRing.mul_zero]
    rw [← CommRing.mul_assoc, inv_mul_cancel ha, CommRing.one_mul] at h1
    exact h1

theorem eq_zero_of_mul_eq_zero_left {a b : K} (ha : a ≠ 0) (h : a * b = 0) : b = 0 := by
  have h1 : CommField.inv a * (a * b) = 0 := by rw [h, CommRing.mul_zero]
  rw [← CommRing.mul_assoc, inv_mul_cancel ha, CommRing.one_mul] at h1
  exact h1

theorem eq_zero_of_mul_eq_zero_right {a b : K} (hb : b ≠ 0) (h : a * b = 0) : a = 0 := by
  rw [CommRing.mul_comm] at h
  exact eq_zero_of_mul_eq_zero_left hb h

theorem mul_left_cancel {a b c : K} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : a * b + -(a * c) = 0 := by rw [h, CR.add_right_neg]
  rw [← CR.mul_neg, ← CommRing.mul_add] at h1
  have h2 : b + -c = 0 := eq_zero_of_mul_eq_zero_left ha h1
  have h3 : b = -(-c) := CR.eq_neg_of_add_eq_zero h2
  rw [CR.neg_neg] at h3
  exact h3

theorem mul_right_cancel {a b c : K} (ha : a ≠ 0) (h : b * a = c * a) : b = c := by
  rw [CommRing.mul_comm b a, CommRing.mul_comm c a] at h
  exact mul_left_cancel ha h

theorem mul_self_eq_zero {a : K} (h : a * a = 0) : a = 0 := by
  rcases eq_zero_or_eq_zero_of_mul_eq_zero h with h1 | h1
  · exact h1
  · exact h1

theorem mul_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases eq_zero_or_eq_zero_of_mul_eq_zero h with h1 | h1
  · exact ha h1
  · exact hb h1

theorem inv_ne_zero {a : K} (ha : a ≠ 0) : CommField.inv a ≠ 0 := by
  intro h
  have h' : a * CommField.inv a = 0 := by rw [h, CommRing.mul_zero]
  rw [CommField.mul_inv_cancel a ha] at h'
  exact CommRing.zero_ne_one h'.symm

theorem mul_inv_self {a : K} (ha : a ≠ 0) : a * CommField.inv a = (1 : K) :=
  CommField.mul_inv_cancel a ha

theorem sub_eq_zero_iff {a b : K} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have hminus : a + -b = 0 := by rw [CommRing.sub_eq_add_neg] at h; exact h
    have h1 : a = -(-b) := CR.eq_neg_of_add_eq_zero hminus
    rw [CR.neg_neg] at h1; exact h1
  · intro h; rw [h, CR.sub_self]

end CRF

structure V2 (K : Type) where
  x0 : K
  x1 : K

namespace V2
variable {K : Type} [CommField K]

theorem ext {u v : V2 K} (h0 : u.x0 = v.x0) (h1 : u.x1 = v.x1) : u = v := by
  cases u; cases v; simp_all

def zero : V2 K := ⟨0, 0⟩
def add (u v : V2 K) : V2 K := ⟨u.x0 + v.x0, u.x1 + v.x1⟩
def smul (c : K) (u : V2 K) : V2 K := ⟨c * u.x0, c * u.x1⟩
def sub (u v : V2 K) : V2 K := ⟨u.x0 - v.x0, u.x1 - v.x1⟩

def det2 (u v : V2 K) : K := u.x0 * v.x1 - u.x1 * v.x0

def Wmul (u v : V2 K) : V2 K :=
  ⟨u.x0 * v.x0, u.x0 * (v.x0 + v.x1)⟩

def LinIndep2 (u v : V2 K) : Prop :=
  ∀ α β : K, add (smul α u) (smul β v) = zero → α = 0 ∧ β = 0

theorem add_zero_left (u : V2 K) : add zero u = u := by
  apply ext
  · simp only [add, zero]; cr_ring
  · simp only [add, zero]; cr_ring
theorem add_zero_right (u : V2 K) : add u zero = u := by
  apply ext
  · simp only [add, zero]; cr_ring
  · simp only [add, zero]; cr_ring
theorem add_comm (u v : V2 K) : add u v = add v u := by
  apply ext
  · simp only [add]; cr_ring
  · simp only [add]; cr_ring
theorem smul_zero (c : K) : smul c zero = zero := by
  apply ext
  · simp only [smul, zero]; cr_ring
  · simp only [smul, zero]; cr_ring
theorem zero_smul (u : V2 K) : smul (0 : K) u = zero := by
  apply ext
  · simp only [smul, zero]; cr_ring
  · simp only [smul, zero]; cr_ring
theorem smul_add (c : K) (u v : V2 K) : smul c (add u v) = add (smul c u) (smul c v) := by
  apply ext
  · simp only [add, smul]; cr_ring
  · simp only [add, smul]; cr_ring

theorem det_eq_zero_of_linIndep2_false : ∀ (u v : V2 K), det2 u v = 0 → ¬ LinIndep2 u v := by
  intro u v hdet hli
  have hcomp : u.x0 * v.x1 + -(u.x1 * v.x0) = 0 := by
    unfold det2 at hdet
    rw [CommRing.sub_eq_add_neg] at hdet
    exact hdet
  by_cases h0 : u.x0 = 0
  · by_cases h1 : u.x1 = 0
    · have hu : u = zero := by
        apply ext
        · simp only [zero]; exact h0
        · simp only [zero]; exact h1
      have hrel : add (smul (1 : K) u) (smul (0 : K) v) = zero := by
        rw [hu, smul_zero, zero_smul, add_zero_left]
      have h := hli 1 0 hrel
      exact CommRing.zero_ne_one h.1.symm
    · have hvx0 : v.x0 = 0 := by
        have hneg : -(u.x1 * v.x0) = 0 := by
          rw [h0, CommRing.zero_mul, CommRing.zero_add] at hcomp
          exact hcomp
        have hv0 : u.x1 * v.x0 = 0 := by
          have hh := congrArg (fun z => -z) hneg
          rwa [CR.neg_neg, CR.neg_zero] at hh
        exact CRF.eq_zero_of_mul_eq_zero_left h1 hv0
      have hrel : add (smul (v.x1) u) (smul (-u.x1) v) = zero := by
        apply ext
        · simp only [add, smul, zero]
          rw [h0, hvx0]; cr_ring
        · simp only [add, smul, zero]
          rw [CR.neg_mul, CommRing.mul_comm v.x1 u.x1, CR.add_right_neg]
      have h := hli v.x1 (-u.x1) hrel
      have hu1 : u.x1 = 0 := by
        have hh := congrArg (fun z => -z) h.2
        rwa [CR.neg_neg, CR.neg_zero] at hh
      exact h1 hu1
  · have hrel : add (smul (v.x0) u) (smul (-u.x0) v) = zero := by
      apply ext
      · simp only [add, smul, zero]
        rw [CR.neg_mul, CommRing.mul_comm v.x0 u.x0]
        exact CR.add_right_neg _
      · simp only [add, smul, zero]
        rw [CR.neg_mul]
        rw [CommRing.mul_comm v.x0 u.x1, CommRing.add_comm]
        have hneg : -(u.x0 * v.x1) + u.x1 * v.x0 = 0 := by
          have hh := congrArg (fun z => -z) hcomp
          rw [CR.neg_zero, CR.neg_add, CR.neg_neg] at hh
          exact hh
        exact hneg
    have h := hli v.x0 (-u.x0) hrel
    have hx : u.x0 = 0 := by
      have hh := congrArg (fun z => -z) h.2
      rwa [CR.neg_neg, CR.neg_zero] at hh
    exact h0 hx

theorem linIndep2_of_det_ne_zero (u v : V2 K) (hdet : det2 u v ≠ 0) : LinIndep2 u v := by
  intro α β h
  have h0 : α * u.x0 + β * v.x0 = 0 := by
    have h' := congrArg V2.x0 h
    simpa only [add, smul, zero] using h'
  have h1 : α * u.x1 + β * v.x1 = 0 := by
    have h' := congrArg V2.x1 h
    simpa only [add, smul, zero] using h'
  have e0 : α * u.x0 = -(β * v.x0) := CR.eq_neg_of_add_eq_zero h0
  have e1 : α * u.x1 = -(β * v.x1) := CR.eq_neg_of_add_eq_zero h1
  have f0 : β * v.x0 = -(α * u.x0) := CR.eq_neg_of_add_eq_zero (by rw [CommRing.add_comm]; exact h0)
  have f1 : β * v.x1 = -(α * u.x1) := CR.eq_neg_of_add_eq_zero (by rw [CommRing.add_comm]; exact h1)
  have hdα : α * det2 u v = 0 := by
    have hcalc : α * det2 u v =
        (-(β * v.x0)) * v.x1 + - ((-(β * v.x1)) * v.x0) := by
      unfold det2
      rw [CR.mul_sub, CommRing.sub_eq_add_neg]
      rw [← CommRing.mul_assoc α u.x0 v.x1, ← CommRing.mul_assoc α u.x1 v.x0, e0, e1]
    have hA : (-(β * v.x0)) * v.x1 = -(β * v.x0 * v.x1) := by
      rw [CR.neg_mul, CommRing.mul_assoc]
    have hB : (-(β * v.x1)) * v.x0 = -(β * v.x0 * v.x1) := by
      rw [CR.neg_mul, CommRing.mul_assoc, CommRing.mul_assoc, CommRing.mul_comm v.x1 v.x0]
    rw [hcalc, hA, hB, CR.neg_neg]
    exact CommRing.add_left_neg _
  have hα : α = 0 := CRF.eq_zero_of_mul_eq_zero_right hdet hdα
  have hdβ : β * det2 u v = 0 := by
    have hcalc : β * det2 u v =
        u.x0 * (β * v.x1) + - (u.x1 * (β * v.x0)) := by
      unfold det2
      rw [CR.mul_sub, CommRing.sub_eq_add_neg]
      rw [CR.mul_left_comm β u.x0 v.x1, CR.mul_left_comm β u.x1 v.x0]
    have hA : u.x0 * (β * v.x1) = -(α * u.x0 * u.x1) := by
      rw [f1, CR.mul_neg]
      rw [show u.x0 * (α * u.x1) = α * u.x0 * u.x1 by cr_ring]
    have hB : u.x1 * (β * v.x0) = -(α * u.x0 * u.x1) := by
      rw [f0, CR.mul_neg]
      rw [show u.x1 * (α * u.x0) = α * u.x0 * u.x1 by cr_ring]
    rw [hcalc, hA, hB, CR.neg_neg]
    exact CommRing.add_left_neg _
  have hβ : β = 0 := CRF.eq_zero_of_mul_eq_zero_right hdet hdβ
  exact ⟨hα, hβ⟩


theorem cancel_mid (P Q T : K) : P + -T + (T + -Q) = P + -Q := by
  rw [← CommRing.add_assoc, CommRing.add_assoc P (-T) T, CommRing.add_left_neg, CommRing.add_zero]

theorem cancel_mid2 (P Q T : K) : T + -Q + (P + -T) = P + -Q := by
  rw [CommRing.add_comm (T + -Q) (P + -T)]
  exact cancel_mid P Q T

theorem det_coeff0 (u0 u1 v0 v1 w0 w1 : K) :
    (w0*v1 - w1*v0)*u0 + (u0*w1 - u1*w0)*v0 = w0*(u0*v1 - u1*v0) := by
  simp only [CommRing.sub_eq_add_neg]
  rw [CommRing.add_mul, CommRing.add_mul, CommRing.mul_add]
  rw [CR.neg_mul, CR.neg_mul, CR.mul_neg]
  have eA : w0 * v1 * u0 = w0 * (u0 * v1) := by cr_ring
  have eB : w1 * v0 * u0 = u0 * w1 * v0 := by cr_ring
  have eD : u1 * w0 * v0 = w0 * (u1 * v0) := by cr_ring
  rw [eA, eB, eD]
  exact cancel_mid (w0*(u0*v1)) (w0*(u1*v0)) (u0*w1*v0)

theorem det_coeff1 (u0 u1 v0 v1 w0 w1 : K) :
    (w0*v1 - w1*v0)*u1 + (u0*w1 - u1*w0)*v1 = w1*(u0*v1 - u1*v0) := by
  simp only [CommRing.sub_eq_add_neg]
  rw [CommRing.add_mul, CommRing.add_mul, CommRing.mul_add]
  rw [CR.neg_mul, CR.neg_mul, CR.mul_neg]
  have eA : w0 * v1 * u1 = u1 * w0 * v1 := by cr_ring
  have eB : w1 * v0 * u1 = w1 * (u1 * v0) := by cr_ring
  have eD : u0 * w1 * v1 = w1 * (u0 * v1) := by cr_ring
  rw [eA, eB, eD]
  exact cancel_mid2 (w1*(u0*v1)) (w1*(u1*v0)) (u1*w0*v1)

theorem det_ne_zero_of_linIndep2 (u v : V2 K) (h : LinIndep2 u v) : det2 u v ≠ 0 :=
  fun hdet => det_eq_zero_of_linIndep2_false u v hdet h

theorem span_of_det_ne_zero (u v w : V2 K) (hdet : det2 u v ≠ 0) :
    ∃ α β : K, w = add (smul α u) (smul β v) := by
  let invD : K := CommField.inv (det2 u v)
  let α : K := (w.x0 * v.x1 - w.x1 * v.x0) * invD
  let β : K := (u.x0 * w.x1 - u.x1 * w.x0) * invD
  refine ⟨α, β, ?_⟩
  have hD : det2 u v * invD = 1 := CommField.mul_inv_cancel (det2 u v) hdet
  have hD' : invD * det2 u v = 1 := by rw [CommRing.mul_comm]; exact hD
  apply ext
  · simp only [add, smul]
    have hdist : (w.x0 * v.x1 - w.x1 * v.x0) * invD * u.x0
        + ((u.x0 * w.x1 - u.x1 * w.x0) * invD) * v.x0
        = ((w.x0 * v.x1 - w.x1 * v.x0) * u.x0
            + (u.x0 * w.x1 - u.x1 * w.x0) * v.x0) * invD := by
      rw [CommRing.add_mul]; cr_ring
    show w.x0 = α * u.x0 + β * v.x0
    dsimp only [α, β]
    have hc := det_coeff0 u.x0 u.x1 v.x0 v.x1 w.x0 w.x1
    rw [hdist, hc]
    change w.x0 = w.x0 * det2 u v * invD
    rw [CommRing.mul_assoc, hD, CommRing.mul_one]
  · simp only [add, smul]
    have hdist : (w.x0 * v.x1 - w.x1 * v.x0) * invD * u.x1
        + ((u.x0 * w.x1 - u.x1 * w.x0) * invD) * v.x1
        = ((w.x0 * v.x1 - w.x1 * v.x0) * u.x1
            + (u.x0 * w.x1 - u.x1 * w.x0) * v.x1) * invD := by
      rw [CommRing.add_mul]; cr_ring
    show w.x1 = α * u.x1 + β * v.x1
    dsimp only [α, β]
    have hc := det_coeff1 u.x0 u.x1 v.x0 v.x1 w.x0 w.x1
    rw [hdist, hc]
    change w.x1 = w.x1 * det2 u v * invD
    rw [CommRing.mul_assoc, hD, CommRing.mul_one]

theorem span_of_linIndep2 (u v w : V2 K) (h : LinIndep2 u v) :
    ∃ α β : K, w = add (smul α u) (smul β v) :=
  span_of_det_ne_zero u v w (det_ne_zero_of_linIndep2 u v h)

end V2

namespace V3
variable {K : Type} [CommRing K]

def add (u v : V3 K) : V3 K := ⟨u.x0 + v.x0, u.x1 + v.x1, u.x2 + v.x2⟩
def smul (c : K) (u : V3 K) : V3 K := ⟨c * u.x0, c * u.x1, c * u.x2⟩
def zero : V3 K := ⟨0, 0, 0⟩

def det3 (a b c : V3 K) : K :=
  a.x0 * (b.x1 * c.x2 - b.x2 * c.x1)
  - a.x1 * (b.x0 * c.x2 - b.x2 * c.x0)
  + a.x2 * (b.x0 * c.x1 - b.x1 * c.x0)

def e0v : V3 K := ⟨1, 0, 0⟩
def e1v : V3 K := ⟨0, 1, 0⟩
def e2v : V3 K := ⟨0, 0, 1⟩

theorem det_P (t : K) :
    det3 (Pmat t e0v) (Pmat t e1v) (Pmat t e2v) = t * t * t * t * t * t := by
  simp only [det3, Pmat, e0v, e1v, e2v]
  cr_ring

theorem At_zero (u v : V3 K) : Atmul 0 u v = A0mul u v := by
  apply ext <;> simp only [Atmul, A0mul] <;> cr_ring

theorem C0_mul_e0e0 : C0mul (e0v (K := K)) (e0v (K := K)) = e1v (K := K) := by
  apply ext <;> simp only [C0mul, e0v, e1v] <;> cr_ring
theorem C0_mul_e0e1 : C0mul (e0v (K := K)) (e1v (K := K)) = zero (K := K) := by
  apply ext <;> simp only [C0mul, e0v, e1v, zero] <;> cr_ring
theorem C0_mul_e0e2 : C0mul (e0v (K := K)) (e2v (K := K)) = smul (-(1+1)) (e0v (K := K)) := by
  apply ext <;> simp only [C0mul, e0v, e2v, smul] <;> cr_ring
theorem C0_mul_e1e0 : C0mul (e1v (K := K)) (e0v (K := K)) = e0v (K := K) := by
  apply ext <;> simp only [C0mul, e0v, e1v] <;> cr_ring
theorem C0_mul_e1e1 : C0mul (e1v (K := K)) (e1v (K := K)) = e1v (K := K) := by
  apply ext <;> simp only [C0mul, e1v] <;> cr_ring
theorem C0_mul_e1e2 : C0mul (e1v (K := K)) (e2v (K := K)) = smul (1+1) (e0v (K := K)) := by
  apply ext <;> simp only [C0mul, e0v, e1v, e2v, smul] <;> cr_ring
theorem C0_mul_e2e0 : C0mul (e2v (K := K)) (e0v (K := K)) = smul (1+1) (e1v (K := K)) := by
  apply ext <;> simp only [C0mul, e0v, e1v, e2v, smul] <;> cr_ring
theorem C0_mul_e2e1 : C0mul (e2v (K := K)) (e1v (K := K)) = smul (-(1+1)) (e0v (K := K)) := by
  apply ext <;> simp only [C0mul, e0v, e1v, e2v, smul] <;> cr_ring
theorem C0_mul_e2e2 : C0mul (e2v (K := K)) (e2v (K := K)) = smul (1+1) (e0v (K := K)) := by
  apply ext <;> simp only [C0mul, e0v, e2v, smul] <;> cr_ring

theorem P_mul_At (t : K) (u v : V3 K) :
    Pmat t (Atmul t u v) = C0mul (Pmat t u) (Pmat t v) := by
  apply ext
  · exact P_mul_At_x0 t u v
  · exact P_mul_At_x1 t u v
  · exact P_mul_At_x2 t u v

end V3

namespace Part1
open V3
variable {K : Type} [CommField K]

def InLine (e x : V3 K) : Prop := ∃ c : K, x = smul c e
def InSpan2 (v1 v2 x : V3 K) : Prop :=
  ∃ a b : K, x = add (smul a v1) (smul b v2)

theorem smul_zero_scalar (u : V3 K) : smul (0 : K) u = zero := by
  apply ext <;> simp only [smul, zero] <;> cr_ring

theorem smul_zero_vec (c : K) : smul c (zero (K := K)) = zero := by
  apply ext <;> simp only [smul, zero] <;> cr_ring

theorem inSpan2_self1 (v1 v2 : V3 K) : InSpan2 v1 v2 v1 := by
  refine ⟨1, 0, ?_⟩
  apply ext <;> simp only [add, smul, zero] <;> cr_ring

theorem inSpan2_self2 (v1 v2 : V3 K) : InSpan2 v1 v2 v2 := by
  refine ⟨0, 1, ?_⟩
  apply ext <;> simp only [add, smul, zero] <;> cr_ring

theorem inSpan2_smul {v1 v2 x : V3 K} (h : InSpan2 v1 v2 x) (c : K) :
    InSpan2 v1 v2 (smul c x) := by
  obtain ⟨a, b, rfl⟩ := h
  refine ⟨c * a, c * b, ?_⟩
  apply ext <;> simp only [add, smul] <;> cr_ring

theorem inSpan2_zero {v1 v2 : V3 K} : InSpan2 v1 v2 (zero (K := K)) := by
  refine ⟨0, 0, ?_⟩
  apply ext <;> simp only [add, smul, zero] <;> cr_ring

theorem det3_zero_x2 (a b c : V3 K) (ha : a.x2 = 0) (hb : b.x2 = 0) (hc : c.x2 = 0) :
    det3 a b c = 0 := by
  simp only [det3, ha, hb, hc, CommRing.mul_zero, CommRing.zero_mul,
    CommRing.sub_eq_add_neg, CommRing.add_zero, CR.neg_zero]

theorem det3_zero_x0 (a b c : V3 K) (ha : a.x0 = 0) (hb : b.x0 = 0) (hc : c.x0 = 0) :
    det3 a b c = 0 := by
  simp only [det3, ha, hb, hc, CommRing.mul_zero, CommRing.zero_mul,
    CommRing.sub_eq_add_neg, CommRing.add_zero, CR.neg_zero]

theorem det3_f1 (p q r s t u : K) :
    det3 (V3.mk 0 1 0) (V3.mk p q r) (V3.mk s t u) = r * s - p * u := by
  simp only [det3, CommRing.sub_eq_add_neg, CommRing.mul_zero, CommRing.zero_mul,
    CommRing.zero_add, CommRing.add_zero, CommRing.one_mul, CR.neg_zero,
    CommRing.mul_comm p u, CommRing.mul_comm r s, CR.neg_neg, CR.neg_add,
    CommRing.add_comm]

theorem det3_eb (b p q r s t u : K) :
    det3 (V3.mk 0 b 0) (V3.mk p q r) (V3.mk s t u) = -(b * (p * u - r * s)) := by
  simp only [det3, CommRing.sub_eq_add_neg, CommRing.mul_zero, CommRing.zero_mul,
    CommRing.zero_add, CommRing.add_zero, CR.neg_zero]

theorem neg_eq_zero_iff (a : K) : a = 0 ↔ -(a) = 0 := by
  constructor
  · intro h; rw [h, CR.neg_zero]
  · intro h
    have hh := congrArg (fun z => -z) h
    rw [CR.neg_neg, CR.neg_zero] at hh
    exact hh

theorem no_qm_dim2_A0 (h2 : (1:K) + (1:K) ≠ 0) :
    ¬ ∃ (e v1 v2 : V3 K),
      V3.det3 e v1 v2 ≠ 0 ∧
      (InLine e (A0mul e e) ∨ InSpan2 v1 v2 (A0mul e e)) ∧
      (∀ x, InSpan2 v1 v2 x → ∃ c, A0mul e x = smul c e) ∧
      (∀ x, InSpan2 v1 v2 x → ∃ c, A0mul x e = smul c e) ∧
      ((∀ x y, InSpan2 v1 v2 x → InSpan2 v1 v2 y → InLine e (A0mul x y)) ∨
       (∀ x y, InSpan2 v1 v2 x → InSpan2 v1 v2 y → InSpan2 v1 v2 (A0mul x y))) := by
  intro h
  obtain ⟨e, v1, v2, hdet, h1, hL, hR, h3⟩ := h
  rcases e with ⟨a, b, c⟩
  rcases v1 with ⟨p, q, r⟩
  rcases v2 with ⟨s, t, u⟩
  have hv1 : InSpan2 (V3.mk p q r) (V3.mk s t u) (V3.mk p q r) :=
    inSpan2_self1 _ _
  have hv2 : InSpan2 (V3.mk p q r) (V3.mk s t u) (V3.mk s t u) :=
    inSpan2_self2 _ _
  have hzero_vec : ∀ x : V3 K, x.x0 = 0 → x.x1 = 0 → x.x2 = 0 → x = zero := by
    intro x hx0 hx1 hx2
    apply ext <;> simp only [zero] <;> assumption
  by_cases hc : c = 0
  · subst hc
    by_cases ha : a = 0
    · subst ha
      -- Case 3: e = (0,b,0), c = a = 0
      have hD : r * s - p * u ≠ 0 := by
        intro hz
        apply hdet
        have hz' : p * u - r * s = 0 := by
          have hneg := congrArg (fun z => -z) hz
          rw [CR.neg_zero, CR.neg_sub, CommRing.add_comm] at hneg
          simpa only [CommRing.sub_eq_add_neg] using hneg
        rw [det3_eb, hz', CommRing.mul_zero, CR.neg_zero]
      let D : K := r * s - p * u
      have hDdef : D = r * s - p * u := rfl
      have hD' : D ≠ 0 := by rw [hDdef]; exact hD
      let w1 : V3 K := smul (CommField.inv D)
        (add (smul r (V3.mk s t u)) (smul (-u) (V3.mk p q r)))
      let w2 : V3 K := smul (CommField.inv D)
        (add (smul s (V3.mk p q r)) (smul (-p) (V3.mk s t u)))
      have hw1span : InSpan2 (V3.mk p q r) (V3.mk s t u) w1 := by
        refine ⟨CommField.inv D * (-u), CommField.inv D * r, ?_⟩
        apply ext <;> simp only [w1, add, smul] <;> cr_ring
      have hw2span : InSpan2 (V3.mk p q r) (V3.mk s t u) w2 := by
        refine ⟨CommField.inv D * s, CommField.inv D * (-p), ?_⟩
        apply ext <;> simp only [w2, add, smul] <;> cr_ring
      have hw1_0 : w1.x0 = 1 := by
        have hinner : r * s + (-u) * p = D := by
          have h1' : r * s + (-u) * p = r * s + -(p * u) := by
            rw [CR.neg_mul, CommRing.mul_comm u p]
          rw [h1', hDdef, CommRing.sub_eq_add_neg]
        have hw : w1.x0 = CommField.inv D * (r * s + (-u) * p) := by
          simp only [w1, add, smul]
        rw [hw, hinner]
        exact CRF.inv_mul_cancel hD'
      have hw1_2 : w1.x2 = 0 := by
        have hw : w1.x2 = CommField.inv D * (r * u + (-u) * r) := by
          simp only [w1, add, smul]
        rw [hw, CR.neg_mul, CommRing.mul_comm u r, CR.add_right_neg, CommRing.mul_zero]
      have hw2_0 : w2.x0 = 0 := by
        have hw : w2.x0 = CommField.inv D * (s * p + (-p) * s) := by
          simp only [w2, add, smul]
        rw [hw, CR.neg_mul, CommRing.mul_comm p s, CR.add_right_neg, CommRing.mul_zero]
      have hw2_2 : w2.x2 = 1 := by
        have hinner : s * r + (-p) * u = D := by
          have h1' : s * r + (-p) * u = r * s + -(p * u) := by
            rw [CR.neg_mul, CommRing.mul_comm s r]
          rw [h1', hDdef, CommRing.sub_eq_add_neg]
        have hw : w2.x2 = CommField.inv D * (s * r + (-p) * u) := by
          simp only [w2, add, smul]
        rw [hw, hinner]
        exact CRF.inv_mul_cancel hD'
      rcases h3 with h3line | h3span
      · obtain ⟨lam, hlam⟩ := h3line w1 w1 hw1span hw1span
        have hx0 := congrArg V3.x0 hlam
        simp only [A0mul, smul] at hx0
        rw [hw1_0] at hx0
        simp only [CommRing.mul_one, CommRing.mul_zero] at hx0
        exact CommRing.zero_ne_one hx0.symm
      · have hmem := h3span w2 w1 hw2span hw1span
        have hprod : A0mul w2 w1 = smul (1 + 1) (V3.mk 0 1 0) := by
          apply ext
          · simp only [A0mul, smul]; rw [hw2_0, hw1_0]; cr_ring
          · simp only [A0mul, smul]
            rw [hw2_0, hw1_0, hw1_2, hw2_2]
            simp only [CommRing.mul_zero, CommRing.zero_mul, CommRing.add_zero,
              CommRing.zero_add, CommRing.mul_one]
          · simp only [A0mul, smul]; cr_ring
        have hf1_mem : InSpan2 (V3.mk p q r) (V3.mk s t u) (V3.mk 0 1 0) := by
          have hstep : V3.mk 0 1 0 = smul (CommField.inv (1 + 1)) (A0mul w2 w1) := by
            rw [hprod]
            apply ext <;> simp only [smul, zero]
            · cr_ring
            · rw [CommRing.mul_one]
              exact (CRF.inv_mul_cancel h2).symm
            · cr_ring
          rw [hstep]
          exact inSpan2_smul hmem _
        obtain ⟨α, β, hαβ⟩ := hf1_mem
        have h0 : α * p + β * s = 0 := by
          have hh := congrArg V3.x0 hαβ
          simp only [add, smul, zero] at hh
          exact hh.symm
        have h2' : α * r + β * u = 0 := by
          have hh := congrArg V3.x2 hαβ
          simp only [add, smul, zero] at hh
          exact hh.symm
        have hαzero : α = 0 := by
          by_cases hs : s = 0
          · have hp0 : α * p = 0 := by
              rw [hs, CommRing.mul_zero, CommRing.add_zero] at h0; exact h0
            have hp0' : p ≠ 0 := by
              intro hp; apply hD; rw [hs, hp]; cr_ring
            exact CRF.eq_zero_of_mul_eq_zero_right hp0' hp0
          · have hbs : β * s = -(α * p) :=
              CR.eq_neg_of_add_eq_zero (by rw [CommRing.add_comm]; exact h0)
            have h2s : (α * r + β * u) * s = 0 := by rw [h2', CommRing.zero_mul]
            rw [CommRing.add_mul] at h2s
            have hterm : β * u * s = -(α * p) * u := by
              rw [show β * u * s = (β * s) * u by cr_ring, hbs]
            rw [hterm] at h2s
            have hfac : α * r * s + -(α * p) * u = α * (r * s - p * u) := by
              rw [CommRing.sub_eq_add_neg, CommRing.mul_add, CR.mul_neg]
              rw [show α * r * s = α * (r * s) by cr_ring,
                  show -(α * p) * u = -(α * (p * u)) by
                    rw [CR.neg_mul, CommRing.mul_assoc]]
            rw [hfac] at h2s
            exact CRF.eq_zero_of_mul_eq_zero_right hD h2s
        rw [hαzero] at h0
        have hβzero : β = 0 := by
          simp only [CommRing.zero_mul, CommRing.zero_add] at h0
          by_cases hs : s = 0
          · rw [hαzero] at h2'
            simp only [CommRing.zero_mul, CommRing.zero_add] at h2'
            have hu0 : u ≠ 0 := by
              intro hu; apply hD; rw [hs, hu]; cr_ring
            exact CRF.eq_zero_of_mul_eq_zero_right hu0 h2'
          · have hs0 : s * β = 0 := by rw [CommRing.mul_comm]; exact h0
            exact CRF.eq_zero_of_mul_eq_zero_left hs hs0
        rw [hαzero, hβzero] at hαβ
        have hx1 := congrArg V3.x1 hαβ
        simp only [add, smul, zero, CommRing.zero_mul, CommRing.add_zero] at hx1
        exact CommRing.zero_ne_one hx1.symm
    · -- Case 2: c = 0, a != 0
      have hLeq : ∀ x : V3 K, InSpan2 (V3.mk p q r) (V3.mk s t u) x →
          (a - b) * x.x0 + a * x.x1 + -((1+1) * (a * x.x2)) = 0 := by
        intro x hx
        obtain ⟨lam, hlam⟩ := hL x hx
        have hx0e := congrArg V3.x0 hlam
        simp only [A0mul, smul] at hx0e
        have hlamx : lam = x.x0 := by
          have h' : a * x.x0 = a * lam := by
            rw [hx0e, CommRing.mul_comm lam a]
          exact (CRF.mul_left_cancel ha h').symm
        have hx1e := congrArg V3.x1 hlam
        simp only [A0mul, smul] at hx1e
        rw [hlamx] at hx1e
        simp only [CommRing.zero_mul, CommRing.mul_zero, CommRing.add_zero] at hx1e
        have hsub : a * (x.x0 + x.x1 + -((1+1) * x.x2)) + -(x.x0 * b)
            = (a - b) * x.x0 + a * x.x1 + -((1+1) * (a * x.x2)) := by
          cr_ring
        rw [← hsub]
        rw [hx1e, CR.add_right_neg]
      have hReq : ∀ x : V3 K, InSpan2 (V3.mk p q r) (V3.mk s t u) x →
          a * (x.x0 + (1+1) * x.x2) = 0 := by
        intro x hx
        obtain ⟨mu, hmu⟩ := hR x hx
        have hx0e := congrArg V3.x0 hmu
        simp only [A0mul, smul] at hx0e
        have hmux : mu = x.x0 :=
          (CRF.mul_right_cancel ha hx0e).symm
        have hx1e := congrArg V3.x1 hmu
        simp only [A0mul, smul] at hx1e
        rw [hmux] at hx1e
        simp only [CommRing.zero_mul, CommRing.mul_zero, CommRing.add_zero,
          CommRing.zero_add, CR.neg_zero] at hx1e
        have hsub : x.x0 * (a + b) + (1+1) * (x.x2 * a) + -(x.x0 * b)
            = a * (x.x0 + (1+1) * x.x2) := by
          cr_ring
        rw [← hsub]
        rw [hx1e, CR.add_right_neg]
      have hvp := hLeq (V3.mk p q r) hv1
      have hvr := hReq (V3.mk p q r) hv1
      have hvp2 := hLeq (V3.mk s t u) hv2
      have hvr2 := hReq (V3.mk s t u) hv2
      have hvr0 := CRF.eq_zero_of_mul_eq_zero_left ha hvr
      have hvr20 := CRF.eq_zero_of_mul_eq_zero_left ha hvr2
      have hp : p = -((1+1) * r) := CR.eq_neg_of_add_eq_zero hvr0
      have hs : s = -((1+1) * u) := CR.eq_neg_of_add_eq_zero hvr20
      let k : K := (1+1) * ((1+1) * a - b)
      have hq : a * q = k * r := by
        have htmp : a * q + -(k * r) = 0 := by
          have hcalc : a * q + -(k * r)
              = (a - b) * p + a * q + -((1+1) * (a * r)) := by
            rw [hp]; simp only [k]; cr_ring
          rw [hcalc]
          exact hvp
        have hh := CR.eq_neg_of_add_eq_zero htmp
        rw [CR.neg_neg] at hh
        exact hh
      have ht : a * t = k * u := by
        have htmp : a * t + -(k * u) = 0 := by
          have hcalc : a * t + -(k * u)
              = (a - b) * s + a * t + -((1+1) * (a * u)) := by
            rw [hs]; simp only [k]; cr_ring
          rw [hcalc]
          exact hvp2
        have hh := CR.eq_neg_of_add_eq_zero htmp
        rw [CR.neg_neg] at hh
        exact hh
      have hcross : p * u - r * s = 0 := by
        rw [hp, hs, CR.neg_mul, CR.mul_neg]
        have hsame : ((1+1) * r) * u = r * ((1+1) * u) := by cr_ring
        rw [hsame]
        simp only [CommRing.sub_eq_add_neg, CR.neg_neg, CommRing.add_left_neg]
      have hfirst : a * (q * u - r * t) = 0 := by
        have hcalc : a * (q * u - r * t) = (a * q) * u + -(r * (a * t)) := by
          cr_ring
        rw [hcalc, hq, ht]
        have hcalc2 : k * r * u + -(r * (k * u)) = 0 := by cr_ring
        exact hcalc2
      have hdet0 : det3 (V3.mk a b 0) (V3.mk p q r) (V3.mk s t u) = 0 := by
        have hcalc : det3 (V3.mk a b 0) (V3.mk p q r) (V3.mk s t u)
            = a * (q * u - r * t) - b * (p * u - r * s) := by
          simp only [det3]; cr_ring
        rw [hcalc, hfirst, hcross]
        simp only [CommRing.mul_zero, CR.sub_self]
      exact hdet hdet0
  · -- Case 1: c != 0
    have hLzero : ∀ x : V3 K, InSpan2 (V3.mk p q r) (V3.mk s t u) x →
        A0mul (V3.mk a b c) x = zero := by
      intro x hx
      obtain ⟨lam, hlam⟩ := hL x hx
      have hx2 := congrArg V3.x2 hlam
      simp only [A0mul, smul] at hx2
      have hl0 : lam = 0 := CRF.eq_zero_of_mul_eq_zero_right hc hx2.symm
      rw [hlam, hl0]
      exact smul_zero_scalar (V3.mk a b c)
    have hRzero : ∀ x : V3 K, InSpan2 (V3.mk p q r) (V3.mk s t u) x →
        A0mul x (V3.mk a b c) = zero := by
      intro x hx
      obtain ⟨lam, hlam⟩ := hR x hx
      have hx2 := congrArg V3.x2 hlam
      simp only [A0mul, smul] at hx2
      have hl0 : lam = 0 := CRF.eq_zero_of_mul_eq_zero_right hc hx2.symm
      rw [hlam, hl0]
      exact smul_zero_scalar (V3.mk a b c)
    by_cases ha : a = 0
    · subst ha
      -- Case 1a: a = 0, c != 0
      have hgetx0 : ∀ x : V3 K, InSpan2 (V3.mk p q r) (V3.mk s t u) x → x.x0 = 0 := by
        intro x hx
        have h := congrArg V3.x1 (hLzero x hx)
        simp only [A0mul, zero] at h
        -- h : (1+1) * (c * x.x0) = 0? orientation
        have h' : (1+1) * (c * x.x0) = 0 := by
          -- h may be 0*(...)+(1+1)*(c*x.x0)=0
          simpa only [CommRing.zero_mul, CommRing.zero_add] using h
        have hcx : c * x.x0 = 0 := CRF.eq_zero_of_mul_eq_zero_left h2 h'
        exact CRF.eq_zero_of_mul_eq_zero_left hc hcx
      have hv1x0 : p = 0 := hgetx0 (V3.mk p q r) hv1
      have hv2x0 : s = 0 := hgetx0 (V3.mk s t u) hv2
      have hdet0 : det3 (V3.mk 0 b c) (V3.mk p q r) (V3.mk s t u) = 0 :=
        det3_zero_x0 _ _ _ rfl hv1x0 hv2x0
      exact hdet hdet0
    · -- Case 1b: a != 0, c != 0
      have hvanish : ∀ x : V3 K, InSpan2 (V3.mk p q r) (V3.mk s t u) x → x = zero := by
        intro x hx
        have hx0 : x.x0 = 0 := by
          have h := congrArg V3.x0 (hLzero x hx)
          simp only [A0mul, zero] at h
          exact CRF.eq_zero_of_mul_eq_zero_left ha h
        have hx2prod : (1+1) * (x.x2 * a) = 0 := by
          have h := congrArg V3.x1 (hRzero x hx)
          simp only [A0mul, zero] at h
          rw [hx0] at h
          simpa only [CommRing.zero_mul, CommRing.zero_add] using h
        have hx2 : x.x2 = 0 := by
          have hxa := CRF.eq_zero_of_mul_eq_zero_left h2 hx2prod
          exact CRF.eq_zero_of_mul_eq_zero_right ha hxa
        have hx1 : x.x1 = 0 := by
          have h := congrArg V3.x1 (hLzero x hx)
          simp only [A0mul, zero] at h
          rw [hx0, hx2] at h
          simp only [CommRing.mul_zero, CommRing.zero_mul, CommRing.add_zero,
            CR.neg_zero, CommRing.zero_add] at h
          exact CRF.eq_zero_of_mul_eq_zero_left ha h
        exact hzero_vec x hx0 hx1 hx2
      have hv1z : V3.mk p q r = zero := hvanish (V3.mk p q r) hv1
      have hv2z : V3.mk s t u = zero := hvanish (V3.mk s t u) hv2
      have hdet0 : det3 (V3.mk a b c) (V3.mk p q r) (V3.mk s t u) = 0 := by
        rw [hv1z, hv2z]
        simp only [det3, zero, CommRing.zero_mul, CommRing.mul_zero,
          CommRing.sub_eq_add_neg, CR.neg_zero, CommRing.add_zero]
      exact hdet hdet0

def WmulLine (p q x : V2 K) : Prop :=
  (∃ c, x = V2.smul c p) ∨ (∃ c, x = V2.smul c q)

def HasMultBasis2 (p q : V2 K) : Prop :=
  V2.LinIndep2 p q ∧
  WmulLine p q (V2.Wmul p p) ∧
  WmulLine p q (V2.Wmul p q) ∧
  WmulLine p q (V2.Wmul q p) ∧
  WmulLine p q (V2.Wmul q q)

theorem V2_zero_ext (x : V2 K) (h0 : x.x0 = 0) (h1 : x.x1 = 0) : x = V2.zero := by
  apply V2.ext <;> simp only [V2.zero] <;> assumption

theorem V2_Lp_eigen_x0 (p y : V2 K) (lam : K) (hp : p.x0 ≠ 0)
    (h : V2.Wmul p y = V2.smul lam y) : y.x0 = 0 := by
  by_cases hy0 : y.x0 = 0
  · exact hy0
  · exfalso
    have h0 := congrArg V2.x0 h
    have h1 := congrArg V2.x1 h
    simp only [V2.Wmul, V2.smul] at h0 h1
    have hlam : p.x0 = lam := CRF.mul_right_cancel hy0 h0
    rw [← hlam] at h1
    have hx1 : y.x0 + y.x1 = y.x1 := CRF.mul_left_cancel hp h1
    have hx1' : y.x0 + y.x1 = (0 : K) + y.x1 := by rw [hx1, CommRing.zero_add]
    exact hy0 (CR.add_right_cancel hx1')

theorem V2_Lp2_eigen_x0 (p y : V2 K) (mu : K) (hp : p.x0 ≠ 0)
    (h2 : (1:K) + (1:K) ≠ 0)
    (h : V2.Wmul p (V2.Wmul p y) = V2.smul mu y) : y.x0 = 0 := by
  by_cases hy0 : y.x0 = 0
  · exact hy0
  · exfalso
    have hformula : V2.Wmul p (V2.Wmul p y)
        = ⟨ (p.x0 * p.x0) * y.x0,
            (1+1) * ((p.x0 * p.x0) * y.x0) + (p.x0 * p.x0) * y.x1 ⟩ := by
      apply V2.ext
      · simp only [V2.Wmul]; rw [CommRing.mul_assoc]
      · simp only [V2.Wmul]; cr_ring
    have h0 := congrArg V2.x0 h
    have h1 := congrArg V2.x1 h
    rw [hformula] at h0 h1
    simp only [V2.smul] at h0 h1
    have hmu : p.x0 * p.x0 = mu := CRF.mul_right_cancel hy0 h0
    rw [hmu] at h1
    have hcancel : (1+1) * (mu * y.x0) + mu * y.x1 = (0:K) + mu * y.x1 := by
      rw [h1, CommRing.zero_add]
    have hzero : (1+1) * (mu * y.x0) = 0 := CR.add_right_cancel hcancel
    have hmy : mu * y.x0 = 0 := CRF.eq_zero_of_mul_eq_zero_left h2 hzero
    have hmu_ne : mu ≠ 0 := by rw [← hmu]; exact CRF.mul_ne_zero hp hp
    exact hy0 (CRF.eq_zero_of_mul_eq_zero_left hmu_ne hmy)

theorem hasMultBasis2_swap (p q : V2 K) (h : HasMultBasis2 p q) : HasMultBasis2 q p := by
  obtain ⟨hli, hpp, hpq, hqp, hqq⟩ := h
  have hli' : V2.LinIndep2 q p := by
    intro a b hrel
    have hrel' : V2.add (V2.smul b p) (V2.smul a q) = V2.zero := by
      rw [V2.add_comm]; exact hrel
    have hh := hli b a hrel'
    exact ⟨hh.2, hh.1⟩
  have swapLine : ∀ x, WmulLine p q x → WmulLine q p x := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inr hx
    · exact Or.inl hx
  exact ⟨hli', swapLine _ hqq, swapLine _ hqp, swapLine _ hpq, swapLine _ hpp⟩

theorem no_mult_basis_Wmul (h2 : (1:K) + (1:K) ≠ 0) :
    ∀ p q : V2 K, ¬ HasMultBasis2 p q := by
  have kill : ∀ p q : V2 K, p.x0 ≠ 0 → HasMultBasis2 p q → False := by
    intro p q hp h
    obtain ⟨hli, hpp, hpq, hqp, hqq⟩ := h
    rcases hpp with ⟨c, hc⟩ | ⟨c, hc⟩
    · -- p*p = c * p
      exact hp (V2_Lp_eigen_x0 p p c hp hc)
    · -- p*p = c * q
      rcases hpq with ⟨d, hd⟩ | ⟨d, hd⟩
      · -- p*q = d * p
        have hlin : V2.Wmul p (V2.smul c q) = V2.smul c (V2.Wmul p q) := by
          apply V2.ext <;> simp only [V2.Wmul, V2.smul] <;> cr_ring
        have hsq : V2.Wmul p (V2.Wmul p p) = V2.smul (c*d) p := by
          rw [hc, hlin, hd]
          apply V2.ext <;> simp only [V2.Wmul, V2.smul] <;> cr_ring
        exact hp (V2_Lp2_eigen_x0 p p (c*d) hp h2 hsq)
      · -- p*q = d * q
        have hq0 : q.x0 = 0 := V2_Lp_eigen_x0 p q d hp hd
        have hx0 := congrArg V2.x0 hc
        simp only [V2.Wmul, V2.smul, hq0, CommRing.mul_zero] at hx0
        have hpp0 : p.x0 * p.x0 = 0 := hx0
        exact hp (CRF.mul_self_eq_zero hpp0)
  intro p q h
  by_cases hp : p.x0 = 0
  · by_cases hq : q.x0 = 0
    · exfalso
      -- both x0 zero contradict LinIndep2
      have hli := h.1
      by_cases hp1 : p.x1 = 0
      · have hpz : p = V2.zero := V2_zero_ext p hp hp1
        have hrel : V2.add (V2.smul (1:K) p) (V2.smul (0:K) q) = V2.zero := by
          rw [hpz]
          apply V2.ext <;> simp only [V2.add, V2.smul, V2.zero] <;> cr_ring
        have hh := hli 1 0 hrel
        exact CommRing.zero_ne_one hh.1.symm
      · have hrel : V2.add (V2.smul (q.x1) p) (V2.smul (-(p.x1)) q) = V2.zero := by
          apply V2.ext
          · simp only [V2.add, V2.smul, V2.zero]; rw [hp, hq]; cr_ring
          · simp only [V2.add, V2.smul, V2.zero]
            rw [CR.neg_mul]
            have heq : q.x1 * p.x1 = p.x1 * q.x1 := by cr_ring
            rw [heq, CR.add_right_neg]
        have hh := hli q.x1 (-(p.x1)) hrel
        have hpx : p.x1 = 0 := (neg_eq_zero_iff (p.x1)).mpr hh.2
        exact hp1 hpx
    · exact kill q p hq (hasMultBasis2_swap p q h)
  · exact kill p q hp h
theorem A0mul_add_left (x y z : V3 K) :
    A0mul (V3.add x y) z = V3.add (A0mul x z) (A0mul y z) := by
  apply V3.ext <;> simp only [A0mul, V3.add] <;> cr_ring

theorem A0mul_add_right (x y z : V3 K) :
    A0mul x (V3.add y z) = V3.add (A0mul x y) (A0mul x z) := by
  apply V3.ext <;> simp only [A0mul, V3.add] <;> cr_ring

theorem A0mul_smul_left (c : K) (x y : V3 K) :
    A0mul (V3.smul c x) y = V3.smul c (A0mul x y) := by
  apply V3.ext <;> simp only [A0mul, V3.smul] <;> cr_ring

theorem A0mul_smul_right (c : K) (x y : V3 K) :
    A0mul x (V3.smul c y) = V3.smul c (A0mul x y) := by
  apply V3.ext <;> simp only [A0mul, V3.smul] <;> cr_ring
def Line3 (v x : V3 K) : Prop := ∃ c : K, x = smul c v

theorem Line3_zero (v : V3 K) : Line3 v zero := by
  refine ⟨0, ?_⟩
  exact (smul_zero_scalar v).symm

theorem Line3_add {v x y : V3 K} (hx : Line3 v x) (hy : Line3 v y) :
    Line3 v (add x y) := by
  obtain ⟨c, hc⟩ := hx
  obtain ⟨d, hd⟩ := hy
  refine ⟨c + d, ?_⟩
  rw [hc, hd]
  apply ext <;> simp only [add, smul] <;> cr_ring

theorem Line3_smul (c : K) {v x : V3 K} (hx : Line3 v x) :
    Line3 v (smul c x) := by
  obtain ⟨d, hd⟩ := hx
  refine ⟨c * d, ?_⟩
  rw [hd]
  apply ext <;> simp only [smul] <;> cr_ring

def proj2 (x : V3 K) : V2 K := V2.mk x.x0 x.x1

theorem proj2_smul (c : K) (x : V3 K) :
    proj2 (smul c x) = V2.smul c (proj2 x) := by
  apply V2.ext <;> simp only [proj2, smul, V2.smul]

theorem proj2_A0mul (p q : V3 K) (hp : p.x2 = 0) (hq : q.x2 = 0) :
    proj2 (A0mul p q) = V2.Wmul (proj2 p) (proj2 q) := by
  apply V2.ext
  · simp only [proj2, A0mul, V2.Wmul]
  · simp only [proj2, A0mul, V2.Wmul]
    rw [hp, hq]
    simp only [CommRing.mul_zero, CR.neg_zero, CommRing.add_zero,
      CommRing.zero_mul, CommRing.add_zero]

def Comb3 (b0 b1 b2 : V3 K) (a0 a1 a2 : K) : V3 K :=
  add (smul a0 b0) (add (smul a1 b1) (smul a2 b2))

def LinIndep3 (b0 b1 b2 : V3 K) : Prop :=
  ∀ a0 a1 a2 : K, Comb3 b0 b1 b2 a0 a1 a2 = zero →
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0

def ML3 (b0 b1 b2 x : V3 K) : Prop :=
  (∃ c, x = smul c b0) ∨ (∃ c, x = smul c b1) ∨ (∃ c, x = smul c b2)

theorem line2_of_ml3 {p q r x : V3 K} (hr : r.x2 ≠ 0) (hx2 : x.x2 = 0)
    (hx : (∃ c, x = smul c p) ∨ (∃ c, x = smul c q) ∨ (∃ c, x = smul c r)) :
    (∃ c, x = smul c p) ∨ (∃ c, x = smul c q) := by
  rcases hx with hx | hx | hx
  · exact Or.inl hx
  · exact Or.inr hx
  · obtain ⟨c, hc⟩ := hx
    have hcx : c * r.x2 = 0 := by
      have h := congrArg V3.x2 hc
      simp only [smul, hx2] at h
      exact h.symm
    have hc0 : c = 0 := CRF.eq_zero_of_mul_eq_zero_right hr hcx
    refine Or.inl ⟨0, ?_⟩
    rw [hc, hc0]
    exact (smul_zero_scalar r).trans (smul_zero_scalar p).symm

theorem A0mul_x2_zero (x y : V3 K) : (A0mul x y).x2 = 0 := rfl

theorem WmulLine_of_proj_line {p q x : V3 K}
    (h : (∃ c, x = smul c p) ∨ (∃ c, x = smul c q)) :
    WmulLine (proj2 p) (proj2 q) (proj2 x) := by
  rcases h with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact Or.inl ⟨c, by rw [hc, proj2_smul]⟩
  · exact Or.inr ⟨c, by rw [hc, proj2_smul]⟩
theorem A0mul_comb_line {b0 b1 b2 v : V3 K}
    (h00 : Line3 v (A0mul b0 b0)) (h01 : Line3 v (A0mul b0 b1))
    (h02 : Line3 v (A0mul b0 b2)) (h10 : Line3 v (A0mul b1 b0))
    (h11 : Line3 v (A0mul b1 b1)) (h12 : Line3 v (A0mul b1 b2))
    (h20 : Line3 v (A0mul b2 b0)) (h21 : Line3 v (A0mul b2 b1))
    (h22 : Line3 v (A0mul b2 b2))
    (a0 a1 a2 c0 c1 c2 : K) :
    Line3 v (A0mul (Comb3 b0 b1 b2 a0 a1 a2) (Comb3 b0 b1 b2 c0 c1 c2)) := by
  simp only [Comb3, A0mul_add_left, A0mul_add_right, A0mul_smul_left, A0mul_smul_right]
  repeat (first | apply Line3_add | apply Line3_smul | assumption)
  all_goals assumption

theorem ml3_zero_of_all_nz {b0 b1 b2 x : V3 K}
    (h0 : b0.x2 ≠ 0) (h1 : b1.x2 ≠ 0) (h2 : b2.x2 ≠ 0) (hx2 : x.x2 = 0)
    (h : (∃ c, x = smul c b0) ∨ (∃ c, x = smul c b1) ∨ (∃ c, x = smul c b2)) :
    x = zero := by
  rcases h with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩
  · have hc0 : c = 0 := by
      have hh := congrArg V3.x2 hc
      simp only [smul, hx2] at hh
      exact CRF.eq_zero_of_mul_eq_zero_right h0 hh.symm
    rw [hc, hc0]; exact smul_zero_scalar _
  · have hc0 : c = 0 := by
      have hh := congrArg V3.x2 hc
      simp only [smul, hx2] at hh
      exact CRF.eq_zero_of_mul_eq_zero_right h1 hh.symm
    rw [hc, hc0]; exact smul_zero_scalar _
  · have hc0 : c = 0 := by
      have hh := congrArg V3.x2 hc
      simp only [smul, hx2] at hh
      exact CRF.eq_zero_of_mul_eq_zero_right h2 hh.symm
    rw [hc, hc0]; exact smul_zero_scalar _

theorem ml3_line_b0 {b0 b1 b2 x : V3 K}
    (h1 : b1.x2 ≠ 0) (h2 : b2.x2 ≠ 0) (hx2 : x.x2 = 0)
    (h : (∃ c, x = smul c b0) ∨ (∃ c, x = smul c b1) ∨ (∃ c, x = smul c b2)) :
    Line3 b0 x := by
  rcases h with h | h | h
  · exact h
  · rcases h with ⟨c, hc⟩
    have hc0 : c = 0 := by
      have hh := congrArg V3.x2 hc
      simp only [smul, hx2] at hh
      exact CRF.eq_zero_of_mul_eq_zero_right h1 hh.symm
    have hz : x = zero := by rw [hc, hc0]; exact smul_zero_scalar b1
    rw [hz]; exact Line3_zero b0
  · rcases h with ⟨c, hc⟩
    have hc0 : c = 0 := by
      have hh := congrArg V3.x2 hc
      simp only [smul, hx2] at hh
      exact CRF.eq_zero_of_mul_eq_zero_right h2 hh.symm
    have hz : x = zero := by rw [hc, hc0]; exact smul_zero_scalar b2
    rw [hz]; exact Line3_zero b0

def Span3 (b0 b1 b2 : V3 K) : Prop :=
  ∀ w : V3 K, ∃ a0 a1 a2 : K, w = Comb3 b0 b1 b2 a0 a1 a2

def HasMultBasis3 (A : V3 K → V3 K → V3 K) : Prop :=
  ∃ b0 b1 b2 : V3 K,
    V3.det3 b0 b1 b2 ≠ 0 ∧
    Span3 b0 b1 b2 ∧
    LinIndep3 b0 b1 b2 ∧
    ML3 b0 b1 b2 (A b0 b0) ∧ ML3 b0 b1 b2 (A b0 b1) ∧ ML3 b0 b1 b2 (A b0 b2) ∧
    ML3 b0 b1 b2 (A b1 b0) ∧ ML3 b0 b1 b2 (A b1 b1) ∧ ML3 b0 b1 b2 (A b1 b2) ∧
    ML3 b0 b1 b2 (A b2 b0) ∧ ML3 b0 b1 b2 (A b2 b1) ∧ ML3 b0 b1 b2 (A b2 b2)
theorem ml3_line_b1 {b0 b1 b2 x : V3 K}
    (h0 : b0.x2 ≠ 0) (h2 : b2.x2 ≠ 0) (hx2 : x.x2 = 0)
    (h : (∃ c, x = smul c b0) ∨ (∃ c, x = smul c b1) ∨ (∃ c, x = smul c b2)) :
    Line3 b1 x := by
  rcases h with h | h | h
  · rcases h with ⟨c, hc⟩
    have hc0 : c = 0 := by
      have hh := congrArg V3.x2 hc
      simp only [smul, hx2] at hh
      exact CRF.eq_zero_of_mul_eq_zero_right h0 hh.symm
    have hz : x = zero := by rw [hc, hc0]; exact smul_zero_scalar b0
    rw [hz]; exact Line3_zero b1
  · exact h
  · rcases h with ⟨c, hc⟩
    have hc0 : c = 0 := by
      have hh := congrArg V3.x2 hc
      simp only [smul, hx2] at hh
      exact CRF.eq_zero_of_mul_eq_zero_right h2 hh.symm
    have hz : x = zero := by rw [hc, hc0]; exact smul_zero_scalar b2
    rw [hz]; exact Line3_zero b1

theorem ml3_line_b2 {b0 b1 b2 x : V3 K}
    (h0 : b0.x2 ≠ 0) (h1 : b1.x2 ≠ 0) (hx2 : x.x2 = 0)
    (h : (∃ c, x = smul c b0) ∨ (∃ c, x = smul c b1) ∨ (∃ c, x = smul c b2)) :
    Line3 b2 x := by
  rcases h with h | h | h
  · rcases h with ⟨c, hc⟩
    have hc0 : c = 0 := by
      have hh := congrArg V3.x2 hc
      simp only [smul, hx2] at hh
      exact CRF.eq_zero_of_mul_eq_zero_right h0 hh.symm
    have hz : x = zero := by rw [hc, hc0]; exact smul_zero_scalar b0
    rw [hz]; exact Line3_zero b2
  · rcases h with ⟨c, hc⟩
    have hc0 : c = 0 := by
      have hh := congrArg V3.x2 hc
      simp only [smul, hx2] at hh
      exact CRF.eq_zero_of_mul_eq_zero_right h1 hh.symm
    have hz : x = zero := by rw [hc, hc0]; exact smul_zero_scalar b1
    rw [hz]; exact Line3_zero b2
  · exact h

theorem line_all_products {b0 b1 b2 v : V3 K} (hspan : Span3 b0 b1 b2)
    (h00 : Line3 v (A0mul b0 b0)) (h01 : Line3 v (A0mul b0 b1))
    (h02 : Line3 v (A0mul b0 b2)) (h10 : Line3 v (A0mul b1 b0))
    (h11 : Line3 v (A0mul b1 b1)) (h12 : Line3 v (A0mul b1 b2))
    (h20 : Line3 v (A0mul b2 b0)) (h21 : Line3 v (A0mul b2 b1))
    (h22 : Line3 v (A0mul b2 b2)) : False := by
  obtain ⟨x0, x1, x2, hx⟩ := hspan (V3.e0v (K := K))
  obtain ⟨y0, y1, y2, hy⟩ := hspan (V3.e1v (K := K))
  have hp0 : Line3 v (A0mul (V3.e0v (K := K)) (V3.e0v (K := K))) := by
    have hc := A0mul_comb_line h00 h01 h02 h10 h11 h12 h20 h21 h22 x0 x1 x2 x0 x1 x2
    rw [← hx] at hc
    exact hc
  have hp1 : Line3 v (A0mul (V3.e0v (K := K)) (V3.e1v (K := K))) := by
    have hc := A0mul_comb_line h00 h01 h02 h10 h11 h12 h20 h21 h22 x0 x1 x2 y0 y1 y2
    rw [← hx, ← hy] at hc
    exact hc
  obtain ⟨c, hc⟩ := hp0
  obtain ⟨d, hd⟩ := hp1
  have hxc := congrArg V3.x0 hc
  have hxd := congrArg V3.x0 hd
  simp only [A0mul, V3.smul, V3.e0v, V3.e1v, CommRing.mul_one, CommRing.one_mul,
    CommRing.mul_zero, CommRing.zero_mul, CommRing.add_zero, CR.neg_zero] at hxc hxd
  have hv0 : v.x0 ≠ 0 := by
    intro hv
    rw [hv, CommRing.mul_zero] at hxc
    exact CommRing.zero_ne_one hxc.symm
  have hd0 : d = 0 := CRF.eq_zero_of_mul_eq_zero_right hv0 hxd.symm
  rw [hd0, smul_zero_scalar] at hd
  have hx1 := congrArg V3.x1 hd
  simp only [A0mul, V3.e0v, V3.e1v, V3.zero, CommRing.mul_one, CommRing.one_mul,
    CommRing.mul_zero, CommRing.zero_mul, CommRing.add_zero, CommRing.zero_add, CR.neg_zero] at hx1
  exact CommRing.zero_ne_one hx1.symm

theorem lin2_01 {b0 b1 b2 : V3 K} (h0 : b0.x2 = 0) (h1 : b1.x2 = 0)
    (hli : LinIndep3 b0 b1 b2) : V2.LinIndep2 (proj2 b0) (proj2 b1) := by
  intro a c hrel
  have hrel0 := congrArg V2.x0 hrel
  have hrel1 := congrArg V2.x1 hrel
  simp only [V2.add, V2.smul, V2.zero, proj2] at hrel0 hrel1
  have hcomb : Comb3 b0 b1 b2 a c 0 = zero := by
    apply V3.ext
    · simp only [Comb3, V3.add, V3.smul, V3.zero, CommRing.zero_mul,
        CommRing.add_zero, CommRing.zero_add]
      exact hrel0
    · simp only [Comb3, V3.add, V3.smul, V3.zero, CommRing.zero_mul,
        CommRing.add_zero, CommRing.zero_add]
      exact hrel1
    · simp only [Comb3, V3.add, V3.smul, V3.zero, h0, h1,
        CommRing.mul_zero, CommRing.zero_mul, CommRing.add_zero]
  have hh := hli a c 0 hcomb
  exact ⟨hh.1, hh.2.1⟩

theorem lin2_02 {b0 b1 b2 : V3 K} (h0 : b0.x2 = 0) (h2 : b2.x2 = 0)
    (hli : LinIndep3 b0 b1 b2) : V2.LinIndep2 (proj2 b0) (proj2 b2) := by
  intro a c hrel
  have hrel0 := congrArg V2.x0 hrel
  have hrel1 := congrArg V2.x1 hrel
  simp only [V2.add, V2.smul, V2.zero, proj2] at hrel0 hrel1
  have hcomb : Comb3 b0 b1 b2 a 0 c = zero := by
    apply V3.ext
    · simp only [Comb3, V3.add, V3.smul, V3.zero, CommRing.zero_mul,
        CommRing.add_zero, CommRing.zero_add]
      exact hrel0
    · simp only [Comb3, V3.add, V3.smul, V3.zero, CommRing.zero_mul,
        CommRing.add_zero, CommRing.zero_add]
      exact hrel1
    · simp only [Comb3, V3.add, V3.smul, V3.zero, h0, h2,
        CommRing.mul_zero, CommRing.zero_mul, CommRing.add_zero]
  have hh := hli a 0 c hcomb
  exact ⟨hh.1, hh.2.2⟩

theorem lin2_12 {b0 b1 b2 : V3 K} (h1 : b1.x2 = 0) (h2 : b2.x2 = 0)
    (hli : LinIndep3 b0 b1 b2) : V2.LinIndep2 (proj2 b1) (proj2 b2) := by
  intro a c hrel
  have hrel0 := congrArg V2.x0 hrel
  have hrel1 := congrArg V2.x1 hrel
  simp only [V2.add, V2.smul, V2.zero, proj2] at hrel0 hrel1
  have hcomb : Comb3 b0 b1 b2 0 a c = zero := by
    apply V3.ext
    · simp only [Comb3, V3.add, V3.smul, V3.zero, CommRing.zero_mul,
        CommRing.add_zero, CommRing.zero_add]
      exact hrel0
    · simp only [Comb3, V3.add, V3.smul, V3.zero, CommRing.zero_mul,
        CommRing.add_zero, CommRing.zero_add]
      exact hrel1
    · simp only [Comb3, V3.add, V3.smul, V3.zero, h1, h2,
        CommRing.mul_zero, CommRing.zero_mul, CommRing.add_zero]
  have hh := hli 0 a c hcomb
  exact ⟨hh.2.1, hh.2.2⟩
theorem no_mult_basis_A0 (h2 : (1:K) + (1:K) ≠ 0) : ¬ HasMultBasis3 (K := K) A0mul := by
  intro h
  rcases h with ⟨b0, b1, b2, hdet, hspan, hli, h00, h01, h02, h10, h11, h12,
    h20, h21, h22⟩
  by_cases hb0 : b0.x2 = 0
  · by_cases hb1 : b1.x2 = 0
    · by_cases hb2 : b2.x2 = 0
      · exact hdet (det3_zero_x2 b0 b1 b2 hb0 hb1 hb2)
      · -- pair b0, b1 in P
        have hli2 := lin2_01 hb0 hb1 hli
        have hn2 : b2.x2 ≠ 0 := hb2
        have w00 := WmulLine_of_proj_line (p := b0) (q := b1) (x := A0mul b0 b0)
          (line2_of_ml3 hn2 (A0mul_x2_zero b0 b0) h00)
        rw [proj2_A0mul b0 b0 hb0 hb0] at w00
        have w01 := WmulLine_of_proj_line (p := b0) (q := b1) (x := A0mul b0 b1)
          (line2_of_ml3 hn2 (A0mul_x2_zero b0 b1) h01)
        rw [proj2_A0mul b0 b1 hb0 hb1] at w01
        have w10 := WmulLine_of_proj_line (p := b0) (q := b1) (x := A0mul b1 b0)
          (line2_of_ml3 hn2 (A0mul_x2_zero b1 b0) h10)
        rw [proj2_A0mul b1 b0 hb1 hb0] at w10
        have w11 := WmulLine_of_proj_line (p := b0) (q := b1) (x := A0mul b1 b1)
          (line2_of_ml3 hn2 (A0mul_x2_zero b1 b1) h11)
        rw [proj2_A0mul b1 b1 hb1 hb1] at w11
        exact no_mult_basis_Wmul h2 (proj2 b0) (proj2 b1) ⟨hli2, w00, w01, w10, w11⟩
    · by_cases hb2 : b2.x2 = 0
      · -- pair b0, b2 in P
        have hli2 := lin2_02 hb0 hb2 hli
        have hn1 : b1.x2 ≠ 0 := hb1
        have arr : ∀ x, ML3 b0 b1 b2 x →
            (∃ c, x = smul c b0) ∨ (∃ c, x = smul c b2) ∨ (∃ c, x = smul c b1) := by
          intro x hx
          rcases hx with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)
        have w00 := WmulLine_of_proj_line (p := b0) (q := b2) (x := A0mul b0 b0)
          (line2_of_ml3 hn1 (A0mul_x2_zero b0 b0) (arr _ h00))
        rw [proj2_A0mul b0 b0 hb0 hb0] at w00
        have w02 := WmulLine_of_proj_line (p := b0) (q := b2) (x := A0mul b0 b2)
          (line2_of_ml3 hn1 (A0mul_x2_zero b0 b2) (arr _ h02))
        rw [proj2_A0mul b0 b2 hb0 hb2] at w02
        have w20 := WmulLine_of_proj_line (p := b0) (q := b2) (x := A0mul b2 b0)
          (line2_of_ml3 hn1 (A0mul_x2_zero b2 b0) (arr _ h20))
        rw [proj2_A0mul b2 b0 hb2 hb0] at w20
        have w22 := WmulLine_of_proj_line (p := b0) (q := b2) (x := A0mul b2 b2)
          (line2_of_ml3 hn1 (A0mul_x2_zero b2 b2) (arr _ h22))
        rw [proj2_A0mul b2 b2 hb2 hb2] at w22
        exact no_mult_basis_Wmul h2 (proj2 b0) (proj2 b2) ⟨hli2, w00, w02, w20, w22⟩
      · -- only b0 in P
        have L : ∀ x : V3 K, x.x2 = 0 → ML3 b0 b1 b2 x → Line3 b0 x :=
          fun x hx2 hx => ml3_line_b0 hb1 hb2 hx2 hx
        exact line_all_products hspan
          (L _ (A0mul_x2_zero b0 b0) h00) (L _ (A0mul_x2_zero b0 b1) h01)
          (L _ (A0mul_x2_zero b0 b2) h02) (L _ (A0mul_x2_zero b1 b0) h10)
          (L _ (A0mul_x2_zero b1 b1) h11) (L _ (A0mul_x2_zero b1 b2) h12)
          (L _ (A0mul_x2_zero b2 b0) h20) (L _ (A0mul_x2_zero b2 b1) h21)
          (L _ (A0mul_x2_zero b2 b2) h22)
  · by_cases hb1 : b1.x2 = 0
    · by_cases hb2 : b2.x2 = 0
      · -- pair b1, b2 in P
        have hli2 := lin2_12 hb1 hb2 hli
        have hn0 : b0.x2 ≠ 0 := hb0
        have arr : ∀ x, ML3 b0 b1 b2 x →
            (∃ c, x = smul c b1) ∨ (∃ c, x = smul c b2) ∨ (∃ c, x = smul c b0) := by
          intro x hx
          rcases hx with h | h | h
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        have w11 := WmulLine_of_proj_line (p := b1) (q := b2) (x := A0mul b1 b1)
          (line2_of_ml3 hn0 (A0mul_x2_zero b1 b1) (arr _ h11))
        rw [proj2_A0mul b1 b1 hb1 hb1] at w11
        have w12 := WmulLine_of_proj_line (p := b1) (q := b2) (x := A0mul b1 b2)
          (line2_of_ml3 hn0 (A0mul_x2_zero b1 b2) (arr _ h12))
        rw [proj2_A0mul b1 b2 hb1 hb2] at w12
        have w21 := WmulLine_of_proj_line (p := b1) (q := b2) (x := A0mul b2 b1)
          (line2_of_ml3 hn0 (A0mul_x2_zero b2 b1) (arr _ h21))
        rw [proj2_A0mul b2 b1 hb2 hb1] at w21
        have w22 := WmulLine_of_proj_line (p := b1) (q := b2) (x := A0mul b2 b2)
          (line2_of_ml3 hn0 (A0mul_x2_zero b2 b2) (arr _ h22))
        rw [proj2_A0mul b2 b2 hb2 hb2] at w22
        exact no_mult_basis_Wmul h2 (proj2 b1) (proj2 b2) ⟨hli2, w11, w12, w21, w22⟩
      · -- only b1 in P
        have L : ∀ x : V3 K, x.x2 = 0 → ML3 b0 b1 b2 x → Line3 b1 x :=
          fun x hx2 hx => ml3_line_b1 hb0 hb2 hx2 hx
        exact line_all_products hspan
          (L _ (A0mul_x2_zero b0 b0) h00) (L _ (A0mul_x2_zero b0 b1) h01)
          (L _ (A0mul_x2_zero b0 b2) h02) (L _ (A0mul_x2_zero b1 b0) h10)
          (L _ (A0mul_x2_zero b1 b1) h11) (L _ (A0mul_x2_zero b1 b2) h12)
          (L _ (A0mul_x2_zero b2 b0) h20) (L _ (A0mul_x2_zero b2 b1) h21)
          (L _ (A0mul_x2_zero b2 b2) h22)
    · by_cases hb2 : b2.x2 = 0
      · -- only b2 in P
        have L : ∀ x : V3 K, x.x2 = 0 → ML3 b0 b1 b2 x → Line3 b2 x :=
          fun x hx2 hx => ml3_line_b2 hb0 hb1 hx2 hx
        exact line_all_products hspan
          (L _ (A0mul_x2_zero b0 b0) h00) (L _ (A0mul_x2_zero b0 b1) h01)
          (L _ (A0mul_x2_zero b0 b2) h02) (L _ (A0mul_x2_zero b1 b0) h10)
          (L _ (A0mul_x2_zero b1 b1) h11) (L _ (A0mul_x2_zero b1 b2) h12)
          (L _ (A0mul_x2_zero b2 b0) h20) (L _ (A0mul_x2_zero b2 b1) h21)
          (L _ (A0mul_x2_zero b2 b2) h22)
      · -- none in P
        let v : V3 K := V3.e0v
        have L : ∀ x : V3 K, x.x2 = 0 → ML3 b0 b1 b2 x → Line3 v x := by
          intro x hx2 hx
          have hz := ml3_zero_of_all_nz hb0 hb1 hb2 hx2 hx
          rw [hz]
          exact Line3_zero v
        exact line_all_products hspan
          (L _ (A0mul_x2_zero b0 b0) h00) (L _ (A0mul_x2_zero b0 b1) h01)
          (L _ (A0mul_x2_zero b0 b2) h02) (L _ (A0mul_x2_zero b1 b0) h10)
          (L _ (A0mul_x2_zero b1 b1) h11) (L _ (A0mul_x2_zero b1 b2) h12)
          (L _ (A0mul_x2_zero b2 b0) h20) (L _ (A0mul_x2_zero b2 b1) h21)
          (L _ (A0mul_x2_zero b2 b2) h22)

namespace Part2
variable {K : Type} [CommField K]

def ncast : Nat -> K
  | 0 => 0
  | n+1 => ncast n + 1

theorem ncast_zero : ncast (K := K) 0 = 0 := rfl
theorem ncast_succ (n : Nat) : ncast (K := K) (n+1) = ncast n + 1 := rfl
theorem ncast_one : ncast (K := K) 1 = 1 := by
  show (0:K) + 1 = 1; rw [CommRing.zero_add]
theorem ncast_add (m n : Nat) : ncast (K := K) (m+n) = ncast m + ncast n := by
  induction m with
  | zero => simp only [Nat.zero_add, ncast_zero, CommRing.zero_add]
  | succ m ih =>
    rw [Nat.succ_add, ncast_succ, ih, ncast_succ]
    cr_ring

def sAdd (f g : Nat -> K) : Nat -> K := fun i => f i + g i
def sSmul (c : K) (f : Nat -> K) : Nat -> K := fun i => c * f i
def sSeq (f g : Nat -> K) : Prop := ∀ i, f i = g i

theorem seq_ext {f g : Nat -> K} (h : sSeq f g) : f = g := funext h
theorem sSmul_smul (c d : K) (f : Nat -> K) :
    sSmul c (sSmul d f) = sSmul (c * d) f := by
  apply seq_ext; intro i
  simp only [sSmul, CommRing.mul_assoc]
theorem sSmul_add (c : K) (f g : Nat -> K) :
    sSmul c (sAdd f g) = sAdd (sSmul c f) (sSmul c g) := by
  apply seq_ext; intro i
  simp only [sSmul, sAdd, CommRing.mul_add]
theorem sSmul_add_scalars (c d : K) (f : Nat -> K) :
    sAdd (sSmul c f) (sSmul d f) = sSmul (c + d) f := by
  apply seq_ext; intro i
  simp only [sSmul, sAdd, CommRing.add_mul]
theorem sSmul_one (f : Nat -> K) : sSmul (1 : K) f = f := by
  apply seq_ext; intro i; simp only [sSmul, CommRing.one_mul]

def uvec (k : Nat) : Nat -> K := fun i => if i = k then (1:K) else 0

def Dt (t : K) (f : Nat -> K) : Nat -> K :=
  fun i => (1 + ncast i * t) * f i

theorem Dt_sAdd (t : K) (f g : Nat -> K) :
    Dt t (sAdd f g) = sAdd (Dt t f) (Dt t g) := by
  apply seq_ext; intro i
  simp only [Dt, sAdd]
  rw [CommRing.mul_add]

theorem Dt_sSmul (t : K) (c : K) (f : Nat -> K) :
    Dt t (sSmul c f) = sSmul c (Dt t f) := by
  apply seq_ext; intro i
  simp only [Dt, sSmul]
  cr_ring

theorem Dt_uvec (t : K) (k : Nat) :
    Dt t (uvec (K := K) k) = sSmul (1 + ncast (K := K) k * t) (uvec k) := by
  apply seq_ext; intro i
  by_cases h : i = k
  · subst i
    simp only [Dt, sSmul, uvec, ite_true, CommRing.mul_one]
  · have hu : uvec (K := K) k i = 0 := by simp only [uvec, h, ite_false]
    simp only [Dt, sSmul]
    rw [hu, CommRing.mul_zero, CommRing.mul_zero]

def cseq (t : K) : Nat -> K
  | 0 => 1
  | r+1 => cseq t r * CommField.inv (ncast (K := K) (r+1) * t)

def fvec (a : Nat) (t : K) : Nat -> (Nat -> K)
  | 0 => uvec a
  | j+1 => sAdd (fvec a t j) (sSmul (cseq t (j+1)) (uvec (a + (j+1))))

theorem cseq_step (t : K) (hchar : ∀ n : Nat, 0 < n → ncast (K := K) n ≠ 0)
    (ht : t ≠ 0) (j : Nat) :
    cseq t (j+1) * (ncast (K := K) (j+1) * t) = cseq t j := by
  show cseq t j * CommField.inv (ncast (K := K) (j+1) * t) *
      (ncast (K := K) (j+1) * t) = cseq t j
  have hn : ncast (K := K) (j+1) ≠ 0 := hchar (j+1) (Nat.succ_pos j)
  have hnt : ncast (K := K) (j+1) * t ≠ 0 := CRF.mul_ne_zero hn ht
  have hinv : CommField.inv (ncast (K := K) (j+1) * t) *
      (ncast (K := K) (j+1) * t) = 1 := CRF.inv_mul_cancel hnt
  rw [CommRing.mul_assoc, hinv, CommRing.mul_one]

theorem Dt_fvec_zero (t : K) (a : Nat) :
    Dt t (fvec a t 0) = sSmul (1 + ncast (K := K) a * t) (fvec a t 0) := by
  show Dt t (uvec a) = sSmul (1 + ncast (K := K) a * t) (uvec a)
  exact Dt_uvec t a

theorem Dt_fvec_succ (t : K) (hchar : ∀ n : Nat, 0 < n → ncast (K := K) n ≠ 0)
    (ht : t ≠ 0) (a j : Nat) :
    Dt t (fvec a t (j+1))
      = sAdd (sSmul (1 + ncast (K := K) a * t) (fvec a t (j+1))) (fvec (a+1) t j) := by
  induction j generalizing a with
  | zero =>
    have hf : fvec a t 1 =
        sAdd (uvec a) (sSmul (cseq t 1) (uvec (a+1))) := rfl
    have hc1 : cseq t 1 * t = 1 := by
      have hh := cseq_step t hchar ht 0
      change cseq t 1 * (ncast (K := K) 1 * t) = 1 at hh
      rw [ncast_one, CommRing.one_mul] at hh
      exact hh
    have hcoef : cseq t 1 * (1 + ncast (K := K) (a+1) * t)
        = (1 + ncast (K := K) a * t) * cseq t 1 + 1 := by
      rw [ncast_succ]
      have hinner : 1 + (ncast (K := K) a + 1) * t
          = (1 + ncast (K := K) a * t) + t := by cr_ring
      rw [hinner, CommRing.mul_add, hc1,
        CommRing.mul_comm (cseq t 1) (1 + ncast (K := K) a * t)]
    have hf0 : fvec (a+1) t 0 = uvec (a+1) := rfl
    rw [hf, hf0, Dt_sAdd, Dt_sSmul, Dt_uvec, Dt_uvec, sSmul_smul, sSmul_add, sSmul_smul]
    apply seq_ext; intro i
    simp only [sAdd, sSmul]
    rw [hcoef, CommRing.add_mul, CommRing.one_mul]
    cr_ring
  | succ j ih =>
    have hfa : fvec a t (j+1+1) =
        sAdd (fvec a t (j+1)) (sSmul (cseq t (j+2)) (uvec (a + (j+2)))) := rfl
    have hfb : fvec (a+1) t (j+1) =
        sAdd (fvec (a+1) t j) (sSmul (cseq t (j+1)) (uvec (a + (j+2)))) := by
      have hidx : (a+1) + (j+1) = a + (j+2) := by omega
      show sAdd (fvec (a+1) t j) (sSmul (cseq t (j+1)) (uvec ((a+1) + (j+1)))) = _
      rw [hidx]
    have hcoef : cseq t (j+2) * (1 + ncast (K := K) (a + (j+2)) * t)
        = (1 + ncast (K := K) a * t) * cseq t (j+2) + cseq t (j+1) := by
      have hidx_ncast : ncast (K := K) (a + (j+2)) =
          ncast (K := K) a + ncast (K := K) (j+2) := ncast_add a (j+2)
      have hstep2 : cseq t (j+2) * (ncast (K := K) (j+2) * t) = cseq t (j+1) :=
        cseq_step t hchar ht (j+1)
      rw [hidx_ncast]
      have hinner : 1 + (ncast (K := K) a + ncast (K := K) (j+2)) * t
          = (1 + ncast (K := K) a * t) + ncast (K := K) (j+2) * t := by cr_ring
      rw [hinner, CommRing.mul_add, hstep2,
        CommRing.mul_comm (1 + ncast (K := K) a * t) (cseq t (j+2))]
    rw [hfa, Dt_sAdd, Dt_sSmul, Dt_uvec, ih a, hfb]
    rw [sSmul_add, sSmul_smul, sSmul_smul]
    apply seq_ext; intro i
    simp only [sAdd, sSmul]
    rw [hcoef, CommRing.add_mul]
    cr_ring

theorem n3_j1_formula (t : K) (hchar : ∀ n : Nat, 0 < n → ncast (K := K) n ≠ 0)
    (ht : t ≠ 0) :
    Dt t (fvec 0 t 1)
      = sAdd (sSmul (1 + ncast (K := K) 0 * t) (fvec 0 t 1)) (fvec 1 t 0) :=
  Dt_fvec_succ t hchar ht 0 0

theorem n4_j2_formula (t : K) (hchar : ∀ n : Nat, 0 < n → ncast (K := K) n ≠ 0)
    (ht : t ≠ 0) :
    Dt t (fvec 0 t 2)
      = sAdd (sSmul (1 + ncast (K := K) 0 * t) (fvec 0 t 2)) (fvec 1 t 1) :=
  Dt_fvec_succ t hchar ht 0 1

end Part2


section AuditExamples
example (K : Type) [CommRing K] (t : K) :
    V3.det3 (V3.Pmat t (V3.e0v (K := K))) (V3.Pmat t (V3.e1v (K := K)))
      (V3.Pmat t (V3.e2v (K := K))) = t * t * t * t * t * t :=
  V3.det_P t

example (K : Type) [CommRing K] (t : K) (u v : V3 K) :
    V3.Pmat t (V3.Atmul t u v) = V3.C0mul (V3.Pmat t u) (V3.Pmat t v) :=
  V3.P_mul_At t u v

example (K : Type) [CommField K] (h2 : (1 : K) + (1 : K) ≠ 0) :
    ¬ Part1.HasMultBasis3 (K := K) V3.A0mul :=
  Part1.no_mult_basis_A0 h2

example (K : Type) [CommField K] (t : K)
    (hchar : ∀ n : Nat, 0 < n → Part2.ncast (K := K) n ≠ 0) (ht : t ≠ 0) :
    Part2.Dt t (Part2.fvec 1 t 0)
      = Part2.sSmul (1 + Part2.ncast (K := K) 1 * t) (Part2.fvec 1 t 0) :=
  Part2.Dt_fvec_zero t 1
end AuditExamples

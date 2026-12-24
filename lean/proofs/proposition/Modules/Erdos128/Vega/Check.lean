/-!
# The certificate checker

A linear form in the thirteen class masses `v 0, …, v 12` and a quadratic form in these masses and
in the six undecided edge masses are packed into one integer: the coefficient of `v i` is the digit
number `rul i` in base `X = 2 ^ 96`, the coefficient of `v i * v j` is the digit `rul i + rul j`, and
the coefficient of `e t` is the digit `epos t`.  As `rul` is a Golomb ruler, a product of two packed
linear forms is the packed product.

The checker keeps two tables.  Entry `k` of the table `T` (`n` entries of `107` digits) is the packed
form `2048 * (v 0 + ⋯ + v 12) - F` of a linear form `F` which is nonnegative at the current node.
Entry `k` of the table `R` (`m` entries of `213` digits) is `2 ^ 42 * (sum of all monomials) - Q` for
a quadratic form `Q` which is nonnegative at the current node.

A certificate is a list of numbers, the nodes of a tree of case distinctions in depth-first order.
The last two bits of a number are the kind of the node:
* `0`, split: a linear form is nonnegative (first child) or nonpositive (second child);
* `1`, rule: adds the quadratic form given by an affine half;
* `2`, rotation: adds the rotation inequality;
* `3`, leaf: minus a nonnegative combination of products and quadratic forms is, up to nonnegative
  coefficients, a sum of squares.  The squares are computed here, by elimination.

This file has only definitions; they use the operations on `Nat` which the kernel evaluates fast.
The soundness of the checker is proved in `Erdos128.Vega.Sound`.
-/

namespace Erdos128.Vega

/-- The nodes which are still to be refuted, with their tables. -/
inductive Stk where
  | nil
  | cons (T n R m : Nat) (s : Stk)

namespace Chk

/-! ### Constants -/

/-- `∑ p < 213, X ^ p` -/
def allR : Nat := Nat.div (Nat.sub (Nat.pow 2 20448) 1) (Nat.sub (Nat.pow 2 96) 1)
/-- the sign bits of all digits -/
def hi : Nat := Nat.mul allR (Nat.pow 2 95)
/-- the lowest `46` bits of all digits -/
def low : Nat := Nat.mul allR (Nat.sub (Nat.pow 2 46) 1)
def mskT : Nat := Nat.sub (Nat.pow 2 10272) 1
def mskR : Nat := Nat.sub (Nat.pow 2 20448) 1

/-- the field of `w` bits of `c` which starts at the bit `s` -/
def fld (c s w : Nat) : Nat := Nat.mod (Nat.shiftRight c s) (Nat.pow 2 w)

/-- Spreads thirteen fields of `w` bits to the digits `rul i`. -/
def expand (w c : Nat) : Nat :=
  let f := fun i r => Nat.shiftLeft (Nat.mod (Nat.shiftRight c (Nat.mul w i)) (Nat.pow 2 w)) r
  Nat.add (f 0 0) (Nat.add (f 1 192) (Nat.add (f 2 480) (Nat.add (f 3 2400) (Nat.add (f 4 3552)
    (Nat.add (f 5 4128) (Nat.add (f 6 5664) (Nat.add (f 7 6720) (Nat.add (f 8 8160)
    (Nat.add (f 9 8544) (Nat.add (f 10 9408) (Nat.add (f 11 9504) (f 12 10176))))))))))))

/-- the packed form `v 0 + ⋯ + v 12` -/
def one : Nat := expand 1 8191

/-! ### The class masses -/

/-- the packed class masses -/
def w0 : Int := Int.ofNat 1
def w1 : Int := Int.ofNat (Nat.pow 2 192)
def w2 : Int := Int.ofNat (Nat.pow 2 480)
def w3 : Int := Int.ofNat (Nat.pow 2 2400)
def w4 : Int := Int.ofNat (Nat.pow 2 3552)
def w5 : Int := Int.subNatNat (Nat.add 1 (Nat.add (Nat.pow 2 192) (Nat.pow 2 480)))
  (Nat.add (Nat.pow 2 2400) (Nat.pow 2 3552))
def w6 : Int := Int.ofNat (Nat.pow 2 4128)
def w7 : Int := Int.ofNat (Nat.pow 2 5664)
def w8 : Int := Int.ofNat (Nat.pow 2 6720)
def w9 : Int := Int.ofNat (Nat.pow 2 8160)
def w10 : Int := Int.ofNat (Nat.pow 2 8544)
def w11 : Int := Int.ofNat (Nat.pow 2 9408)
def w12 : Int := Int.ofNat (Nat.pow 2 9504)
def w13 : Int := Int.ofNat (Nat.pow 2 10176)
/-- the packed total mass -/
def tot : Int := Int.add (Int.ofNat one) w5
/-- the square of the total mass -/
def sq : Int := Int.mul tot tot

/-- the entry `k` of a list -/
noncomputable def nth (l : List Int) : Nat → Int :=
  List.rec (motive := fun _ => Nat → Int) (fun _ => Int.ofNat 0)
    (fun a _ ih k => Nat.rec (motive := fun _ => Int) a (fun k _ => ih k) k) l

/-- the packed mass of the class `k` -/
noncomputable def wt (k : Nat) : Int :=
  nth [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13] k

/-! ### Signs of the digits -/

noncomputable def nonneg (N : Int) : Bool :=
  Int.rec (motive := fun _ => Bool) (fun n => Nat.beq (Nat.land n hi) 0) (fun _ => false) N

/-- all digits of `N` have absolute value at most `2 ^ k` -/
noncomputable def small (k : Nat) (N : Int) : Bool :=
  and (nonneg (Int.add (Int.ofNat (Nat.mul (Nat.pow 2 k) allR)) N))
    (nonneg (Int.sub (Int.ofNat (Nat.mul (Nat.pow 2 k) allR)) N))

/-! ### Tables -/

noncomputable def entry (T k : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul 10272 k)) mskT
noncomputable def entryR (R k : Nat) : Nat := Nat.land (Nat.shiftRight R (Nat.mul 20448 k)) mskR
/-- the `k`-th linear form -/
noncomputable def form (T k : Nat) : Int := Int.subNatNat (Nat.mul 2048 one) (entry T k)
/-- the `k`-th quadratic form -/
noncomputable def formR (R k : Nat) : Int := Int.subNatNat (Nat.mul (Nat.pow 2 42) allR) (entryR R k)
def push (T n E : Nat) : Nat := Nat.add T (Nat.shiftLeft E (Nat.mul 10272 n))
/-- appends the quadratic form `N / 2 ^ 50`, rounded up -/
def pushR (R m : Nat) (N : Int) : Nat :=
  Nat.add R (Nat.shiftLeft (Nat.land (Nat.shiftRight (Int.toNat (Int.sub
    (Int.ofNat (Nat.mul (Nat.pow 2 92) allR)) N)) 50) low) (Nat.mul 20448 m))

/-! ### Nonnegative combinations -/

/-- `∑ y * form T j` for the `n` items `(j, y)` of `c`, which have `7` and `w` bits -/
noncomputable def comb (T w n c : Nat) : Int :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Int)
    (fun _ P Y => Int.subNatNat (Nat.mul Y (Nat.mul 2048 one)) P)
    (fun _ ih c P Y => ih (Nat.shiftRight c (Nat.add 7 w))
      (Nat.add P (Nat.mul (Nat.mod (Nat.shiftRight c 7) (Nat.pow 2 w)) (entry T (Nat.mod c 128))))
      (Nat.add Y (Nat.mod (Nat.shiftRight c 7) (Nat.pow 2 w)))) n c 0 0

/-- `∑ form T i * comb T w …` for `n` groups `i` (`7` bits), number of items (`5` bits), items -/
noncomputable def groups (T w n c : Nat) : Int :=
  Nat.rec (motive := fun _ => Nat → Int → Int) (fun _ a => a)
    (fun _ ih c a => ih (Nat.shiftRight c (Nat.add 12 (Nat.mul (Nat.add 7 w) (fld c 7 5))))
      (Int.add a (Int.mul (form T (Nat.mod c 128))
        (comb T w (fld c 7 5) (Nat.shiftRight c 12))))) n c (Int.ofNat 0)

/-- `∑ y * formR R k` for the `n` items `(k, y)` of `c`, which have `7` and `w` bits -/
noncomputable def rows (R w n c : Nat) : Int :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Int)
    (fun _ P Y => Int.subNatNat (Nat.mul Y (Nat.mul (Nat.pow 2 42) allR)) P)
    (fun _ ih c P Y => ih (Nat.shiftRight c (Nat.add 7 w))
      (Nat.add P (Nat.mul (Nat.mod (Nat.shiftRight c 7) (Nat.pow 2 w)) (entryR R (Nat.mod c 128))))
      (Nat.add Y (Nat.mod (Nat.shiftRight c 7) (Nat.pow 2 w)))) n c 0 0

/-! ### Sums of squares -/

/-- the packed form of the masses `v j` with digits above the bit `r`, where `r` is a digit -/
def tl (r : Nat) : Nat := Nat.shiftLeft (Nat.shiftRight one (Nat.add r 96)) (Nat.add r 96)

/-- a linear form with coefficients less than `2 ^ 26`: the digits of `G`, with offset `2 ^ 26` -/
def lform (G : Nat) : Int :=
  Int.subNatNat (Nat.land G (Nat.mul (Nat.sub (Nat.pow 2 27) 1) one)) (Nat.mul (Nat.pow 2 26) one)

/-- the factor `u` of the square: the pivot, with digit `r + r`, without its last `40` bits -/
def piv (r A : Nat) : Nat :=
  fld (Nat.sub (fld A (Nat.add r r) 96) (Nat.pow 2 78)) 40 38

/-- the digits of the linear form: `2 ^ 20` at `r`, and the quotients of the digits of the row by
`2 ^ 21 * u` above, rounded down; `q = 2 ^ 58 / u` -/
def quo (r A q : Nat) : Nat :=
  Nat.sub (Nat.add (Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.shiftRight A (Nat.add r 40))
      (Nat.mul (tl r) (Nat.sub (Nat.pow 2 56) 1))) q) 39) (Nat.mul (tl r) (Nat.sub (Nat.pow 2 57) 1)))
    (Nat.add (Nat.mul (Nat.pow 2 26) one) (Nat.shiftLeft (Nat.pow 2 20) r)))
    (Nat.mul (tl r) (Nat.succ (Nat.shiftRight (Nat.succ q) 1)))

/-- `N` minus a square which eliminates the mass with the digit `r` -/
def elim (r : Nat) (N : Int) : Int :=
  (fun A => (fun u => Int.sub N (Int.mul (Int.ofNat u)
    ((fun f => Int.mul f f) (lform (quo r A (Nat.div (Nat.pow 2 58) u)))))) (piv r A))
    (Int.toNat (Int.add N (Int.ofNat (Nat.mul (Nat.pow 2 78) allR))))

/-- the last form of the elimination of the masses with the digits `rs` -/
noncomputable def elims (rs : List Nat) (N : Int) : Int :=
  List.rec (motive := fun _ => Int → Int) (fun N => N)
    (fun r _ ih N => Int.rec (motive := fun _ => Int) (fun a => ih (elim r (Int.ofNat a)))
      (fun a => ih (elim r (Int.negSucc a))) N) rs N

/-- A leaf has the fields width of the multipliers, number of quadratic forms, number of groups
(`5` bits each), quadratic forms, groups of products. -/
noncomputable def leafOK (T R c : Nat) : Bool :=
  and (Nat.ble (fld c 0 5) 30) (nonneg (elims [0, 192, 480, 2400, 3552, 4128, 5664, 6720, 8160, 8544,
    9408, 9504, 10176] (Int.mul (Int.ofNat (Nat.pow 2 (Nat.sub 30 (fld c 0 5)))) (Int.neg (Int.add sq
      (Int.add (rows R (fld c 0 5) (fld c 5 5) (Nat.shiftRight c 15))
        (Int.mul (Int.ofNat (Nat.pow 2 22)) (groups T (fld c 0 5) (fld c 10 5) (Nat.shiftRight c
          (Nat.add 15 (Nat.mul (Nat.add 7 (fld c 0 5)) (fld c 5 5)))))))))))) 

/-! ### Affine halves -/

/-- `(d + 1) * N` is at least `256` times a nonnegative combination of the forms in `T`; the code `c`
has the fields number of items (`4` bits), width `w` (`5` bits), `d` (`w` bits), items -/
noncomputable def ge0 (T : Nat) (N : Int) (c : Nat) : Bool :=
  nonneg (Int.sub (Int.mul (Int.ofNat (Nat.succ (fld c 9 (fld c 4 5)))) N)
    (Int.mul (Int.ofNat 256) (comb T (fld c 4 5) (Nat.mod c 16) (Nat.shiftRight c (Nat.add 9 (fld c 4 5))))))

/-- the code after a code for `ge0` -/
def next (c : Nat) : Nat :=
  Nat.shiftRight c (Nat.add (Nat.add 9 (fld c 4 5)) (Nat.mul (Nat.add 7 (fld c 4 5)) (Nat.mod c 16)))

/-- the fraction of the class `k`, times `2 ^ 17`: `20` bits of `P` -/
def th (P k : Nat) : Nat := fld P (Nat.mul 20 k) 20

/-- all fractions are at most `1` -/
noncomputable def thOK (P : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun k ih => and (Nat.ble (th P k) (Nat.pow 2 17)) ih) 14

/-- the fractions which are equal to `1`: fourteen bits of `c` -/
noncomputable def full (c : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun k ih => Nat.add ih (Nat.shiftLeft (fld c k 1) (Nat.add (Nat.mul 20 k) 17))) 14

/-- adds `n` fractions of `b` bits, each with the class (`4` bits) in front -/
noncomputable def fracs (b n c P : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ P => P)
    (fun _ ih c P => ih (Nat.shiftRight c (Nat.add 4 b))
      (Nat.add P (Nat.shiftLeft (fld c 4 b) (Nat.add (Nat.mul 20 (Nat.mod c 16)) (Nat.sub 17 b)))))
    n c P

/-- `a` for the class `l`, and `b` for the other classes -/
noncomputable def sel (l k a b : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) b a (Nat.beq k l)

/-- The mass taken from the class `k`, times `2 ^ 17`: `M` for the class `l`, and a multiple of the mass
`W` for the other classes. -/
noncomputable def cls (l P : Nat) (M : Int) (k : Nat) (W : Int) : Int :=
  Bool.rec (motive := fun _ => Int) (Int.mul (Int.ofNat (th P k)) W) M (Nat.beq k l)

/-- the packed edge mass of the pair `t`: `p * p' * e t`, or
`M * M' + a * a' * (e t - W * W')`, where `a * W ≤ M ≤ p * W` and `a' * W' ≤ M' ≤ p' * W'` -/
noncomputable def pair (md t pos p p' a a' : Nat) (W W' M M' : Int) : Int :=
  Bool.rec (motive := fun _ => Int) (Int.ofNat (Nat.shiftLeft (Nat.mul p p') pos))
    (Int.add (Int.mul M M') (Int.mul (Int.ofNat (Nat.mul a a'))
      (Int.sub (Int.ofNat (Nat.pow 2 pos)) (Int.mul W W'))))
    (Nat.beq (Nat.mod (Nat.shiftRight md t) 2) 1)

/-- the edge mass between the classes for the known pairs -/
def kn (M0 M1 M2 M3 M4 M5 M6 M7 M8 M9 M10 M11 M12 M13 : Int) : Int :=
  Int.add (Int.mul M0 (Int.add M4 (Int.add M6 M9)))
  (Int.add (Int.mul M1 (Int.add M5 (Int.add M7 M10)))
  (Int.add (Int.mul M2 (Int.add M3 (Int.add M8 M11)))
  (Int.add (Int.mul M3 (Int.add M6 M9))
  (Int.add (Int.mul M4 (Int.add M7 M10))
  (Int.add (Int.mul M5 (Int.add M8 M11))
  (Int.add (Int.mul M6 (Int.add M10 (Int.add M11 M12)))
  (Int.add (Int.mul M7 (Int.add M9 (Int.add M11 M12)))
  (Int.add (Int.mul M8 (Int.add M9 (Int.add M10 M12)))
    (Int.mul M13 (Int.add M9 (Int.add M10 (Int.add M11 M12))))))))))))

def sum14 (M0 M1 M2 M3 M4 M5 M6 M7 M8 M9 M10 M11 M12 M13 : Int) : Int :=
  Int.add M0 (Int.add M1 (Int.add M2 (Int.add M3 (Int.add M4 (Int.add M5 (Int.add M6 (Int.add M7
    (Int.add M8 (Int.add M9 (Int.add M10 (Int.add M11 (Int.add M12 M13))))))))))))

/-- `25 * (edge mass) - 2 * (mass) ^ 2`, times `2 ^ 34` -/
noncomputable def halfRow (md p0 p1 p2 p3 p4 p5 a0 a1 a2 a3 a4 a5 : Nat)
    (M0 M1 M2 M3 M4 M5 M6 M7 M8 M9 M10 M11 M12 M13 : Int) : Int :=
  Int.sub (Int.mul (Int.ofNat 25)
    (Int.add (kn M0 M1 M2 M3 M4 M5 M6 M7 M8 M9 M10 M11 M12 M13)
      (Int.add (pair md 0 96 p0 p1 a0 a1 w0 w1 M0 M1)
      (Int.add (pair md 1 288 p1 p2 a1 a2 w1 w2 M1 M2)
      (Int.add (pair md 2 576 p2 p0 a2 a0 w2 w0 M2 M0)
      (Int.add (pair md 3 768 p3 p4 a3 a4 w3 w4 M3 M4)
      (Int.add (pair md 4 864 p4 p5 a4 a5 w4 w5 M4 M5)
        (pair md 5 1056 p5 p3 a5 a3 w5 w3 M5 M3))))))))
    (Int.mul (Int.ofNat 2)
      ((fun s => Int.mul s s) (sum14 M0 M1 M2 M3 M4 M5 M6 M7 M8 M9 M10 M11 M12 M13)))

/-- The half takes the fraction `th P k / 2 ^ 17` of the class `k`, and mass `M` from the class `l`,
which is between the fractions `a` and `p`. -/
noncomputable def ruleRow (md l p a P : Nat) (M : Int) : Int :=
  halfRow md (sel l 0 p (th P 0)) (sel l 1 p (th P 1)) (sel l 2 p (th P 2)) (sel l 3 p (th P 3))
    (sel l 4 p (th P 4)) (sel l 5 p (th P 5)) (sel l 0 a (th P 0)) (sel l 1 a (th P 1))
    (sel l 2 a (th P 2)) (sel l 3 a (th P 3)) (sel l 4 a (th P 4)) (sel l 5 a (th P 5))
    (cls l P M 0 w0) (cls l P M 1 w1) (cls l P M 2 w2) (cls l P M 3 w3) (cls l P M 4 w4)
    (cls l P M 5 w5) (cls l P M 6 w6) (cls l P M 7 w7) (cls l P M 8 w8) (cls l P M 9 w9)
    (cls l P M 10 w10) (cls l P M 11 w11) (cls l P M 12 w12) (cls l P M 13 w13)

/-- the mass which completes the fractions `P` to a half, times `2 ^ 17` -/
def rest (P : Nat) : Int :=
  Int.sub (Int.mul (Int.ofNat (Nat.pow 2 16)) tot)
    (sum14 (Int.mul (Int.ofNat (th P 0)) w0) (Int.mul (Int.ofNat (th P 1)) w1)
      (Int.mul (Int.ofNat (th P 2)) w2) (Int.mul (Int.ofNat (th P 3)) w3)
      (Int.mul (Int.ofNat (th P 4)) w4) (Int.mul (Int.ofNat (th P 5)) w5)
      (Int.mul (Int.ofNat (th P 6)) w6) (Int.mul (Int.ofNat (th P 7)) w7)
      (Int.mul (Int.ofNat (th P 8)) w8) (Int.mul (Int.ofNat (th P 9)) w9)
      (Int.mul (Int.ofNat (th P 10)) w10) (Int.mul (Int.ofNat (th P 11)) w11)
      (Int.mul (Int.ofNat (th P 12)) w12) (Int.mul (Int.ofNat (th P 13)) w13))

/-- The half is valid: if `l < 14`, the class `l` completes it with the mass `M`, and `c` certifies
`a * W ≤ M ≤ p * W` for the mass `W` of this class; otherwise `c` certifies that the mass `M` which is
missing is at most `0`. -/
noncomputable def ruleOK (T l p a P : Nat) (M : Int) (c : Nat) : Bool :=
  and (thOK P) (Bool.rec (motive := fun _ => Bool)
    (ge0 T (Int.neg M) c)
    (and (Nat.beq (th P l) 0) (and (ge0 T (Int.sub M (Int.mul (Int.ofNat a) (wt l))) c)
      (ge0 T (Int.sub (Int.mul (Int.ofNat p) (wt l)) M) (next c))))
    (Nat.ble l 13))

/-- The pairs which use the second form of the edge mass: only pairs with the class `l` matter, and
these are chosen by two bits. -/
def modes (l k : Nat) : Nat :=
  fld 0xc20400610200a202001840800c2040144040 (Nat.mul 6 (Nat.add (Nat.mul 4 l) k)) 6

/-- number of bits of the fractions -/
def bits (c : Nat) : Nat := Nat.add 8 (Nat.mul 3 (fld c 4 2))

/-- all fractions of a rule except for the class `l` -/
noncomputable def fr (c b : Nat) : Nat :=
  fracs b (fld c 20 4) (Nat.shiftRight c (Nat.add 30 (Nat.add b b))) (full (Nat.shiftRight c 6))

/-- the position of the code of the excess -/
def pex (c b : Nat) : Nat :=
  Nat.add (Nat.add 30 (Nat.add b b)) (Nat.mul (Nat.add 4 b) (fld c 20 4))

/-- the certificates of a rule -/
def tail (c b : Nat) : Nat :=
  Nat.shiftRight c (Nat.add (pex c b) (Nat.mul 17 (fld c 24 4)))

/-- the mass taken from the class `l`: a half may have more than half of the mass -/
noncomputable def tak (T c b P : Nat) : Int :=
  Int.add (rest P) (comb T 10 (fld c 24 4) (Nat.shiftRight c (pex c b)))

/-! ### Rotation -/

/-- the masses of `x` and of `y` -/
def xx : Int := Int.add w6 (Int.add w7 w8)
def yy : Int := Int.add w9 (Int.add w10 w11)
def cc : Int := Int.add w12 w13
def gg : Int := Int.add (Int.mul w12 xx) (Int.mul w13 yy)
def pq : Int := Int.mul w12 w13
def dd : Int := Int.add (Int.add (Int.mul w6 w7) (Int.add (Int.mul w7 w8) (Int.mul w8 w6)))
  (Int.add (Int.mul w9 w10) (Int.add (Int.mul w10 w11) (Int.mul w11 w9)))
/-- the sum of the six undecided edge masses -/
def ee : Int := Int.ofNat (Nat.add (Nat.pow 2 96) (Nat.add (Nat.pow 2 288) (Nat.add (Nat.pow 2 576)
  (Nat.add (Nat.pow 2 768) (Nat.add (Nat.pow 2 864) (Nat.pow 2 1056))))))
def k0 : Int := Int.add (kn w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13) ee

/-- the condition `gg + pq ≤ 2 (l / 1000) (1 / 5 - l / 1000)`, times `10 ^ 6` -/
def rotCond (l : Nat) : Int :=
  Int.sub (Int.mul (Int.ofNat (Nat.mul (Nat.mul 2 l) (Nat.sub 200 l))) sq)
    (Int.mul (Int.ofNat 1000000) (Int.add gg pq))

/-- the rotation inequality, times `10 * l * 16 * 2 ^ 50` -/
def rotRow (l : Nat) : Int :=
  Int.mul (Int.ofNat (Nat.pow 2 54)) (Int.sub
    (Int.add (Int.mul (Int.ofNat (Nat.mul 10 l)) k0)
    (Int.add (Int.mul (Int.ofNat (Nat.mul 5 l)) (Int.add (Int.mul cc cc) dd))
    (Int.add (Int.mul (Int.ofNat 5000) gg)
      (Int.mul (Int.ofNat (Nat.sub 10000 (Nat.mul 10 l))) pq))))
    (Int.add (Int.mul (Int.ofNat (Nat.mul 2 l)) sq)
      (Int.mul (Int.ofNat (Nat.mul 3 l)) (Int.mul cc tot))))

/-- the header of a list of groups: number of groups and width of the multipliers (`6` bits each) -/
def num (c : Nat) : Nat := Nat.mod c 64
def wid (c : Nat) : Nat := Nat.mod (Nat.shiftRight c 6) 64

noncomputable def rotOK (T l K c : Nat) : Bool :=
  and (and (and (Nat.ble 100 l) (Nat.ble l 199)) (Nat.ble (wid c) 43))
    (and (and (Nat.ble 1 K) (Nat.ble K (Nat.pow 2 32)))
      (nonneg (Int.sub (Int.mul (Int.ofNat K) (rotCond l))
        (groups T (wid c) (num c) (Nat.shiftRight c 12)))))

/-! ### The checker -/

/-- the packed class mass `k` in base `2 ^ 12` -/
noncomputable def cw (k : Nat) : Int :=
  nth [Int.ofNat 1, Int.ofNat (Nat.pow 2 12), Int.ofNat (Nat.pow 2 24), Int.ofNat (Nat.pow 2 36),
    Int.ofNat (Nat.pow 2 48), Int.subNatNat 16781313 281543696187392, Int.ofNat (Nat.pow 2 60),
    Int.ofNat (Nat.pow 2 72), Int.ofNat (Nat.pow 2 84), Int.ofNat (Nat.pow 2 96),
    Int.ofNat (Nat.pow 2 108), Int.ofNat (Nat.pow 2 120), Int.ofNat (Nat.pow 2 132),
    Int.ofNat (Nat.pow 2 144)] k

/-- the sum of the class masses `k` with the bit `k` of `c` -/
noncomputable def cset (c : Nat) : Int :=
  Nat.rec (motive := fun _ => Int) (Int.ofNat 0)
    (fun k ih => Int.add ih (Int.mul (Int.ofNat (fld c k 1)) (cw k))) 14

/-- The code (`13` fields of `12` bits, offset `2048`, sign changed) of the form
`x * (total mass) + y * (mass of a set of classes) + z * (mass of a class)`. -/
noncomputable def code (c : Nat) : Nat :=
  Int.toNat (Int.sub (Int.mul (Int.ofNat 2048) (Int.ofNat 0x1001001001001001001001001001001001001))
    (Int.add (Int.mul (Int.subNatNat (fld c 18 12) 2048) (cset 16383))
    (Int.add (Int.mul (Int.subNatNat (fld c 30 12) 2048) (cset c))
      (Int.mul (Int.subNatNat (fld c 42 12) 2048) (cw (fld c 14 4))))))

/-- `T`: table of linear forms, `n`: its length, `R`: table of quadratic forms, `m`: its length -/
noncomputable def chk (cs : List Nat) : Stk → Bool :=
  List.rec (motive := fun _ => Stk → Bool)
    (fun s => Stk.rec (motive := fun _ => Bool) true (fun _ _ _ _ _ _ => false) s)
    (fun c _ ih s => Stk.rec (motive := fun _ => Bool) false (fun T n R m s _ =>
      Nat.rec (motive := fun _ => Bool)
        ((fun E => ih (Stk.cons (push T n E) (Nat.succ n) R m
          (Stk.cons (push T n (Nat.sub (Nat.mul 4096 one) E)) (Nat.succ n) R m s)))
          (expand 12 (code (Nat.shiftRight c 2))))
        (fun k _ => Nat.rec (motive := fun _ => Bool)
          ((fun c => (fun b => (fun l p a P => (fun M => (fun N =>
              and (and (ruleOK T l p a P M (tail c b)) (small 42 N))
                (ih (Stk.cons T n (pushR R m (Int.mul (Int.ofNat (Nat.pow 2 50)) N)) (Nat.succ m) s)))
              (ruleRow (modes l (fld c (Nat.add 28 (Nat.add b b)) 2)) l p a P M)) (tak T c b P))
            (Nat.mod c 16)
            (Nat.sub (Nat.pow 2 17) (Nat.shiftLeft (fld c 28 b) (Nat.sub 17 b)))
            (Nat.shiftLeft (fld c (Nat.add 28 b) b) (Nat.sub 17 b)) (fr c b))
            (bits c)) (Nat.shiftRight c 2))
          (fun k _ => Nat.rec (motive := fun _ => Bool)
            ((fun c => (fun N => and (and (rotOK T (fld c 0 8) (fld c 8 33) (Nat.shiftRight c 41))
                (small 69 N))
              (ih (Stk.cons T n (pushR R m (Int.mul (Int.ofNat (Nat.pow 2 23)) N)) (Nat.succ m) s)))
              (rotRow (fld c 0 8))) (Nat.shiftRight c 2))
            (fun _ _ => and (leafOK T R (Nat.shiftRight c 2)) (ih s)) k) k) (Nat.mod c 4)) s) cs

/-! ### The tables at the root -/

/-- codes (`13` fields of `12` bits, offset `2048`, sign changed) of the forms which are nonnegative
everywhere: class masses, total mass, independent sets, normalisation -/
def base : List Nat := 
  [0x800800800800800800800800800800800800700, 0x800800800800800800800800800800800700800,
   0x800800800800800800800800800800700800800, 0x800800800800800800800800800700800800800,
   0x800800800800800800800800700800800800800, 0x800800800800800800800800900900700700700,
   0x800800800800800800800700800800800800800, 0x800800800800800800700800800800800800800,
   0x800800800800800700800800800800800800800, 0x800800800800700800800800800800800800800,
   0x800800800700800800800800800800800800800, 0x800800700800800800800800800800800800800,
   0x800700800800800800800800800800800800800, 0x700800800800800800800800800800800800800,
   0x700700700700700700700700800800600600600, 0x7807807807808c07807808c0940800700840700,
   0x7807807807808c07807808c0940800840700700, 0x7807807807808c07807808c06c06c0980840840,
   0x7807807808c07807808c0780800940700700840, 0x7807807808c07807808c07806c06c0840840980,
   0x7807807808c07807808c07806c06c0980840840, 0x7807808c07807808c0780780800940700700840,
   0x7807808c07807808c0780780800940700840700, 0x7807808c07807808c0780780940800700840700,
   0x7808c07807808c0780780780940800840700700, 0x7808c07808c07807807807806c06c0840840980,
   0x7808c07808c08c07807807806c06c0980840840, 0x7808c08c0780780780780780800940700840700,
   0x7808c08c07808c0780780780940800700840700, 0x7808c08c08c0780780780780800940700700840,
   0x7808c08c08c08c0780780780800800700700700, 0x8c07807807807807807808c0940800840700700,
   0x8c07807807807807808c07806c06c0840840980, 0x8c07807807807807808c08c06c06c0980840840,
   0x8c07807807807808c0780780800940700840700, 0x8c07807807807808c07808c0940800700840700,
   0x8c07807807807808c08c0780800940700700840, 0x8c07807807807808c08c08c0800800700700700,
   0x800800800900700800900700800800800800800, 0x800800900700800900700800800800800800800,
   0x900700800800800800800800800800800800800]

/-- appends the forms with the given codes -/
noncomputable def pushes (cs : List Nat) (T n : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat) (fun T _ => T)
    (fun c _ ih T n => ih (push T n (expand 12 c)) (Nat.succ n)) cs T n

/-- the quadratic forms which are nonnegative everywhere, times `2 ^ 26` -/
def baseRows : List Int :=
  let e := fun t => Int.ofNat (Nat.pow 2 t)
  let u := fun a b t => Int.sub (Int.mul a b) (e t)
  let t := fun p a b c => Int.sub (Int.mul p p) (Int.mul (Int.ofNat 4) (Int.add (e a) (Int.add (e b) (e c))))
  let d := fun a s p q => Int.sub (Int.mul a (Int.sub (Int.mul (Int.ofNat 2) tot) (Int.mul (Int.ofNat 5) s)))
    (Int.mul (Int.ofNat 5) (Int.add (e p) (e q)))
  let a := Int.add w0 (Int.add w1 w2)
  let b := Int.add w3 (Int.add w4 w5)
  let z := fun k N => Int.mul (Int.ofNat (Nat.pow 2 k)) N
  [z 66 (u w0 w1 96), z 66 (u w1 w2 288), z 66 (u w2 w0 576),
   z 66 (u w3 w4 768), z 66 (u w4 w5 864), z 66 (u w5 w3 1056),
   z 64 (t a 96 288 576), z 64 (t b 768 864 1056),
   z 64 (d w0 (Int.add w4 (Int.add w6 w9)) 96 576), z 64 (d w1 (Int.add w5 (Int.add w7 w10)) 96 288),
   z 64 (d w2 (Int.add w3 (Int.add w8 w11)) 288 576), z 64 (d w3 (Int.add w2 (Int.add w6 w9)) 768 1056),
   z 64 (d w4 (Int.add w0 (Int.add w7 w10)) 768 864), z 64 (d w5 (Int.add w1 (Int.add w8 w11)) 864 1056),
   z 58 (Int.sub (Int.mul (Int.ofNat 99) sq) (Int.mul (Int.ofNat 500) k0)),
   z 59 (Int.sub (Int.add (Int.mul (Int.ofNat 20) k0) (Int.add (Int.mul (Int.ofNat 10) (Int.add (Int.mul cc cc) dd))
      (Int.add (Int.mul (Int.ofNat 165) gg) (Int.mul (Int.ofNat 180) pq))))
      (Int.add (Int.mul (Int.ofNat 4) sq) (Int.mul (Int.ofNat 6) (Int.mul cc tot))))]

noncomputable def pushesR (rs : List Int) (R m : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat) (fun R _ => R)
    (fun r _ ih R m => ih (pushR R m (Int.mul (Int.ofNat (Nat.pow 2 24)) r)) (Nat.succ m)) rs R m

/-- the certificate `cs` excludes the points at which the forms with codes `path` are nonnegative -/
noncomputable def run (path cs : List Nat) : Bool :=
  chk cs (Stk.cons (pushes path (pushes base 0 0) 41) (Nat.add 41 (List.length path))
    (pushesR baseRows 0 0) 16 Stk.nil)

end Chk
end Erdos128.Vega

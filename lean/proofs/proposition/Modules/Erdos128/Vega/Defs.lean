import Erdos128.Vega.Sequence
import Erdos128.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The line model of Vega graphs and the finite system satisfied by a counterexample

Every Vega graph embeds in the infinite triangle-free graph `LV`: the border vertices are the
integers `J p`, coloured by `p` modulo `3`, and `J p`, `J q` with `p < q` are adjacent when
`q ≡ p + 1 (mod 3)`; the hexagon consists of `x c`, `y c`, where `x c`, `y c` are joined to all border
vertices of colour `c` and `x c`, `y d` are adjacent when `c ≠ d`; finally there are two adjacent
centres `X`, `Y`, joined to all `x c`, respectively all `y c`.

Cut the border into two pieces of equal mass.  This gives fourteen classes:
`0,1,2` (colours `0,1,2` of the first piece), `3,4,5` (second piece), `6,7,8` (`x 0, x 1, x 2`),
`9,10,11` (`y 0, y 1, y 2`), `12` (`X`) and `13` (`Y`).  All pairs of classes are complete or empty,
except for the six pairs `(3a+c, 3a+(c+1)%3)`, whose edge masses are the numbers `e (3a+c)`.
`P2 w e` lists the inequalities satisfied by the class masses `w` and by `e` in a counterexample.
-/

namespace Erdos128.Vega

open Finset

/-- Vertices of the line model. -/
inductive LV where
  | J (p : ℤ)
  | x (c : ZMod 3)
  | y (c : ZMod 3)
  | X
  | Y
  deriving DecidableEq

/-- Adjacency of the line model. -/
def LV.Adj : LV → LV → Prop
  | .J p, .J q => (p < q ∧ (q : ZMod 3) = p + 1) ∨ (q < p ∧ (p : ZMod 3) = q + 1)
  | .J p, .x c | .J p, .y c | .x c, .J p | .y c, .J p => (p : ZMod 3) = c
  | .x c, .y d | .y c, .x d => c ≠ d
  | .X, .x _ | .x _, .X | .Y, .y _ | .y _, .Y | .X, .Y | .Y, .X => True
  | _, _ => False

/-- The edges of the class graph which are certain, as ordered pairs `(i, j)` with `i < j`. -/
def known : List (Fin 14 × Fin 14) :=
  [(0, 4), (1, 5), (2, 3),
   (0, 6), (1, 7), (2, 8), (3, 6), (4, 7), (5, 8),
   (0, 9), (1, 10), (2, 11), (3, 9), (4, 10), (5, 11),
   (6, 10), (6, 11), (7, 9), (7, 11), (8, 9), (8, 10),
   (6, 12), (7, 12), (8, 12), (9, 13), (10, 13), (11, 13), (12, 13)]

/-- The six undecided pairs of classes. -/
def unk : Fin 6 → Fin 14 × Fin 14 := ![(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)]

/-- The edge mass of the known pairs, for class masses `m`. -/
def K0 (m : Fin 14 → ℝ) : ℝ := (known.map fun p => m p.1 * m p.2).sum

/-- The class graph in which the undecided pairs count as edges. -/
def adjMax (i j : Fin 14) : Bool :=
  known.contains (i, j) || known.contains (j, i) ||
    (List.finRange 6).any fun t => unk t == (i, j) || unk t == (j, i)

/-- The system of inequalities for the class masses `w` and the undecided edge masses `e`. -/
structure P2 (w : Fin 14 → ℝ) (e : Fin 6 → ℝ) : Prop where
  w0 : ∀ i, 0 ≤ w i
  w1 : ∑ i, w i = 1
  e0 : ∀ t, 0 ≤ e t
  eU : ∀ t, e t ≤ w (unk t).1 * w (unk t).2
  /-- both pieces of the border have the same mass -/
  bal : w 0 + w 1 + w 2 = w 3 + w 4 + w 5
  /-- normalisation of the colours and of the two sides -/
  z01 : w 7 + w 10 ≤ w 6 + w 9
  z12 : w 8 + w 11 ≤ w 7 + w 10
  xy : w 13 ≤ w 12
  /-- independent sets have mass at most `2/5` -/
  indep : ∀ S : Finset (Fin 14), (∀ i ∈ S, ∀ j ∈ S, adjMax i j = false) → ∑ i ∈ S, w i ≤ 2 / 5
  /-- Mantel's theorem in each piece -/
  mantel0 : e 0 + e 1 + e 2 ≤ (w 0 + w 1 + w 2) ^ 2 / 4
  mantel1 : e 3 + e 4 + e 5 ≤ (w 3 + w 4 + w 5) ^ 2 / 4
  /-- degrees are at most `2/5`, integrated over the border classes -/
  deg0 : w 0 * (w 4 + w 6 + w 9) + e 0 + e 2 ≤ 2 / 5 * w 0
  deg1 : w 1 * (w 5 + w 7 + w 10) + e 0 + e 1 ≤ 2 / 5 * w 1
  deg2 : w 2 * (w 3 + w 8 + w 11) + e 1 + e 2 ≤ 2 / 5 * w 2
  deg3 : w 3 * (w 2 + w 6 + w 9) + e 3 + e 5 ≤ 2 / 5 * w 3
  deg4 : w 4 * (w 0 + w 7 + w 10) + e 3 + e 4 ≤ 2 / 5 * w 4
  deg5 : w 5 * (w 1 + w 8 + w 11) + e 4 + e 5 ≤ 2 / 5 * w 5
  /-- the graph has fewer than `0.198 n²` edges -/
  dens : K0 w + ∑ t, e t ≤ 198 / 1000
  /-- every scaled half has more than `1/50` -/
  half : ∀ θ : Fin 14 → ℝ, (∀ i, 0 ≤ θ i) → (∀ i, θ i ≤ 1) → 1 / 2 ≤ ∑ i, θ i * w i →
    2 / 25 * (∑ i, θ i * w i) ^ 2 ≤
      K0 (fun i => θ i * w i) + ∑ t, θ (unk t).1 * θ (unk t).2 * e t
  /-- the rotation inequality -/
  rot : ∀ l : ℝ, 1 / 10 ≤ l → l < 1 / 5 →
    w 12 * (w 6 + w 7 + w 8) + w 13 * (w 9 + w 10 + w 11) + w 12 * w 13 ≤ 2 * l * (1 / 5 - l) →
    1 / 5 + 3 / 10 * (w 12 + w 13) ≤
      K0 w + ∑ t, e t + (w 12 + w 13) ^ 2 / 2 +
      (w 6 * w 7 + w 7 * w 8 + w 8 * w 6 + w 9 * w 10 + w 10 * w 11 + w 11 * w 9) / 2 +
      1 / (2 * l) * (w 12 * (w 6 + w 7 + w 8) + w 13 * (w 9 + w 10 + w 11)) +
      (1 / l - 1) * (w 12 * w 13)

end Erdos128.Vega

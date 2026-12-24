import Erdos128.Vega.Defs
import Erdos128.Vega.Sequence

/-!
# Statements that link the parts of the proof
-/

namespace Erdos128.Vega

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The mass of the vertices mapped to `u`. -/
noncomputable def fib (W : WG V) (f : V → LV) (u : LV) : ℝ :=
  W.mass fun v => if f v = u then 1 else 0

/-- `f` identifies the graph of `W` with the pullback of the line model. -/
def Full (W : WG V) (f : V → LV) : Prop :=
  ∀ u v, W.G.Adj u v ↔ LV.Adj (f u) (f v)

/-- The rotation inequality for a weighted graph over the line model. -/
def RotationRow (W : WG V) (f : V → LV) : Prop :=
  ∀ l : ℝ, 1 / 10 ≤ l → l < 1 / 5 →
    fib W f .X * (fib W f (.x 0) + fib W f (.x 1) + fib W f (.x 2)) +
        fib W f .Y * (fib W f (.y 0) + fib W f (.y 1) + fib W f (.y 2)) +
        fib W f .X * fib W f .Y ≤ 2 * l * (1 / 5 - l) →
    1 / 5 + 3 / 10 * (fib W f .X + fib W f .Y) ≤
      W.Q (fun _ => 1) (fun _ => 1) / 2 + (fib W f .X + fib W f .Y) ^ 2 / 2 +
      (fib W f (.x 0) * fib W f (.x 1) + fib W f (.x 1) * fib W f (.x 2) +
        fib W f (.x 2) * fib W f (.x 0) + fib W f (.y 0) * fib W f (.y 1) +
        fib W f (.y 1) * fib W f (.y 2) + fib W f (.y 2) * fib W f (.y 0)) / 2 +
      1 / (2 * l) * (fib W f .X * (fib W f (.x 0) + fib W f (.x 1) + fib W f (.x 2)) +
        fib W f .Y * (fib W f (.y 0) + fib W f (.y 1) + fib W f (.y 2))) +
      (1 / l - 1) * (fib W f .X * fib W f .Y)

end Erdos128.Vega

import Erdos128.Vega.Interface

/-!
# Basic facts on the line model

The line model `LV` is a triangle-free graph, so a map `f : V → LV` defines on `V` a triangle-free
graph with the uniform weight, `pull f`, the pullback of the line model along `f`.
-/

namespace Erdos128.Vega

/-- The colour of `J q` follows the colour of `J p`, in terms of integers. -/
private theorem line_succ {p q : ℤ} (h : (q : ZMod 3) = p + 1) : (q - p) % 3 = 1 := by
  have h1 : ((q : ℤ) : ZMod 3) = ((p + 1 : ℤ) : ZMod 3) := by rw [h]; push_cast; rfl
  have h2 := (ZMod.intCast_eq_intCast_iff' q (p + 1) 3).1 h1
  omega

/-- Two border vertices of the same colour are not adjacent. -/
private theorem line_border_ne {p q : ℤ} (h : LV.Adj (.J p) (.J q)) : (p : ZMod 3) ≠ q := by
  intro h1
  have h2 := (ZMod.intCast_eq_intCast_iff' p q 3).1 h1
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> have h3 := line_succ h <;> omega

/-- There is no triangle in the border. -/
private theorem line_border_tri {p q r : ℤ} (h1 : LV.Adj (.J p) (.J q)) (h2 : LV.Adj (.J q) (.J r))
    (h3 : LV.Adj (.J p) (.J r)) : False := by
  rcases h1 with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rcases h2 with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
    rcases h3 with ⟨h3, e3⟩ | ⟨h3, e3⟩ <;>
    have e1 := line_succ e1 <;> have e2 := line_succ e2 <;> have e3 := line_succ e3 <;> omega

/-- Adjacency of the line model is symmetric. -/
theorem LV.adj_comm (a b : LV) : LV.Adj a b ↔ LV.Adj b a := by
  cases a <;> cases b <;> first | exact Iff.rfl | exact or_comm | exact ne_comm

/-- The line model has no loops. -/
theorem LV.adj_irrefl (a : LV) : ¬ LV.Adj a a := by
  cases a with
  | J p => exact fun h => h.elim (fun h => lt_irrefl p h.1) fun h => lt_irrefl p h.1
  | _ => exact id

/-- The line model is triangle-free. -/
theorem LV.no_triangle (a b c : LV) : LV.Adj a b → LV.Adj b c → LV.Adj a c → False := by
  intro h1 h2 h3
  cases a <;> cases b <;> cases c <;>
    first
    | exact h1
    | exact h2
    | exact h3
    | exact line_border_tri h1 h2 h3
    | exact line_border_ne h1 (h3.trans h2.symm)
    | exact line_border_ne h2 (h1.trans h3.symm)
    | exact line_border_ne h3 (h1.trans h2.symm)
    | exact h1 (h3.symm.trans h2)
    | exact h2 (h1.symm.trans h3)
    | exact h3 (h1.symm.trans h2)

/-- The pullback of the line model along `f`, with the uniform weight. -/
noncomputable def pull {V : Type*} [Fintype V] [Nonempty V] (f : V → LV) : WG V where
  G :=
    { Adj := fun u v => LV.Adj (f u) (f v)
      symm := ⟨fun u v h => (LV.adj_comm (f u) (f v)).1 h⟩
      loopless := ⟨fun u h => LV.adj_irrefl (f u) h⟩ }
  μ := fun _ => 1 / Fintype.card V
  μ_nonneg := fun _ => by positivity
  μ_sum := by simp
  tri := fun a b c => LV.no_triangle (f a) (f b) (f c)

/-- `f` identifies the graph of `pull f` with the pullback of the line model. -/
theorem full_pull {V : Type*} [Fintype V] [Nonempty V] (f : V → LV) : Full (pull f) f :=
  fun _ _ => Iff.rfl

end Erdos128.Vega

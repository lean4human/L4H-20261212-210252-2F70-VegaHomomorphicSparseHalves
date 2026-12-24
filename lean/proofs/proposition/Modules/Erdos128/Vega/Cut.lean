import Erdos128.Vega.Rotation
import Erdos128.Final
import Erdos128.Vega.Interface

/-!
# The cut of the border and the finite system

Let `W` be a dense weighted graph and let `f` identify it with the pullback of the line model `LV`.

* A symmetry of `LV` orders the three colours and the two sides (`cut_exists_normal`).
* A real number `r` cuts the border: the part `lft r p = max 0 (min 1 (r - p))` of the vertex `J p`
  goes to the first piece and the rest to the second one.  By the intermediate value theorem both
  pieces have the same mass for some `r` (`exists_cut`).
* This gives fourteen functions `cv f r k` with values in `[0,1]` and sum `1`.  If `J p` meets the
  first piece and `J q` the second one, then `p ≤ q`; hence the classes of a pair in `known` are
  completely joined (`adj_of_known`), and there are no edges between two classes which are not
  adjacent in the class graph `adjMax` (`adjMax_of_adj`).
* So the edge form of a linear combination of the classes is given by the masses `cw W f r k` of the
  classes and by the edge masses `ce W f r t` of the six undecided pairs (`Q_comb`), and the
  inequalities `P2` follow from the properties of `W` (`exists_P2`).
-/

namespace Erdos128.Vega

open Finset

/-! ### Symmetries of the line model -/

section Symmetry

/-- Translation of the border by `a`. -/
private def cutShift (a : ℤ) : LV → LV
  | .J p => .J (p + a)
  | .x c => .x (c + a)
  | .y c => .y (c + a)
  | .X => .X
  | .Y => .Y

/-- Reflection of the border. -/
private def cutRefl : LV → LV
  | .J p => .J (-p)
  | .x c => .x (-c)
  | .y c => .y (-c)
  | .X => .X
  | .Y => .Y

/-- Exchange of the two sides of the hexagon. -/
private def cutSwap : LV → LV
  | .J p => .J p
  | .x c => .y c
  | .y c => .x c
  | .X => .Y
  | .Y => .X

private theorem cutShift_adj (a : ℤ) (u v : LV) :
    (cutShift a u).Adj (cutShift a v) ↔ u.Adj v := by
  cases u <;> cases v <;> simp [cutShift, LV.Adj, add_right_comm _ (a : ZMod 3)]

private theorem cutRefl_adj (u v : LV) : (cutRefl u).Adj (cutRefl v) ↔ u.Adj v := by
  have key : ∀ a b : ZMod 3, -b = -a + 1 ↔ a = b + 1 := by decide
  cases u <;> cases v <;> simp [cutRefl, LV.Adj, key, or_comm]

private theorem cutSwap_adj (u v : LV) : (cutSwap u).Adj (cutSwap v) ↔ u.Adj v := by
  cases u <;> cases v <;> simp [cutSwap, LV.Adj]

private theorem cutShift_inj (a : ℤ) : Function.Injective (cutShift a) := fun u v h => by
  cases u <;> cases v <;> simp_all [cutShift]

private theorem cutRefl_inj : Function.Injective cutRefl := fun u v h => by
  cases u <;> cases v <;> simp_all [cutRefl]

private theorem cutSwap_inj : Function.Injective cutSwap := fun u v h => by
  cases u <;> cases v <;> simp_all [cutSwap]

variable {V : Type*} [Fintype V] {W : WG V} {f : V → LV}

private theorem cut_full_comp (hf : Full W f) {φ : LV → LV}
    (hφ : ∀ u v, (φ u).Adj (φ v) ↔ u.Adj v) : Full W (φ ∘ f) :=
  fun u v => (hf u v).trans (hφ _ _).symm

private theorem cut_fib_comp {φ : LV → LV} (hφ : Function.Injective φ) (u : LV) :
    fib W (φ ∘ f) (φ u) = fib W f u := by
  simp [fib, hφ.eq_iff]

/-- After a symmetry of the line model the colours and the two sides are ordered. -/
private theorem cut_exists_normal (hf : Full W f) :
    ∃ g : V → LV, Full W g ∧
      fib W g (.x 1) + fib W g (.y 1) ≤ fib W g (.x 0) + fib W g (.y 0) ∧
      fib W g (.x 2) + fib W g (.y 2) ≤ fib W g (.x 1) + fib W g (.y 1) ∧
      fib W g .Y ≤ fib W g .X := by
  -- a translation moves the colour with the largest mass to `0`
  obtain ⟨g₁, h₁, hz₁⟩ : ∃ g : V → LV, Full W g ∧ ∀ c,
      fib W g (.x c) + fib W g (.y c) ≤ fib W g (.x 0) + fib W g (.y 0) := by
    obtain ⟨m, hm⟩ := Finite.exists_max fun c : ZMod 3 => fib W f (.x c) + fib W f (.y c)
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective (-m)
    have hc : ∀ c : ZMod 3, c + m + a = c := fun c => by rw [ha, add_neg_cancel_right]
    have hx : ∀ c, fib W (cutShift a ∘ f) (.x c) = fib W f (.x (c + m)) := fun c => by
      rw [← cut_fib_comp (cutShift_inj a) (.x (c + m)), cutShift, hc]
    have hy : ∀ c, fib W (cutShift a ∘ f) (.y c) = fib W f (.y (c + m)) := fun c => by
      rw [← cut_fib_comp (cutShift_inj a) (.y (c + m)), cutShift, hc]
    refine ⟨cutShift a ∘ f, cut_full_comp hf (cutShift_adj a), fun c => ?_⟩
    rw [hx, hy, hx, hy, zero_add]
    exact hm _
  -- the reflection fixes the colour `0` and exchanges the other two
  obtain ⟨g₂, h₂, hz₂, hz₂'⟩ : ∃ g : V → LV, Full W g ∧
      fib W g (.x 1) + fib W g (.y 1) ≤ fib W g (.x 0) + fib W g (.y 0) ∧
      fib W g (.x 2) + fib W g (.y 2) ≤ fib W g (.x 1) + fib W g (.y 1) := by
    rcases le_total (fib W g₁ (.x 2) + fib W g₁ (.y 2)) (fib W g₁ (.x 1) + fib W g₁ (.y 1))
      with h | h
    · exact ⟨g₁, h₁, hz₁ 1, h⟩
    · have hx : ∀ c, fib W (cutRefl ∘ g₁) (.x (-c)) = fib W g₁ (.x c) := fun c =>
        cut_fib_comp cutRefl_inj (.x c)
      have hy : ∀ c, fib W (cutRefl ∘ g₁) (.y (-c)) = fib W g₁ (.y c) := fun c =>
        cut_fib_comp cutRefl_inj (.y c)
      have e0 : (0 : ZMod 3) = -0 := by decide
      have e1 : (1 : ZMod 3) = -2 := by decide
      have e2 : (2 : ZMod 3) = -1 := by decide
      refine ⟨cutRefl ∘ g₁, cut_full_comp h₁ cutRefl_adj, ?_, ?_⟩
      · rw [e1, e0, hx, hy, hx, hy]; exact hz₁ 2
      · rw [e2, hx, hy, e1, hx, hy]; exact h
  -- the exchange of the two sides does not change the masses of the colours
  rcases le_total (fib W g₂ .Y) (fib W g₂ .X) with h | h
  · exact ⟨g₂, h₂, hz₂, hz₂', h⟩
  · have hx : ∀ c, fib W (cutSwap ∘ g₂) (.x c) = fib W g₂ (.y c) := fun c =>
      cut_fib_comp cutSwap_inj (.y c)
    have hy : ∀ c, fib W (cutSwap ∘ g₂) (.y c) = fib W g₂ (.x c) := fun c =>
      cut_fib_comp cutSwap_inj (.x c)
    have hX : fib W (cutSwap ∘ g₂) .X = fib W g₂ .Y := cut_fib_comp cutSwap_inj .Y
    have hY : fib W (cutSwap ∘ g₂) .Y = fib W g₂ .X := cut_fib_comp cutSwap_inj .X
    refine ⟨cutSwap ∘ g₂, cut_full_comp h₂ cutSwap_adj, ?_, ?_, ?_⟩
    · rw [hx, hy, hx, hy]; linarith
    · rw [hx, hy, hx, hy]; linarith
    · rw [hX, hY]; exact h

end Symmetry

/-! ### The cut of the border -/

section Border

variable {r : ℝ}

/-- The part of the border vertex `p` which lies on the left of the cut at `r`. -/
private noncomputable def lft (r : ℝ) (p : ℤ) : ℝ := max 0 (min 1 (r - p))

private theorem lft_nonneg (r : ℝ) (p : ℤ) : 0 ≤ lft r p := le_max_left _ _

private theorem lft_le_one (r : ℝ) (p : ℤ) : lft r p ≤ 1 := max_le zero_le_one (min_le_left _ _)

private theorem lft_eq_zero {p : ℤ} (h : r ≤ p) : lft r p = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

private theorem lft_eq_one {p : ℤ} (h : p + 1 ≤ r) : lft r p = 1 := by
  rw [lft, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The difference of the two parts of a border vertex. -/
private noncomputable def cutBal (r : ℝ) : LV → ℝ
  | .J p => lft r p - (1 - lft r p)
  | _ => 0

private theorem continuous_cutBal (u : LV) : Continuous fun r => cutBal r u := by
  cases u with
  | J p => simp only [cutBal, lft]; fun_prop
  | _ => exact continuous_const

/-- Some cut divides the border into two pieces of equal mass. -/
private theorem exists_cut {V : Type*} [Fintype V] (W : WG V) (f : V → LV) :
    ∃ r : ℝ, W.mass (fun v => cutBal r (f v)) = 0 := by
  -- all the positions lie in an interval `[-M, M]`
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ v p, f v = .J p → |p| ≤ M := by
    refine ⟨∑ v, (match f v with | .J p => |p| | _ => 0), fun v p hp => ?_⟩
    have h0 : ∀ v ∈ univ, (0 : ℤ) ≤ (match f v with | .J p => |p| | _ => 0) := fun v _ => by
      split <;> simp
    have := single_le_sum h0 (mem_univ v)
    simpa [hp] using this
  have hcont : Continuous fun r => W.mass (fun v => cutBal r (f v)) := by
    unfold WG.mass
    exact continuous_finsetSum _ fun v _ => continuous_const.mul (continuous_cutBal _)
  refine mem_range_of_exists_le_of_exists_ge hcont ⟨-M, ?_⟩ ⟨M + 1, ?_⟩
  · refine (W.mass_mono (g := fun _ => 0) fun v => ?_).trans (W.mass_const 0).le
    cases h : f v with
    | J p =>
      have h1 : (-M : ℝ) ≤ p := by exact_mod_cast (abs_le.1 (hM v p h)).1
      simp only [cutBal, lft_eq_zero h1]; norm_num
    | _ => exact le_rfl
  · refine (W.mass_const 0).ge.trans (W.mass_mono (f := fun _ => 0) fun v => ?_)
    cases h : f v with
    | J p =>
      have h1 : (p + 1 : ℝ) ≤ M + 1 := by exact_mod_cast add_le_add_left (abs_le.1 (hM v p h)).2 1
      simp only [cutBal, lft_eq_one h1]; norm_num
    | _ => exact le_rfl

end Border

/-! ### The fourteen classes -/

section Classes

variable {r : ℝ}

/-- The class with colour `c` in the block `b`; the blocks are the two pieces of the border and the
two sides of the hexagon. -/
private def blk (b : Fin 4) (c : ZMod 3) : Fin 14 :=
  (![![0, 1, 2], ![3, 4, 5], ![6, 7, 8], ![9, 10, 11]] : Fin 4 → Fin 3 → Fin 14) b c

private theorem blk_inj (a b : Fin 4) (c d : ZMod 3) : blk a c = blk b d ↔ a = b ∧ c = d := by
  revert a b c d; decide

private theorem blk_ne (a : Fin 4) (c : ZMod 3) : 12 ≠ blk a c ∧ 13 ≠ blk a c := by
  revert a c; decide

/-- The value of the class `k` at a vertex of the line model. -/
private noncomputable def cl (r : ℝ) (k : Fin 14) : LV → ℝ
  | .J p => (if k = blk 0 p then lft r p else 0) + (if k = blk 1 p then 1 - lft r p else 0)
  | .x c => if k = blk 2 c then 1 else 0
  | .y c => if k = blk 3 c then 1 else 0
  | .X => if k = 12 then 1 else 0
  | .Y => if k = 13 then 1 else 0

private theorem cl_nonneg (r : ℝ) (k : Fin 14) (u : LV) : 0 ≤ cl r k u := by
  have h0 := lft_nonneg r
  have h1 := fun p => sub_nonneg.2 (lft_le_one r p)
  cases u with
  | J p => exact add_nonneg (by split_ifs <;> simp [h0]) (by split_ifs <;> simp [h1])
  | _ => simp only [cl]; split_ifs <;> norm_num

private theorem cl_sum (r : ℝ) (u : LV) : ∑ k, cl r k u = 1 := by
  cases u <;> simp [cl, sum_add_distrib]

/-- The masses of the two pieces of the border. -/
private theorem cl_bal (r : ℝ) (u : LV) : cl r 0 u + cl r 1 u + cl r 2 u =
    cl r 3 u + cl r 4 u + cl r 5 u + cutBal r u := by
  cases u with
  | J p =>
    simp only [cl, cutBal]
    generalize (p : ZMod 3) = c
    fin_cases c <;> simp [blk]
  | x c => fin_cases c <;> simp [cl, blk, cutBal]
  | y c => fin_cases c <;> simp [cl, blk, cutBal]
  | X => simp [cl, cutBal]
  | Y => simp [cl, cutBal]

/-- `Supp r k u` describes the classes `k` which do not vanish at the vertex `u`. -/
private inductive Supp (r : ℝ) : Fin 14 → LV → Prop
  | lo (p : ℤ) : (p : ℝ) < r → Supp r (blk 0 p) (.J p)
  | hi (p : ℤ) : r < p + 1 → Supp r (blk 1 p) (.J p)
  | x (c : ZMod 3) : Supp r (blk 2 c) (.x c)
  | y (c : ZMod 3) : Supp r (blk 3 c) (.y c)
  | X : Supp r 12 .X
  | Y : Supp r 13 .Y

private theorem supp_of_ne {k : Fin 14} {u : LV} (h : cl r k u ≠ 0) : Supp r k u := by
  cases u with
  | J p =>
    by_cases h0 : k = blk 0 p
    · by_cases h1 : lft r p = 0
      · have h2 : k ≠ blk 1 p := fun h2 =>
          absurd ((blk_inj _ _ _ _).1 (h0.symm.trans h2)).1 (by decide)
        exact absurd (by simp [cl, h1, h2]) h
      · exact h0 ▸ .lo p (lt_of_not_ge fun hc => h1 (lft_eq_zero hc))
    · have h1 : k = blk 1 p := by
        by_contra h1
        exact h (by simp [cl, h0, h1])
      refine h1 ▸ .hi p (lt_of_not_ge fun hc => h ?_)
      simp [cl, h0, lft_eq_one hc]
  | x c =>
    obtain rfl : k = blk 2 c := by_contra fun h1 => h (ite_eq_right h1)
    exact .x c
  | y c =>
    obtain rfl : k = blk 3 c := by_contra fun h1 => h (ite_eq_right h1)
    exact .y c
  | X =>
    obtain rfl : k = 12 := by_contra fun h1 => h (ite_eq_right h1)
    exact .X
  | Y =>
    obtain rfl : k = 13 := by_contra fun h1 => h (ite_eq_right h1)
    exact .Y

/-- The pairs of classes in `known` are completely joined. -/
private theorem adj_of_known {k l : Fin 14} {u v : LV} (hu : Supp r k u) (hv : Supp r l v)
    (h : known.contains (k, l) = true) : u.Adj v := by
  have key : ∀ (a b : Fin 4) (c d : ZMod 3), known.contains (blk a c, blk b d) = true →
      a < b ∧ (a = 0 → b = 1 → d = c + 1) ∧ (a < 2 → 2 ≤ b → c = d) ∧ (a = 2 → c ≠ d) := by
    decide
  have key' : ∀ (a : Fin 4) (c : ZMod 3), (known.contains (blk a c, 12) = true → a = 2) ∧
      (known.contains (blk a c, 13) = true → a = 3) ∧
      known.contains (12, blk a c) = false ∧ known.contains (13, blk a c) = false := by
    decide
  cases hu <;> cases hv <;> simp only [LV.Adj]
  case lo.hi p hp q hq =>
    have h1 := (key _ _ _ _ h).2.1 rfl rfl
    have h2 : p < q + 1 := by exact_mod_cast hp.trans hq
    refine .inl ⟨lt_of_le_of_ne (by omega) ?_, h1⟩
    rintro rfl
    exact (by decide : ∀ c : ZMod 3, c ≠ c + 1) _ h1
  case lo.x | lo.y | hi.x | hi.y => exact (key _ _ _ _ h).2.2.1 (by decide) (by decide)
  case x.y => exact (key _ _ _ _ h).2.2.2 rfl
  case lo.lo | hi.lo | hi.hi | x.lo | x.hi | x.x | y.lo | y.hi | y.x | y.y =>
    exact absurd (key _ _ _ _ h).1 (by decide)
  case lo.X | hi.X | y.X => exact absurd ((key' _ _).1 h) (by decide)
  case lo.Y | hi.Y | x.Y => exact absurd ((key' _ _).2.1 h) (by decide)
  case X.lo | X.hi | X.y => exact Bool.noConfusion ((key' _ _).2.2.1.symm.trans h)
  case Y.lo | Y.hi | Y.x => exact Bool.noConfusion ((key' _ _).2.2.2.symm.trans h)
  case X.X | Y.Y => exact absurd h (by decide)

/-- Adjacent vertices lie in classes which are adjacent in the class graph. -/
private theorem adjMax_of_adj {k l : Fin 14} {u v : LV} (hu : Supp r k u) (hv : Supp r l v)
    (h : u.Adj v) : adjMax k l = true := by
  have key : ∀ (a b : Fin 4) (c d : ZMod 3),
      (a < 2 ∧ b < 2 ∧ (a ≤ b ∧ d = c + 1 ∨ b ≤ a ∧ c = d + 1)) ∨
      ((a < 2 ↔ 2 ≤ b) ∧ c = d) ∨ (2 ≤ a ∧ 2 ≤ b ∧ a ≠ b ∧ c ≠ d) →
      adjMax (blk a c) (blk b d) = true := by decide
  have key' : ∀ c : ZMod 3, adjMax (blk 2 c) 12 = true ∧ adjMax 12 (blk 2 c) = true ∧
      adjMax (blk 3 c) 13 = true ∧ adjMax 13 (blk 3 c) = true := by decide
  cases hu <;> cases hv <;> simp only [LV.Adj] at h
  case lo.lo p hp q hq =>
    exact key _ _ _ _ (.inl ⟨by decide, by decide, h.imp (fun h => ⟨le_rfl, h.2⟩)
      fun h => ⟨le_rfl, h.2⟩⟩)
  case hi.hi p hp q hq =>
    exact key _ _ _ _ (.inl ⟨by decide, by decide, h.imp (fun h => ⟨le_rfl, h.2⟩)
      fun h => ⟨le_rfl, h.2⟩⟩)
  case lo.hi p hp q hq =>
    have h2 : p < q + 1 := by exact_mod_cast hp.trans hq
    refine key _ _ _ _ (.inl ⟨by decide, by decide, .inl ⟨by decide, ?_⟩⟩)
    exact h.elim (fun h => h.2) fun h => absurd h.1 (by omega)
  case hi.lo p hp q hq =>
    have h2 : q < p + 1 := by exact_mod_cast hq.trans hp
    refine key _ _ _ _ (.inl ⟨by decide, by decide, .inr ⟨by decide, ?_⟩⟩)
    exact h.elim (fun h => absurd h.1 (by omega)) fun h => h.2
  case lo.x | lo.y | hi.x | hi.y => exact key _ _ _ _ (.inr (.inl ⟨by decide, h⟩))
  case x.lo | x.hi | y.lo | y.hi => exact key _ _ _ _ (.inr (.inl ⟨by decide, h.symm⟩))
  case x.y | y.x => exact key _ _ _ _ (.inr (.inr ⟨by decide, by decide, by decide, h⟩))
  case x.X => exact (key' _).1
  case X.x => exact (key' _).2.1
  case y.Y => exact (key' _).2.2.1
  case Y.y => exact (key' _).2.2.2
  case X.Y | Y.X => decide

variable {V : Type*} {f : V → LV}

/-- The class `k` as a function on the vertices of the graph. -/
private noncomputable def cv (f : V → LV) (r : ℝ) (k : Fin 14) (v : V) : ℝ := cl r k (f v)

/-- The linear combination of the classes with coefficients `θ`. -/
private noncomputable def comb (f : V → LV) (r : ℝ) (θ : Fin 14 → ℝ) (v : V) : ℝ :=
  ∑ k, θ k * cv f r k v

private theorem cv_nonneg (k : Fin 14) (v : V) : 0 ≤ cv f r k v := cl_nonneg _ _ _

private theorem cv_sum (v : V) : ∑ k, cv f r k v = 1 := cl_sum _ _

private theorem comb_one : comb f r (fun _ => 1) = fun _ => 1 := funext fun v => by
  simp [comb, cv_sum]

private theorem comb_nonneg {θ : Fin 14 → ℝ} (h : ∀ i, 0 ≤ θ i) (v : V) : 0 ≤ comb f r θ v :=
  sum_nonneg fun k _ => mul_nonneg (h k) (cv_nonneg k v)

private theorem comb_le_one {θ : Fin 14 → ℝ} (h : ∀ i, θ i ≤ 1) (v : V) : comb f r θ v ≤ 1 :=
  (sum_le_sum fun k _ => mul_le_of_le_one_left (cv_nonneg k v) (h k)).trans (cv_sum v).le

end Classes

/-! ### Edge masses between classes -/

section Table

/-- The edge mass between the classes `k` and `l`, in terms of the class masses `w` and the
undecided edge masses `e`. -/
private noncomputable def tbl (w : Fin 14 → ℝ) (e : Fin 6 → ℝ) (k l : Fin 14) : ℝ :=
  if known.contains (k, l) || known.contains (l, k) then w k * w l else
    ∑ t, if unk t = (k, l) ∨ unk t = (l, k) then e t else 0

/-- The sum of the table, with coefficients `θ`. -/
private theorem tbl_form (w θ : Fin 14 → ℝ) (e : Fin 6 → ℝ) :
    ∑ k, θ k * ∑ l, θ l * tbl w e k l =
      2 * (K0 (fun i => θ i * w i) + ∑ t, θ (unk t).1 * θ (unk t).2 * e t) := by
  simp [tbl, Fin.sum_univ_succ, K0, known, unk]
  ring

/-- The rows of the table for the six border classes. -/
private theorem tbl_row (w : Fin 14 → ℝ) (e : Fin 6 → ℝ) :
    ∑ l, tbl w e 0 l = w 0 * (w 4 + w 6 + w 9) + e 0 + e 2 ∧
    ∑ l, tbl w e 1 l = w 1 * (w 5 + w 7 + w 10) + e 0 + e 1 ∧
    ∑ l, tbl w e 2 l = w 2 * (w 3 + w 8 + w 11) + e 1 + e 2 ∧
    ∑ l, tbl w e 3 l = w 3 * (w 2 + w 6 + w 9) + e 3 + e 5 ∧
    ∑ l, tbl w e 4 l = w 4 * (w 0 + w 7 + w 10) + e 3 + e 4 ∧
    ∑ l, tbl w e 5 l = w 5 * (w 1 + w 8 + w 11) + e 4 + e 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [tbl, Fin.sum_univ_succ, known, unk] <;> ring

variable {V : Type*} [Fintype V] {W : WG V} {f : V → LV} {r : ℝ}

/-- The mass of a class. -/
private noncomputable def cw (W : WG V) (f : V → LV) (r : ℝ) (k : Fin 14) : ℝ := W.mass (cv f r k)

/-- The edge mass of an undecided pair of classes. -/
private noncomputable def ce (W : WG V) (f : V → LV) (r : ℝ) (t : Fin 6) : ℝ :=
  W.Q (cv f r (unk t).1) (cv f r (unk t).2)

/-- The edge form of two functions with completely joined supports. -/
private theorem cut_Q_eq_mul {g h : V → ℝ} (H : ∀ u v, g u ≠ 0 → h v ≠ 0 → W.G.Adj u v) :
    W.Q g h = W.mass g * W.mass h := by
  rw [WG.Q_eq_mass, mul_comm, ← WG.mass_smul]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : g v = 0
  · simp [hv]
  · have : W.nb h v = W.mass h := sum_congr rfl fun u _ => by
      by_cases hu : h u = 0
      · simp [hu]
      · rw [ite_eq_left (H v u hv hu)]
    simp only [this, mul_comm]

private theorem cut_Q_sum_right (g : V → ℝ) (h : Fin 14 → V → ℝ) (θ : Fin 14 → ℝ) :
    W.Q g (fun v => ∑ l, θ l * h l v) = ∑ l, θ l * W.Q g (h l) := by
  simp only [WG.Q, WG.nb_sum, WG.nb_smul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun v _ => by ring

/-- The edge mass between two classes. -/
private theorem Q_cv (hf : Full W f) (k l : Fin 14) :
    W.Q (cv f r k) (cv f r l) = tbl (cw W f r) (ce W f r) k l := by
  have hk : ∀ k l, known.contains (k, l) = true →
      W.Q (cv f r k) (cv f r l) = cw W f r k * cw W f r l := fun k l h =>
    cut_Q_eq_mul fun u v hu hv => (hf u v).2 (adj_of_known (supp_of_ne hu) (supp_of_ne hv) h)
  unfold tbl
  split_ifs with h
  · rcases Bool.or_eq_true_iff.1 h with h | h
    · exact hk k l h
    · rw [W.Q_comm, hk l k h, mul_comm]
  · by_cases h1 : ∃ t, unk t = (k, l) ∨ unk t = (l, k)
    · obtain ⟨t, ht⟩ := h1
      have hu : ∀ t t', unk t = unk t' ∨ unk t = (unk t').swap → t = t' := by decide
      rw [sum_eq_single t, ite_eq_left ht]
      · rcases ht with ht | ht
        · simp [ce, ht]
        · simp [ce, ht, W.Q_comm]
      · refine fun t' _ hne => ite_eq_right fun ht' => hne (hu t' t ?_)
        rcases ht with ht | ht <;> rcases ht' with ht' | ht' <;> simp [ht, ht']
      · simp
    · rw [sum_eq_zero fun t _ => ite_eq_right fun ht => h1 ⟨t, ht⟩]
      refine W.Q_eq_zero fun u v huv => ?_
      by_contra hc
      push Not at hc
      have h2 := adjMax_of_adj (supp_of_ne hc.1) (supp_of_ne hc.2) ((hf u v).1 huv)
      simp only [adjMax, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h2
      rcases h2 with h2 | ⟨t, -, ht⟩
      · exact h (Bool.or_eq_true_iff.2 h2)
      · exact h1 ⟨t, ht⟩

private theorem mass_comb (θ : Fin 14 → ℝ) : W.mass (comb f r θ) = ∑ k, θ k * cw W f r k := by
  unfold comb
  rw [WG.mass_sum]
  exact sum_congr rfl fun k _ => W.mass_smul _ _

/-- The edge form of a linear combination of the classes. -/
private theorem Q_comb (hf : Full W f) (θ : Fin 14 → ℝ) :
    W.Q (comb f r θ) (comb f r θ) = 2 * (K0 (fun i => θ i * cw W f r i) +
      ∑ t, θ (unk t).1 * θ (unk t).2 * ce W f r t) := by
  rw [← tbl_form]
  unfold comb
  rw [cut_Q_sum_right]
  refine sum_congr rfl fun k _ => ?_
  rw [W.Q_comm, cut_Q_sum_right]
  simp only [Q_cv hf]

/-- Twice the number of edges. -/
private theorem Q_one (hf : Full W f) :
    W.Q (fun _ => 1) (fun _ => 1) = 2 * (K0 (cw W f r) + ∑ t, ce W f r t) := by
  have := Q_comb (r := r) hf fun _ => 1
  rw [comb_one] at this
  simpa using this

/-! ### Class masses and fibres -/

private theorem fib_eq_cw (u : LV) (k : Fin 14) (h : ∀ v, cl r k v = if v = u then 1 else 0) :
    fib W f u = cw W f r k :=
  congrArg W.mass (funext fun v => (h (f v)).symm)

private theorem fib_x (c : ZMod 3) : fib W f (.x c) = cw W f r (blk 2 c) :=
  fib_eq_cw _ _ fun v => by
    cases v <;> simp [cl, blk_inj, (blk_ne _ _).1.symm, (blk_ne _ _).2.symm, eq_comm]

private theorem fib_y (c : ZMod 3) : fib W f (.y c) = cw W f r (blk 3 c) :=
  fib_eq_cw _ _ fun v => by
    cases v <;> simp [cl, blk_inj, (blk_ne _ _).1.symm, (blk_ne _ _).2.symm, eq_comm]

private theorem fib_X : fib W f .X = cw W f r 12 :=
  fib_eq_cw _ _ fun v => by cases v <;> simp [cl, (blk_ne _ _).1]

private theorem fib_Y : fib W f .Y = cw W f r 13 :=
  fib_eq_cw _ _ fun v => by cases v <;> simp [cl, (blk_ne _ _).2]

/-! ### The inequalities -/

/-- The two pieces of the border have the same mass. -/
private theorem cut_bal (h : W.mass (fun v => cutBal r (f v)) = 0) :
    cw W f r 0 + cw W f r 1 + cw W f r 2 = cw W f r 3 + cw W f r 4 + cw W f r 5 := by
  have h1 : W.mass (fun v => cv f r 0 v + cv f r 1 v + cv f r 2 v) =
      W.mass (fun v => cv f r 3 v + cv f r 4 v + cv f r 5 v + cutBal r (f v)) :=
    congrArg W.mass (funext fun v => cl_bal r (f v))
  simp only [WG.mass_add, h, add_zero] at h1
  exact h1

/-- Independent sets of classes have mass at most `2/5`. -/
private theorem cut_indep (hD : W.Dense) (hf : Full W f) (S : Finset (Fin 14))
    (hS : ∀ i ∈ S, ∀ j ∈ S, adjMax i j = false) : ∑ i ∈ S, cw W f r i ≤ 2 / 5 := by
  classical
  -- the union of the supports is an independent set
  obtain ⟨I, hI⟩ : ∃ I : Finset V, ∀ v, v ∈ I ↔ ∃ k ∈ S, cv f r k v ≠ 0 :=
    ⟨univ.filter fun v => ∃ k ∈ S, cv f r k v ≠ 0, fun v => by simp⟩
  have h : W.mass (ind I) < 2 / 5 := W.indep_lt hD I fun u hu v hv huv => by
    obtain ⟨k, hk, hu⟩ := (hI u).1 hu
    obtain ⟨l, hl, hv⟩ := (hI v).1 hv
    have := adjMax_of_adj (supp_of_ne hu) (supp_of_ne hv) ((hf u v).1 huv)
    rw [hS k hk l hl] at this
    exact Bool.noConfusion this
  refine le_trans ?_ h.le
  unfold cw
  rw [← WG.mass_sum]
  refine W.mass_mono fun v => ?_
  by_cases hv : v ∈ I
  · rw [ind_of_mem hv, ← cv_sum (f := f) (r := r) v]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun k _ _ => cv_nonneg k v
  · rw [ind_of_notMem hv]
    exact (sum_eq_zero fun k hk => by_contra fun h => hv ((hI v).2 ⟨k, hk, h⟩)).le

/-- Mantel's theorem for a linear combination of the classes. -/
private theorem cut_mantel (hf : Full W f) (θ : Fin 14 → ℝ) (h0 : ∀ i, 0 ≤ θ i) :
    K0 (fun i => θ i * cw W f r i) + ∑ t, θ (unk t).1 * θ (unk t).2 * ce W f r t ≤
      (∑ i, θ i * cw W f r i) ^ 2 / 4 := by
  have := W.mantel (comb_nonneg (f := f) (r := r) h0)
  rw [Q_comb hf, mass_comb] at this
  linarith

/-- The degrees are at most `2/5`, integrated over a class. -/
private theorem cut_deg (hD : W.Dense) (hf : Full W f) (k : Fin 14) :
    ∑ l, tbl (cw W f r) (ce W f r) k l ≤ 2 / 5 * cw W f r k := by
  have h1 : ∑ l, tbl (cw W f r) (ce W f r) k l = W.Q (cv f r k) (fun _ => 1) := by
    rw [← comb_one (f := f) (r := r)]
    unfold comb
    rw [cut_Q_sum_right]
    simp only [Q_cv hf, one_mul]
  rw [h1, WG.Q_one_right, cw, ← WG.mass_smul]
  refine W.mass_mono fun v => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (W.d_lt hD v).le (cv_nonneg k v)

/-- Every scaled half spans more than `1/50`. -/
private theorem cut_half (hD : W.Dense) (hf : Full W f) (θ : Fin 14 → ℝ) (h0 : ∀ i, 0 ≤ θ i)
    (h1 : ∀ i, θ i ≤ 1) (hT : 1 / 2 ≤ ∑ i, θ i * cw W f r i) :
    2 / 25 * (∑ i, θ i * cw W f r i) ^ 2 ≤
      K0 (fun i => θ i * cw W f r i) + ∑ t, θ (unk t).1 * θ (unk t).2 * ce W f r t := by
  have hQ := Q_comb (r := r) hf θ
  rw [← mass_comb] at hT ⊢
  generalize K0 (fun i => θ i * cw W f r i) + ∑ t, θ (unk t).1 * θ (unk t).2 * ce W f r t = R
    at hQ ⊢
  obtain ⟨T, hT'⟩ : ∃ T, T = W.mass (comb f r θ) := ⟨_, rfl⟩
  rw [← hT'] at hT ⊢
  have hT0 : 0 < T := by linarith
  have hc0 : 0 ≤ 1 / (2 * T) := by positivity
  have hc1 : 1 / (2 * T) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have h := hD (fun v => 1 / (2 * T) * comb f r θ v) (fun v => mul_nonneg hc0 (comb_nonneg h0 v))
    (fun v => (mul_le_of_le_one_left (comb_nonneg h0 v) hc1).trans (comb_le_one h1 v))
    (by rw [WG.mass_smul, ← hT']; field_simp)
  rw [WG.Q_smul_left, WG.Q_smul_right, hQ,
    show 1 / (2 * T) * (1 / (2 * T) * (2 * R)) = R / (2 * T ^ 2) by field_simp,
    lt_div_iff₀ (by positivity)] at h
  linarith

end Table

/-- **The finite system.** In a dense weighted graph over the line model, the class masses and the
undecided edge masses satisfy the inequalities `P2`. -/
theorem exists_P2 {V : Type*} [Fintype V] (W : WG V) (hD : W.Dense) (f : V → LV) (hf : Full W f)
    (hrot : ∀ g : V → LV, Full W g → RotationRow W g) :
    ∃ (w : Fin 14 → ℝ) (e : Fin 6 → ℝ), P2 w e := by
  obtain ⟨g, hg, h01, h12, hXY⟩ := cut_exists_normal hf
  obtain ⟨r, hr⟩ := exists_cut W g
  have hQ := Q_one (r := r) hg
  have hrow := hrot g hg
  have x0 : fib W g (.x 0) = cw W g r 6 := fib_x 0
  have x1 : fib W g (.x 1) = cw W g r 7 := fib_x 1
  have x2 : fib W g (.x 2) = cw W g r 8 := fib_x 2
  have y0 : fib W g (.y 0) = cw W g r 9 := fib_y 0
  have y1 : fib W g (.y 1) = cw W g r 10 := fib_y 1
  have y2 : fib W g (.y 2) = cw W g r 11 := fib_y 2
  have hX : fib W g .X = cw W g r 12 := fib_X
  have hY : fib W g .Y = cw W g r 13 := fib_Y
  rw [x0, x1, y0, y1] at h01
  rw [x1, x2, y1, y2] at h12
  rw [hX, hY] at hXY
  simp only [RotationRow, x0, x1, x2, y0, y1, y2, hX, hY, hQ] at hrow
  obtain ⟨d0, d1, d2, d3, d4, d5⟩ := tbl_row (cw W g r) (ce W g r)
  exact ⟨cw W g r, ce W g r,
    { w0 := fun k => W.mass_nonneg fun v => cv_nonneg k v
      w1 := by
        have := mass_comb (W := W) (f := g) (r := r) fun _ => 1
        rw [comb_one, WG.mass_const] at this
        simpa using this.symm
      e0 := fun t => W.Q_nonneg (fun v => cv_nonneg _ v) fun v => cv_nonneg _ v
      eU := fun t => W.Q_le_mul (fun v => cv_nonneg _ v) fun v => cv_nonneg _ v
      bal := cut_bal hr
      z01 := h01
      z12 := h12
      xy := hXY
      indep := cut_indep hD hg
      mantel0 := by
        have := cut_mantel (r := r) hg (fun i => if i < 3 then 1 else 0) fun i => by
          split_ifs <;> norm_num
        simpa [K0, known, unk, Fin.sum_univ_succ, add_assoc] using this
      mantel1 := by
        have := cut_mantel (r := r) hg (fun i => if 3 ≤ i ∧ i < 6 then 1 else 0) fun i => by
          split_ifs <;> norm_num
        simpa [K0, known, unk, Fin.sum_univ_succ, add_assoc] using this
      deg0 := d0.symm.trans_le (cut_deg hD hg 0)
      deg1 := d1.symm.trans_le (cut_deg hD hg 1)
      deg2 := d2.symm.trans_le (cut_deg hD hg 2)
      deg3 := d3.symm.trans_le (cut_deg hD hg 3)
      deg4 := d4.symm.trans_le (cut_deg hD hg 4)
      deg5 := d5.symm.trans_le (cut_deg hD hg 5)
      dens := by
        have h1 : 1 / 250 < W.mass W.D := lt_of_not_ge fun h => W.not_dense h hD
        rw [WG.mass_D, hQ] at h1
        linarith
      half := cut_half hD hg
      rot := fun l h1 h2 h3 => by
        have := hrow l h1 h2 h3
        linarith }⟩

end Erdos128.Vega

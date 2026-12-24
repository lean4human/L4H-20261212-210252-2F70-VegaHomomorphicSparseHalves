import Erdos128.Vega.Line
import Erdos128.Independent
import Erdos128.Vega.Interface

/-!
# The rotation inequality

Let `f` identify the graph of a dense `W` with the pullback of the line model.  The vertices of the
line model other than the two centres `X`, `Y` are arranged on a circle, and the rotation lemma
`rotation_seq` is applied to their masses.

**The circle.**  The border vertices that occur are `J (n + 3 s)` with `n < M`.  The items of the
circle are indexed by `i : ℕ`; the item `i` has the block `b = i / (M + 2)` and the position
`j = i % (M + 2)`.  The positions `j < M` of the block `b` carry the border vertices of colour `b`
(and nothing at the other positions), the positions `M`, `M + 1` carry `x (b + 2)`, `y (b + 2)`, in
this order when `b` is even and in the opposite order when `b` is odd.  The arrangement has period
six blocks, and every vertex occurs twice in one period.  Its properties are:

* items at distance less than one block are not adjacent (`rot_at_near`);
* a vertex occurs at most once in `3 (M + 2) - 1` consecutive items (`rot_at_far`);
* a vertex occurs in every interval of `3 (M + 2) + 1` items (`rot_at_exists`), hence
  `3 (M + 2) - 1` consecutive items miss only an independent set (`rot_window`);
* every pair of vertices which are not adjacent occurs twice at distance less than one block, except
  the pairs `x c, x d` and the pairs `y c, y d`, which occur once (`rot_pair`).

**The arcs.**  The two centres together with the items taken from `a` on until the total mass is
`1 / 2` form a fractional half; `rot_arc` bounds the number of edges that it spans, and this gives
the hypothesis `hcost` of `rotation_seq` (`rot_cost`).  The last property of the circle gives a
lower bound for the sum of the gap terms `rotG` (`rot_coverage`).
-/

namespace Erdos128.Vega

open Finset
open scoped Classical

/-! ### Adjacency of the line model in a form that `omega` understands -/

/-- Adjacency of the line model, stated with remainders of integers. -/
private def RotAdj : LV → LV → Prop
  | .J p, .J q => (p < q ∧ (q - p) % 3 = 1) ∨ (q < p ∧ (p - q) % 3 = 1)
  | .J p, .x c | .J p, .y c | .x c, .J p | .y c, .J p => p % 3 = c.val
  | .x c, .y d | .y c, .x d => c.val ≠ d.val
  | .X, .x _ | .x _, .X | .Y, .y _ | .y _, .Y | .X, .Y | .Y, .X => True
  | _, _ => False

/-- The colour of an integer as a remainder. -/
private theorem rot_cast_eq (p : ℤ) (c : ZMod 3) : (p : ZMod 3) = c ↔ p % 3 = c.val := by
  have h := ZMod.intCast_eq_intCast_iff p (c.val : ℤ) 3
  have h2 : ((c.val : ℤ) : ZMod 3) = c := by simp
  rw [h2] at h
  rw [h, Int.ModEq]
  have := ZMod.val_lt c
  push_cast
  omega

private theorem rot_cast_succ (p q : ℤ) : (q : ZMod 3) = p + 1 ↔ (q - p) % 3 = 1 := by
  have := ZMod.intCast_eq_intCast_iff q (p + 1) 3
  push_cast at this
  rw [this, Int.ModEq]; omega

private theorem rot_adj_iff (u u' : LV) : LV.Adj u u' ↔ RotAdj u u' := by
  cases u <;> cases u' <;> first
    | (simp only [LV.Adj, RotAdj, rot_cast_succ]; done)
    | simp only [LV.Adj, RotAdj, rot_cast_eq, (ZMod.val_injective 3).ne_iff]

private theorem rot_adj_symm {u u' : LV} (h : LV.Adj u u') : LV.Adj u' u := by
  rw [rot_adj_iff] at h ⊢
  cases u <;> cases u' <;> simp only [RotAdj] at h ⊢ <;> omega

/-! ### The circle -/

variable {M : ℕ} {s : ℤ}

/-- The vertex `u` sits at position `j` of block `b`. -/
private def RotAtB (M : ℕ) (s : ℤ) (b j : ℕ) : LV → Prop
  | .J p => p = j + 3 * s ∧ j < M ∧ j % 3 = b % 3
  | .x c => (b + 2) % 3 = c.val ∧ j = M + b % 2
  | .y c => (b + 2) % 3 = c.val ∧ j + b % 2 = M + 1
  | .X => False
  | .Y => False

/-- The vertex `u` is the item `i` of the circle. -/
private def RotAt (M : ℕ) (s : ℤ) (i : ℕ) (u : LV) : Prop :=
  RotAtB M s (i / (M + 2)) (i % (M + 2)) u

/-- The vertices that occur on the circle. -/
private def RotCirc (M : ℕ) (s : ℤ) : LV → Prop
  | .J p => ∃ n : ℕ, n < M ∧ p = n + 3 * s
  | .x _ => True
  | .y _ => True
  | .X => False
  | .Y => False

/-- Blocks and positions of two items at distance less than one block. -/
private theorem rot_block_near {B i i' : ℕ} (hB : 0 < B) (h1 : i ≤ i') (h2 : i' < i + B) :
    (i' / B = i / B ∧ i % B ≤ i' % B) ∨ (i' / B = i / B + 1 ∧ i' % B < i % B) := by
  have e1 := Nat.div_add_mod i B
  have e2 := Nat.div_add_mod i' B
  have l1 := Nat.mod_lt i hB
  have l2 := Nat.mod_lt i' hB
  have b1 : i / B ≤ i' / B := Nat.div_le_div_right h1
  have b2 : i' / B ≤ i / B + 1 := by
    have := Nat.div_le_div_right (c := B) h2.le
    rwa [Nat.add_div_right _ hB] at this
  generalize i / B = b at *
  generalize i' / B = b' at *
  rcases Nat.lt_or_ge b b' with h | h
  · obtain rfl : b' = b + 1 := by omega
    rw [Nat.mul_add] at e2
    exact Or.inr ⟨rfl, by omega⟩
  · obtain rfl : b' = b := by omega
    exact Or.inl ⟨rfl, by omega⟩

/-- Blocks and positions of two items at distance less than three blocks minus one. -/
private theorem rot_block_far {B i i' : ℕ} (hB : 0 < B) (h1 : i < i') (h2 : i' + 1 < i + 3 * B) :
    (i' / B = i / B ∧ i % B < i' % B) ∨ i' / B = i / B + 1 ∨ i' / B = i / B + 2 ∨
      (i' / B = i / B + 3 ∧ i' % B + 1 < i % B) := by
  have e1 := Nat.div_add_mod i B
  have e2 := Nat.div_add_mod i' B
  have l1 := Nat.mod_lt i hB
  have l2 := Nat.mod_lt i' hB
  have b1 : i / B ≤ i' / B := Nat.div_le_div_right h1.le
  have b2 : i' / B ≤ i / B + 3 := by
    have := Nat.div_le_div_right (c := B) (show i' ≤ i + 3 * B by omega)
    rwa [Nat.add_mul_div_right _ _ hB] at this
  generalize i / B = b at *
  generalize i' / B = b' at *
  obtain rfl | rfl | rfl | rfl : b' = b ∨ b' = b + 1 ∨ b' = b + 2 ∨ b' = b + 3 := by omega
  · exact Or.inl ⟨rfl, by omega⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · rw [Nat.mul_add] at e2
    exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))

/-- Items at distance less than one block are not adjacent. -/
private theorem rot_at_near {i i' : ℕ} {u u' : LV} (h1 : i ≤ i')
    (h2 : i' < i + (M + 2)) (hu : RotAt M s i u) (hu' : RotAt M s i' u') : ¬ LV.Adj u u' := by
  have hb := rot_block_near (by omega) h1 h2
  have l1 := Nat.mod_lt i (show 0 < M + 2 by omega)
  have l2 := Nat.mod_lt i' (show 0 < M + 2 by omega)
  rw [rot_adj_iff]
  unfold RotAt at hu hu'
  generalize i / (M + 2) = b at *
  generalize i % (M + 2) = j at *
  generalize i' / (M + 2) = b' at *
  generalize i' % (M + 2) = j' at *
  cases u <;> cases u' <;> simp only [RotAtB, RotAdj, not_false_eq_true] at hu hu' ⊢ <;> omega

/-- The occurrences of a vertex are at distance at least three blocks minus one. -/
private theorem rot_at_far {i i' : ℕ} {u : LV} (h1 : i < i')
    (hu : RotAt M s i u) (hu' : RotAt M s i' u) : i + 3 * (M + 2) ≤ i' + 1 := by
  by_contra hc
  have hb := rot_block_far (B := M + 2) (by omega) h1 (by omega)
  have l1 := Nat.mod_lt i (show 0 < M + 2 by omega)
  have l2 := Nat.mod_lt i' (show 0 < M + 2 by omega)
  unfold RotAt at hu hu'
  generalize i / (M + 2) = b at *
  generalize i % (M + 2) = j at *
  generalize i' / (M + 2) = b' at *
  generalize i' % (M + 2) = j' at *
  cases u <;> simp only [RotAtB] at hu hu' <;> omega

/-- The circle has period six blocks. -/
private theorem rot_at_add (M : ℕ) (s : ℤ) (i : ℕ) (u : LV) :
    RotAt M s (i + 6 * (M + 2)) u ↔ RotAt M s i u := by
  unfold RotAt
  rw [Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right]
  cases u <;> simp only [RotAtB] <;> omega

/-- The item at position `j` of block `b`. -/
private theorem rot_at_mul {b j : ℕ} {u : LV} (hj : j < M + 2) :
    RotAt M s ((M + 2) * b + j) u ↔ RotAtB M s b j u := by
  unfold RotAt
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.mul_add_mod, Nat.mod_eq_of_lt hj,
    add_zero]

/-- Every vertex of the circle occurs in every interval of `3 (M + 2) + 1` items. -/
private theorem rot_at_exists {u : LV} (hu : RotCirc M s u) (a : ℕ) :
    ∃ i, a ≤ i ∧ i ≤ a + 3 * (M + 2) ∧ RotAt M s i u := by
  have ea := Nat.div_add_mod a (M + 2)
  have la := Nat.mod_lt a (show 0 < M + 2 by omega)
  generalize a / (M + 2) = b at *
  generalize a % (M + 2) = j at *
  have key : ∀ b' j', j' < M + 2 → RotAtB M s b' j' u → (b' = b ∧ j ≤ j') ∨ b' = b + 1 ∨
      b' = b + 2 ∨ (b' = b + 3 ∧ j' ≤ j) → ∃ i, a ≤ i ∧ i ≤ a + 3 * (M + 2) ∧ RotAt M s i u := by
    intro b' j' hj' hu' h
    refine ⟨(M + 2) * b' + j', ?_, ?_, (rot_at_mul hj').2 hu'⟩ <;>
    · rcases h with ⟨rfl, h⟩ | rfl | rfl | ⟨rfl, h⟩ <;> (try simp only [Nat.mul_add]) <;> omega
  have hmod : ∀ γ, γ < 3 → (b % 3 = γ ∨ (b + 1) % 3 = γ ∨ (b + 2) % 3 = γ) := by omega
  cases u with
  | J p =>
    obtain ⟨n, hn, rfl⟩ := hu
    rcases hmod (n % 3) (by omega) with h | h | h
    · rcases Nat.lt_or_ge n j with h' | h'
      · exact key (b + 3) n (by omega) ⟨rfl, hn, by omega⟩ (by omega)
      · exact key b n (by omega) ⟨rfl, hn, by omega⟩ (by omega)
    · exact key (b + 1) n (by omega) ⟨rfl, hn, by omega⟩ (by omega)
    · exact key (b + 2) n (by omega) ⟨rfl, hn, by omega⟩ (by omega)
  | x c =>
    have hc := ZMod.val_lt c
    rcases hmod ((c.val + 1) % 3) (by omega) with h | h | h
    · rcases Nat.lt_or_ge (M + b % 2) j with h' | h'
      · exact key (b + 3) (M + (b + 3) % 2) (by omega) ⟨by omega, rfl⟩ (by omega)
      · exact key b (M + b % 2) (by omega) ⟨by omega, rfl⟩ (by omega)
    · exact key (b + 1) (M + (b + 1) % 2) (by omega) ⟨by omega, rfl⟩ (by omega)
    · exact key (b + 2) (M + (b + 2) % 2) (by omega) ⟨by omega, rfl⟩ (by omega)
  | y c =>
    have hc := ZMod.val_lt c
    rcases hmod ((c.val + 1) % 3) (by omega) with h | h | h
    · rcases Nat.lt_or_ge (M + 1 - b % 2) j with h' | h'
      · exact key (b + 3) (M + 1 - (b + 3) % 2) (by omega) ⟨by omega, by omega⟩ (by omega)
      · exact key b (M + 1 - b % 2) (by omega) ⟨by omega, by omega⟩ (by omega)
    · exact key (b + 1) (M + 1 - (b + 1) % 2) (by omega) ⟨by omega, by omega⟩ (by omega)
    · exact key (b + 2) (M + 1 - (b + 2) % 2) (by omega) ⟨by omega, by omega⟩ (by omega)
  | X => exact hu.elim
  | Y => exact hu.elim

/-! ### Counting occurrences -/

/-- The indicator that `u` is the item `i`. -/
private noncomputable def rotE (M : ℕ) (s : ℤ) (i : ℕ) (u : LV) : ℝ :=
  if RotAt M s i u then 1 else 0

private theorem rotE_nonneg (M : ℕ) (s : ℤ) (i : ℕ) (u : LV) : 0 ≤ rotE M s i u := by
  unfold rotE; split_ifs <;> norm_num

private theorem rotE_le_one (M : ℕ) (s : ℤ) (i : ℕ) (u : LV) : rotE M s i u ≤ 1 := by
  unfold rotE; split_ifs <;> norm_num

private theorem rotE_of {i : ℕ} {u : LV} (h : RotAt M s i u) : rotE M s i u = 1 := by
  simp [rotE, h]

private theorem rotE_of_not {i : ℕ} {u : LV} (h : ¬ RotAt M s i u) : rotE M s i u = 0 := by
  simp [rotE, h]

/-- A sum over `n` blocks of length `B`. -/
private theorem rot_sum_blocks (B n : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ range (n * B), g i = ∑ b ∈ range n, ∑ j ∈ range B, g (B * b + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, Nat.mul_comm n B]

/-- Every vertex of the circle occurs exactly twice in one period. -/
private theorem rot_sum_E {u : LV} (hu : RotCirc M s u) :
    ∑ i ∈ range (6 * (M + 2)), rotE M s i u = 2 := by
  rw [rot_sum_blocks]
  have h1 : ∀ b, ∑ j ∈ range (M + 2), rotE M s ((M + 2) * b + j) u =
      ∑ j ∈ range (M + 2), if RotAtB M s b j u then (1 : ℝ) else 0 := fun b =>
    sum_congr rfl fun j hj => by rw [rotE]; simp only [rot_at_mul (mem_range.1 hj)]
  simp only [h1]
  -- a function of the block that is supported at one position
  have h2 : ∀ (P : ℕ → Prop) (pos : ℕ → ℕ), (∀ b, pos b < M + 2) →
      (∀ b j, j < M + 2 → (RotAtB M s b j u ↔ P b ∧ j = pos b)) →
      ∀ b, (∑ j ∈ range (M + 2), if RotAtB M s b j u then (1 : ℝ) else 0) =
        if P b then 1 else 0 := by
    intro P pos hpos h b
    rw [sum_eq_single (pos b)]
    · simp only [h b _ (hpos b), and_true]
    · intro j hj hne
      rw [ite_eq_right]
      rw [h b j (mem_range.1 hj)]
      exact fun h' => hne h'.2
    · intro h'
      exact absurd (mem_range.2 (hpos b)) h'
  have h3 : ∀ γ, γ < 3 → ∑ b ∈ range 6, (if b % 3 = γ then (1 : ℝ) else 0) = 2 := by
    intro γ hγ
    interval_cases γ <;> simp only [sum_range_succ, sum_range_zero] <;> norm_num
  have h4 : ∀ γ, γ < 3 → ∑ b ∈ range 6, (if (b + 2) % 3 = γ then (1 : ℝ) else 0) = 2 := by
    intro γ hγ
    interval_cases γ <;> simp only [sum_range_succ, sum_range_zero] <;> norm_num
  cases u with
  | J p =>
    obtain ⟨n, hn, rfl⟩ := hu
    simp only [h2 (fun b => b % 3 = n % 3) (fun _ => n) (fun _ => by omega) (fun b j hj => by
      simp only [RotAtB]; omega)]
    convert h3 (n % 3) (by omega)
  | x c =>
    simp only [h2 (fun b => (b + 2) % 3 = c.val) (fun b => M + b % 2) (fun _ => by omega)
      (fun b j hj => by simp only [RotAtB])]
    convert h4 _ (ZMod.val_lt c)
  | y c =>
    simp only [h2 (fun b => (b + 2) % 3 = c.val) (fun b => M + 1 - b % 2) (fun _ => by omega)
      (fun b j hj => by simp only [RotAtB]; omega)]
    convert h4 _ (ZMod.val_lt c)
  | X => exact hu.elim
  | Y => exact hu.elim

/-- In an interval of `3 (M + 2) - 1` items every vertex occurs at most once. -/
private theorem rot_sum_E_le (u : LV) {a n : ℕ} (hn : n + 1 ≤ a + 3 * (M + 2)) :
    ∑ i ∈ Ico a n, rotE M s i u ≤ 1 := by
  by_cases h : ∃ i ∈ Ico a n, RotAt M s i u
  · obtain ⟨i, hi, hu⟩ := h
    rw [sum_eq_single_of_mem i hi]
    · exact rotE_le_one M s i u
    · intro i' hi' hne
      refine rotE_of_not fun hu' => ?_
      rw [mem_Ico] at hi hi'
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := rot_at_far h hu' hu; omega
      · have := rot_at_far h hu hu'; omega
  · push Not at h
    rw [sum_eq_zero fun i hi => rotE_of_not (h i hi)]
    norm_num

private theorem rotE_add (M : ℕ) (s : ℤ) (i : ℕ) (u : LV) :
    rotE M s (i + 6 * (M + 2)) u = rotE M s i u := by
  unfold rotE; simp only [rot_at_add]

/-! ### Pairs of vertices at distance less than one block -/

/-- The number of occurrences of the pair `u`, `u'`, in this order, at distance less than one block
in one period; an item is half a pair with itself. -/
private noncomputable def rotCnt (M : ℕ) (s : ℤ) (u u' : LV) : ℝ :=
  ∑ i ∈ range (6 * (M + 2)), (rotE M s i u * rotE M s i u' / 2 +
    rotE M s i u * ∑ j ∈ Ico (i + 1) (i + (M + 2)), rotE M s j u')

private theorem rot_term_nonneg (M : ℕ) (s : ℤ) (u u' : LV) (i : ℕ) :
    0 ≤ rotE M s i u * rotE M s i u' / 2 +
      rotE M s i u * ∑ j ∈ Ico (i + 1) (i + (M + 2)), rotE M s j u' := by
  have h1 := rotE_nonneg M s i u
  have h2 := rotE_nonneg M s i u'
  have h3 : 0 ≤ ∑ j ∈ Ico (i + 1) (i + (M + 2)), rotE M s j u' :=
    sum_nonneg fun j _ => rotE_nonneg M s j u'
  positivity

private theorem rotCnt_nonneg (M : ℕ) (s : ℤ) (u u' : LV) : 0 ≤ rotCnt M s u u' :=
  sum_nonneg fun i _ => rot_term_nonneg M s u u' i

/-- An item `u` that is followed by `u'` at distance less than one block. -/
private theorem rot_term_ge {u u' : LV} {i j : ℕ} (hij : i < j) (hj : j < i + (M + 2))
    (hu : RotAt M s i u) (hu' : RotAt M s j u') :
    1 ≤ rotE M s i u * rotE M s i u' / 2 +
      rotE M s i u * ∑ j ∈ Ico (i + 1) (i + (M + 2)), rotE M s j u' := by
  have h2 := rotE_nonneg M s i u'
  have h3 : 1 ≤ ∑ j ∈ Ico (i + 1) (i + (M + 2)), rotE M s j u' := by
    rw [← rotE_of hu']
    exact single_le_sum (f := fun j => rotE M s j u') (fun j _ => rotE_nonneg M s j u')
      (mem_Ico.2 ⟨by omega, hj⟩)
  rw [rotE_of hu]
  linarith

private theorem rotCnt_self {u : LV} (hu : RotCirc M s u) : 1 ≤ rotCnt M s u u := by
  have h1 : ∑ i ∈ range (6 * (M + 2)), rotE M s i u / 2 ≤ rotCnt M s u u := by
    refine sum_le_sum fun i _ => ?_
    have h2 := rotE_nonneg M s i u
    have h3 : 0 ≤ ∑ j ∈ Ico (i + 1) (i + (M + 2)), rotE M s j u :=
      sum_nonneg fun j _ => rotE_nonneg M s j u
    have h4 : rotE M s i u * rotE M s i u = rotE M s i u := by
      unfold rotE; split_ifs <;> norm_num
    rw [h4]
    have := mul_nonneg h2 h3
    linarith
  rw [← sum_div, rot_sum_E hu] at h1
  linarith

/-- One occurrence of a pair, given by blocks and positions. -/
private theorem rot_cnt_one {u u' : LV} {b j b' j' : ℕ} (hb : b < 6) (hj : j < M + 2)
    (hj' : j' < M + 2) (hu : RotAtB M s b j u) (hu' : RotAtB M s b' j' u')
    (h : (b' = b ∧ j < j') ∨ (b' = b + 1 ∧ j' < j)) : 1 ≤ rotCnt M s u u' := by
  have h1 : (M + 2) * b + j < 6 * (M + 2) := by nlinarith
  have h2 : (1 : ℝ) ≤ _ := rot_term_ge (M := M) (s := s) (i := (M + 2) * b + j)
    (j := (M + 2) * b' + j')
    (by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> (try simp only [Nat.mul_add]) <;> omega)
    (by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> (try simp only [Nat.mul_add]) <;> omega)
    ((rot_at_mul hj).2 hu) ((rot_at_mul hj').2 hu')
  exact h2.trans (single_le_sum (fun i _ => rot_term_nonneg M s u u' i) (mem_range.2 h1))

/-- Two occurrences of a pair, three blocks apart. -/
private theorem rot_cnt_two {u u' : LV} {b : ℕ} (hb : b < 3)
    (h : ∀ c, c = b ∨ c = b + 3 → ∃ j b' j', j < M + 2 ∧ j' < M + 2 ∧ RotAtB M s c j u ∧
      RotAtB M s b' j' u' ∧ ((b' = c ∧ j < j') ∨ (b' = c + 1 ∧ j' < j))) :
    2 ≤ rotCnt M s u u' := by
  have h1 : ∀ c, c = b ∨ c = b + 3 → ∃ j, j < M + 2 ∧ 1 ≤
      rotE M s ((M + 2) * c + j) u * rotE M s ((M + 2) * c + j) u' / 2 +
      rotE M s ((M + 2) * c + j) u * ∑ k ∈ Ico ((M + 2) * c + j + 1)
        ((M + 2) * c + j + (M + 2)), rotE M s k u' := by
    intro c hc
    obtain ⟨j, b', j', hj, hj', hu, hu', h⟩ := h c hc
    exact ⟨j, hj, rot_term_ge (j := (M + 2) * b' + j')
      (by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> (try simp only [Nat.mul_add]) <;> omega)
      (by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> (try simp only [Nat.mul_add]) <;> omega)
      ((rot_at_mul hj).2 hu) ((rot_at_mul hj').2 hu')⟩
  obtain ⟨j1, hj1, h2⟩ := h1 b (Or.inl rfl)
  obtain ⟨j2, hj2, h3⟩ := h1 (b + 3) (Or.inr rfl)
  have l1 : (M + 2) * b + j1 < 6 * (M + 2) := by nlinarith
  have l2 : (M + 2) * (b + 3) + j2 < 6 * (M + 2) := by nlinarith
  have l3 : (M + 2) * b + j1 ≠ (M + 2) * (b + 3) + j2 := by
    simp only [Nat.mul_add]; omega
  generalize (M + 2) * b + j1 = i1 at *
  generalize (M + 2) * (b + 3) + j2 = i2 at *
  have h4 : ∑ i ∈ ({i1, i2} : Finset ℕ), (rotE M s i u * rotE M s i u' / 2 +
      rotE M s i u * ∑ j ∈ Ico (i + 1) (i + (M + 2)), rotE M s j u') ≤ rotCnt M s u u' := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => rot_term_nonneg M s u u' i
    intro i hi
    rcases mem_insert.1 hi with rfl | hi
    · exact mem_range.2 l1
    · rw [mem_singleton.1 hi]; exact mem_range.2 l2
  rw [sum_pair l3] at h4
  linarith

/-- The indicator of the vertex `w`. -/
private noncomputable def rotI (w u : LV) : ℝ := if u = w then 1 else 0

/-- Consecutive hexagon vertices with the same letter; these pairs occur only once on the circle. -/
private noncomputable def rotDD (u u' : LV) : ℝ :=
  rotI (.x 0) u * rotI (.x 1) u' + rotI (.x 1) u * rotI (.x 2) u' + rotI (.x 2) u * rotI (.x 0) u' +
  rotI (.y 0) u * rotI (.y 1) u' + rotI (.y 1) u * rotI (.y 2) u' + rotI (.y 2) u * rotI (.y 0) u'

private theorem rot_zmod_cases (c : ZMod 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  revert c; decide

private theorem rot_zmod_ne : (0 : ZMod 3) ≠ 1 ∧ (1 : ZMod 3) ≠ 0 ∧ (0 : ZMod 3) ≠ 2 ∧
    (2 : ZMod 3) ≠ 0 ∧ (1 : ZMod 3) ≠ 2 ∧ (2 : ZMod 3) ≠ 1 := by decide

private theorem rot_zmod_add : (0 : ZMod 3) + 1 = 1 ∧ (1 : ZMod 3) + 1 = 2 ∧
    (2 : ZMod 3) + 1 = 0 := by decide

private theorem rotDD_nonneg (u u' : LV) : 0 ≤ rotDD u u' := by
  have h : ∀ w u, 0 ≤ rotI w u := fun w u => by unfold rotI; split_ifs <;> norm_num
  have h2 : ∀ w u w' u', 0 ≤ rotI w u * rotI w' u' := fun w u w' u' => mul_nonneg (h w u) (h w' u')
  unfold rotDD
  linarith [h2 (.x 0) u (.x 1) u', h2 (.x 1) u (.x 2) u', h2 (.x 2) u (.x 0) u',
    h2 (.y 0) u (.y 1) u', h2 (.y 1) u (.y 2) u', h2 (.y 2) u (.y 0) u']

private theorem rotDD_x (c : ZMod 3) : rotDD (.x c) (.x (c + 1)) = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := rot_zmod_ne
  obtain ⟨a1, a2, a3⟩ := rot_zmod_add
  obtain rfl | rfl | rfl := rot_zmod_cases c <;>
    simp only [rotDD, rotI, LV.x.injEq, reduceCtorEq, a1, a2, a3, h1, h2, h3, h4, h5, h6,
      ite_true, ite_false] <;> norm_num

private theorem rotDD_y (c : ZMod 3) : rotDD (.y c) (.y (c + 1)) = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := rot_zmod_ne
  obtain ⟨a1, a2, a3⟩ := rot_zmod_add
  obtain rfl | rfl | rfl := rot_zmod_cases c <;>
    simp only [rotDD, rotI, LV.y.injEq, reduceCtorEq, a1, a2, a3, h1, h2, h3, h4, h5, h6,
      ite_true, ite_false] <;> norm_num

/-- Existence of blocks with prescribed residues. -/
private theorem rot_block (γ ε : ℕ) (hγ : γ < 3) (hε : ε < 2) :
    ∃ b, b < 6 ∧ (b + 2) % 3 = γ ∧ b % 2 = ε := by
  interval_cases γ <;> interval_cases ε
  · exact ⟨4, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨3, by norm_num⟩

/-- The statement of the pair inequality: `u` and `u'` occur, in some order, at least twice at
distance less than one block, unless they are adjacent or are hexagon vertices with the same
letter. -/
private def RotPair (M : ℕ) (s : ℤ) (u u' : LV) : Prop :=
  2 - 2 * (if LV.Adj u u' then 1 else 0) - rotDD u u' - rotDD u' u ≤
    rotCnt M s u u' + rotCnt M s u' u

private theorem rotPair_symm {u u' : LV} (h : RotPair M s u u') : RotPair M s u' u := by
  unfold RotPair at h ⊢
  have : LV.Adj u u' ↔ LV.Adj u' u := ⟨rot_adj_symm, rot_adj_symm⟩
  simp only [this] at h
  linarith

private theorem rotPair_of_adj {u u' : LV} (h : LV.Adj u u') : RotPair M s u u' := by
  unfold RotPair
  simp only [h, ite_true]
  linarith [rotCnt_nonneg M s u u', rotCnt_nonneg M s u' u, rotDD_nonneg u u', rotDD_nonneg u' u]

private theorem rotPair_of_two {u u' : LV} (h : 2 ≤ rotCnt M s u u') :
    RotPair M s u u' := by
  unfold RotPair
  have : (0 : ℝ) ≤ if LV.Adj u u' then 1 else 0 := by split_ifs <;> norm_num
  linarith [rotCnt_nonneg M s u' u, rotDD_nonneg u u', rotDD_nonneg u' u]

private theorem rotPair_of_one {u u' : LV} (h : 1 ≤ rotCnt M s u u')
    (h' : 1 ≤ rotCnt M s u' u) : RotPair M s u u' := by
  unfold RotPair
  have : (0 : ℝ) ≤ if LV.Adj u u' then 1 else 0 := by split_ifs <;> norm_num
  linarith [rotDD_nonneg u u', rotDD_nonneg u' u]

private theorem rotPair_of_DD {u u' : LV} (h : 1 ≤ rotCnt M s u u')
    (h' : rotDD u u' = 1) : RotPair M s u u' := by
  unfold RotPair
  have : (0 : ℝ) ≤ if LV.Adj u u' then 1 else 0 := by split_ifs <;> norm_num
  linarith [rotCnt_nonneg M s u' u, rotDD_nonneg u' u]

/-- Two border vertices, in the order in which they occur on the circle. -/
private theorem rot_cnt_JJ {n n' : ℕ} (hn : n < M) (hn' : n' < M)
    (h : (n < n' ∧ n' % 3 = n % 3) ∨ (n' < n ∧ n' % 3 = (n + 1) % 3)) :
    2 ≤ rotCnt M s (.J (n + 3 * s)) (.J (n' + 3 * s)) := by
  refine rot_cnt_two (b := n % 3) (by omega) fun c hc => ?_
  rcases h with h | h
  · exact ⟨n, c, n', by omega, by omega, ⟨rfl, hn, by omega⟩, ⟨rfl, hn', by omega⟩, by omega⟩
  · exact ⟨n, c + 1, n', by omega, by omega, ⟨rfl, hn, by omega⟩, ⟨rfl, hn', by omega⟩, by omega⟩

private theorem rot_cnt_Jx {n : ℕ} {c : ZMod 3} (hn : n < M) (h : c.val = (n + 2) % 3) :
    2 ≤ rotCnt M s (.J (n + 3 * s)) (.x c) := by
  refine rot_cnt_two (b := n % 3) (by omega) fun b hb => ?_
  exact ⟨n, b, M + b % 2, by omega, by omega, ⟨rfl, hn, by omega⟩, ⟨by omega, rfl⟩, by omega⟩

private theorem rot_cnt_Jy {n : ℕ} {c : ZMod 3} (hn : n < M) (h : c.val = (n + 2) % 3) :
    2 ≤ rotCnt M s (.J (n + 3 * s)) (.y c) := by
  refine rot_cnt_two (b := n % 3) (by omega) fun b hb => ?_
  exact ⟨n, b, M + 1 - b % 2, by omega, by omega, ⟨rfl, hn, by omega⟩, ⟨by omega, by omega⟩,
    by omega⟩

private theorem rot_cnt_xJ {n : ℕ} {c : ZMod 3} (hn : n < M) (h : c.val = (n + 1) % 3) :
    2 ≤ rotCnt M s (.x c) (.J (n + 3 * s)) := by
  refine rot_cnt_two (b := (n + 2) % 3) (by omega) fun b hb => ?_
  exact ⟨M + b % 2, b + 1, n, by omega, by omega, ⟨by omega, rfl⟩, ⟨rfl, hn, by omega⟩, by omega⟩

private theorem rot_cnt_yJ {n : ℕ} {c : ZMod 3} (hn : n < M) (h : c.val = (n + 1) % 3) :
    2 ≤ rotCnt M s (.y c) (.J (n + 3 * s)) := by
  refine rot_cnt_two (b := (n + 2) % 3) (by omega) fun b hb => ?_
  exact ⟨M + 1 - b % 2, b + 1, n, by omega, by omega, ⟨by omega, by omega⟩, ⟨rfl, hn, by omega⟩,
    by omega⟩

private theorem rot_cnt_xy (M : ℕ) (s : ℤ) (c : ZMod 3) : 1 ≤ rotCnt M s (.x c) (.y c) := by
  obtain ⟨b, hb, h1, h2⟩ := rot_block c.val 0 (ZMod.val_lt c) (by norm_num)
  exact rot_cnt_one (b := b) (j := M) (b' := b) (j' := M + 1) hb (by omega) (by omega)
    ⟨h1, by omega⟩ ⟨h1, by omega⟩ (by omega)

private theorem rot_cnt_yx (M : ℕ) (s : ℤ) (c : ZMod 3) : 1 ≤ rotCnt M s (.y c) (.x c) := by
  obtain ⟨b, hb, h1, h2⟩ := rot_block c.val 1 (ZMod.val_lt c) (by norm_num)
  exact rot_cnt_one (b := b) (j := M) (b' := b) (j' := M + 1) hb (by omega) (by omega)
    ⟨h1, by omega⟩ ⟨h1, by omega⟩ (by omega)

private theorem rot_val_succ (c : ZMod 3) : (c + 1).val = (c.val + 1) % 3 := by
  rw [ZMod.val_add]; rfl

private theorem rot_cnt_xx (M : ℕ) (s : ℤ) (c : ZMod 3) : 1 ≤ rotCnt M s (.x c) (.x (c + 1)) := by
  obtain ⟨b, hb, h1, h2⟩ := rot_block c.val 1 (ZMod.val_lt c) (by norm_num)
  have h3 := rot_val_succ c
  exact rot_cnt_one (b := b) (j := M + 1) (b' := b + 1) (j' := M) hb (by omega) (by omega)
    ⟨h1, by omega⟩ ⟨by omega, by omega⟩ (by omega)

private theorem rot_cnt_yy (M : ℕ) (s : ℤ) (c : ZMod 3) : 1 ≤ rotCnt M s (.y c) (.y (c + 1)) := by
  obtain ⟨b, hb, h1, h2⟩ := rot_block c.val 0 (ZMod.val_lt c) (by norm_num)
  have h3 := rot_val_succ c
  exact rot_cnt_one (b := b) (j := M + 1) (b' := b + 1) (j' := M) hb (by omega) (by omega)
    ⟨h1, by omega⟩ ⟨by omega, by omega⟩ (by omega)

/-- Two elements of `ZMod 3` are equal or consecutive. -/
private theorem rot_zmod_three (c d : ZMod 3) : c = d ∨ d = c + 1 ∨ c = d + 1 := by
  revert c d; decide

/-- Every pair of vertices of the circle which are not adjacent occurs twice, except the pairs
of hexagon vertices with the same letter, which occur once. -/
private theorem rot_pair {u u' : LV} (hu : RotCirc M s u) (hu' : RotCirc M s u') :
    RotPair M s u u' := by
  by_cases hadj : LV.Adj u u'
  · exact rotPair_of_adj hadj
  have hself : u = u' → RotPair M s u u' := by
    rintro rfl
    exact rotPair_of_one (rotCnt_self hu) (rotCnt_self hu)
  have hJx : ∀ n < M, ∀ c : ZMod 3, ¬ RotAdj (.J (n + 3 * s)) (.x c) →
      RotPair M s (.J (n + 3 * s)) (.x c) := by
    intro n hn c hadj
    simp only [RotAdj] at hadj
    have hc := ZMod.val_lt c
    rcases (by omega : c.val = (n + 2) % 3 ∨ c.val = (n + 1) % 3) with h | h
    · exact rotPair_of_two (rot_cnt_Jx hn h)
    · exact rotPair_symm (rotPair_of_two (rot_cnt_xJ hn h))
  have hJy : ∀ n < M, ∀ c : ZMod 3, ¬ RotAdj (.J (n + 3 * s)) (.y c) →
      RotPair M s (.J (n + 3 * s)) (.y c) := by
    intro n hn c hadj
    simp only [RotAdj] at hadj
    have hc := ZMod.val_lt c
    rcases (by omega : c.val = (n + 2) % 3 ∨ c.val = (n + 1) % 3) with h | h
    · exact rotPair_of_two (rot_cnt_Jy hn h)
    · exact rotPair_symm (rotPair_of_two (rot_cnt_yJ hn h))
  rw [rot_adj_iff] at hadj
  cases u with
  | J p =>
    obtain ⟨n, hn, rfl⟩ := hu
    cases u' with
    | J q =>
      obtain ⟨n', hn', rfl⟩ := hu'
      simp only [RotAdj] at hadj
      rcases (by omega : n = n' ∨ ((n < n' ∧ n' % 3 = n % 3) ∨ (n' < n ∧ n' % 3 = (n + 1) % 3)) ∨
        ((n' < n ∧ n % 3 = n' % 3) ∨ (n < n' ∧ n % 3 = (n' + 1) % 3))) with h | h | h
      · exact hself (by rw [h])
      · exact rotPair_of_two (rot_cnt_JJ hn hn' h)
      · exact rotPair_symm (rotPair_of_two (rot_cnt_JJ hn' hn h))
    | x c => exact hJx n hn c hadj
    | y c => exact hJy n hn c hadj
    | X => exact hu'.elim
    | Y => exact hu'.elim
  | x c =>
    cases u' with
    | J q =>
      obtain ⟨n, hn, rfl⟩ := hu'
      exact rotPair_symm (hJx n hn c hadj)
    | x d =>
      rcases rot_zmod_three c d with h | rfl | rfl
      · exact hself (by rw [h])
      · exact rotPair_of_DD (rot_cnt_xx M s c) (rotDD_x c)
      · exact rotPair_symm (rotPair_of_DD (rot_cnt_xx M s d) (rotDD_x d))
    | y d =>
      simp only [RotAdj, not_not] at hadj
      obtain rfl : c = d := ZMod.val_injective 3 hadj
      exact rotPair_of_one (rot_cnt_xy M s c) (rot_cnt_yx M s c)
    | X => exact hu'.elim
    | Y => exact hu'.elim
  | y c =>
    cases u' with
    | J q =>
      obtain ⟨n, hn, rfl⟩ := hu'
      exact rotPair_symm (hJy n hn c hadj)
    | x d =>
      simp only [RotAdj, not_not] at hadj
      obtain rfl : c = d := ZMod.val_injective 3 hadj
      exact rotPair_of_one (rot_cnt_yx M s c) (rot_cnt_xy M s c)
    | y d =>
      rcases rot_zmod_three c d with h | rfl | rfl
      · exact hself (by rw [h])
      · exact rotPair_of_DD (rot_cnt_yy M s c) (rotDD_y c)
      · exact rotPair_symm (rotPair_of_DD (rot_cnt_yy M s d) (rotDD_y d))
    | X => exact hu'.elim
    | Y => exact hu'.elim
  | X => exact hu.elim
  | Y => exact hu.elim

section

variable {V : Type*} [Fintype V]

/-! ### Arcs -/

/-- A telescoping sum over an interval. -/
private theorem rot_telescope (g : ℕ → ℝ) {c d : ℕ} (h : c ≤ d) :
    ∑ i ∈ Ico c d, (g (i + 1) - g i) = g d - g c := by
  induction d, h using Nat.le_induction with
  | base => simp
  | succ d h ih => rw [sum_Ico_succ_top h, ih]; ring

/-- The edge form is linear in the second argument. -/
private theorem rot_Q_sum_right (W : WG V) (g : V → ℝ) (R : Finset ℕ) (θ : ℕ → ℝ) (F : ℕ → V → ℝ) :
    W.Q g (fun v => ∑ i ∈ R, θ i * F i v) = ∑ i ∈ R, θ i * W.Q g (F i) := by
  unfold WG.Q
  simp only [W.nb_sum R (fun i v => θ i * F i v), W.nb_smul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => by ring

/-- The cost of an arc: a function `C + ∑ θ i * F i` whose items `F i` are taken from the left until
the mass `K` is reached. -/
private theorem rot_arc (W : WG V) (C : V → ℝ) (F : ℕ → V → ℝ) (ω κ : ℕ → ℝ) {a n B : ℕ} {K r : ℝ}
    (hω : ∀ i, ω i = W.mass (F i)) (hF : ∀ i v, 0 ≤ F i v) (hκ : ∀ i, 0 ≤ κ i) (hK : 0 ≤ K)
    (han : a ≤ n) (hn : pS ω a + K ≤ pS ω n)
    (hQ0 : ∀ i j, i ≤ j → j < i + B → W.Q (F i) (F j) = 0)
    (hQC : ∀ i, W.Q C (F i) ≤ κ i * ω i) (hCC : W.Q C C ≤ 2 * r) :
    ∃ θ : ℕ → ℝ, (∀ i, 0 ≤ θ i) ∧ (∀ i, θ i ≤ 1) ∧
      W.mass (fun v => C v + ∑ i ∈ Ico a n, θ i * F i v) = W.mass C + K ∧
      W.Q (fun v => C v + ∑ i ∈ Ico a n, θ i * F i v)
          (fun v => C v + ∑ i ∈ Ico a n, θ i * F i v) ≤
        2 * (∑ i ∈ Ico a n, ω i * max 0 (pS ω a + K - pS ω (i + B)) +
          ∑ i ∈ Ico a n, (if pS ω i < pS ω a + K then κ i * ω i else 0) + r) := by
  have h0 : ∀ i, 0 ≤ ω i := fun i => by rw [hω]; exact W.mass_nonneg (hF i)
  set t := pS ω a + K with ht
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℝ, ∀ i, m i = min (pS ω (i + 1)) t - min (pS ω i) t :=
    ⟨_, fun _ => rfl⟩
  have hm0 : ∀ i, 0 ≤ m i := fun i => by
    rw [hm, sub_nonneg]
    exact min_le_min_right t (pS_mono h0 (Nat.le_succ i))
  have hm1 : ∀ i, m i ≤ ω i := fun i => by
    rw [hm, pS_succ]
    have := h0 i
    rcases le_total (pS ω i) t with h | h
    · rw [min_eq_left h]; linarith [min_le_left (pS ω i + ω i) t]
    · rw [min_eq_right h]; linarith [min_le_right (pS ω i + ω i) t]
  have hm2 : ∀ i, ¬ pS ω i < t → m i = 0 := fun i h => by
    have h1 := not_lt.1 h
    have h2 : t ≤ pS ω (i + 1) := h1.trans (pS_mono h0 (Nat.le_succ i))
    rw [hm, min_eq_right h1, min_eq_right h2, sub_self]
  have hsum : ∀ c d, c ≤ d → ∑ i ∈ Ico c d, m i = min (pS ω d) t - min (pS ω c) t := by
    intro c d h
    rw [← rot_telescope (fun i => min (pS ω i) t) h]
    exact sum_congr rfl fun i _ => hm i
  have hθω : ∀ i, m i / ω i * ω i = m i := fun i => by
    rcases eq_or_ne (ω i) 0 with h | h
    · have h1 := hm0 i
      have h2 := hm1 i
      rw [h] at h2
      rw [h, mul_zero]; linarith
    · exact div_mul_cancel₀ _ h
  have hθ0 : ∀ i, 0 ≤ m i / ω i := fun i => div_nonneg (hm0 i) (h0 i)
  refine ⟨fun i => m i / ω i, hθ0, fun i => div_le_one_of_le₀ (hm1 i) (h0 i), ?_, ?_⟩
  · rw [W.mass_add, W.mass_sum]
    simp only [W.mass_smul, ← hω, hθω]
    rw [hsum a n han, min_eq_right hn, min_eq_left (by linarith)]
    ring
  · have e1 : W.Q (fun v => C v + ∑ i ∈ Ico a n, m i / ω i * F i v)
          (fun v => C v + ∑ i ∈ Ico a n, m i / ω i * F i v) =
        W.Q C C + 2 * W.Q C (fun v => ∑ i ∈ Ico a n, m i / ω i * F i v) +
          W.Q (fun v => ∑ i ∈ Ico a n, m i / ω i * F i v)
            (fun v => ∑ i ∈ Ico a n, m i / ω i * F i v) := by
      rw [W.Q_add_left, W.Q_add_right, W.Q_add_right,
        W.Q_comm (fun v => ∑ i ∈ Ico a n, m i / ω i * F i v) C]
      ring
    have e2 : W.Q C (fun v => ∑ i ∈ Ico a n, m i / ω i * F i v) ≤
        ∑ i ∈ Ico a n, (if pS ω i < t then κ i * ω i else 0) := by
      rw [rot_Q_sum_right W C (Ico a n) (fun i => m i / ω i) F]
      refine sum_le_sum fun i _ => ?_
      have h1 : m i / ω i * W.Q C (F i) ≤ κ i * m i := by
        refine (mul_le_mul_of_nonneg_left (hQC i) (hθ0 i)).trans (le_of_eq ?_)
        rw [mul_left_comm, hθω]
      refine h1.trans ?_
      split_ifs with h
      · exact mul_le_mul_of_nonneg_left (hm1 i) (hκ i)
      · rw [hm2 i h, mul_zero]
    have hQ1 : ∀ i j, m i / ω i * (m j / ω j * W.Q (F i) (F j)) ≤
        (if i + B ≤ j then m i * m j else 0) + (if j + B ≤ i then m j * m i else 0) := by
      intro i j
      have hp1 : 0 ≤ (if i + B ≤ j then m i * m j else 0) := by
        split_ifs
        · exact mul_nonneg (hm0 i) (hm0 j)
        · exact le_rfl
      have hp2 : 0 ≤ (if j + B ≤ i then m j * m i else 0) := by
        split_ifs
        · exact mul_nonneg (hm0 j) (hm0 i)
        · exact le_rfl
      have hle : m i / ω i * (m j / ω j * W.Q (F i) (F j)) ≤ m i * m j := by
        have h1 : W.Q (F i) (F j) ≤ ω i * ω j := by
          rw [hω, hω]; exact W.Q_le_mul (hF i) (hF j)
        have h2 : m i / ω i * (m j / ω j * W.Q (F i) (F j)) ≤
            m i / ω i * (m j / ω j * (ω i * ω j)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (hθ0 j)) (hθ0 i)
        refine h2.trans (le_of_eq ?_)
        calc m i / ω i * (m j / ω j * (ω i * ω j))
            = (m i / ω i * ω i) * (m j / ω j * ω j) := by ring
          _ = m i * m j := by rw [hθω, hθω]
      rcases le_total i j with h | h
      · by_cases h1 : i + B ≤ j
        · rw [ite_eq_left h1]; linarith
        · rw [hQ0 i j h (by omega), mul_zero, mul_zero]; linarith
      · by_cases h1 : j + B ≤ i
        · rw [ite_eq_left h1, mul_comm (m j)]; linarith
        · rw [W.Q_comm, hQ0 j i h (by omega), mul_zero, mul_zero]; linarith
    have hin : ∀ i, ∑ j ∈ Ico a n, (if i + B ≤ j then m i * m j else 0) ≤
        ω i * max 0 (t - pS ω (i + B)) := by
      intro i
      have h1 : ∑ j ∈ Ico a n, (if i + B ≤ j then m i * m j else 0) =
          m i * ∑ j ∈ (Ico a n).filter (fun j => i + B ≤ j), m j := by
        rw [sum_filter, mul_sum]
        exact sum_congr rfl fun j _ => by split_ifs <;> simp
      have h2 : ∑ j ∈ (Ico a n).filter (fun j => i + B ≤ j), m j ≤ max 0 (t - pS ω (i + B)) := by
        rcases Nat.lt_or_ge n (i + B) with h | h
        · rw [filter_eq_empty_iff.2 fun j hj => by have := (mem_Ico.1 hj).2; omega, sum_empty]
          exact le_max_left _ _
        · have h3 : ∑ j ∈ (Ico a n).filter (fun j => i + B ≤ j), m j ≤
              ∑ j ∈ Ico (i + B) n, m j := by
            refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => hm0 j
            rw [mem_filter, mem_Ico] at hj
            exact mem_Ico.2 ⟨hj.2, hj.1.2⟩
          refine h3.trans ?_
          rw [hsum _ _ h, min_eq_right hn]
          rcases le_total (pS ω (i + B)) t with h4 | h4
          · rw [min_eq_left h4]; exact le_max_right _ _
          · rw [min_eq_right h4, sub_self]; exact le_max_left _ _
      rw [h1]
      exact mul_le_mul (hm1 i) h2 (sum_nonneg fun j _ => hm0 j) (h0 i)
    have e3 : W.Q (fun v => ∑ i ∈ Ico a n, m i / ω i * F i v)
        (fun v => ∑ i ∈ Ico a n, m i / ω i * F i v) ≤
        2 * ∑ i ∈ Ico a n, ω i * max 0 (t - pS ω (i + B)) := by
      rw [W.Q_comm, rot_Q_sum_right W _ (Ico a n) (fun i => m i / ω i) F]
      have h1 : ∀ i, m i / ω i * W.Q (fun v => ∑ i ∈ Ico a n, m i / ω i * F i v) (F i) =
          ∑ j ∈ Ico a n, m i / ω i * (m j / ω j * W.Q (F i) (F j)) := fun i => by
        rw [W.Q_comm, rot_Q_sum_right W (F i) (Ico a n) (fun i => m i / ω i) F, mul_sum]
      simp only [h1]
      have h2 : ∑ i ∈ Ico a n, ∑ j ∈ Ico a n, m i / ω i * (m j / ω j * W.Q (F i) (F j)) ≤
          ∑ i ∈ Ico a n, ∑ j ∈ Ico a n, (if i + B ≤ j then m i * m j else 0) +
          ∑ i ∈ Ico a n, ∑ j ∈ Ico a n, (if j + B ≤ i then m j * m i else 0) := by
        rw [← sum_add_distrib]
        refine sum_le_sum fun i _ => ?_
        rw [← sum_add_distrib]
        exact sum_le_sum fun j _ => hQ1 i j
      rw [sum_comm (f := fun i j => if j + B ≤ i then m j * m i else 0), ← two_mul] at h2
      refine h2.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hin i) (by norm_num))
    rw [e1]
    linarith

/-! ### Weights of the items -/

/-- The weight of the item `i`. -/
private noncomputable def rotW (W : WG V) (f : V → LV) (M : ℕ) (s : ℤ) (i : ℕ) : ℝ :=
  W.mass (fun v => rotE M s i (f v))

/-- The sum of the masses of the `x c`. -/
private noncomputable def rotX (W : WG V) (f : V → LV) : ℝ :=
  fib W f (.x 0) + fib W f (.x 1) + fib W f (.x 2)

/-- The sum of the masses of the `y c`. -/
private noncomputable def rotY (W : WG V) (f : V → LV) : ℝ :=
  fib W f (.y 0) + fib W f (.y 1) + fib W f (.y 2)

/-- The indicator of the vertices `x c`. -/
private noncomputable def rotIx (u : LV) : ℝ := rotI (.x 0) u + rotI (.x 1) u + rotI (.x 2) u

/-- The indicator of the vertices `y c`. -/
private noncomputable def rotIy (u : LV) : ℝ := rotI (.y 0) u + rotI (.y 1) u + rotI (.y 2) u

private theorem rotI_nonneg (w u : LV) : 0 ≤ rotI w u := by unfold rotI; split_ifs <;> norm_num

private theorem rotI_X (u : LV) : rotI .X u = (match u with | .X => 1 | _ => 0 : ℝ) := by
  cases u <;> simp [rotI]

private theorem rotI_Y (u : LV) : rotI .Y u = (match u with | .Y => 1 | _ => 0 : ℝ) := by
  cases u <;> simp [rotI]

private theorem rotIx_eq (u : LV) : rotIx u = (match u with | .x _ => 1 | _ => 0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := rot_zmod_ne
  cases u with
  | x c =>
    obtain rfl | rfl | rfl := rot_zmod_cases c <;>
      simp only [rotIx, rotI, LV.x.injEq, h1, h2, h3, h4, h5, h6, ite_true, ite_false] <;> norm_num
  | _ => simp [rotIx, rotI]

private theorem rotIy_eq (u : LV) : rotIy u = (match u with | .y _ => 1 | _ => 0 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := rot_zmod_ne
  cases u with
  | y c =>
    obtain rfl | rfl | rfl := rot_zmod_cases c <;>
      simp only [rotIy, rotI, LV.y.injEq, h1, h2, h3, h4, h5, h6, ite_true, ite_false] <;> norm_num
  | _ => simp [rotIy, rotI]

private theorem rot_fib (W : WG V) (f : V → LV) (w : LV) :
    fib W f w = W.mass (fun v => rotI w (f v)) := rfl

private theorem rot_mass_Ix (W : WG V) (f : V → LV) : W.mass (fun v => rotIx (f v)) = rotX W f := by
  unfold rotIx rotX
  rw [W.mass_add, W.mass_add]; rfl

private theorem rot_mass_Iy (W : WG V) (f : V → LV) : W.mass (fun v => rotIy (f v)) = rotY W f := by
  unfold rotIy rotY
  rw [W.mass_add, W.mass_add]; rfl

/-- The factor of the hexagon vertices in the cost of an arc, as a function on the vertices. -/
private noncomputable def rotKv (p q : ℝ) (u : LV) : ℝ := p * rotIx u + q * rotIy u

/-- The factor of the hexagon vertices in the cost of an arc, as a function on the items. -/
private noncomputable def rotK (M : ℕ) (p q : ℝ) (i : ℕ) : ℝ :=
  if i % (M + 2) < M then 0 else if (i % (M + 2) + i / (M + 2)) % 2 = M % 2 then p else q

private theorem rotK_nonneg (M : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (i : ℕ) :
    0 ≤ rotK M p q i := by
  unfold rotK; split_ifs <;> first | exact le_rfl | assumption

private theorem rotK_add (M : ℕ) (p q : ℝ) (i : ℕ) :
    rotK M p q (i + 6 * (M + 2)) = rotK M p q i := by
  unfold rotK
  rw [Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right]
  have : (i % (M + 2) + (i / (M + 2) + 6)) % 2 = (i % (M + 2) + i / (M + 2)) % 2 := by omega
  rw [this]

/-- The two versions of the factor agree on every item. -/
private theorem rotK_mul (M : ℕ) (s : ℤ) (p q : ℝ) (i : ℕ) (u : LV) :
    rotK M p q i * rotE M s i u = rotE M s i u * rotKv p q u := by
  by_cases h : RotAt M s i u
  · rw [rotE_of h, one_mul, mul_one]
    unfold RotAt at h
    unfold rotK rotKv
    rw [rotIx_eq, rotIy_eq]
    generalize i / (M + 2) = b at *
    generalize i % (M + 2) = j at *
    cases u <;> simp only [RotAtB] at h
    · rw [ite_eq_left (by omega)]; ring
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  · rw [rotE_of_not h]; ring

private theorem rotKv_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (u : LV) : 0 ≤ rotKv p q u := by
  unfold rotKv rotIx rotIy
  have := rotI_nonneg
  have h1 := add_nonneg (add_nonneg (this (.x 0) u) (this (.x 1) u)) (this (.x 2) u)
  have h2 := add_nonneg (add_nonneg (this (.y 0) u) (this (.y 1) u)) (this (.y 2) u)
  exact add_nonneg (mul_nonneg hp h1) (mul_nonneg hq h2)

private theorem rot_mass_Kv (W : WG V) (f : V → LV) (p q : ℝ) :
    W.mass (fun v => rotKv p q (f v)) = p * rotX W f + q * rotY W f := by
  unfold rotKv
  rw [W.mass_add, W.mass_smul, W.mass_smul, rot_mass_Ix, rot_mass_Iy]

private theorem rotW_nonneg (W : WG V) (f : V → LV) (M : ℕ) (s : ℤ) (i : ℕ) : 0 ≤ rotW W f M s i :=
  W.mass_nonneg fun v => rotE_nonneg M s i (f v)

private theorem rotW_add (W : WG V) (f : V → LV) (M : ℕ) (s : ℤ) (i : ℕ) :
    rotW W f M s (i + 6 * (M + 2)) = rotW W f M s i := by
  unfold rotW; simp only [rotE_add]

/-- The weight of the hexagon vertices at the item `i`, as an integral. -/
private theorem rot_K_mul_W (W : WG V) (f : V → LV) (M : ℕ) (s : ℤ) (p q : ℝ) (i : ℕ) :
    rotK M p q i * rotW W f M s i = W.mass (fun v => rotE M s i (f v) * rotKv p q (f v)) := by
  unfold rotW
  rw [← W.mass_smul]
  simp only [rotK_mul]

/-- Every vertex is one of the centres or lies on the circle. -/
private def RotRange (f : V → LV) (M : ℕ) (s : ℤ) : Prop :=
  ∀ v, f v = .X ∨ f v = .Y ∨ RotCirc M s (f v)

/-- The indicator of the circle. -/
private noncomputable def rotO (u : LV) : ℝ := 1 - rotI .X u - rotI .Y u

private theorem rotO_X : rotO .X = 0 := by simp [rotO, rotI]
private theorem rotO_Y : rotO .Y = 0 := by simp [rotO, rotI]

private theorem rotO_of {u : LV} (hu : RotCirc M s u) : rotO u = 1 := by
  cases u with
  | X => exact hu.elim
  | Y => exact hu.elim
  | _ => simp [rotO, rotI]

private theorem rot_mass_O (W : WG V) (f : V → LV) :
    W.mass (fun v => rotO (f v)) = 1 - fib W f .X - fib W f .Y := by
  unfold rotO
  rw [W.mass_sub, W.mass_sub, W.mass_const]; rfl

private theorem rotE_X (M : ℕ) (s : ℤ) (i : ℕ) : rotE M s i .X = 0 := rotE_of_not fun h => h
private theorem rotE_Y (M : ℕ) (s : ℤ) (i : ℕ) : rotE M s i .Y = 0 := rotE_of_not fun h => h

omit [Fintype V] in
private theorem rot_sum_E' {f : V → LV} (hf : RotRange f M s) (v : V) :
    ∑ i ∈ range (6 * (M + 2)), rotE M s i (f v) = 2 * rotO (f v) := by
  rcases hf v with h | h | h
  · rw [h, rotO_X]; simp only [rotE_X, sum_const_zero, mul_zero]
  · rw [h, rotO_Y]; simp only [rotE_Y, sum_const_zero, mul_zero]
  · rw [rot_sum_E h, rotO_of h, mul_one]

/-- The total weight of a period. -/
private theorem rot_pS_period (W : WG V) {f : V → LV} (hf : RotRange f M s) :
    pS (rotW W f M s) (6 * (M + 2)) = 2 * (1 - fib W f .X - fib W f .Y) := by
  unfold pS rotW
  rw [← W.mass_sum]
  simp only [rot_sum_E' hf]
  rw [W.mass_smul, rot_mass_O]

private theorem rotKv_mul_O (p q : ℝ) (u : LV) : rotO u * rotKv p q u = rotKv p q u := by
  unfold rotKv rotO
  rw [rotIx_eq, rotIy_eq, rotI_X, rotI_Y]
  cases u <;> ring

/-- The total weight of the hexagon in a period. -/
private theorem rot_sum_K_period (W : WG V) {f : V → LV} (hf : RotRange f M s) (p q : ℝ) :
    ∑ i ∈ range (6 * (M + 2)), rotK M p q i * rotW W f M s i =
      2 * (p * rotX W f + q * rotY W f) := by
  simp only [rot_K_mul_W]
  rw [← W.mass_sum]
  simp only [← sum_mul, rot_sum_E' hf, mul_assoc, rotKv_mul_O]
  rw [W.mass_smul, rot_mass_Kv]

/-- The weight of the hexagon in an interval of `3 (M + 2) - 1` items. -/
private theorem rot_sum_K_le (W : WG V) (f : V → LV) (M : ℕ) (s : ℤ) {p q : ℝ} (hp : 0 ≤ p)
    (hq : 0 ≤ q) {a n : ℕ} (hn : n + 1 ≤ a + 3 * (M + 2)) :
    ∑ i ∈ Ico a n, rotK M p q i * rotW W f M s i ≤ p * rotX W f + q * rotY W f := by
  simp only [rot_K_mul_W]
  rw [← W.mass_sum, ← rot_mass_Kv]
  refine W.mass_mono fun v => ?_
  rw [← sum_mul]
  have h1 := rot_sum_E_le (M := M) (s := s) (f v) hn
  have h2 := rotKv_nonneg hp hq (f v)
  nlinarith

/-! ### The weight of a long window -/

/-- The set of vertices that map to a given vertex is independent, so it has mass less than
`2/5`. -/
private theorem rot_fib_lt (W : WG V) (hD : W.Dense) {f : V → LV} (hf : Full W f) {w : LV}
    (hw : ¬ LV.Adj w w) : fib W f w < 2 / 5 := by
  have h := W.indep_lt hD (univ.filter fun v => f v = w) fun u hu v hv huv => by
    have h1 := (hf u v).1 huv
    rw [(mem_filter.1 hu).2, (mem_filter.1 hv).2] at h1
    exact hw h1
  refine lt_of_eq_of_lt ?_ h
  unfold fib
  congr 1
  funext v
  simp [ind]

/-- `3 (M + 2) - 1` consecutive items miss less than `2/5` of the circle. -/
private theorem rot_window (W : WG V) (hD : W.Dense) {f : V → LV} (hfull : Full W f)
    (hf : RotRange f M s) {a n : ℕ} (hn : n + 1 = a + 3 * (M + 2)) :
    pS (rotW W f M s) a + (3 / 5 - fib W f .X - fib W f .Y) ≤ pS (rotW W f M s) n := by
  have h1 := sum_Ico_eq_pS (ω := rotW W f M s) a n (by omega)
  set S := univ.filter fun v => RotCirc M s (f v) ∧ ∀ i ∈ Ico a n, ¬ RotAt M s i (f v) with hS
  have h2 : W.mass (ind S) < 2 / 5 := by
    refine W.indep_lt hD S fun u hu v hv huv => ?_
    obtain ⟨hu1, hu2⟩ := (mem_filter.1 hu).2
    obtain ⟨hv1, hv2⟩ := (mem_filter.1 hv).2
    obtain ⟨i, hi1, hi2, hi⟩ := rot_at_exists hu1 a
    obtain ⟨j, hj1, hj2, hj⟩ := rot_at_exists hv1 a
    have hi3 : n ≤ i := by
      by_contra hc
      exact hu2 i (mem_Ico.2 ⟨hi1, by omega⟩) hi
    have hj3 : n ≤ j := by
      by_contra hc
      exact hv2 j (mem_Ico.2 ⟨hj1, by omega⟩) hj
    have hadj := (hfull u v).1 huv
    rcases le_total i j with h | h
    · exact rot_at_near h (by omega) hi hj hadj
    · exact rot_at_near h (by omega) hj hi (rot_adj_symm hadj)
  have h3 : W.mass (fun v => rotO (f v) - ind S v) ≤ ∑ i ∈ Ico a n, rotW W f M s i := by
    unfold rotW
    rw [← W.mass_sum]
    refine W.mass_mono fun v => ?_
    have h0 : 0 ≤ ∑ i ∈ Ico a n, rotE M s i (f v) := sum_nonneg fun i _ => rotE_nonneg M s i _
    have h4 := ind_nonneg S v
    rcases hf v with h | h | h
    · rw [h, rotO_X]; rw [h] at h0; linarith
    · rw [h, rotO_Y]; rw [h] at h0; linarith
    · rw [rotO_of h]
      by_cases hv : v ∈ S
      · rw [ind_of_mem hv]; linarith
      · have h5 : ∃ i ∈ Ico a n, RotAt M s i (f v) := by
          by_contra hc
          push Not at hc
          exact hv (mem_filter.2 ⟨mem_univ v, h, hc⟩)
        obtain ⟨i, hi, hi'⟩ := h5
        have h6 := single_le_sum (f := fun i => rotE M s i (f v))
          (fun i _ => rotE_nonneg M s i (f v)) hi
        simp only [rotE_of hi'] at h6
        linarith
  rw [W.mass_sub, rot_mass_O] at h3
  linarith

/-! ### Bilinear forms -/

/-- The bilinear form with kernel `b` on the vertices of the line model. -/
private noncomputable def rotB (W : WG V) (f : V → LV) (b : LV → LV → ℝ) : ℝ :=
  ∑ v, ∑ v', W.μ v * W.μ v' * b (f v) (f v')

private theorem rotB_mul (W : WG V) (f : V → LV) (g g' : LV → ℝ) :
    rotB W f (fun u u' => g u * g' u') =
      W.mass (fun v => g (f v)) * W.mass (fun v => g' (f v)) := by
  unfold rotB WG.mass
  rw [sum_mul_sum]
  exact sum_congr rfl fun v _ => sum_congr rfl fun v' _ => by ring

private theorem rotB_swap (W : WG V) (f : V → LV) (b : LV → LV → ℝ) :
    rotB W f (fun u u' => b u' u) = rotB W f b := by
  unfold rotB
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun v' _ => by ring

private theorem rotB_mono (W : WG V) (f : V → LV) {b b' : LV → LV → ℝ}
    (h : ∀ v v', b (f v) (f v') ≤ b' (f v) (f v')) : rotB W f b ≤ rotB W f b' :=
  sum_le_sum fun v _ => sum_le_sum fun v' _ =>
    mul_le_mul_of_nonneg_left (h v v') (mul_nonneg (W.μ_nonneg v) (W.μ_nonneg v'))

private theorem rotB_add (W : WG V) (f : V → LV) (b b' : LV → LV → ℝ) :
    rotB W f (fun u u' => b u u' + b' u u') = rotB W f b + rotB W f b' := by
  simp only [rotB, ← sum_add_distrib, mul_add]

private theorem rotB_smul (W : WG V) (f : V → LV) (c : ℝ) (b : LV → LV → ℝ) :
    rotB W f (fun u u' => c * b u u') = c * rotB W f b := by
  simp only [rotB, mul_sum]
  exact sum_congr rfl fun v _ => sum_congr rfl fun v' _ => by ring

private theorem rotB_sub (W : WG V) (f : V → LV) (b b' : LV → LV → ℝ) :
    rotB W f (fun u u' => b u u' - b' u u') = rotB W f b - rotB W f b' := by
  simp only [rotB, ← sum_sub_distrib, mul_sub]

private theorem rotB_sum (W : WG V) (f : V → LV) (R : Finset ℕ) (b : ℕ → LV → LV → ℝ) :
    rotB W f (fun u u' => ∑ i ∈ R, b i u u') = ∑ i ∈ R, rotB W f (b i) := by
  simp only [rotB, mul_sum]
  rw [sum_comm]
  have : ∀ v, ∑ v', ∑ i ∈ R, W.μ v * W.μ v' * b i (f v) (f v') =
      ∑ i ∈ R, ∑ v', W.μ v * W.μ v' * b i (f v) (f v') := fun v => sum_comm
  rw [sum_comm]
  simp only [this]
  rw [sum_comm]

/-- The kernel of the edge form. -/
private theorem rotB_adj (W : WG V) {f : V → LV} (hf : Full W f) :
    rotB W f (fun u u' => if LV.Adj u u' then 1 else 0) = W.Q (fun _ => 1) (fun _ => 1) := by
  rw [W.Q_eq_sum]
  refine sum_congr rfl fun v _ => sum_congr rfl fun v' _ => ?_
  have := hf v v'
  beta_reduce
  by_cases h : W.G.Adj v v'
  · rw [ite_eq_left h, ite_eq_left (this.1 h)]; ring
  · rw [ite_eq_right h, ite_eq_right fun h' => h (this.2 h')]; ring

/-- The sum of the gap terms counts the pairs at distance less than one block. -/
private theorem rot_sum_G (W : WG V) (f : V → LV) (M : ℕ) (s : ℤ) :
    ∑ i ∈ range (6 * (M + 2)), rotG (rotW W f M s) (M + 2) i = rotB W f (rotCnt M s) := by
  have h : rotCnt M s = fun u u' => ∑ i ∈ range (6 * (M + 2)),
      ((1 / 2 : ℝ) * (rotE M s i u * rotE M s i u') +
        rotE M s i u * ∑ j ∈ Ico (i + 1) (i + (M + 2)), rotE M s j u') := by
    funext u u'
    unfold rotCnt
    exact sum_congr rfl fun i _ => by ring
  rw [h, rotB_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [rotB_add, rotB_smul, rotB_mul, rotB_mul W f (rotE M s i)
    (fun u' => ∑ j ∈ Ico (i + 1) (i + (M + 2)), rotE M s j u'), W.mass_sum]
  have h2 := sum_Ico_eq_pS (ω := rotW W f M s) (i + 1) (i + (M + 2)) (by omega)
  have h3 : ∑ j ∈ Ico (i + 1) (i + (M + 2)), W.mass (fun v => rotE M s j (f v)) =
      ∑ j ∈ Ico (i + 1) (i + (M + 2)), rotW W f M s j := rfl
  have h4 : W.mass (fun v => rotE M s i (f v)) = rotW W f M s i := rfl
  rw [h3, h4, h2]
  unfold rotG
  ring

/-- The edges at the two centres. -/
private noncomputable def rotXY (u u' : LV) : ℝ :=
  rotI .X u * rotIx u' + rotIx u * rotI .X u' + rotI .Y u * rotIy u' + rotIy u * rotI .Y u' +
    rotI .X u * rotI .Y u' + rotI .Y u * rotI .X u'

private theorem rotB_XY (W : WG V) (f : V → LV) :
    rotB W f rotXY = 2 * (fib W f .X * rotX W f + fib W f .Y * rotY W f) +
      2 * (fib W f .X * fib W f .Y) := by
  unfold rotXY
  simp only [rotB_add, rotB_mul, rot_mass_Ix, rot_mass_Iy, ← rot_fib]
  ring

private theorem rotB_DD (W : WG V) (f : V → LV) :
    rotB W f rotDD = fib W f (.x 0) * fib W f (.x 1) + fib W f (.x 1) * fib W f (.x 2) +
        fib W f (.x 2) * fib W f (.x 0) + fib W f (.y 0) * fib W f (.y 1) +
        fib W f (.y 1) * fib W f (.y 2) + fib W f (.y 2) * fib W f (.y 0) := by
  unfold rotDD
  simp only [rotB_add, rotB_mul, ← rot_fib]

private theorem rotXY_circ {u u' : LV} (hu : RotCirc M s u) (hu' : RotCirc M s u') :
    rotXY u u' = 0 := by
  unfold rotXY
  simp only [rotI_X, rotI_Y, rotIx_eq, rotIy_eq]
  cases u <;> cases u' <;> first | exact hu.elim | exact hu'.elim | norm_num

/-- The edges at the centres are the edges of the line model at the centres. -/
private theorem rotXY_centre {u u' : LV} (h : u = .X ∨ u = .Y ∨ u' = .X ∨ u' = .Y) :
    (if LV.Adj u u' then (1 : ℝ) else 0) = rotXY u u' ∧ rotDD u u' = 0 ∧ rotO u * rotO u' = 0 := by
  unfold rotXY rotDD
  simp only [rotI_X, rotI_Y, rotIx_eq, rotIy_eq]
  rcases h with rfl | rfl | rfl | rfl
  · cases u' <;> simp [LV.Adj, rotI, rotO]
  · cases u' <;> simp [LV.Adj, rotI, rotO]
  · cases u <;> simp [LV.Adj, rotI, rotO]
  · cases u <;> simp [LV.Adj, rotI, rotO]

/-- **Coverage.** The gap terms of one period dominate the pairs which are not adjacent. -/
private theorem rot_coverage (W : WG V) {f : V → LV} (hfull : Full W f)
    (hf : RotRange f M s) :
    (1 - fib W f .X - fib W f .Y) ^ 2 - W.Q (fun _ => 1) (fun _ => 1) +
      2 * (fib W f .X * rotX W f + fib W f .Y * rotY W f) + 2 * (fib W f .X * fib W f .Y) -
      (fib W f (.x 0) * fib W f (.x 1) + fib W f (.x 1) * fib W f (.x 2) +
        fib W f (.x 2) * fib W f (.x 0) + fib W f (.y 0) * fib W f (.y 1) +
        fib W f (.y 1) * fib W f (.y 2) + fib W f (.y 2) * fib W f (.y 0)) ≤
      ∑ i ∈ range (6 * (M + 2)), rotG (rotW W f M s) (M + 2) i := by
  have key : rotB W f (fun u u' => 2 * (rotO u * rotO u') -
      2 * (if LV.Adj u u' then 1 else 0) + 2 * rotXY u u' - rotDD u u' - rotDD u' u) ≤
      rotB W f (fun u u' => rotCnt M s u u' + rotCnt M s u' u) := by
    refine rotB_mono W f fun v v' => ?_
    have h1 := rotCnt_nonneg M s (f v) (f v')
    have h2 := rotCnt_nonneg M s (f v') (f v)
    by_cases hc : f v = .X ∨ f v = .Y ∨ f v' = .X ∨ f v' = .Y
    · obtain ⟨h3, h4, h5⟩ := rotXY_centre hc
      obtain ⟨-, h6, -⟩ := rotXY_centre (u := f v') (u' := f v) (by tauto)
      rw [h3, h4, h5, h6]
      linarith
    · push Not at hc
      have hv : RotCirc M s (f v) := by
        rcases hf v with h | h | h
        · exact absurd h hc.1
        · exact absurd h hc.2.1
        · exact h
      have hv' : RotCirc M s (f v') := by
        rcases hf v' with h | h | h
        · exact absurd h hc.2.2.1
        · exact absurd h hc.2.2.2
        · exact h
      have h3 := rot_pair hv hv'
      unfold RotPair at h3
      rw [rotXY_circ hv hv', rotO_of hv, rotO_of hv']
      linarith
  rw [rotB_sub, rotB_sub, rotB_add, rotB_sub, rotB_smul, rotB_smul, rotB_smul, rotB_mul,
    rotB_adj W hfull, rotB_XY, rotB_swap W f rotDD, rotB_DD, rotB_add, rotB_swap W f (rotCnt M s),
    ← rot_sum_G, rot_mass_O] at key
  linarith

/-! ### The edges between the centres and the items -/

/-- The edges between the centres and an item. -/
private theorem rot_Q_centre_item (W : WG V) {f : V → LV} (hfull : Full W f) (M : ℕ) (s : ℤ)
    (i : ℕ) :
    W.Q (fun v => rotI .X (f v) + rotI .Y (f v)) (fun v => rotE M s i (f v)) =
      rotK M (fib W f .X) (fib W f .Y) i * rotW W f M s i := by
  rw [W.Q_comm, rot_K_mul_W, W.Q_eq_mass]
  refine congrArg W.mass (funext fun v => ?_)
  by_cases h : RotAt M s i (f v)
  swap
  · rw [rotE_of_not h, zero_mul, zero_mul]
  congr 1
  have h1 : ∀ g : LV → ℝ, (∀ u, (if LV.Adj (f v) u then rotI .X u + rotI .Y u else 0) = g u) →
      W.nb (fun v => rotI .X (f v) + rotI .Y (f v)) v = W.mass (fun v => g (f v)) := by
    intro g hg
    refine sum_congr rfl fun u _ => ?_
    beta_reduce
    rw [← hg (f u)]
    by_cases h2 : W.G.Adj v u
    · rw [ite_eq_left h2, ite_eq_left ((hfull v u).1 h2)]
    · rw [ite_eq_right h2, ite_eq_right fun h3 => h2 ((hfull v u).2 h3), mul_zero]
  unfold rotKv
  rw [rotIx_eq, rotIy_eq]
  generalize hw : f v = w at h h1
  cases w with
  | J p =>
    rw [h1 (fun _ => 0) (fun u => by cases u <;> simp [LV.Adj, rotI]), W.mass_const]
    ring
  | x c =>
    rw [h1 (rotI .X) (fun u => by cases u <;> simp [LV.Adj, rotI]), ← rot_fib]
    ring
  | y c =>
    rw [h1 (rotI .Y) (fun u => by cases u <;> simp [LV.Adj, rotI]), ← rot_fib]
    ring
  | X => exact h.elim
  | Y => exact h.elim

/-- The edges between the centres. -/
private theorem rot_Q_centres (W : WG V) {f : V → LV} (hfull : Full W f) :
    W.Q (fun v => rotI .X (f v) + rotI .Y (f v)) (fun v => rotI .X (f v) + rotI .Y (f v)) ≤
      2 * (fib W f .X * fib W f .Y) := by
  rw [W.Q_add_left, W.Q_add_right, W.Q_add_right]
  have h1 : ∀ w, ¬ LV.Adj w w →
      W.Q (fun v => rotI w (f v)) (fun v => rotI w (f v)) = 0 := fun w hw => by
    refine W.Q_eq_zero fun u v huv => ?_
    by_cases hu : f u = w
    · by_cases hv : f v = w
      · have := (hfull u v).1 huv
        rw [hu, hv] at this
        exact absurd this hw
      · exact Or.inr (by simp [rotI, hv])
    · exact Or.inl (by simp [rotI, hu])
  have h2 : W.Q (fun v => rotI .X (f v)) (fun v => rotI .Y (f v)) ≤ fib W f .X * fib W f .Y :=
    W.Q_le_mul (fun v => rotI_nonneg _ _) (fun v => rotI_nonneg _ _)
  rw [h1 .X (fun h => h), h1 .Y (fun h => h),
    W.Q_comm (fun v => rotI .Y (f v)) (fun v => rotI .X (f v))]
  linarith

/-- The hypothesis `hcost` of the rotation lemma. -/
private theorem rot_cost (W : WG V) (hD : W.Dense) {f : V → LV} (hfull : Full W f)
    (hf : RotRange f M s) (hc : fib W f .X + fib W f .Y ≤ 1 / 2) (a : ℕ) :
    1 / 50 < ∑ i ∈ Ico a (a + 6 * (M + 2)), rotW W f M s i *
        max 0 (pS (rotW W f M s) a + (1 / 2 - (fib W f .X + fib W f .Y)) -
          pS (rotW W f M s) (i + (M + 2))) +
      ∑ i ∈ Ico a (a + 6 * (M + 2)),
        (if pS (rotW W f M s) i < pS (rotW W f M s) a + (1 / 2 - (fib W f .X + fib W f .Y)) then
          rotK M (fib W f .X) (fib W f .Y) i * rotW W f M s i else 0) +
      fib W f .X * fib W f .Y := by
  have hp : 0 ≤ fib W f .X := W.mass_nonneg fun v => rotI_nonneg _ _
  have hq : 0 ≤ fib W f .Y := W.mass_nonneg fun v => rotI_nonneg _ _
  have hw := rot_window W hD hfull hf (a := a) (n := a + (3 * M + 5)) (by omega)
  obtain ⟨θ, h0, h1, h2, h3⟩ := rot_arc W (fun v => rotI .X (f v) + rotI .Y (f v))
    (fun i v => rotE M s i (f v)) (rotW W f M s) (rotK M (fib W f .X) (fib W f .Y))
    (a := a) (n := a + (3 * M + 5)) (B := M + 2) (K := 1 / 2 - (fib W f .X + fib W f .Y))
    (r := fib W f .X * fib W f .Y) (fun _ => rfl) (fun i v => rotE_nonneg M s i (f v))
    (rotK_nonneg M hp hq) (by linarith) (by omega) (by linarith)
    (fun i j hij hj => W.Q_eq_zero fun u v huv => by
      by_cases hu : RotAt M s i (f u)
      · by_cases hv : RotAt M s j (f v)
        · exact absurd ((hfull u v).1 huv) (rot_at_near hij hj hu hv)
        · exact Or.inr (rotE_of_not hv)
      · exact Or.inl (rotE_of_not hu))
    (fun i => (rot_Q_centre_item W hfull M s i).le) (rot_Q_centres W hfull)
  have g0 : ∀ v, 0 ≤ rotI .X (f v) + rotI .Y (f v) +
      ∑ i ∈ Ico a (a + (3 * M + 5)), θ i * rotE M s i (f v) := fun v =>
    add_nonneg (add_nonneg (rotI_nonneg _ _) (rotI_nonneg _ _))
      (sum_nonneg fun i _ => mul_nonneg (h0 i) (rotE_nonneg M s i (f v)))
  have g1 : ∀ v, rotI .X (f v) + rotI .Y (f v) +
      ∑ i ∈ Ico a (a + (3 * M + 5)), θ i * rotE M s i (f v) ≤ 1 := by
    intro v
    have h5 : ∑ i ∈ Ico a (a + (3 * M + 5)), θ i * rotE M s i (f v) ≤
        ∑ i ∈ Ico a (a + (3 * M + 5)), rotE M s i (f v) :=
      sum_le_sum fun i _ => by
        have := mul_le_mul_of_nonneg_right (h1 i) (rotE_nonneg M s i (f v))
        linarith
    have h6 := rot_sum_E_le (M := M) (s := s) (f v) (a := a) (n := a + (3 * M + 5)) (by omega)
    rcases hf v with h | h | h
    · rw [h] at h5 ⊢
      simp only [rotE_X, sum_const_zero] at h5 ⊢
      simp only [rotI_X, rotI_Y]
      linarith
    · rw [h] at h5 ⊢
      simp only [rotE_Y, sum_const_zero] at h5 ⊢
      simp only [rotI_X, rotI_Y]
      linarith
    · have := rotO_of h
      unfold rotO at this
      linarith
  have g2 : W.mass (fun v => rotI .X (f v) + rotI .Y (f v) +
      ∑ i ∈ Ico a (a + (3 * M + 5)), θ i * rotE M s i (f v)) = 1 / 2 := by
    rw [h2, W.mass_add]
    change fib W f .X + fib W f .Y + _ = _
    ring
  have h5 := (hD _ g0 g1 g2).trans_le h3
  have h6 := rotW_nonneg W f M s
  have h7 : Ico a (a + (3 * M + 5)) ⊆ Ico a (a + 6 * (M + 2)) :=
    Ico_subset_Ico_right (by omega)
  have h8 := sum_le_sum_of_subset_of_nonneg (f := fun i => rotW W f M s i *
      max 0 (pS (rotW W f M s) a + (1 / 2 - (fib W f .X + fib W f .Y)) -
        pS (rotW W f M s) (i + (M + 2)))) h7
    fun i _ _ => mul_nonneg (h6 i) (le_max_left _ _)
  have h9 := sum_le_sum_of_subset_of_nonneg (f := fun i =>
      (if pS (rotW W f M s) i < pS (rotW W f M s) a + (1 / 2 - (fib W f .X + fib W f .Y)) then
        rotK M (fib W f .X) (fib W f .Y) i * rotW W f M s i else 0)) h7
    fun i _ _ => by
      split_ifs
      · exact mul_nonneg (rotK_nonneg M hp hq i) (h6 i)
      · exact le_rfl
  linarith

/-- The hypothesis `hE` of the rotation lemma. -/
private theorem rot_extra (W : WG V) (hD : W.Dense) {f : V → LV} (hfull : Full W f)
    (hf : RotRange f M s) (a : ℕ) :
    ∑ i ∈ Ico a (a + 6 * (M + 2)),
        (if pS (rotW W f M s) i < pS (rotW W f M s) a + (1 / 2 - (fib W f .X + fib W f .Y)) then
          rotK M (fib W f .X) (fib W f .Y) i * rotW W f M s i else 0) ≤
      fib W f .X * rotX W f + fib W f .Y * rotY W f := by
  have hp : 0 ≤ fib W f .X := W.mass_nonneg fun v => rotI_nonneg _ _
  have hq : 0 ≤ fib W f .Y := W.mass_nonneg fun v => rotI_nonneg _ _
  have hw := rot_window W hD hfull hf (a := a) (n := a + (3 * M + 5)) (by omega)
  have h6 := rotW_nonneg W f M s
  have h7 := rotK_nonneg M hp hq
  refine le_trans ?_ (rot_sum_K_le W f M s hp hq (a := a) (n := a + (3 * M + 5)) (by omega))
  rw [← sum_Ico_consecutive _ (show a ≤ a + (3 * M + 5) by omega)
    (show a + (3 * M + 5) ≤ a + 6 * (M + 2) by omega)]
  have h8 : ∑ i ∈ Ico (a + (3 * M + 5)) (a + 6 * (M + 2)),
      (if pS (rotW W f M s) i < pS (rotW W f M s) a + (1 / 2 - (fib W f .X + fib W f .Y)) then
          rotK M (fib W f .X) (fib W f .Y) i * rotW W f M s i else 0) = 0 := by
    refine sum_eq_zero fun i hi => ite_eq_right ?_
    have := pS_mono h6 (mem_Ico.1 hi).1
    exact not_lt.2 (by linarith)
  rw [h8, add_zero]
  refine sum_le_sum fun i _ => ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (h7 i) (h6 i)

omit [Fintype V] in
/-- The border vertices that occur lie in a finite interval. -/
private theorem rot_range [Finite V] (f : V → LV) : ∃ M s, RotRange f M s := by
  have := Fintype.ofFinite V
  let g : LV → ℕ := fun u => match u with | .J p => p.natAbs | _ => 0
  refine ⟨4 * (∑ v, g (f v)) + 1, -(∑ v, g (f v) : ℕ), fun v => ?_⟩
  have h : g (f v) ≤ ∑ v, g (f v) := single_le_sum (f := fun v => g (f v))
    (fun _ _ => Nat.zero_le _) (mem_univ v)
  generalize (∑ v, g (f v)) = P at h ⊢
  generalize f v = u at h ⊢
  cases u with
  | J p =>
    have h' : p.natAbs ≤ P := h
    exact Or.inr (Or.inr ⟨(p + 3 * P).toNat, by omega, by omega⟩)
  | x c => exact Or.inr (Or.inr trivial)
  | y c => exact Or.inr (Or.inr trivial)
  | X => exact Or.inl rfl
  | Y => exact Or.inr (Or.inl rfl)

end

/-- **The rotation inequality** for a dense weighted graph over the line model. -/
theorem rotation_row {V : Type*} [Fintype V] (W : WG V) (hD : W.Dense) (f : V → LV)
    (hf : Full W f) : RotationRow W f := by
  intro l hl1 hl2 hG
  obtain ⟨M, s, hr⟩ := rot_range f
  have hl : 0 < l := by linarith
  have hp : 0 ≤ fib W f .X := W.mass_nonneg fun v => rotI_nonneg _ _
  have hq : 0 ≤ fib W f .Y := W.mass_nonneg fun v => rotI_nonneg _ _
  have hp2 := rot_fib_lt W hD hf (w := .X) (fun h => h)
  have hq2 := rot_fib_lt W hD hf (w := .Y) (fun h => h)
  have hX : 0 ≤ rotX W f := by
    rw [← rot_mass_Ix]
    exact W.mass_nonneg fun v => by rw [rotIx_eq]; split <;> norm_num
  have hY : 0 ≤ rotY W f := by
    rw [← rot_mass_Iy]
    exact W.mass_nonneg fun v => by rw [rotIy_eq]; split <;> norm_num
  have hcov := rot_coverage W hf hr
  have hT := rot_pS_period W hr
  have hKT := rot_sum_K_period W hr (fib W f .X) (fib W f .Y)
  change fib W f .X * rotX W f + fib W f .Y * rotY W f + fib W f .X * fib W f .Y ≤ _ at hG
  change _ ≤ W.Q (fun _ => 1) (fun _ => 1) / 2 + (fib W f .X + fib W f .Y) ^ 2 / 2 +
    (fib W f (.x 0) * fib W f (.x 1) + fib W f (.x 1) * fib W f (.x 2) +
        fib W f (.x 2) * fib W f (.x 0) + fib W f (.y 0) * fib W f (.y 1) +
        fib W f (.y 1) * fib W f (.y 2) + fib W f (.y 2) * fib W f (.y 0)) / 2 +
    1 / (2 * l) * (fib W f .X * rotX W f + fib W f .Y * rotY W f) +
    (1 / l - 1) * (fib W f .X * fib W f .Y)
  have hcost := rot_cost W hD hf hr
  have hextra := rot_extra W hD hf hr
  have hG0 : 0 ≤ fib W f .X * rotX W f + fib W f .Y * rotY W f :=
    add_nonneg (mul_nonneg hp hX) (mul_nonneg hq hY)
  have hpq : 0 ≤ fib W f .X * fib W f .Y := mul_nonneg hp hq
  -- the centres have mass less than one half
  have hc : fib W f .X + fib W f .Y < 1 / 2 := by
    have h1 : fib W f .X * fib W f .Y ≤ 1 / 50 := by nlinarith [sq_nonneg (l - 1 / 10)]
    by_contra hc
    push Not at hc
    nlinarith
  have hseq := rotation_seq (ω := rotW W f M s) (κ := rotK M (fib W f .X) (fib W f .Y))
    (T := 6 * (M + 2)) (L := M + 2) (K := 1 / 2 - (fib W f .X + fib W f .Y)) (l := l)
    (r := fib W f .X * fib W f .Y) (rotW_nonneg W f M s) (rotK_nonneg M hp hq) hpq (by omega)
    (rotW_add W f M s) (rotK_add M _ _) (by linarith) (by rw [hT]; linarith) hl1
    (fun a => by linarith [hextra a]) (hcost hc.le)
  rw [sum_sub_distrib, ← mul_sum] at hseq
  have hT' : ∑ i ∈ range (6 * (M + 2)), rotW W f M s i = 2 * (1 - fib W f .X - fib W f .Y) := hT
  rw [hT', hKT, hT] at hseq
  generalize fib W f .X * rotX W f + fib W f .Y * rotY W f = G at *
  generalize fib W f (.x 0) * fib W f (.x 1) + fib W f (.x 1) * fib W f (.x 2) +
        fib W f (.x 2) * fib W f (.x 0) + fib W f (.y 0) * fib W f (.y 1) +
        fib W f (.y 1) * fib W f (.y 2) + fib W f (.y 2) * fib W f (.y 0) = D at *
  generalize fib W f .X = p at *
  generalize fib W f .Y = q at *
  generalize W.Q (fun _ => 1) (fun _ => 1) = E at *
  generalize ∑ i ∈ range (6 * (M + 2)), rotG (rotW W f M s) (M + 2) i = R at *
  have e1 : 1 / (2 * l) * G = G / l / 2 := by field_simp
  have e2 : (1 / l - 1) * (p * q) = p * q / l - p * q := by ring
  have e3 : ((1 / 2 - (p + q)) / l + 1) * (2 * G) = (1 - 2 * (p + q)) * (G / l) + 2 * G := by ring
  have e4 : p * q * (2 * (1 - p - q)) / l = 2 * (1 - p - q) * (p * q / l) := by ring
  have h1 : 0 ≤ G / l := div_nonneg hG0 hl.le
  have h2 : 0 ≤ p * q / l := div_nonneg hpq hl.le
  rw [e3, e4] at hseq
  rw [e1, e2]
  generalize G / l = G' at *
  generalize p * q / l = r' at *
  have h3 : 0 ≤ (p + q) * G' := mul_nonneg (add_nonneg hp hq) h1
  have h4 : 0 ≤ (p + q) * r' := mul_nonneg (add_nonneg hp hq) h2
  nlinarith

end Erdos128.Vega

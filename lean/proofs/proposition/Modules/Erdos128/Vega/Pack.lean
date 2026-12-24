import Erdos128.Vega.Cut
import Erdos128.Vega.Check
import Erdos128.Vega.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Packed forms

`Lin v B N x` says that the integer `N` is a packed linear form with value `x` at the masses `v` and
with coefficients of absolute value at most `B`; `Quad v e B N x` is the same for quadratic forms.
These predicates are closed under the arithmetic operations.
-/

namespace Erdos128.Vega

open Finset

/-- positions of the digits of the thirteen masses: a Golomb ruler -/
def rul : Fin 13 → ℕ := ![0, 2, 5, 25, 37, 43, 59, 70, 85, 89, 98, 99, 106]

/-- positions of the digits of the six undecided edge masses -/
def epos : Fin 6 → ℕ := ![1, 3, 6, 8, 9, 11]

/-- the value of the monomial with digit number `p` -/
noncomputable def pval (v : Fin 13 → ℝ) (e : Fin 6 → ℝ) (p : ℕ) : ℝ :=
  (∑ i, ∑ j, if i ≤ j ∧ rul i + rul j = p then v i * v j else 0) +
    ∑ t, if epos t = p then e t else 0

/-- `N` is the packed form of a linear form with coefficients at most `B` and value `x`. -/
def Lin (v : Fin 13 → ℝ) (B N : ℤ) (x : ℝ) : Prop :=
  ∃ c : Fin 13 → ℤ, (∀ i, |c i| ≤ B) ∧ N = ∑ i, c i * 2 ^ (96 * rul i) ∧ x = ∑ i, c i * v i

/-- `N` is the packed form of a quadratic form with coefficients at most `B` and value `x`. -/
def Quad (v : Fin 13 → ℝ) (e : Fin 6 → ℝ) (B N : ℤ) (x : ℝ) : Prop :=
  ∃ c : ℕ → ℤ, (∀ p, |c p| ≤ B) ∧ N = ∑ p ∈ range 213, c p * 2 ^ (96 * p) ∧
    x = ∑ p ∈ range 213, c p * pval v e p

variable {v : Fin 13 → ℝ} {e : Fin 6 → ℝ} {B C N M : ℤ} {x y : ℝ}

/-! ### Values of the monomials -/

/-- The marks `rul` form a Golomb ruler: a sum of two marks determines the marks. -/
private theorem rul_golomb : ∀ i j k l : Fin 13, i ≤ j → k ≤ l →
    rul i + rul j = rul k + rul l → i = k ∧ j = l := by
  decide +kernel

/-- The digits of the edge masses are not used by products of two class masses. -/
private theorem epos_ne : ∀ (t : Fin 6) (i j : Fin 13), epos t ≠ rul i + rul j := by
  decide +kernel

private theorem epos_inj : ∀ s t : Fin 6, epos s = epos t → s = t := by
  decide +kernel

private theorem epos_lt : ∀ t : Fin 6, epos t < 213 := by
  decide +kernel

private theorem rul_add_lt : ∀ i j : Fin 13, rul i + rul j < 213 := by
  decide +kernel

/-- `rul_golomb` without the order of the pairs -/
private theorem rul_pair {i j k l : Fin 13} (h : rul i + rul j = rul k + rul l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  rcases le_total i j with h1 | h1 <;> rcases le_total k l with h2 | h2
  · exact .inl (rul_golomb _ _ _ _ h1 h2 h)
  · exact .inr (rul_golomb _ _ _ _ h1 h2 (by omega))
  · exact .inr (rul_golomb _ _ _ _ h1 h2 (by omega)).symm
  · exact .inl (rul_golomb _ _ _ _ h1 h2 (by omega)).symm

/-- At most two ordered pairs of masses have their product at the digit `p`. -/
private theorem card_pairs (p : ℕ) :
    (Finset.univ.filter fun q : Fin 13 × Fin 13 => rul q.1 + rul q.2 = p).card ≤ 2 := by
  rcases Finset.eq_empty_or_nonempty {q : Fin 13 × Fin 13 | rul q.1 + rul q.2 = p} with h | ⟨q, hq⟩
  · simp [h]
  · refine (card_le_card (t := {q, (q.2, q.1)}) fun r hr => ?_).trans card_le_two
    simp only [mem_filter, mem_univ, true_and] at hq hr
    simpa [Prod.ext_iff] using rul_pair (hr.trans hq.symm)

theorem pval_nonneg (hv : ∀ i, 0 ≤ v i) (he : ∀ t, 0 ≤ e t) (p : ℕ) : 0 ≤ pval v e p := by
  refine add_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => ?_) (sum_nonneg fun t _ => ?_)
  · split_ifs
    exacts [mul_nonneg (hv i) (hv j), le_rfl]
  · split_ifs
    exacts [he t, le_rfl]

theorem pval_mul (i j : Fin 13) : pval v e (rul i + rul j) = v i * v j := by
  wlog h : i ≤ j generalizing i j
  · rw [add_comm, mul_comm, this j i (le_of_not_ge h)]
  have h1 (k l : Fin 13) : (k ≤ l ∧ rul k + rul l = rul i + rul j) ↔ (l = j ∧ k = i) :=
    ⟨fun hk => (rul_golomb _ _ _ _ hk.1 h hk.2).symm, by rintro ⟨rfl, rfl⟩; exact ⟨h, rfl⟩⟩
  simp only [pval, h1, ite_and, epos_ne, ite_false, sum_const_zero, add_zero, sum_ite_eq', mem_univ,
    ite_true]

theorem pval_edge (t : Fin 6) : pval v e (epos t) = e t := by
  have h1 (s : Fin 6) : epos s = epos t ↔ s = t := ⟨epos_inj s t, congrArg epos⟩
  simp only [pval, h1, (epos_ne t _ _).symm, and_false, ite_false, sum_const_zero, zero_add,
    sum_ite_eq', mem_univ, ite_true]

/-! ### Linear forms -/

namespace Lin

theorem mono (h : Lin v B N x) (hB : B ≤ C) : Lin v C N x := by
  obtain ⟨c, hc, hN, hx⟩ := h
  exact ⟨c, fun i => (hc i).trans hB, hN, hx⟩

theorem zero : Lin v 0 0 0 := by
  exact ⟨0, by simp, by simp, by simp⟩

/-- the packed form of a single mass -/
theorem single (i : Fin 13) : Lin v 1 (2 ^ (96 * rul i)) (v i) := by
  refine ⟨fun k => if k = i then 1 else 0, fun k => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs <;> simp
  · simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  · simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul, sum_ite_eq',
      mem_univ, ite_true]

theorem add (h : Lin v B N x) (h' : Lin v C M y) : Lin v (B + C) (N + M) (x + y) := by
  obtain ⟨a, ha, rfl, rfl⟩ := h
  obtain ⟨b, hb, rfl, rfl⟩ := h'
  refine ⟨a + b, fun i => (abs_add_le _ _).trans (add_le_add (ha i) (hb i)), ?_, ?_⟩
  · simp only [Pi.add_apply, add_mul, sum_add_distrib]
  · simp only [Pi.add_apply, Int.cast_add, add_mul, sum_add_distrib]

theorem neg (h : Lin v B N x) : Lin v B (-N) (-x) := by
  obtain ⟨a, ha, rfl, rfl⟩ := h
  refine ⟨-a, fun i => (abs_neg (a i)).trans_le (ha i), ?_, ?_⟩
  · simp only [Pi.neg_apply, neg_mul, sum_neg_distrib]
  · simp only [Pi.neg_apply, Int.cast_neg, neg_mul, sum_neg_distrib]

theorem sub (h : Lin v B N x) (h' : Lin v C M y) : Lin v (B + C) (N - M) (x - y) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem smul (k : ℤ) (h : Lin v B N x) : Lin v (|k| * B) (k * N) (k * x) := by
  obtain ⟨a, ha, rfl, rfl⟩ := h
  refine ⟨fun i => k * a i, fun i => ?_, ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ha i) (abs_nonneg k)
  · simp only [mul_sum, mul_assoc]
  · simp only [Int.cast_mul, mul_sum, mul_assoc]

/-- Reorders the monomials of a product by their digits. -/
private theorem sum_digits {R : Type*} [CommRing R] (g : Fin 13 → Fin 13 → R) (f : ℕ → R) :
    ∑ p ∈ range 213, (∑ i, ∑ j, if rul i + rul j = p then g i j else 0) * f p =
      ∑ i, ∑ j, g i j * f (rul i + rul j) := by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq, ite_eq_left (mem_range.2 (rul_add_lt i j))]

theorem mul (h : Lin v B N x) (h' : Lin v C M y) : Quad v e (2 * (B * C)) (N * M) (x * y) := by
  obtain ⟨a, ha, rfl, rfl⟩ := h
  obtain ⟨b, hb, rfl, rfl⟩ := h'
  have hB : 0 ≤ B := (abs_nonneg _).trans (ha 0)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  refine ⟨fun p => ∑ i, ∑ j, if rul i + rul j = p then a i * b j else 0, fun p => ?_, ?_, ?_⟩
  · calc |∑ i, ∑ j, if rul i + rul j = p then a i * b j else 0|
        = |∑ q : Fin 13 × Fin 13 with rul q.1 + rul q.2 = p, a q.1 * b q.2| := by
          rw [sum_filter, Fintype.sum_prod_type]
      _ ≤ (Finset.univ.filter fun q : Fin 13 × Fin 13 => rul q.1 + rul q.2 = p).card • (B * C) :=
          (abs_sum_le_sum_abs _ _).trans <| sum_le_card_nsmul _ _ _ fun q _ => by
            rw [abs_mul]
            exact mul_le_mul (ha _) (hb _) (abs_nonneg _) hB
      _ ≤ 2 * (B * C) := by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (mod_cast card_pairs p) (mul_nonneg hB hC)
  · rw [sum_digits, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [mul_add 96, pow_add]
    ring
  · simp only [Int.cast_sum, Int.cast_ite, Int.cast_mul, Int.cast_zero]
    rw [sum_digits, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [pval_mul]
    ring

end Lin

/-! ### Quadratic forms -/

namespace Quad

theorem mono (h : Quad v e B N x) (hB : B ≤ C) : Quad v e C N x := by
  obtain ⟨c, hc, hN, hx⟩ := h
  exact ⟨c, fun p => (hc p).trans hB, hN, hx⟩

theorem zero : Quad v e 0 0 0 := by
  exact ⟨0, by simp, by simp, by simp⟩

/-- the packed form of an edge mass -/
theorem edge (t : Fin 6) : Quad v e 1 (2 ^ (96 * epos t)) (e t) := by
  have ht := mem_range.2 (epos_lt t)
  refine ⟨fun p => if p = epos t then 1 else 0, fun p => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs <;> simp
  · simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', ite_eq_left ht]
  · simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul, sum_ite_eq',
      ite_eq_left ht, pval_edge]

theorem add (h : Quad v e B N x) (h' : Quad v e C M y) : Quad v e (B + C) (N + M) (x + y) := by
  obtain ⟨a, ha, rfl, rfl⟩ := h
  obtain ⟨b, hb, rfl, rfl⟩ := h'
  refine ⟨a + b, fun i => (abs_add_le _ _).trans (add_le_add (ha i) (hb i)), ?_, ?_⟩
  · simp only [Pi.add_apply, add_mul, sum_add_distrib]
  · simp only [Pi.add_apply, Int.cast_add, add_mul, sum_add_distrib]

theorem neg (h : Quad v e B N x) : Quad v e B (-N) (-x) := by
  obtain ⟨a, ha, rfl, rfl⟩ := h
  refine ⟨-a, fun i => (abs_neg (a i)).trans_le (ha i), ?_, ?_⟩
  · simp only [Pi.neg_apply, neg_mul, sum_neg_distrib]
  · simp only [Pi.neg_apply, Int.cast_neg, neg_mul, sum_neg_distrib]

theorem sub (h : Quad v e B N x) (h' : Quad v e C M y) : Quad v e (B + C) (N - M) (x - y) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem smul (k : ℤ) (h : Quad v e B N x) : Quad v e (|k| * B) (k * N) (k * x) := by
  obtain ⟨a, ha, rfl, rfl⟩ := h
  refine ⟨fun i => k * a i, fun i => ?_, ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ha i) (abs_nonneg k)
  · simp only [mul_sum, mul_assoc]
  · simp only [Int.cast_mul, mul_sum, mul_assoc]

end Quad

end Erdos128.Vega

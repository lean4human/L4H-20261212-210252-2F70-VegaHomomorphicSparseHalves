import Erdos128.Rounding
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# The rotation lemma for periodic sequences

`ω` is a nonnegative sequence with period `T`; think of items of weight `ω i` arranged on a circle.
The item `i` sees only the items from `i + L` on.  The arc of mass `K` starting at the item `a` spans at
most `∑ i ≥ a, ω i (S a + K - S (i + L))⁺`, where `S` denotes partial sums.  In addition the arc pays
`κ i ω i` for every item it meets, and `r`.  If all arcs cost more than `1/50`, then a certain linear
combination of the total weights is positive.

The proof is by a potential: the function `rotPhi` increases along `a ↦ rotNext a`, which is
impossible at a maximum over one period unless the increment over one period is positive.
-/

namespace Erdos128.Vega

open Finset

variable (ω κ : ℕ → ℝ) (T L : ℕ) (K l r : ℝ)

/-- Partial sums. -/
def pS (n : ℕ) : ℝ := ∑ i ∈ range n, ω i

/-- The gap term `ω i ^ 2 / 2 + ω i * (weight of the items strictly between i and i + L)`. -/
noncomputable def rotG (i : ℕ) : ℝ := ω i ^ 2 / 2 + ω i * (pS ω (i + L) - pS ω (i + 1))

/-- The potential of a single item. -/
noncomputable def rotPsi (i a : ℕ) : ℝ :=
  if i < a then K / l + 1 else max 0 (pS ω a - pS ω i + K) / l

/-- The total potential. -/
noncomputable def rotPhi (a : ℕ) : ℝ :=
  ∑ i ∈ range a, ((K - 1 / 5) * ω i - rotG ω L i) +
    ∑ i ∈ range (3 * T), κ i * ω i * rotPsi ω K l i a + r * pS ω a / l

variable {ω κ T L K l r}

theorem pS_succ (n : ℕ) : pS ω (n + 1) = pS ω n + ω n := by simp [pS, sum_range_succ]

theorem pS_mono (h0 : ∀ i, 0 ≤ ω i) : Monotone (pS ω) :=
  monotone_nat_of_le_succ fun n => by rw [pS_succ]; linarith [h0 n]

theorem pS_add_period (hT : ∀ i, ω (i + T) = ω i) (n : ℕ) :
    pS ω (n + T) = pS ω n + pS ω T := by
  induction n with
  | zero => simp [pS]
  | succ n ih =>
    rw [show n + 1 + T = (n + T) + 1 by ring, pS_succ, pS_succ, ih, hT]; ring

/-- `∑ ω i (S (i+1) - S a)` over an interval starting at `a`. -/
theorem sum_mul_pS (a n : ℕ) (h : a ≤ n) :
    ∑ i ∈ Ico a n, ω i * (pS ω (i + 1) - pS ω a) =
      (pS ω n - pS ω a) ^ 2 / 2 + ∑ i ∈ Ico a n, ω i ^ 2 / 2 := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih => rw [sum_Ico_succ_top h, sum_Ico_succ_top h, ih, pS_succ]; ring

theorem sum_Ico_eq_pS (a n : ℕ) (h : a ≤ n) : ∑ i ∈ Ico a n, ω i = pS ω n - pS ω a := by
  rw [sum_Ico_eq_sub _ h]; rfl

/-- The potential of an item is monotone, and it increases by at least `1 - (1 - ℓ/l)⁺` when the
arc that starts at `a` meets the item. -/
theorem rotPsi_mono (h0 : ∀ i, 0 ≤ ω i) (hK : 0 ≤ K) (hl : 0 < l) (i : ℕ) {a b : ℕ} (hab : a ≤ b) :
    rotPsi ω K l i a ≤ rotPsi ω K l i b := by
  have hS := pS_mono h0 hab
  unfold rotPsi
  split_ifs with h1 h2 h2
  · exact le_rfl
  · omega
  · have h3 : pS ω a ≤ pS ω i := pS_mono h0 (by omega)
    have : max 0 (pS ω a - pS ω i + K) ≤ K := max_le hK (by linarith)
    have := div_le_div_of_nonneg_right this hl.le
    linarith
  · exact div_le_div_of_nonneg_right (max_le_max le_rfl (by linarith)) hl.le

theorem rotPsi_step (h0 : ∀ i, 0 ≤ ω i) (hl : 0 < l) {i a b : ℕ} (hai : a ≤ i)
    (hi : pS ω i < pS ω a + K) (hab : a ≤ b) :
    1 - max 0 (1 - (pS ω b - pS ω a) / l) ≤ rotPsi ω K l i b - rotPsi ω K l i a := by
  have hS := pS_mono h0 hab
  have h3 : pS ω a ≤ pS ω i := pS_mono h0 hai
  unfold rotPsi
  rw [ite_eq_right (by omega : ¬ i < a), max_eq_right (by linarith : 0 ≤ pS ω a - pS ω i + K)]
  split_ifs with h1
  · have h4 : (pS ω a - pS ω i + K) / l ≤ K / l :=
      div_le_div_of_nonneg_right (by linarith) hl.le
    linarith [le_max_left (0 : ℝ) (1 - (pS ω b - pS ω a) / l)]
  · rw [max_eq_right (by linarith : 0 ≤ pS ω b - pS ω i + K), ← sub_div]
    have := le_max_right (0 : ℝ) (1 - (pS ω b - pS ω a) / l)
    have e : pS ω b - pS ω i + K - (pS ω a - pS ω i + K) = pS ω b - pS ω a := by ring
    rw [e]; linarith

/-- **Rotation lemma.** -/
theorem rotation_seq (h0 : ∀ i, 0 ≤ ω i) (hκ0 : ∀ i, 0 ≤ κ i) (hr : 0 ≤ r) (hTpos : 0 < T)
    (hT : ∀ i, ω (i + T) = ω i) (hκT : ∀ i, κ (i + T) = κ i) (hK : 0 ≤ K) (hKT : K ≤ pS ω T)
    (hl : 1 / 10 ≤ l)
    (hE : ∀ a, ∑ i ∈ Ico a (a + T), (if pS ω i < pS ω a + K then κ i * ω i else 0) + r ≤
      2 * l * (1 / 5 - l))
    (hcost : ∀ a, 1 / 50 < ∑ i ∈ Ico a (a + T), ω i * max 0 (pS ω a + K - pS ω (i + L)) +
      ∑ i ∈ Ico a (a + T), (if pS ω i < pS ω a + K then κ i * ω i else 0) + r) :
    0 < ∑ i ∈ range T, ((K - 1 / 5) * ω i - rotG ω L i) +
      (K / l + 1) * ∑ i ∈ range T, κ i * ω i + r * pS ω T / l := by
  have hlp : 0 < l := by linarith
  have hmono := pS_mono h0
  -- one step
  have step : ∀ a < T, ∃ b, a ≤ b ∧ b ≤ a + T ∧ rotPhi ω κ T L K l r a < rotPhi ω κ T L K l r b := by
    intro a haT
    have hex : ∃ n, a ≤ n ∧ pS ω a + K ≤ pS ω (n + L) := ⟨a + T, by omega, by
      have h1 := pS_add_period hT a
      have h2 : pS ω (a + T) ≤ pS ω (a + T + L) := hmono (by omega)
      linarith⟩
    classical
    obtain ⟨hb1, hb2⟩ := Nat.find_spec hex
    have hbmin : ∀ m, m < Nat.find hex → ¬ (a ≤ m ∧ pS ω a + K ≤ pS ω (m + L)) := fun m hm =>
      Nat.find_min hex hm
    have hbT : Nat.find hex ≤ a + T := Nat.find_min' hex ⟨by omega, by
      have h1 := pS_add_period hT a
      have h2 : pS ω (a + T) ≤ pS ω (a + T + L) := hmono (by omega)
      linarith⟩
    generalize Nat.find hex = b at hb1 hb2 hbmin hbT
    refine ⟨b, hb1, hbT, ?_⟩
    set ℓ := pS ω b - pS ω a with hℓ
    have hℓ0 : 0 ≤ ℓ := sub_nonneg.2 (hmono hb1)
    set C := ∑ i ∈ Ico a (a + T), (if pS ω i < pS ω a + K then κ i * ω i else 0) with hC
    -- the edge part
    have e1 : ∑ i ∈ Ico a (a + T), ω i * max 0 (pS ω a + K - pS ω (i + L)) =
        ∑ i ∈ Ico a b, (K * ω i - rotG ω L i) - ℓ ^ 2 / 2 := by
      rw [← sum_Ico_consecutive _ hb1 hbT]
      have z : ∑ i ∈ Ico b (a + T), ω i * max 0 (pS ω a + K - pS ω (i + L)) = 0 :=
        sum_eq_zero fun i hi => by
          have h1 : pS ω (b + L) ≤ pS ω (i + L) := hmono (by have := (mem_Ico.1 hi).1; omega)
          rw [max_eq_left (by linarith), mul_zero]
      rw [z, add_zero]
      have h2 : ∑ i ∈ Ico a b, ω i * max 0 (pS ω a + K - pS ω (i + L)) =
          ∑ i ∈ Ico a b, ((K * ω i - rotG ω L i) + ω i ^ 2 / 2) -
            ∑ i ∈ Ico a b, ω i * (pS ω (i + 1) - pS ω a) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun i hi => ?_
        have h3 := hbmin i (mem_Ico.1 hi).2
        have h4 : pS ω (i + L) < pS ω a + K := by
          by_contra hc
          exact h3 ⟨(mem_Ico.1 hi).1, not_lt.1 hc⟩
        rw [max_eq_right (by linarith), rotG]; ring
      rw [h2, sum_mul_pS a b hb1, sum_add_distrib]; ring
    have h5 := hcost a
    rw [e1] at h5
    have h6 : ∑ i ∈ Ico a b, ((K - 1 / 5) * ω i - rotG ω L i) =
        ∑ i ∈ Ico a b, (K * ω i - rotG ω L i) - ℓ / 5 := by
      have : ℓ / 5 = ∑ i ∈ Ico a b, ω i / 5 := by
        rw [← sum_div, sum_Ico_eq_pS a b hb1]
      rw [this, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    -- the potential part
    set δ := max 0 (1 - ℓ / l) with hδ
    have h7 : C + r - (C + r) * δ ≤
        (∑ i ∈ range (3 * T), κ i * ω i * rotPsi ω K l i b + r * pS ω b / l) -
        (∑ i ∈ range (3 * T), κ i * ω i * rotPsi ω K l i a + r * pS ω a / l) := by
      have h8 : C * (1 - δ) ≤ ∑ i ∈ range (3 * T), κ i * ω i * rotPsi ω K l i b -
          ∑ i ∈ range (3 * T), κ i * ω i * rotPsi ω K l i a := by
        rw [← sum_sub_distrib, hC, sum_mul]
        refine (sum_le_sum_of_subset_of_nonneg (s := Ico a (a + T))
          (t := range (3 * T)) (f := fun i => κ i * ω i * rotPsi ω K l i b -
            κ i * ω i * rotPsi ω K l i a) ?_ ?_).trans' ?_
        · intro i hi; have := (mem_Ico.1 hi).2; exact mem_range.2 (by omega)
        · intro i _ _
          have := rotPsi_mono (K := K) (l := l) h0 hK hlp i hb1
          have h9 := mul_nonneg (hκ0 i) (h0 i)
          nlinarith
        · refine sum_le_sum fun i hi => ?_
          have h9 := mul_nonneg (hκ0 i) (h0 i)
          split_ifs with h10
          · have := rotPsi_step (l := l) h0 hlp (mem_Ico.1 hi).1 h10 hb1
            rw [← mul_sub]
            exact mul_le_mul_of_nonneg_left this h9
          · have := rotPsi_mono (K := K) (l := l) h0 hK hlp i hb1
            rw [zero_mul, ← mul_sub]
            exact mul_nonneg h9 (by linarith)
      have h9 : r * (1 - δ) ≤ r * pS ω b / l - r * pS ω a / l := by
        have h10 : r * pS ω b / l - r * pS ω a / l = r * (ℓ / l) := by rw [hℓ]; ring
        rw [h10]
        exact mul_le_mul_of_nonneg_left (by linarith [le_max_right (0 : ℝ) (1 - ℓ / l)]) hr
      nlinarith
    have h11 : (C + r) * δ ≤ (ℓ - 1 / 5) ^ 2 / 2 := by
      rcases le_total l ℓ with h12 | h12
      · have : δ = 0 := by
          rw [hδ]; exact max_eq_left (by rw [sub_nonpos, le_div_iff₀ hlp]; linarith)
        rw [this, mul_zero]; positivity
      · have h13 : 0 ≤ 1 - ℓ / l := by rw [sub_nonneg, div_le_iff₀ hlp]; linarith
        have h14 : δ = 1 - ℓ / l := max_eq_right h13
        have h15 : (C + r) * δ ≤ 2 * l * (1 / 5 - l) * (1 - ℓ / l) := by
          rw [h14]; exact mul_le_mul_of_nonneg_right (hE a) h13
        have h16 : 2 * l * (1 / 5 - l) * (1 - ℓ / l) = 2 * (1 / 5 - l) * (l - ℓ) := by
          field_simp
        rw [h16] at h15
        nlinarith [sq_nonneg ((1 / 5 - l) - (l - ℓ))]
    have h17 : ∑ i ∈ range b, ((K - 1 / 5) * ω i - rotG ω L i) =
        ∑ i ∈ range a, ((K - 1 / 5) * ω i - rotG ω L i) +
          ∑ i ∈ Ico a b, ((K - 1 / 5) * ω i - rotG ω L i) := (sum_range_add_sum_Ico _ hb1).symm
    unfold rotPhi
    rw [h17, h6]
    nlinarith
  -- the increment over one period
  have hinc : ∀ a < T, rotPhi ω κ T L K l r (a + T) ≤ rotPhi ω κ T L K l r a +
      (∑ i ∈ range T, ((K - 1 / 5) * ω i - rotG ω L i) +
        (K / l + 1) * ∑ i ∈ range T, κ i * ω i + r * pS ω T / l) := by
    intro a haT
    have hGT : ∀ i, rotG ω L (i + T) = rotG ω L i := fun i => by
      unfold rotG
      rw [hT, show i + T + L = (i + L) + T by ring, show i + T + 1 = (i + 1) + T by ring,
        pS_add_period hT, pS_add_period hT]; ring
    have h1 : ∑ i ∈ range (a + T), ((K - 1 / 5) * ω i - rotG ω L i) =
        ∑ i ∈ range T, ((K - 1 / 5) * ω i - rotG ω L i) +
          ∑ i ∈ range a, ((K - 1 / 5) * ω i - rotG ω L i) := by
      rw [add_comm a T, sum_range_add]
      congr 1
      exact sum_congr rfl fun i _ => by rw [add_comm T i, hT, hGT]
    have hpsi : ∀ i, rotPsi ω K l (i + T) (a + T) = rotPsi ω K l i a := fun i => by
      unfold rotPsi
      rw [pS_add_period hT, pS_add_period hT]
      have e : pS ω a + pS ω T - (pS ω i + pS ω T) + K = pS ω a - pS ω i + K := by ring
      simp only [add_lt_add_iff_right, e]
    have hpsi0 : ∀ i, 0 ≤ κ i * ω i * rotPsi ω K l i a := fun i => by
      refine mul_nonneg (mul_nonneg (hκ0 i) (h0 i)) ?_
      unfold rotPsi
      split_ifs
      · positivity
      · positivity
    have h2 : ∑ i ∈ range (3 * T), κ i * ω i * rotPsi ω K l i (a + T) ≤
        (K / l + 1) * ∑ i ∈ range T, κ i * ω i +
          ∑ i ∈ range (3 * T), κ i * ω i * rotPsi ω K l i a := by
      rw [show 3 * T = T + 2 * T by ring, sum_range_add, mul_sum]
      refine add_le_add (sum_le_sum fun i hi => ?_) ?_
      · have : i < a + T := by have := mem_range.1 hi; omega
        rw [rotPsi, ite_eq_left this]; exact (mul_comm _ _).le
      · rw [show T + 2 * T = 2 * T + T by ring, sum_range_add]
        have : ∑ i ∈ range (2 * T), κ (T + i) * ω (T + i) * rotPsi ω K l (T + i) (a + T) =
            ∑ i ∈ range (2 * T), κ i * ω i * rotPsi ω K l i a :=
          sum_congr rfl fun i _ => by rw [add_comm T i, hT, hκT, hpsi]
        rw [this]
        linarith [sum_nonneg fun i (_ : i ∈ range T) => hpsi0 (2 * T + i)]
    unfold rotPhi
    rw [h1, pS_add_period hT]
    have h3 : r * (pS ω a + pS ω T) / l = r * pS ω a / l + r * pS ω T / l := by ring
    rw [h3]; linarith
  by_contra hc
  push Not at hc
  obtain ⟨a, ha, hmax⟩ := exists_max_image (range T) (rotPhi ω κ T L K l r)
    ⟨0, mem_range.2 hTpos⟩
  obtain ⟨b, hab, hbT, hlt⟩ := step a (mem_range.1 ha)
  rcases lt_or_ge b T with hb | hb
  · exact absurd (hmax b (mem_range.2 hb)) (not_le.2 hlt)
  · have haT := mem_range.1 ha
    have h1 := hinc (b - T) (by omega)
    rw [Nat.sub_add_cancel hb] at h1
    have h2 := hmax (b - T) (mem_range.2 (by omega))
    linarith

end Erdos128.Vega

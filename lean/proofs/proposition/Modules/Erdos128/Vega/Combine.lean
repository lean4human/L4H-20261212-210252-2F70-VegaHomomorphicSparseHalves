import Erdos128.Vega.Table

/-!
# Nonnegative combinations of the entries of the tables

The combinations formed by the checker are nonnegative; hence a certified leaf is impossible.
-/

namespace Erdos128.Vega

open Finset

variable {v : Fin 13 → ℝ} {e : Fin 6 → ℝ}

seal Chk.one Chk.allR Chk.tot

/-- The common loop of `Chk.comb` and `Chk.rows`: if `A - E k` satisfies `Q b` for all `k`, where
`Q B N` is closed under nonnegative combinations, then so does `Y * A - P` with the bound `Y * b`;
each of the `n` remaining items adds less than `2 ^ w` to `Y`. -/
private theorem loop_sound {Q : ℤ → ℤ → Prop} (mono : ∀ {B C N}, Q B N → B ≤ C → Q C N)
    (add : ∀ {B C N M}, Q B N → Q C M → Q (B + C) (N + M))
    (smul : ∀ (y : ℕ) {B N}, Q B N → Q (y * B) (y * N)) {b : ℤ} (hb : 0 ≤ b) (A : ℕ) (E : ℕ → ℕ)
    (hE : ∀ k, Q b (Int.subNatNat A (E k))) (w s n : ℕ) :
    ∀ (c P Y K : ℕ), Y ≤ K * 2 ^ w → Q (Y * b) (Int.subNatNat (Nat.mul Y A) P) →
      Q ((K + n : ℕ) * 2 ^ w * b)
        (Nat.rec (motive := fun _ => Nat → Nat → Nat → Int)
          (fun _ P Y => Int.subNatNat (Nat.mul Y A) P)
          (fun _ ih c P Y => ih (Nat.shiftRight c s)
            (Nat.add P (Nat.mul (Nat.mod (Nat.shiftRight c 7) (Nat.pow 2 w)) (E (Nat.mod c 128))))
            (Nat.add Y (Nat.mod (Nat.shiftRight c 7) (Nat.pow 2 w)))) n c P Y) := by
  induction n with
  | zero =>
    intro c P Y K hY h
    exact mono h (mul_le_mul_of_nonneg_right (by exact_mod_cast hY) hb)
  | succ n ih =>
    intro c P Y K hY h
    have hy := (Nat.mod_lt (Nat.shiftRight c 7) (Nat.two_pow_pos w)).le
    have h' := add h (smul (Nat.mod (Nat.shiftRight c 7) (Nat.pow 2 w)) (hE (Nat.mod c 128)))
    rw [show K + (n + 1) = K + 1 + n by omega]
    refine ih _ _ _ (K + 1) (by rw [add_mul, one_mul]; exact Nat.add_le_add hY hy) ?_
    generalize Nat.mod (Nat.shiftRight c 7) (Nat.pow 2 w) = y at h' ⊢
    convert h' using 1
    · rw [Nat.add_eq]; push_cast; ring
    · simp only [Int.subNatNat_eq_coe, Nat.add_eq, Nat.mul_eq]; push_cast; ring

theorem comb_sound {T n : ℕ} (h : TabT v T n) (w k c : ℕ) :
    ∃ x, 0 ≤ x ∧ Lin v (k * 2 ^ w * 2048) (Chk.comb T w k c) x := by
  have := loop_sound (Q := fun B N => ∃ x, 0 ≤ x ∧ Lin v B N x)
    (fun ⟨x, hx, h⟩ hB => ⟨x, hx, h.mono hB⟩)
    (fun ⟨x, hx, h⟩ ⟨y, hy, h'⟩ => ⟨x + y, add_nonneg hx hy, h.add h'⟩)
    (fun y _ _ ⟨x, hx, h⟩ => ⟨(y : ℤ) * x, by positivity, by simpa using h.smul (y : ℤ)⟩)
    (b := 2048) (by norm_num) (Nat.mul 2048 Chk.one) (Chk.entry T) h.2 w (Nat.add 7 w) k c 0 0 0
    (Nat.zero_le _) ⟨0, le_rfl, by simpa [Int.subNatNat_eq_coe] using Lin.zero⟩
  rw [Nat.zero_add] at this
  exact this

theorem rows_sound {R m : ℕ} (h : TabR v e R m) (w k c : ℕ) :
    ∃ x, 0 ≤ x ∧ Quad v e (k * 2 ^ w * 2 ^ 42) (Chk.rows R w k c) x := by
  have := loop_sound (Q := fun B N => ∃ x, 0 ≤ x ∧ Quad v e B N x)
    (fun ⟨x, hx, h⟩ hB => ⟨x, hx, h.mono hB⟩)
    (fun ⟨x, hx, h⟩ ⟨y, hy, h'⟩ => ⟨x + y, add_nonneg hx hy, h.add h'⟩)
    (fun y _ _ ⟨x, hx, h⟩ => ⟨(y : ℤ) * x, by positivity, by simpa using h.smul (y : ℤ)⟩)
    (b := 2 ^ 42) (by positivity) (Nat.mul (Nat.pow 2 42) Chk.allR) (Chk.entryR R) h.2 w (Nat.add 7 w) k c
    0 0 0 (Nat.zero_le _) ⟨0, le_rfl, by simpa [Int.subNatNat_eq_coe] using Quad.zero⟩
  rw [Nat.zero_add] at this
  exact this

theorem groups_sound {T n : ℕ} (h : TabT v T n) (w k : ℕ) : ∀ (c : ℕ) (a B : ℤ),
    (∃ x, 0 ≤ x ∧ Quad v e B a x) → ∃ x, 0 ≤ x ∧ Quad v e (B + k * (31 * 2 ^ w * 2 ^ 23))
      (Nat.rec (motive := fun _ => Nat → Int → Int) (fun _ a => a)
        (fun _ ih c a => ih (Nat.shiftRight c (Nat.add 12 (Nat.mul (Nat.add 7 w) (Chk.fld c 7 5))))
          (Int.add a (Int.mul (Chk.form T (Nat.mod c 128))
            (Chk.comb T w (Chk.fld c 7 5) (Nat.shiftRight c 12))))) k c a) x := by
  induction k with
  | zero => intro c a B h; simpa using h
  | succ k ih =>
    rintro c a B ⟨z, hz, ha⟩
    obtain ⟨x, hx, h1⟩ := h.2 (Nat.mod c 128)
    have hm : Chk.fld c 7 5 < 32 := Nat.mod_lt _ (by norm_num)
    obtain ⟨y, hy, h2⟩ := comb_sound h w (Chk.fld c 7 5) (Nat.shiftRight c 12)
    have h3 : Quad v e (31 * 2 ^ w * 2 ^ 23) _ _ := (h1.mul h2).mono (by
      have hm' : (Chk.fld c 7 5 : ℤ) ≤ 31 := by omega
      have := mul_le_mul_of_nonneg_right hm' (by positivity : (0 : ℤ) ≤ 2 ^ w * 2 ^ 23)
      linarith)
    have := ih (Nat.shiftRight c (Nat.add 12 (Nat.mul (Nat.add 7 w) (Chk.fld c 7 5)))) _
      (B + 31 * 2 ^ w * 2 ^ 23) ⟨z + x * y, add_nonneg hz (mul_nonneg hx hy), ha.add h3⟩
    rwa [show B + ((k + 1 : ℕ) : ℤ) * (31 * 2 ^ w * 2 ^ 23) =
      B + 31 * 2 ^ w * 2 ^ 23 + k * (31 * 2 ^ w * 2 ^ 23) by push_cast; ring]

/-- Each step of the elimination subtracts a square with a nonnegative factor. -/
private theorem elim_sound (r : ℕ) {B N : ℤ} {x : ℝ} (h : Quad v e B N x) :
    ∃ y ≤ x, Quad v e (B + 2 ^ 91) (Chk.elim r N) y := by
  have e1 : ∃ u G : ℕ, u < 2 ^ 38 ∧ Chk.elim r N =
      Int.sub N (Int.mul (Int.ofNat u) ((fun f => Int.mul f f) (Chk.lform G))) := by
    unfold Chk.elim
    exact ⟨_, _, Nat.mod_lt _ (Nat.two_pow_pos 38), rfl⟩
  have key : ∀ u G : ℕ, u < 2 ^ 38 → ∃ y ≤ x, Quad v e (B + 2 ^ 91)
      (Int.sub N (Int.mul (Int.ofNat u) ((fun f => Int.mul f f) (Chk.lform G)))) y := by
    intro u G hu
    obtain ⟨z, hz⟩ := lform_lin (v := v) G
    have h1 : Quad v e (2 ^ 91) ((u : ℤ) * (Chk.lform G * Chk.lform G)) _ :=
      ((hz.mul hz).smul (u : ℤ)).mono (by
        have : (u : ℤ) ≤ 2 ^ 38 := by exact_mod_cast hu.le
        rw [Nat.abs_cast]
        linarith)
    exact ⟨_, sub_le_self _ (mul_nonneg (by positivity) (mul_self_nonneg z)), h.sub h1⟩
  obtain ⟨u, G, hu, h1⟩ := e1
  rw [h1]
  exact key u G hu

seal Chk.elim

private theorem elims_cons (r : ℕ) (rs : List ℕ) (N : ℤ) :
    Chk.elims (r :: rs) N = Chk.elims rs (Chk.elim r N) := by
  unfold Chk.elims
  generalize Chk.elim = f
  cases N <;> rfl

private theorem elims_sound (rs : List ℕ) : ∀ {B N : ℤ} {x : ℝ}, Quad v e B N x →
    ∃ y ≤ x, Quad v e (B + rs.length * 2 ^ 91) (Chk.elims rs N) y := by
  induction rs with
  | nil =>
    intro B N x h
    refine ⟨x, le_rfl, ?_⟩
    rw [List.length_nil, Nat.cast_zero, zero_mul, add_zero]
    exact h
  | cons r rs ih =>
    intro B N x h
    obtain ⟨y, hy, h1⟩ := elim_sound r h
    obtain ⟨z, hz, h2⟩ := ih h1
    refine ⟨z, hz.trans hy, ?_⟩
    rw [elims_cons, List.length_cons, show B + ((rs.length + 1 : ℕ) : ℤ) * 2 ^ 91 =
      B + 2 ^ 91 + rs.length * 2 ^ 91 by push_cast; ring]
    exact h2

theorem leaf_sound (hv : ∀ i, 0 ≤ v i) (he : ∀ t, 0 ≤ e t) (hs : ∑ i, mass v i = 1)
    {T n R m : ℕ} (hT : TabT v T n) (hR : TabR v e R m) {c : ℕ}
    (h : Chk.leafOK T R c = true) : False := by
  obtain ⟨hw, h⟩ := Bool.and_eq_true_iff.mp h
  have hw : Chk.fld c 0 5 ≤ 30 := Nat.le_of_ble_eq_true hw
  have lt (s : ℕ) : Chk.fld c s 5 < 32 := Nat.mod_lt _ (by norm_num)
  have hr := lt 5
  have hg := lt 10
  generalize Chk.fld c 5 5 = k at h hr
  generalize Chk.fld c 10 5 = l at h hg
  generalize Chk.fld c 0 5 = w at h hw
  obtain ⟨x, hx, h1⟩ := rows_sound hR w k (Nat.shiftRight c 15)
  obtain ⟨y, hy, h2⟩ := groups_sound (e := e) hT w l
    (Nat.shiftRight c (Nat.add 15 (Nat.mul (Nat.add 7 w) k))) (Int.ofNat 0) 0 ⟨0, le_rfl, Quad.zero⟩
  have h0 : Quad v e (2 * (2 * 2)) Chk.sq _ := Lin.tot.mul Lin.tot
  have h3 := ((h0.add (h1.add (h2.smul (2 ^ 22)))).neg).smul (2 ^ (30 - w))
  obtain ⟨z, hz, h4⟩ := elims_sound [0, 192, 480, 2400, 3552, 4128, 5664, 6720, 8160, 8544,
    9408, 9504, 10176] h3
  have hp : (2 : ℤ) ^ (30 - w) * 2 ^ w = 2 ^ 30 := by rw [← pow_add, Nat.sub_add_cancel hw]
  have hp1 : (1 : ℤ) ≤ 2 ^ (30 - w) := one_le_pow₀ (by norm_num)
  have hp2 : (2 : ℤ) ^ (30 - w) ≤ 2 ^ 30 := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have h5 := Quad.nonneg hv he h4 ?_ h
  · rw [hs] at hz
    push_cast at hz
    have h6 : (1 : ℝ) ≤ 2 ^ (30 - w) := one_le_pow₀ (by norm_num)
    have h7 : (0 : ℝ) ≤ x + 2 ^ 22 * y := by positivity
    nlinarith [mul_nonneg (zero_le_one.trans h6) h7]
  · have hk : (k : ℤ) ≤ 31 := by omega
    have hl : (l : ℤ) ≤ 31 := by omega
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    calc (2 : ℤ) ^ (30 - w) * (2 * (2 * 2) + (k * 2 ^ w * 2 ^ 42 +
          2 ^ 22 * (0 + l * (31 * 2 ^ w * 2 ^ 23)))) + ((13 : ℕ) : ℤ) * 2 ^ 91
        = 8 * 2 ^ (30 - w) + 2 ^ (30 - w) * 2 ^ w * (k * 2 ^ 42 + 2 ^ 22 * (l * (31 * 2 ^ 23))) +
          13 * 2 ^ 91 := by push_cast; ring
      _ < 2 ^ 95 := by rw [hp]; linarith

end Erdos128.Vega

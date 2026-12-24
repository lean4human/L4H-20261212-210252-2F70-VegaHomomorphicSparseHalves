import Erdos128.Vega.Pack

/-!
# The sign test and the constants of the checker

`Chk.nonneg` tests whether all coefficients of a packed form are nonnegative.
-/

namespace Erdos128.Vega

open Finset

/-- the fourteen class masses; the two pieces of the border have the same mass -/
def mass (v : Fin 13 → ℝ) : Fin 14 → ℝ :=
  ![v 0, v 1, v 2, v 3, v 4, v 0 + v 1 + v 2 - v 3 - v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12]

/-- the packed class masses -/
def pw : Fin 14 → ℤ :=
  ![Chk.w0, Chk.w1, Chk.w2, Chk.w3, Chk.w4, Chk.w5, Chk.w6, Chk.w7, Chk.w8, Chk.w9, Chk.w10,
    Chk.w11, Chk.w12, Chk.w13]

variable {v : Fin 13 → ℝ} {e : Fin 6 → ℝ} {B C N M : ℤ} {x y : ℝ}

/-! ### The sign test -/

/-- A number whose digits `c p` in base `2 ^ 96` are less than `2 ^ 95` in absolute value and whose
bits `96 * p + 95` vanish has only nonnegative digits. -/
private theorem digits_nonneg (k : ℕ) : ∀ (c : ℕ → ℤ) (n : ℕ), (∀ p, |c p| < 2 ^ 95) →
    (n : ℤ) = ∑ p ∈ range k, c p * 2 ^ (96 * p) →
    (∀ p < k, n.testBit (96 * p + 95) = false) → ∀ p < k, 0 ≤ c p := by
  induction k with
  | zero => intro c n _ _ _ p hp; omega
  | succ k ih =>
    intro c n hc hn hb
    obtain ⟨s, hs⟩ : ∃ s : ℤ, s = ∑ p ∈ range k, c (p + 1) * 2 ^ (96 * p) := ⟨_, rfl⟩
    have hn' : (n : ℤ) = 2 ^ 96 * s + c 0 := by
      rw [hn, sum_range_succ', hs, mul_sum]
      simp only [mul_zero, pow_zero, mul_one]
      congr 1
      refine sum_congr rfl fun p _ => ?_
      rw [show 96 * (p + 1) = 96 * p + 96 by ring, pow_add]
      ring
    have h0 := hb 0 (by omega)
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at h0
    have hc0 := abs_lt.1 (hc 0)
    have h0' : 0 ≤ c 0 := by norm_num at h0 hc0 hn'; omega
    have hdiv : ((n / 2 ^ 96 : ℕ) : ℤ) = s := by norm_num at h0 hc0 hn' ⊢; omega
    intro p hp
    rcases p with _ | p
    · exact h0'
    · refine ih (fun p => c (p + 1)) (n / 2 ^ 96) (fun p => hc _) (hdiv.trans hs) ?_ p (by omega)
      intro q hq
      rw [Nat.testBit_div_two_pow, show 96 * q + 95 + 96 = 96 * (q + 1) + 95 by ring]
      exact hb _ (by omega)

/-- The quotient in the definition of `Chk.allR` is a geometric sum. -/
private theorem div_eq_sum (a k r : ℕ) (hr : r = a * k) (ha : a ≠ 0) :
    Nat.div (Nat.sub (Nat.pow 2 r) 1) (Nat.sub (Nat.pow 2 a) 1) = ∑ p ∈ range k, 2 ^ (a * p) := by
  have h := Nat.geomSum_eq (m := 2 ^ a) (Nat.le_self_pow ha 2) k
  simp only [← pow_mul, ← hr] at h
  exact h.symm

private theorem allR_eq : Chk.allR = ∑ p ∈ range 213, 2 ^ (96 * p) := by
  unfold Chk.allR
  generalize h : 20448 = r
  exact div_eq_sum 96 213 r h.symm (by norm_num)

private theorem hi_eq : Chk.hi = Chk.allR * 2 ^ 95 := by
  unfold Chk.hi
  generalize Chk.allR = a
  rfl

private theorem geom_succ (a k : ℕ) :
    ∑ q ∈ range (k + 1), 2 ^ (a * q) = 2 ^ a * (∑ q ∈ range k, 2 ^ (a * q)) + 1 := by
  rw [sum_range_succ', mul_sum, mul_zero, pow_zero]
  simp only [mul_add, mul_one, pow_add, mul_comm]

/-- The bits of a sum of powers of `2 ^ 96`. -/
private theorem testBit_geom (k : ℕ) : ∀ p < k,
    (∑ q ∈ range k, 2 ^ (96 * q)).testBit (96 * p) = true := by
  induction k with
  | zero => intro p hp; omega
  | succ k ih =>
    intro p hp
    rw [geom_succ]
    generalize hs : ∑ q ∈ range k, 2 ^ (96 * q) = s at ih
    rcases p with _ | p
    · rw [mul_zero, Nat.testBit_zero, decide_eq_true_iff]
      omega
    · rw [mul_add, mul_one, ← Nat.testBit_div_two_pow, show (2 ^ 96 * s + 1) / 2 ^ 96 = s by omega]
      exact ih p (by omega)

/-- The sign test for coefficients. -/
private theorem coeff_nonneg (c : ℕ → ℤ) (hc : ∀ p, |c p| < 2 ^ 95)
    (hn : N = ∑ p ∈ range 213, c p * 2 ^ (96 * p)) (hN : Chk.nonneg N = true) :
    ∀ p < 213, 0 ≤ c p := by
  rcases N with n | n
  · have h : n &&& Chk.hi = 0 := Nat.eq_of_beq_eq_true hN
    refine digits_nonneg 213 c n hc hn fun p hp => ?_
    have hb : Chk.hi.testBit (96 * p + 95) = true := by
      rw [hi_eq, allR_eq, Nat.testBit_mul_two_pow]
      simpa using testBit_geom 213 p hp
    have := congrArg (fun m => m.testBit (96 * p + 95)) h
    simpa [Nat.testBit_and, hb] using this
  · exact absurd hN (by intro h; exact Bool.false_ne_true h)

private theorem rul_inj : Function.Injective rul := by decide

private theorem rul_lt (i : Fin 13) : rul i < 213 := by revert i; decide

/-- The sign test for the coefficients of a linear form. -/
private theorem lin_nonneg (c : Fin 13 → ℤ) (hc : ∀ i, |c i| < 2 ^ 95)
    (hn : N = ∑ i, c i * 2 ^ (96 * rul i)) (hN : Chk.nonneg N = true) (i : Fin 13) : 0 ≤ c i := by
  have hd : ∀ j, (∑ i, if rul i = rul j then c i else 0) = c j := fun j => by
    simp [rul_inj.eq_iff]
  rw [← hd i]
  refine coeff_nonneg (fun p => ∑ i, if rul i = p then c i else 0) (fun p => ?_) ?_ hN _ (rul_lt i)
  · by_cases h : ∃ j, rul j = p
    · obtain ⟨j, rfl⟩ := h
      simpa only [hd] using hc j
    · push Not at h
      simp [h]
  · simp only [sum_mul, ite_mul, zero_mul]
    rw [hn, sum_comm]
    exact sum_congr rfl fun i _ => by simp [rul_lt i]

theorem Lin.nonneg (hv : ∀ i, 0 ≤ v i) (h : Lin v B N x) (hB : B < 2 ^ 95)
    (hN : Chk.nonneg N = true) : 0 ≤ x := by
  obtain ⟨c, hc, hn, rfl⟩ := h
  have h0 := lin_nonneg c (fun i => (hc i).trans_lt hB) hn hN
  exact sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast h0 i) (hv i)

theorem Quad.nonneg (hv : ∀ i, 0 ≤ v i) (he : ∀ t, 0 ≤ e t) (h : Quad v e B N x) (hB : B < 2 ^ 95)
    (hN : Chk.nonneg N = true) : 0 ≤ x := by
  obtain ⟨c, hc, hn, rfl⟩ := h
  have h0 := coeff_nonneg c (fun i => (hc i).trans_lt hB) hn hN
  exact sum_nonneg fun p hp =>
    mul_nonneg (by exact_mod_cast h0 p (mem_range.1 hp)) (pval_nonneg hv he p)

/-! ### The constants of the checker -/

private theorem sum_fin13 (f : Fin 13 → ℕ) : ∑ i, f i = Nat.add (f 0) (Nat.add (f 1)
    (Nat.add (f 2) (Nat.add (f 3) (Nat.add (f 4) (Nat.add (f 5) (Nat.add (f 6) (Nat.add (f 7)
    (Nat.add (f 8) (Nat.add (f 9) (Nat.add (f 10) (Nat.add (f 11) (f 12)))))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

/-- The checker spreads the fields of `w` bits of `c` to the digits `rul i`. -/
theorem expand_eq (w c : ℕ) :
    Chk.expand w c = ∑ i : Fin 13, (c >>> (w * i) % 2 ^ w) * 2 ^ (96 * rul i) := by
  have h : ∀ i r j, r = 96 * rul j →
      Nat.shiftLeft (Nat.mod (Nat.shiftRight c (Nat.mul w i)) (Nat.pow 2 w)) r =
      (c >>> (w * i) % 2 ^ w) * 2 ^ (96 * rul j) := by
    rintro i r j rfl
    exact Nat.shiftLeft_eq _ _
  rw [sum_fin13]
  unfold Chk.expand
  dsimp only
  rw [h 0 0 0 rfl, h 1 192 1 rfl, h 2 480 2 rfl, h 3 2400 3 rfl, h 4 3552 4 rfl, h 5 4128 5 rfl,
    h 6 5664 6 rfl, h 7 6720 7 rfl, h 8 8160 8 rfl, h 9 8544 9 rfl, h 10 9408 10 rfl,
    h 11 9504 11 rfl, h 12 10176 12 rfl]
  rfl

/-- the packed form of the sum of the thirteen masses -/
private theorem one_eq : ((Chk.one : ℕ) : ℤ) = ∑ i, 1 * 2 ^ (96 * rul i) := by
  have h : ∀ i : Fin 13, 8191 >>> (1 * (i : ℕ)) % 2 ^ 1 = 1 := by decide
  rw [Chk.one, expand_eq]
  simp only [h]
  push_cast
  rfl

/-- A form which passes the test `Chk.small k` has coefficients at most `2 ^ k`. -/
theorem Quad.small (h : Quad v e B N x) (hB : B ≤ 2 ^ 94) {k : ℕ} (hk : k ≤ 93)
    (hN : Chk.small k N = true) : Quad v e (2 ^ k) N x := by
  obtain ⟨c, hc, hn, hx⟩ := h
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hN
  have hb : ∀ p, -2 ^ 94 ≤ c p ∧ c p ≤ 2 ^ 94 := fun p => abs_le.1 ((hc p).trans hB)
  have hk0 : (0 : ℤ) ≤ 2 ^ k := by positivity
  have hk1 : (2 : ℤ) ^ k ≤ 2 ^ 93 := pow_le_pow_right₀ (by norm_num) hk
  have h2k : ((Nat.pow 2 k : ℕ) : ℤ) = 2 ^ k := Nat.cast_pow 2 k
  have e1 : Int.add (Int.ofNat (Nat.mul (Nat.pow 2 k) Chk.allR)) N =
      ∑ p ∈ range 213, (2 ^ k + c p) * 2 ^ (96 * p) := by
    change ((Nat.pow 2 k * Chk.allR : ℕ) : ℤ) + N = _
    rw [Nat.cast_mul, h2k, allR_eq, hn]
    push_cast
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => (add_mul _ _ _).symm
  have e2 : Int.sub (Int.ofNat (Nat.mul (Nat.pow 2 k) Chk.allR)) N =
      ∑ p ∈ range 213, (2 ^ k - c p) * 2 ^ (96 * p) := by
    change ((Nat.pow 2 k * Chk.allR : ℕ) : ℤ) - N = _
    rw [Nat.cast_mul, h2k, allR_eq, hn]
    push_cast
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun p _ => (sub_mul _ _ _).symm
  have a1 := coeff_nonneg (fun p => 2 ^ k + c p)
    (fun p => abs_lt.2 (by have := hb p; constructor <;> linarith)) e1 h1
  have a2 := coeff_nonneg (fun p => 2 ^ k - c p)
    (fun p => abs_lt.2 (by have := hb p; constructor <;> linarith)) e2 h2
  refine ⟨fun p => if p < 213 then c p else 0, fun p => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs with hp
    · exact abs_le.2 ⟨by linarith [a1 p hp], by linarith [a2 p hp]⟩
    · rwa [abs_zero]
  · rw [hn]
    exact sum_congr rfl fun p hp => by dsimp only; rw [ite_eq_left (mem_range.1 hp)]
  · rw [hx]
    exact sum_congr rfl fun p hp => by dsimp only; rw [ite_eq_left (mem_range.1 hp)]

theorem Lin.one : Lin v 1 (Chk.one : ℕ) (∑ i, v i) :=
  ⟨fun _ => 1, by simp, one_eq, by simp⟩

/-- A power of two of the checker as a power of `2 ^ 96`. -/
private theorem pow_eq (j : Fin 13) (r : ℕ) (hr : r = 96 * rul j) :
    ((Nat.pow 2 r : ℕ) : ℤ) = 2 ^ (96 * rul j) := by
  rw [hr]
  exact Nat.cast_pow 2 _

private theorem lin_pow (j : Fin 13) (r : ℕ) (hr : r = 96 * rul j) :
    Lin v 1 (Int.ofNat (Nat.pow 2 r)) (v j) := by
  have h := Lin.single (v := v) j
  rwa [← pow_eq j r hr] at h

private theorem w5_eq (a b c d : ℕ) (ha : a = 96 * rul 1) (hb : b = 96 * rul 2)
    (hc : c = 96 * rul 3) (hd : d = 96 * rul 4) :
    Int.subNatNat (Nat.add 1 (Nat.add (Nat.pow 2 a) (Nat.pow 2 b)))
      (Nat.add (Nat.pow 2 c) (Nat.pow 2 d)) = 2 ^ (96 * rul 0) + (2 ^ (96 * rul 1) +
        2 ^ (96 * rul 2)) - (2 ^ (96 * rul 3) + 2 ^ (96 * rul 4)) := by
  rw [← pow_eq 1 a ha, ← pow_eq 2 b hb, ← pow_eq 3 c hc, ← pow_eq 4 d hd]
  exact Int.subNatNat_eq_coe

private theorem lin_w5 : Lin v 1 Chk.w5 (v 0 + v 1 + v 2 - v 3 - v 4) := by
  have h : ∀ f : Fin 13 → ℤ, f 0 + (f 1 + f 2) - (f 3 + f 4) =
      ∑ i, (![1, 1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 13 → ℤ) i * f i := fun f => by
    simp [Fin.sum_univ_succ]
    ring
  refine ⟨![1, 1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0], by decide, ?_, ?_⟩
  · rw [← h fun i => 2 ^ (96 * rul i)]
    unfold Chk.w5
    generalize ha : 192 = a, hb : 480 = b, hc : 2400 = c, hd : 3552 = d
    exact w5_eq a b c d ha.symm hb.symm hc.symm hd.symm
  · simp [Fin.sum_univ_succ]
    ring

seal Chk.w0 Chk.w1 Chk.w2 Chk.w3 Chk.w4 Chk.w5 Chk.w6 Chk.w7 Chk.w8 Chk.w9 Chk.w10 Chk.w11 Chk.w12 Chk.w13 Chk.one

theorem Lin.pw (i : Fin 14) : Lin v 1 (pw i) (mass v i) := by
  fin_cases i
  · change Lin v 1 Chk.w0 (v 0); unfold Chk.w0; exact lin_pow 0 0 rfl
  · change Lin v 1 Chk.w1 (v 1); unfold Chk.w1; generalize h : 192 = r
    exact lin_pow 1 r h.symm
  · change Lin v 1 Chk.w2 (v 2); unfold Chk.w2; generalize h : 480 = r
    exact lin_pow 2 r h.symm
  · change Lin v 1 Chk.w3 (v 3); unfold Chk.w3; generalize h : 2400 = r
    exact lin_pow 3 r h.symm
  · change Lin v 1 Chk.w4 (v 4); unfold Chk.w4; generalize h : 3552 = r
    exact lin_pow 4 r h.symm
  · exact lin_w5
  · change Lin v 1 Chk.w6 (v 5); unfold Chk.w6; generalize h : 4128 = r
    exact lin_pow 5 r h.symm
  · change Lin v 1 Chk.w7 (v 6); unfold Chk.w7; generalize h : 5664 = r
    exact lin_pow 6 r h.symm
  · change Lin v 1 Chk.w8 (v 7); unfold Chk.w8; generalize h : 6720 = r
    exact lin_pow 7 r h.symm
  · change Lin v 1 Chk.w9 (v 8); unfold Chk.w9; generalize h : 8160 = r
    exact lin_pow 8 r h.symm
  · change Lin v 1 Chk.w10 (v 9); unfold Chk.w10; generalize h : 8544 = r
    exact lin_pow 9 r h.symm
  · change Lin v 1 Chk.w11 (v 10); unfold Chk.w11; generalize h : 9408 = r
    exact lin_pow 10 r h.symm
  · change Lin v 1 Chk.w12 (v 11); unfold Chk.w12; generalize h : 9504 = r
    exact lin_pow 11 r h.symm
  · change Lin v 1 Chk.w13 (v 12); unfold Chk.w13; generalize h : 10176 = r
    exact lin_pow 12 r h.symm

theorem Lin.tot : Lin v 2 Chk.tot (∑ i, mass v i) := by
  have hx : ∑ i, mass v i = ∑ i, v i + mass v 5 := by
    simp [Fin.sum_univ_succ, mass]
    ring
  rw [hx]
  exact Lin.one.add (Lin.pw 5)

end Erdos128.Vega

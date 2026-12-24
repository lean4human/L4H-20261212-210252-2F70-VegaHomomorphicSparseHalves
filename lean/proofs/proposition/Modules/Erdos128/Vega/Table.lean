import Erdos128.Vega.Digits

/-!
# The tables of the checker

`TabT v T n`: all entries of `T` are linear forms which are nonnegative at `v`.
`TabR v e R m`: all entries of `R` are quadratic forms which are nonnegative at `v, e`.
-/

namespace Erdos128.Vega

open Finset

variable {v : Fin 13 → ℝ} {e : Fin 6 → ℝ}

/-- the value at `v` of the linear form with code `c` -/
noncomputable def cval (v : Fin 13 → ℝ) (c : ℕ) : ℝ :=
  ∑ i : Fin 13, (2048 - ((c >>> (12 * (i : ℕ)) % 4096 : ℕ) : ℝ)) * v i

def TabT (v : Fin 13 → ℝ) (T n : ℕ) : Prop :=
  T < 2 ^ (10272 * n) ∧ ∀ k, ∃ x, 0 ≤ x ∧ Lin v 2048 (Chk.form T k) x

def TabR (v : Fin 13 → ℝ) (e : Fin 6 → ℝ) (R m : ℕ) : Prop :=
  R < 2 ^ (20448 * m) ∧ ∀ k, ∃ x, 0 ≤ x ∧ Quad v e (2 ^ 42) (Chk.formR R k) x

/-! ### The constants -/

private theorem mskT_eq : Chk.mskT = 2 ^ 10272 - 1 := by decide +kernel

private theorem mskR_eq : Chk.mskR = 2 ^ 20448 - 1 := by decide +kernel

private theorem one_eq : Chk.one = ∑ i : Fin 13, 2 ^ (96 * rul i) := by
  rw [Chk.one, expand_eq]
  refine sum_congr rfl fun i _ => ?_
  have : 8191 >>> (1 * (i : ℕ)) % 2 ^ 1 = 1 := by revert i; decide
  rw [this, one_mul]

private theorem allR_eq : Chk.allR = ∑ p ∈ range 213, 2 ^ (96 * p) := by
  decide +kernel

private theorem low_eq : Chk.low = ∑ p ∈ range 213, (2 ^ 46 - 1) * 2 ^ (96 * p) := by
  decide +kernel

seal Chk.mskT Chk.mskR Chk.one Chk.allR Chk.low

/-! ### Entries of a table with stride `s` -/

/-- the entry `k` as a quotient and a remainder -/
private theorem entry_eq (s T k : ℕ) :
    (T >>> (s * k)) &&& (2 ^ s - 1) = T / 2 ^ (s * k) % 2 ^ s := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

/-- the length of the table after appending `E` -/
private theorem push_lt {s T n E : ℕ} (hT : T < 2 ^ (s * n)) (hE : E < 2 ^ s) :
    T + E <<< (s * n) < 2 ^ (s * (n + 1)) := by
  rw [Nat.shiftLeft_eq, Nat.mul_succ, pow_add, mul_comm (2 ^ (s * n))]
  calc T + E * 2 ^ (s * n) < (E + 1) * 2 ^ (s * n) := by rw [add_mul, one_mul]; omega
    _ ≤ 2 ^ s * 2 ^ (s * n) := Nat.mul_le_mul_right _ hE

/-- Appending `E` as entry `n` changes only the entry `n`. -/
private theorem entry_push {s T n E : ℕ} (hT : T < 2 ^ (s * n)) (hE : E < 2 ^ s) (k : ℕ) :
    ((T + E <<< (s * n)) >>> (s * k)) &&& (2 ^ s - 1) =
      if k = n then E else (T >>> (s * k)) &&& (2 ^ s - 1) := by
  rw [entry_eq, entry_eq]
  have hp (k : ℕ) : 0 < 2 ^ (s * k) := by positivity
  rcases lt_trichotomy k n with h | rfl | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
    have : E * 2 ^ (s * (k + j + 1)) = 2 ^ (s * k) * (2 ^ s * (E * 2 ^ (s * j))) := by ring
    rw [ite_eq_right h.ne, Nat.shiftLeft_eq, this, Nat.add_mul_div_left _ _ (hp k),
      Nat.add_mul_mod_self_left]
  · rw [ite_eq_left rfl, Nat.shiftLeft_eq, Nat.add_mul_div_right _ _ (hp k), Nat.div_eq_of_lt hT,
      zero_add, Nat.mod_eq_of_lt hE]
  · have h1 := (push_lt hT hE).trans_le
      (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left s (Nat.succ_le_of_lt h)))
    rw [ite_eq_right h.ne', Nat.div_eq_of_lt h1,
      Nat.div_eq_of_lt ((Nat.le_add_right _ _).trans_lt h1)]

/-! ### The table of linear forms -/

/-- the sum of the digits `f i` at the positions `rul i` -/
private def pack (f : Fin 13 → ℕ) : ℕ := ∑ i, f i * 2 ^ (96 * rul i)

private theorem pack_lt {f : Fin 13 → ℕ} (hf : ∀ i, f i ≤ 4096) : pack f < 2 ^ 10272 := by
  have hr : ∀ i, 96 * rul i ≤ 10176 := by decide
  calc pack f ≤ ∑ _i : Fin 13, 4096 * 2 ^ 10176 :=
        sum_le_sum fun i _ => Nat.mul_le_mul (hf i) (pow_le_pow_right₀ one_le_two (hr i))
    _ = 13 * 4096 * 2 ^ 10176 := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
    _ < 2 ^ 96 * 2 ^ 10176 := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = 2 ^ 10272 := by rw [← pow_add]

private theorem entry_pushT {T n E : ℕ} (hT : T < 2 ^ (10272 * n)) (hE : E < 2 ^ 10272)
    (k : ℕ) :
    Chk.entry (Chk.push T n E) k = if k = n then E else Chk.entry T k := by
  have := entry_push hT hE k
  rwa [← mskT_eq] at this

/-- Appends the form with the coefficients `2048 - f i`. -/
private theorem TabT.push_pack {T n : ℕ} (h : TabT v T n) {f : Fin 13 → ℕ}
    (hf : ∀ i, f i ≤ 4096) (hx : 0 ≤ ∑ i, (2048 - (f i : ℝ)) * v i) :
    TabT v (Chk.push T n (pack f)) (n + 1) := by
  refine ⟨push_lt (s := 10272) h.1 (pack_lt hf), fun k => ?_⟩
  rw [Chk.form, entry_pushT h.1 (pack_lt hf)]
  by_cases hk : k = n
  · rw [ite_eq_left hk]
    refine ⟨_, hx, fun i => 2048 - f i, fun i => ?_, ?_, ?_⟩
    · have := hf i
      change |(2048 : ℤ) - f i| ≤ 2048
      rw [abs_le]
      constructor <;> omega
    · rw [Int.subNatNat_eq_coe, Nat.mul_eq, one_eq, pack]
      push_cast
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => (sub_mul _ _ _).symm
    · push_cast
      rfl
  · rw [ite_eq_right hk]
    exact h.2 k

private theorem field_lt (c : ℕ) (i : Fin 13) : c >>> (12 * (i : ℕ)) % 4096 < 4096 :=
  Nat.mod_lt _ (by norm_num)

private theorem expand_pack (c : ℕ) :
    Chk.expand 12 c = pack fun i => c >>> (12 * (i : ℕ)) % 4096 := by
  have h := expand_eq 12 c
  have h2 : (2 : ℕ) ^ 12 = 4096 := by norm_num
  rw [h2] at h
  exact h

/-! ### The table of quadratic forms -/

/-- the number with the digits `d p`, `p < n`, in base `2 ^ 96` -/
private def digs (d : ℕ → ℕ) (n : ℕ) : ℕ := ∑ p ∈ range n, d p * 2 ^ (96 * p)

private theorem digs_succ (d : ℕ → ℕ) (n : ℕ) :
    digs d (n + 1) = 2 ^ 96 * digs (fun p => d (p + 1)) n + d 0 := by
  rw [digs, sum_range_succ', digs, mul_sum, mul_zero, pow_zero, mul_one]
  refine congrArg (· + d 0) (sum_congr rfl fun p _ => ?_)
  rw [Nat.mul_succ, pow_add]
  ring

private theorem digs_lt {d : ℕ → ℕ} (hd : ∀ p, d p < 2 ^ 96) (n : ℕ) :
    digs d n < 2 ^ (96 * n) := by
  induction n with
  | zero => simp [digs]
  | succ n ih =>
    have := push_lt ih (hd n)
    rwa [Nat.shiftLeft_eq, digs, ← sum_range_succ (fun p => d p * 2 ^ (96 * p))] at this

/-- Dividing all digits by `2 ^ 50` at once: shift, then keep `46` bits of each digit. -/
private theorem digs_shift_and (n : ℕ) : ∀ d : ℕ → ℕ, (∀ p, d p < 2 ^ 96) →
    digs d n >>> 50 &&& digs (fun _ => 2 ^ 46 - 1) n = digs (fun p => d p / 2 ^ 50) n := by
  induction n with
  | zero => intro d _; simp [digs]
  | succ n ih =>
    intro d hd
    have h0 := hd 0
    have h1 : d 0 / 2 ^ 50 < 2 ^ 46 := by omega
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [digs_succ, digs_succ, digs_succ, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_mul_add _ h0, Nat.testBit_two_pow_mul_add _ (by norm_num),
      Nat.testBit_two_pow_mul_add _ (h1.trans (by norm_num)), Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 96
    · rw [ite_eq_left hi, ite_eq_left hi, Nat.testBit_div_two_pow]
      by_cases h46 : i < 46
      · rw [ite_eq_left (by omega), decide_eq_true h46, Bool.and_true, add_comm]
      · have := Nat.testBit_lt_two_pow (h1.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 h46)))
        rw [Nat.testBit_div_two_pow] at this
        rw [this, decide_eq_false h46, Bool.and_false]
    · have := congrArg (Nat.testBit · (i - 96)) (ih (fun p => d (p + 1)) fun p => hd _)
      simp only [Nat.testBit_and, Nat.testBit_shiftRight] at this
      rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right (by omega), ← this,
        Nat.add_sub_assoc (not_lt.1 hi)]

/-- Keeping the lowest `b p` bits of the digit `p` of `G`. -/
private theorem and_digs (n : ℕ) : ∀ (G : ℕ) (b : ℕ → ℕ), (∀ p, b p ≤ 96) →
    G &&& digs (fun p => 2 ^ b p - 1) n = digs (fun p => G >>> (96 * p) % 2 ^ b p) n := by
  induction n with
  | zero => intro G b _; simp [digs]
  | succ n ih =>
    intro G b hb
    have h0 : 2 ^ b 0 ≤ 2 ^ 96 := Nat.pow_le_pow_right two_pos (hb 0)
    have hp := Nat.two_pow_pos (b 0)
    refine Nat.eq_of_testBit_eq fun i => ?_
    have h1 : (fun p => G >>> (96 * (p + 1)) % 2 ^ b (p + 1)) =
        fun p => (G >>> 96) >>> (96 * p) % 2 ^ b (p + 1) := funext fun p => by
      rw [← Nat.shiftRight_add, Nat.mul_succ, Nat.add_comm]
    rw [digs_succ, digs_succ, h1, ← ih (G >>> 96) (fun p => b (p + 1)) fun p => hb _, mul_zero,
      Nat.shiftRight_zero, Nat.testBit_and, Nat.testBit_two_pow_mul_add _ (by omega),
      Nat.testBit_two_pow_mul_add _ ((Nat.mod_lt _ hp).trans_le h0)]
    by_cases hi : i < 96
    · rw [ite_eq_left hi, ite_eq_left hi, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow,
        Bool.and_comm]
    · rw [ite_eq_right hi, ite_eq_right hi, Nat.testBit_and, Nat.testBit_shiftRight,
        Nat.add_sub_of_le (not_lt.1 hi)]

private theorem rul_inj : Function.Injective rul := by decide

/-- the bits of the digits which `Chk.lform` keeps -/
private def bit27 (p : ℕ) : ℕ := if p ∈ List.ofFn rul then 27 else 0

unseal Chk.one in
private theorem mask_eq :
    Nat.mul (Nat.sub (Nat.pow 2 27) 1) Chk.one = digs (fun p => 2 ^ bit27 p - 1) 213 := by
  decide +kernel

/-- The forms whose squares the checker subtracts. -/
theorem lform_lin (G : ℕ) : ∃ x, Lin v (2 ^ 26) (Chk.lform G) x := by
  have h1 : ∀ i, bit27 (rul i) = 27 := by decide
  have h2 : ∀ p, bit27 p ≤ 96 := fun p => by unfold bit27; split_ifs <;> norm_num
  have h3 : digs (fun p => G >>> (96 * p) % 2 ^ bit27 p) 213 =
      ∑ i, (G >>> (96 * rul i) % 2 ^ 27) * 2 ^ (96 * rul i) := by
    have h4 : univ.image rul ⊆ range 213 := by decide
    rw [digs, ← sum_subset h4 fun p _ hp => ?_, sum_image fun _ _ _ _ h => rul_inj h]
    · exact sum_congr rfl fun i _ => by rw [h1]
    · have : bit27 p = 0 := by
        unfold bit27
        refine ite_eq_right fun h => hp ?_
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 h
        exact mem_image_of_mem _ (mem_univ i)
      rw [this, pow_zero, Nat.mod_one, zero_mul]
  refine ⟨_, fun i => ((G >>> (96 * rul i) % 2 ^ 27 : ℕ) : ℤ) - 2 ^ 26, fun i => ?_, ?_, rfl⟩
  · dsimp only
    have := Nat.mod_lt (G >>> (96 * rul i)) (Nat.two_pow_pos 27)
    rw [abs_le]
    constructor <;> omega
  · have h5 : Nat.land G (Nat.mul (Nat.sub (Nat.pow 2 27) 1) Chk.one) =
        ∑ i, (G >>> (96 * rul i) % 2 ^ 27) * 2 ^ (96 * rul i) := by
      rw [mask_eq, ← h3]
      exact and_digs 213 G bit27 h2
    rw [Chk.lform, h5, Int.subNatNat_eq_coe, Nat.mul_eq, one_eq]
    push_cast
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => (sub_mul _ _ _).symm

private theorem entry_pushR {R m E : ℕ} (hR : R < 2 ^ (20448 * m)) (hE : E < 2 ^ 20448)
    (k : ℕ) :
    Chk.entryR (R + E <<< (20448 * m)) k = if k = m then E else Chk.entryR R k := by
  have := entry_push hR hE k
  rwa [← mskR_eq] at this

/-- The entry which is appended for a form with the coefficients `2 ^ 92 - d p`. -/
private theorem pushR_eq (R m : ℕ) {N : ℤ} {d : ℕ → ℕ} (hd : ∀ p, d p < 2 ^ 96)
    (hN : N = ∑ p ∈ range 213, (2 ^ 92 - (d p : ℤ)) * 2 ^ (96 * p)) :
    Chk.pushR R m N = R + digs (fun p => d p / 2 ^ 50) 213 <<< (20448 * m) := by
  have h : ((2 ^ 92 * Chk.allR : ℕ) : ℤ) - N = (digs d 213 : ℕ) := by
    rw [hN, allR_eq, digs]
    push_cast
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by ring
  change R + ((((2 ^ 92 * Chk.allR : ℕ) : ℤ) - N).toNat >>> 50 &&& Chk.low) <<< (20448 * m) = _
  rw [h, Int.toNat_natCast, low_eq]
  exact congrArg (R + · <<< (20448 * m)) (digs_shift_and 213 d hd)

/-! ### Building the tables -/

theorem TabT.zero (hv : ∀ i, 0 ≤ v i) : TabT v 0 0 := by
  refine ⟨by simp, fun k => ⟨∑ i, 2048 * v i,
    sum_nonneg fun i _ => mul_nonneg (by norm_num) (hv i),
    fun _ => 2048, fun _ => by norm_num, ?_, by push_cast; rfl⟩⟩
  have h : Chk.entry 0 k = 0 := by
    change 0 >>> (10272 * k) &&& Chk.mskT = 0
    rw [Nat.zero_shiftRight, Nat.zero_and]
  rw [Chk.form, h, Int.subNatNat_eq_coe, Nat.mul_eq, one_eq]
  push_cast
  rw [mul_sum, sub_zero]

theorem TabT.push {T n : ℕ} (h : TabT v T n) (c : ℕ) (hc : 0 ≤ cval v c) :
    TabT v (Chk.push T n (Chk.expand 12 c)) (n + 1) := by
  rw [expand_pack]
  exact h.push_pack (fun i => (field_lt c i).le) hc

theorem TabT.push_neg {T n : ℕ} (h : TabT v T n) (c : ℕ) (hc : cval v c ≤ 0) :
    TabT v (Chk.push T n (Nat.sub (Nat.mul 4096 Chk.one) (Chk.expand 12 c))) (n + 1) := by
  have hE : Nat.sub (Nat.mul 4096 Chk.one) (Chk.expand 12 c) =
      pack fun i => 4096 - c >>> (12 * (i : ℕ)) % 4096 := by
    rw [expand_pack, Nat.sub_eq, Nat.mul_eq, one_eq, pack, pack, mul_sum,
      ← sum_tsub_distrib _ fun i _ => Nat.mul_le_mul_right _ (field_lt c i).le]
    exact sum_congr rfl fun i _ => (Nat.sub_mul _ _ _).symm
  rw [hE]
  refine h.push_pack (fun i => Nat.sub_le _ _) ?_
  have : ∑ i : Fin 13, (2048 - ((4096 - c >>> (12 * (i : ℕ)) % 4096 : ℕ) : ℝ)) * v i =
      -cval v c := by
    rw [cval, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.cast_sub (field_lt c i).le]
    push_cast
    ring
  rw [this]
  exact neg_nonneg.2 hc

theorem TabR.zero (hv : ∀ i, 0 ≤ v i) (he : ∀ t, 0 ≤ e t) : TabR v e 0 0 := by
  refine ⟨by simp, fun k => ⟨∑ p ∈ range 213, 2 ^ 42 * pval v e p,
    sum_nonneg fun p _ => mul_nonneg (by positivity) (pval_nonneg hv he p),
    fun _ => 2 ^ 42, fun _ => by norm_num, ?_, sum_congr rfl fun p _ => by norm_num⟩⟩
  have h : Chk.entryR 0 k = 0 := by
    change 0 >>> (20448 * k) &&& Chk.mskR = 0
    rw [Nat.zero_shiftRight, Nat.zero_and]
  rw [Chk.formR, h, Int.subNatNat_eq_coe, Nat.mul_eq, Nat.pow_eq, allR_eq]
  push_cast
  rw [mul_sum, sub_zero]

/-- The digits of `N / 2 ^ 50` are rounded up, which is allowed as the monomials are nonnegative. -/
theorem TabR.push (hv : ∀ i, 0 ≤ v i) (he : ∀ t, 0 ≤ e t) {R m : ℕ} (h : TabR v e R m)
    {N : ℤ} {x : ℝ} (hN : Quad v e (2 ^ 92) N x) (hx : 0 ≤ x) :
    TabR v e (Chk.pushR R m N) (m + 1) := by
  obtain ⟨c, hc, hNc, hxc⟩ := hN
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℕ, ∀ p, (d p : ℤ) = 2 ^ 92 - c p :=
    ⟨fun p => (2 ^ 92 - c p).toNat, fun p =>
      Int.toNat_of_nonneg (sub_nonneg.2 ((le_abs_self _).trans (hc p)))⟩
  have hd1 (p : ℕ) : d p ≤ 2 ^ 93 := by
    have h1 := (abs_le.1 (hc p)).1
    have h2 := hd p
    omega
  have hd2 (p : ℕ) : d p / 2 ^ 50 ≤ 2 ^ 43 := by
    have := hd1 p
    omega
  have habs (p : ℕ) : |(2 ^ 42 : ℤ) - (d p / 2 ^ 50 : ℕ)| ≤ 2 ^ 42 := by
    have := hd2 p
    rw [abs_le]
    constructor <;> omega
  have hle (p : ℕ) : c p ≤ (2 ^ 42 - (d p / 2 ^ 50 : ℕ)) * 2 ^ 50 := by
    have := hd p
    omega
  have hE := digs_lt (fun p => (hd2 p).trans_lt (by norm_num)) 213
  rw [show 96 * 213 = 20448 by norm_num] at hE
  rw [pushR_eq R m (fun p => (hd1 p).trans_lt (by norm_num)) (d := d) (by
    rw [hNc]; exact sum_congr rfl fun p _ => by rw [hd, sub_sub_cancel])]
  refine ⟨push_lt (s := 20448) h.1 hE, fun k => ?_⟩
  rw [Chk.formR, entry_pushR h.1 hE]
  by_cases hk : k = m
  · rw [ite_eq_left hk]
    refine ⟨∑ p ∈ range 213, ((2 ^ 42 - (d p / 2 ^ 50 : ℕ) : ℤ) : ℝ) * pval v e p, ?_,
      fun p => 2 ^ 42 - (d p / 2 ^ 50 : ℕ), habs, ?_, rfl⟩
    · refine (div_nonneg hx (by positivity : (0 : ℝ) ≤ 2 ^ 50)).trans ?_
      rw [hxc, sum_div]
      refine sum_le_sum fun p _ => ?_
      rw [mul_div_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pval_nonneg hv he p)
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast hle p
    · rw [Int.subNatNat_eq_coe, Nat.mul_eq, Nat.pow_eq, allR_eq, digs]
      push_cast
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun p _ => (sub_mul _ _ _).symm
  · rw [ite_eq_right hk]
    exact h.2 k

end Erdos128.Vega

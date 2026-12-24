import Erdos128.Vega.Combine

/-!
# Affine halves in the checker
-/

namespace Erdos128.Vega

open Finset

variable {v : Fin 13 → ℝ} {e : Fin 6 → ℝ}

/-- the edge mass allowed for the undecided pair `t` of a half with masses `m`, where `m i` is at
most `φ i` times and at least `α i` times the class mass `w i` -/
noncomputable def pairMass (w : Fin 14 → ℝ) (e : Fin 6 → ℝ) (md : ℕ) (φ α m : Fin 14 → ℝ)
    (t : Fin 6) : ℝ :=
  if (md >>> (t : ℕ)) % 2 = 1 then m (unk t).1 * m (unk t).2 +
    α (unk t).1 * α (unk t).2 * (e t - w (unk t).1 * w (unk t).2)
  else φ (unk t).1 * φ (unk t).2 * e t

/-- The condition on halves for masses `α i * w i ≤ m i ≤ φ i * w i`, with common scale `S`. -/
theorem half_real {w : Fin 14 → ℝ} (h : P2 w e) (md : ℕ) {S : ℝ} {φ α m : Fin 14 → ℝ}
    (hφ0 : ∀ i, 0 ≤ φ i) (hφ : ∀ i, φ i ≤ S) (hm0 : ∀ i, 0 ≤ m i) (hm : ∀ i, m i ≤ φ i * w i)
    (hα0 : ∀ i, 0 ≤ α i) (hα : ∀ i, α i * w i ≤ m i) (hs : S ≤ 2 * ∑ i, m i) :
    0 ≤ 25 * (K0 m + ∑ t, pairMass w e md φ α m t) - 2 * (∑ i, m i) ^ 2 := by
  have hS0 : 0 ≤ S := (hφ0 0).trans (hφ 0)
  rcases hS0.eq_or_lt with rfl | hS
  · have hφ' : ∀ i, φ i = 0 := fun i => le_antisymm (hφ i) (hφ0 i)
    have hm' : ∀ i, m i = 0 := fun i => le_antisymm (by simpa [hφ' i] using hm i) (hm0 i)
    have hα' : ∀ i, α i * w i = 0 := fun i =>
      le_antisymm ((hα i).trans_eq (hm' i)) (mul_nonneg (hα0 i) (h.w0 i))
    have hP : ∀ t, 0 ≤ pairMass w e md φ α m t := fun t => by
      unfold pairMass
      split_ifs
      · have h1 := mul_nonneg (mul_nonneg (hα0 (unk t).1) (hα0 (unk t).2)) (h.e0 t)
        have h2 : α (unk t).1 * w (unk t).1 * (α (unk t).2 * w (unk t).2) = 0 := by
          rw [hα', zero_mul]
        rw [hm', hm']
        linarith
      · rw [hφ', hφ']
        simp
    have hK : K0 m = 0 := by simp [K0, known, hm']
    have hM : ∑ i, m i = 0 := by simp [hm']
    have := sum_nonneg fun t (_ : t ∈ univ) => hP t
    rw [hK, hM]
    linarith
  have hw := h.w0
  have hle : ∀ i, m i ≤ S * w i := fun i =>
    (hm i).trans (mul_le_mul_of_nonneg_right (hφ i) (hw i))
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin 14 → ℝ, ∀ i, θ i = m i / (S * w i) := ⟨_, fun _ => rfl⟩
  have hθ0 : ∀ i, 0 ≤ θ i := fun i => hθ i ▸ div_nonneg (hm0 i) (mul_nonneg hS0 (hw i))
  have hθm : ∀ i, S * (θ i * w i) = m i := fun i => by
    rcases (hw i).eq_or_lt with hi | hi
    · have := hle i
      rw [← hi] at this ⊢
      linarith [hm0 i]
    · rw [hθ i]
      field_simp
  have hθφ : ∀ i, S * θ i ≤ φ i := fun i => by
    rcases (hw i).eq_or_lt with hi | hi
    · rw [hθ i, ← hi]
      simpa using hφ0 i
    · refine le_of_mul_le_mul_right ?_ hi
      linarith [hm i, hθm i]
  have hθ1 : ∀ i, θ i ≤ 1 := fun i =>
    le_of_mul_le_mul_left (by linarith [hθφ i, hφ i] : S * θ i ≤ S * 1) hS
  have hsum : S * ∑ i, θ i * w i = ∑ i, m i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => hθm i
  have hK : S ^ 2 * K0 (fun i => θ i * w i) = K0 m := by
    simp only [K0, known, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ← hθm]
    ring
  have hαθ : ∀ i, 0 < w i → α i ≤ S * θ i := fun i hi => by
    refine le_of_mul_le_mul_right ?_ hi
    linarith [hα i, hθm i]
  have hP : S ^ 2 * ∑ t, θ (unk t).1 * θ (unk t).2 * e t ≤ ∑ t, pairMass w e md φ α m t := by
    rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    unfold pairMass
    split_ifs
    · have hu := h.eU t
      rcases (hw (unk t).1).eq_or_lt with h1 | h1
      · rw [← h1, zero_mul] at hu ⊢
        rw [le_antisymm hu (h.e0 t), ← hθm (unk t).1, ← h1]
        simp
      rcases (hw (unk t).2).eq_or_lt with h2 | h2
      · rw [← h2, mul_zero] at hu ⊢
        rw [le_antisymm hu (h.e0 t), ← hθm (unk t).2, ← h2]
        simp
      have h3 := mul_le_mul (hαθ _ h1) (hαθ _ h2) (hα0 _) (mul_nonneg hS0 (hθ0 _))
      have h4 := mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 hu)
      rw [← hθm (unk t).1, ← hθm (unk t).2]
      linarith
    · have := mul_le_mul (hθφ (unk t).1) (hθφ (unk t).2) (mul_nonneg hS0 (hθ0 _)) (hφ0 _)
      linarith [mul_le_mul_of_nonneg_right this (h.e0 t)]
  have hhalf := h.half θ hθ0 hθ1 (le_of_mul_le_mul_left (by linarith) hS)
  have := mul_le_mul_of_nonneg_left hhalf (sq_nonneg S)
  rw [← hsum]
  linarith [mul_pow S (∑ i, θ i * w i) 2]

theorem ge0_sound (hv : ∀ i, 0 ≤ v i) {T n : ℕ} (hT : TabT v T n) {B N : ℤ} {x : ℝ}
    (hN : Lin v B N x) (hB : B ≤ 2 ^ 60) {c : ℕ} (h : Chk.ge0 T N c = true) : 0 ≤ x := by
  obtain ⟨w, hw⟩ : ∃ w, w = Chk.fld c 4 5 := ⟨_, rfl⟩
  have hw' : w < 32 := hw ▸ Nat.mod_lt _ (by norm_num)
  obtain ⟨d, hd⟩ : ∃ d, d = Nat.succ (Chk.fld c 9 w) := ⟨_, rfl⟩
  have hp : 2 ^ w ≤ 2 ^ 31 := Nat.pow_le_pow_right two_pos (by omega)
  have hd1 : 1 ≤ d := hd ▸ Nat.succ_le_succ (Nat.zero_le _)
  have hd2 : d ≤ 2 ^ 31 := (hd ▸ Nat.mod_lt _ (Nat.two_pow_pos w) : d ≤ 2 ^ w).trans hp
  have hk : Nat.mod c 16 < 16 := Nat.mod_lt _ (by norm_num)
  obtain ⟨y, hy, hL⟩ := comb_sound hT w (Nat.mod c 16) (Nat.shiftRight c (Nat.add 9 w))
  have h' : Chk.nonneg ((d : ℤ) * N - 256 * Chk.comb T w (Nat.mod c 16)
      (Nat.shiftRight c (Nat.add 9 w))) = true := by
    rw [hd, hw]
    exact h
  have hb : ((Nat.mod c 16 : ℕ) : ℤ) * 2 ^ w * 2048 ≤ 15 * 2 ^ 31 * 2048 := by
    exact_mod_cast Nat.mul_le_mul_right 2048 (Nat.mul_le_mul (Nat.le_of_lt_succ hk) hp)
  have hx := (((hN.mono hB).smul (d : ℤ)).sub ((hL.mono hb).smul 256)).nonneg hv ?_ h'
  · rw [Int.cast_natCast] at hx
    have hD0 : (0 : ℝ) < d := by exact_mod_cast hd1
    push_cast at hx
    exact nonneg_of_mul_nonneg_right (by linarith) hD0
  · rw [Nat.abs_cast]
    have : (d : ℤ) ≤ 2 ^ 31 := by exact_mod_cast hd2
    norm_num
    linarith

/-- The packed edge mass of an undecided pair. -/
private theorem pair_sound (md : ℕ) (t : Fin 6) {p p' a a' : ℕ} (hp : p ≤ 2 ^ 20) (hp' : p' ≤ 2 ^ 20)
    (ha : a ≤ 2 ^ 20) (ha' : a' ≤ 2 ^ 20) {W W' M N : ℤ} {w w' m n : ℝ}
    (hW : Lin v 1 W w) (hW' : Lin v 1 W' w') (hM : Lin v (2 ^ 26) M m) (hN : Lin v (2 ^ 26) N n) :
    Quad v e (2 ^ 54) (Chk.pair md t (96 * epos t) p p' a a' W W' M N)
      (if (md >>> (t : ℕ)) % 2 = 1 then m * n + (a : ℝ) * a' * (e t - w * w')
        else (p : ℝ) * p' * e t) := by
  have mb {x y : ℕ} (hx : x ≤ 2 ^ 20) (hy : y ≤ 2 ^ 20) : ((x * y : ℕ) : ℤ) ≤ 2 ^ 40 := by
    exact_mod_cast (Nat.mul_le_mul hx hy).trans_eq (by norm_num)
  unfold Chk.pair
  split_ifs with h
  · rw [show Nat.beq (Nat.mod (Nat.shiftRight md t) 2) 1 = true from Nat.beq_eq.mpr h]
    have hq := ((Quad.edge (v := v) (e := e) t).sub (hW.mul hW')).smul ((a * a' : ℕ) : ℤ)
    have hs : (Int.ofNat (Nat.pow 2 (96 * epos t)) : ℤ) = 2 ^ (96 * epos t) :=
      Nat.cast_pow 2 _
    have hb : 2 * (2 ^ 26 * 2 ^ 26) + |((a * a' : ℕ) : ℤ)| * (1 + 2 * (1 * 1)) ≤ 2 ^ 54 := by
      rw [Nat.abs_cast]
      linarith [mb ha ha']
    have := ((hM.mul hN).add hq).mono hb
    rw [← hs] at this
    push_cast at this
    exact this
  · rw [show Nat.beq (Nat.mod (Nat.shiftRight md t) 2) 1 = false from
      Bool.eq_false_iff.mpr fun h' => h (Nat.beq_eq.mp h')]
    have hq := (Quad.edge (v := v) (e := e) t).smul ((p * p' : ℕ) : ℤ)
    have hs : (Int.ofNat (Nat.shiftLeft (Nat.mul p p') (96 * epos t)) : ℤ) =
        ((p * p' : ℕ) : ℤ) * 2 ^ (96 * epos t) := by
      change (((p * p') <<< (96 * epos t) : ℕ) : ℤ) = _
      rw [Nat.shiftLeft_eq]
      push_cast
      rfl
    have hb : |((p * p' : ℕ) : ℤ)| * 1 ≤ 2 ^ 54 := by
      rw [Nat.abs_cast]
      linarith [mb hp hp']
    have := hq.mono hb
    rw [← hs] at this
    simpa using this

/-- The packed total mass of a half. -/
private theorem sum14_sound {M : Fin 14 → ℤ} {m : Fin 14 → ℝ} {B : ℤ}
    (hM : ∀ i, Lin v B (M i) (m i)) :
    Lin v (14 * B) (Chk.sum14 (M 0) (M 1) (M 2) (M 3) (M 4) (M 5) (M 6) (M 7) (M 8) (M 9) (M 10)
      (M 11) (M 12) (M 13)) (∑ i, m i) := by
  have h := (hM 0).add <| (hM 1).add <| (hM 2).add <| (hM 3).add <| (hM 4).add <| (hM 5).add <|
    (hM 6).add <| (hM 7).add <| (hM 8).add <| (hM 9).add <| (hM 10).add <| (hM 11).add <|
    (hM 12).add (hM 13)
  refine (congrArg (Lin v (14 * B) _) ?_).mp (h.mono (by linarith))
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp

seal Chk.w0 Chk.w1 Chk.w2 Chk.w3 Chk.w4 Chk.w5 Chk.w6 Chk.w7 Chk.w8 Chk.w9 Chk.w10 Chk.w11 Chk.w12
  Chk.w13 Chk.tot

theorem halfRow_sound (md : ℕ) (p a : Fin 14 → ℕ) (hp : ∀ i, p i ≤ 2 ^ 20) (ha : ∀ i, a i ≤ 2 ^ 20)
    (M : Fin 14 → ℤ) (m : Fin 14 → ℝ) (hM : ∀ i, Lin v (2 ^ 26) (M i) (m i)) :
    Quad v e (2 ^ 68)
      (Chk.halfRow md (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
        (M 0) (M 1) (M 2) (M 3) (M 4) (M 5) (M 6) (M 7) (M 8) (M 9) (M 10) (M 11) (M 12) (M 13))
      (25 * (K0 m + ∑ t, pairMass (mass v) e md (fun i => (p i : ℝ)) (fun i => (a i : ℝ)) m t) -
        2 * (∑ i, m i) ^ 2) := by
  have b (i j : Fin 14) : Lin v (2 ^ 27) (M i + M j) (m i + m j) :=
    ((hM i).add (hM j)).mono (by norm_num)
  have q (i j k : Fin 14) : Lin v (3 * 2 ^ 26) (M i + (M j + M k)) (m i + (m j + m k)) :=
    ((hM i).add (b j k)).mono (by norm_num)
  have q' : Lin v (2 ^ 28) (M 9 + (M 10 + (M 11 + M 12))) (m 9 + (m 10 + (m 11 + m 12))) :=
    ((hM 9).add (q 10 11 12)).mono (by norm_num)
  have hK := ((hM 0).mul (e := e) (q 4 6 9)).add <| ((hM 1).mul (q 5 7 10)).add <|
    ((hM 2).mul (q 3 8 11)).add <| ((hM 3).mul (b 6 9)).add <| ((hM 4).mul (b 7 10)).add <|
    ((hM 5).mul (b 8 11)).add <| ((hM 6).mul (q 10 11 12)).add <|
    ((hM 7).mul (q 9 11 12)).add <| ((hM 8).mul (q 9 10 12)).add <| (hM 13).mul q'
  have r (t : Fin 6) (i j : Fin 14) := pair_sound (e := e) md t (hp i) (hp j) (ha i) (ha j)
    (Lin.pw i) (Lin.pw j) (hM i) (hM j)
  have hP := (r 0 0 1).add <| (r 1 1 2).add <| (r 2 2 0).add <| (r 3 3 4).add <|
    (r 4 4 5).add (r 5 5 3)
  have hs := sum14_sound hM
  have h := (((hK.add hP).smul 25).sub ((hs.mul hs).smul 2)).mono (C := 2 ^ 68) (by norm_num)
  refine (congrArg (Quad v e (2 ^ 68) _) ?_).mp h
  simp only [K0, known, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.sum_univ_six, pairMass]
  simp only [show unk 0 = (0, 1) from rfl, show unk 1 = (1, 2) from rfl,
    show unk 2 = (2, 0) from rfl, show unk 3 = (3, 4) from rfl, show unk 4 = (4, 5) from rfl,
    show unk 5 = (5, 3) from rfl]
  push_cast
  ring

/-! ### The fractions of a rule -/

private theorem th_lt (P k : ℕ) : Chk.th P k < 2 ^ 20 := Nat.mod_lt _ (Nat.two_pow_pos 20)

private theorem sel_eq (l k a b : ℕ) : Chk.sel l k a b = if k = l then a else b := by
  unfold Chk.sel
  split_ifs with h
  · rw [show Nat.beq k l = true from Nat.beq_eq.mpr h]
  · rw [show Nat.beq k l = false from Bool.eq_false_iff.mpr fun h' => h (Nat.beq_eq.mp h')]

private theorem cls_eq (l P : ℕ) (M : ℤ) (k : ℕ) (W : ℤ) :
    Chk.cls l P M k W = if k = l then M else (Chk.th P k : ℤ) * W := by
  unfold Chk.cls
  split_ifs with h
  · rw [show Nat.beq k l = true from Nat.beq_eq.mpr h]
  · rw [show Nat.beq k l = false from Bool.eq_false_iff.mpr fun h' => h (Nat.beq_eq.mp h')]
    rfl

private theorem thOK_sound {P : ℕ} (h : Chk.thOK P = true) (k : Fin 14) :
    Chk.th P k ≤ 2 ^ 17 := by
  have key : ∀ n : ℕ, Nat.rec (motive := fun _ => Bool) true
      (fun k ih => and (Nat.ble (Chk.th P k) (Nat.pow 2 17)) ih) n = true →
      ∀ k < n, Chk.th P k ≤ 2 ^ 17 := by
    intro n
    induction n with
    | zero => intro _ k hk; omega
    | succ n ih =>
      intro h k hk
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact ih h2 k hk
      · exact Nat.le_of_ble_eq_true h1
  exact key 14 h k k.isLt

private theorem smul_nat {B N : ℤ} {x : ℝ} (k : ℕ) (h : Lin v B N x) :
    Lin v (k * B) (Int.mul (Int.ofNat k) N) (k * x) := by
  simpa using h.smul k

/-- The mass which completes the fractions `P` to a half. -/
private theorem rest_sound (hs : ∑ i, mass v i = 1) (P : ℕ) :
    Lin v (2 ^ 25) (Chk.rest P) (2 ^ 16 - ∑ i : Fin 14, (Chk.th P i : ℝ) * mass v i) := by
  have h1 := smul_nat (Nat.pow 2 16) (Lin.tot (v := v))
  have h2 (i : Fin 14) : Lin v (2 ^ 20) (Int.mul (Int.ofNat (Chk.th P i)) (pw i))
      ((Chk.th P i : ℝ) * mass v i) := (smul_nat _ (Lin.pw i)).mono (by
    have : (Chk.th P i : ℤ) < 2 ^ 20 := by exact_mod_cast th_lt P i
    linarith)
  have h3 := (h1.sub (sum14_sound h2)).mono (C := 2 ^ 25) (by norm_num)
  have h4 : ((Nat.pow 2 16 : ℕ) : ℝ) = 2 ^ 16 := Nat.cast_pow 2 16
  rw [hs, h4, mul_one] at h3
  exact h3

/-- The table of the class masses. -/
private theorem wt_eq (i : Fin 14) : Chk.wt i = pw i := by
  fin_cases i <;> rfl

/-- The new row of a certified affine half is nonnegative. -/
theorem rule_sound (h : P2 (mass v) e) {T n : ℕ} (hT : TabT v T n) (md l : ℕ) {p a : ℕ}
    (hp : p ≤ 2 ^ 17) (ha : a ≤ 2 ^ 17) (P w c c' : ℕ) (hw : w ≤ 10) (k : ℕ) (hk : k < 16)
    (hr : Chk.ruleOK T l p a P (Int.add (Chk.rest P) (Chk.comb T w k c)) c' = true) :
    ∃ x, 0 ≤ x ∧ Quad v e (2 ^ 68)
      (Chk.ruleRow md l p a P (Int.add (Chk.rest P) (Chk.comb T w k c))) x := by
  have hw0 := h.w0
  have hv : ∀ i, 0 ≤ v i := fun i => by
    fin_cases i
    exacts [hw0 0, hw0 1, hw0 2, hw0 3, hw0 4, hw0 6, hw0 7, hw0 8, hw0 9, hw0 10, hw0 11, hw0 12,
      hw0 13]
  obtain ⟨X, hX, hL⟩ := comb_sound hT w k c
  have hM := ((rest_sound h.w1 P).add hL).mono (C := 2 ^ 26) (by
    have h1 : 2 ^ w ≤ 2 ^ 10 := Nat.pow_le_pow_right two_pos hw
    have h2 : (k : ℤ) * 2 ^ w * 2048 ≤ 15 * 2 ^ 10 * 2048 := by
      exact_mod_cast Nat.mul_le_mul_right 2048 (Nat.mul_le_mul (Nat.le_of_lt_succ hk) h1)
    linarith)
  change Lin v (2 ^ 26) (Int.add (Chk.rest P) (Chk.comb T w k c)) _ at hM
  generalize Int.add (Chk.rest P) (Chk.comb T w k c) = M at hM hr ⊢
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hr
  have hth := thOK_sound h1
  obtain ⟨y, hy⟩ : ∃ y, y = 2 ^ 16 - ∑ i : Fin 14, (Chk.th P i : ℝ) * mass v i + X := ⟨_, rfl⟩
  rw [← hy] at hM
  -- the masses taken from the classes and their bounds
  obtain ⟨m, hm⟩ : ∃ m : Fin 14 → ℝ, ∀ i, m i = if (i : ℕ) = l then y else
      (Chk.th P i : ℝ) * mass v i := ⟨_, fun _ => rfl⟩
  have hLm (i : Fin 14) : Lin v (2 ^ 26) (Chk.cls l P M i (pw i)) (m i) := by
    rw [cls_eq, hm]
    split_ifs
    · exact hM
    · have := (Lin.pw (v := v) i).smul (Chk.th P i : ℤ)
      rw [Int.cast_natCast] at this
      refine this.mono ?_
      have : (Chk.th P i : ℤ) < 2 ^ 20 := by exact_mod_cast th_lt P i
      rw [Nat.abs_cast]
      linarith
  have hrow := halfRow_sound (e := e) md (fun i => Chk.sel l i p (Chk.th P i))
    (fun i => Chk.sel l i a (Chk.th P i))
    (fun i => by
      rw [sel_eq]
      split_ifs
      exacts [hp.trans (by norm_num), (th_lt P i).le])
    (fun i => by
      rw [sel_eq]
      split_ifs
      exacts [ha.trans (by norm_num), (th_lt P i).le]) _ m hLm
  refine ⟨_, ?_, hrow⟩
  -- the class `l`, if there is one
  have hl : (∀ i : Fin 14, (i : ℕ) = l → Chk.th P i = 0 ∧ (a : ℝ) * mass v i ≤ y ∧
      y ≤ p * mass v i) ∧ ((∀ i : Fin 14, (i : ℕ) ≠ l) → y ≤ 0) := by
    by_cases hl : l ≤ 13
    · rw [show Nat.ble l 13 = true from Nat.ble_eq.mpr hl] at h2
      obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp h2
      obtain ⟨h4, h5⟩ := Bool.and_eq_true_iff.mp h4
      refine ⟨fun i hi => ?_, fun hi => absurd rfl (hi ⟨l, by omega⟩)⟩
      subst hi
      rw [wt_eq] at h4 h5
      have b1 := smul_nat a (Lin.pw (v := v) i)
      have b2 := smul_nat p (Lin.pw (v := v) i)
      have ha' : (a : ℤ) ≤ 2 ^ 17 := by exact_mod_cast ha
      have hp' : (p : ℤ) ≤ 2 ^ 17 := by exact_mod_cast hp
      exact ⟨Nat.eq_of_beq_eq_true h3,
        sub_nonneg.mp (ge0_sound hv hT (hM.sub b1) (by linarith) h4),
        sub_nonneg.mp (ge0_sound hv hT (b2.sub hM) (by linarith) h5)⟩
    · rw [show Nat.ble l 13 = false from Bool.eq_false_iff.mpr fun h' => hl (Nat.ble_eq.mp h')] at h2
      refine ⟨fun i hi => absurd i.isLt (by omega), fun _ => ?_⟩
      exact neg_nonneg.mp (ge0_sound hv hT hM.neg (by norm_num) h2)
  have hsum : (2 : ℝ) ^ 16 ≤ ∑ i, m i := by
    by_cases hi : ∃ i : Fin 14, (i : ℕ) = l
    · obtain ⟨i, hi⟩ := hi
      have h3 : ∀ j, m j = (Chk.th P j : ℝ) * mass v j + if j = i then y else 0 := fun j => by
        rw [hm]
        by_cases hj : j = i
        · subst hj
          rw [ite_eq_left hi, ite_eq_left rfl, (hl.1 j hi).1]
          simp
        · rw [ite_eq_right fun h' => hj (Fin.ext (h'.trans hi.symm)), ite_eq_right hj, add_zero]
      simp only [h3, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
      linarith
    · push Not at hi
      have h3 : ∀ j, m j = (Chk.th P j : ℝ) * mass v j := fun j => by rw [hm, ite_eq_right (hi j)]
      have := hl.2 hi
      simp only [h3]
      linarith
  have hsel (i : Fin 14) (b : ℕ) : ((Chk.sel l i b (Chk.th P i) : ℕ) : ℝ) =
      if (i : ℕ) = l then (b : ℝ) else Chk.th P i := by
    rw [sel_eq]
    split_ifs <;> rfl
  refine half_real h md (S := 2 ^ 17) (fun i => Nat.cast_nonneg _) (fun i => ?_) (fun i => ?_)
    (fun i => ?_) (fun i => Nat.cast_nonneg _) (fun i => ?_) (by linarith)
  · rw [hsel]
    split_ifs
    · exact_mod_cast hp
    · exact_mod_cast hth i
  · rw [hm]
    split_ifs with hi
    · exact (mul_nonneg (Nat.cast_nonneg _) (hw0 i)).trans (hl.1 i hi).2.1
    · exact mul_nonneg (Nat.cast_nonneg _) (hw0 i)
  · rw [hm, hsel]
    split_ifs with hi
    · exact (hl.1 i hi).2.2
    · exact le_rfl
  · rw [hm, hsel]
    split_ifs with hi
    · exact (hl.1 i hi).2.1
    · exact le_rfl

end Erdos128.Vega

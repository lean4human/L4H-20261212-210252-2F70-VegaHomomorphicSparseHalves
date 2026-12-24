import Erdos128.Vega.Half
import Erdos128.Vega.Root

/-!
# Soundness of the certificate checker
-/

namespace Erdos128.Vega

open Finset

variable {v : Fin 13 → ℝ} {e : Fin 6 → ℝ}

/-- The thirteen variables are class masses. -/
private theorem mass_nonneg (h : ∀ i, 0 ≤ mass v i) : ∀ i, 0 ≤ v i := by
  intro i
  match i with
  | 0 => exact h 0
  | 1 => exact h 1
  | 2 => exact h 2
  | 3 => exact h 3
  | 4 => exact h 4
  | 5 => exact h 6
  | 6 => exact h 7
  | 7 => exact h 8
  | 8 => exact h 9
  | 9 => exact h 10
  | 10 => exact h 11
  | 11 => exact h 12
  | 12 => exact h 13

/-- One of the open nodes admits the masses `v, e`. -/
def Live (v : Fin 13 → ℝ) (e : Fin 6 → ℝ) (s : Stk) : Prop :=
  Stk.rec (motive := fun _ => Prop) False
    (fun T n R m _ ih => (TabT v T n ∧ TabR v e R m) ∨ ih) s

seal Chk.w0 Chk.w1 Chk.w2 Chk.w3 Chk.w4 Chk.w5 Chk.w6 Chk.w7 Chk.w8 Chk.w9 Chk.w10 Chk.w11 Chk.w12
  Chk.w13 Chk.ruleOK Chk.ruleRow Chk.pushR Chk.push Chk.expand Chk.one Chk.rotOK Chk.rotRow
  Chk.leafOK Chk.small Chk.code Chk.rest Chk.comb Chk.fr Chk.pex Chk.tail Chk.modes

private theorem smul_push (hv : ∀ i, 0 ≤ v i) (he : ∀ t, 0 ≤ e t) {R m : ℕ} (h : TabR v e R m)
    {B N : ℤ} {x : ℝ} (hN : Quad v e B N x) (hB : B ≤ 2 ^ 94) (hx : 0 ≤ x) (k l : ℕ)
    (hkl : k + l = 92) (hs : Chk.small l N = true) :
    TabR v e (Chk.pushR R m (Int.mul (Int.ofNat (Nat.pow 2 k)) N)) (m + 1) := by
  have h1 := (hN.small hB (by omega) hs).smul ((Nat.pow 2 k : ℕ) : ℤ)
  refine h.push hv he (h1.mono ?_) (mul_nonneg (by positivity) hx)
  rw [Nat.abs_cast, show ((Nat.pow 2 k : ℕ) : ℤ) = 2 ^ k from Nat.cast_pow 2 k, ← pow_add, hkl]

/-- The checker accepts only certificates of contradictions. -/
theorem chk_sound (h : P2 (mass v) e) (cs : List ℕ) : ∀ s : Stk, Live v e s →
    Chk.chk cs s = true → False := by
  have hv := mass_nonneg h.w0
  induction cs with
  | nil =>
    intro s hs hc
    cases s with
    | nil => exact hs
    | cons T n R m s => exact Bool.false_ne_true hc
  | cons c cs ih =>
    intro s hs hc
    cases s with
    | nil => exact hs
    | cons T n R m s =>
      have hs : (TabT v T n ∧ TabR v e R m) ∨ Live v e s := hs
      match h4 : Nat.mod c 4 with
      | 0 =>
        have hc : Chk.chk cs (Stk.cons (Chk.push T n (Chk.expand 12 (Chk.code (Nat.shiftRight c 2))))
            (Nat.succ n) R m (Stk.cons (Chk.push T n (Nat.sub (Nat.mul 4096 Chk.one)
              (Chk.expand 12 (Chk.code (Nat.shiftRight c 2))))) (Nat.succ n) R m s)) = true := by
          unfold Chk.chk at hc ⊢
          dsimp only at hc
          rw [h4] at hc
          exact hc
        refine ih _ ?_ hc
        rcases hs with ⟨hT, hR⟩ | hs
        · rcases le_total 0 (cval v (Chk.code (Nat.shiftRight c 2))) with h0 | h0
          · exact .inl ⟨hT.push _ h0, hR⟩
          · exact .inr (.inl ⟨hT.push_neg _ h0, hR⟩)
        · exact .inr (.inr hs)
      | 1 =>
        obtain ⟨d, hd⟩ : ∃ d, d = Nat.shiftRight c 2 := ⟨_, rfl⟩
        obtain ⟨b, hb⟩ : ∃ b, b = Chk.bits d := ⟨_, rfl⟩
        obtain ⟨p, hp⟩ : ∃ p, p = Nat.sub (Nat.pow 2 17) (Nat.shiftLeft (Chk.fld d 28 b)
          (Nat.sub 17 b)) := ⟨_, rfl⟩
        obtain ⟨a, ha⟩ : ∃ a, a = Nat.shiftLeft (Chk.fld d (Nat.add 28 b) b) (Nat.sub 17 b) :=
          ⟨_, rfl⟩
        obtain ⟨md, hmd⟩ : ∃ md, md = Chk.modes (Nat.mod d 16) (Chk.fld d (Nat.add 28 (Nat.add b b)) 2) :=
          ⟨_, rfl⟩
        have hc : and (and (Chk.ruleOK T (Nat.mod d 16) p a (Chk.fr d b) (Chk.tak T d b (Chk.fr d b))
              (Chk.tail d b)) (Chk.small 42 (Chk.ruleRow md (Nat.mod d 16) p a (Chk.fr d b)
                (Chk.tak T d b (Chk.fr d b)))))
            (Chk.chk cs (Stk.cons T n (Chk.pushR R m (Int.mul (Int.ofNat (Nat.pow 2 50))
              (Chk.ruleRow md (Nat.mod d 16) p a (Chk.fr d b) (Chk.tak T d b (Chk.fr d b)))))
              (Nat.succ m) s)) = true := by
          subst hd hb hp ha hmd
          unfold Chk.chk at hc ⊢
          dsimp only at hc
          rw [h4] at hc
          exact hc
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
        obtain ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h1
        refine ih _ ?_ h2
        rcases hs with ⟨hT, hR⟩ | hs
        · have hb17 : b ≤ 17 := by
            have : Chk.fld d 4 2 < 4 := Nat.mod_lt _ (by norm_num)
            rw [hb]
            change 8 + 3 * Chk.fld d 4 2 ≤ 17
            omega
          have ha17 : a ≤ 2 ^ 17 := by
            have h5 : Chk.fld d (Nat.add 28 b) b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
            have h6 : a = Chk.fld d (Nat.add 28 b) b * 2 ^ (17 - b) := by
              rw [ha]
              exact Nat.shiftLeft_eq _ _
            rw [h6]
            calc Chk.fld d (Nat.add 28 b) b * 2 ^ (17 - b) ≤ 2 ^ b * 2 ^ (17 - b) :=
                  Nat.mul_le_mul_right _ h5.le
              _ = 2 ^ 17 := by rw [← pow_add, Nat.add_sub_cancel' hb17]
          have hp17 : p ≤ 2 ^ 17 := hp ▸ Nat.sub_le _ _
          obtain ⟨x, hx, hN⟩ := rule_sound h hT md (Nat.mod d 16) hp17 ha17 (Chk.fr d b) 10
            (Nat.shiftRight d (Chk.pex d b)) (Chk.tail d b) le_rfl (Chk.fld d 24 4)
            (Nat.mod_lt _ (by norm_num)) h1
          exact .inl ⟨hT, smul_push hv h.e0 hR hN (by norm_num) hx 50 42 rfl h3⟩
        · exact .inr hs
      | 2 =>
        obtain ⟨d, hd⟩ : ∃ d, d = Nat.shiftRight c 2 := ⟨_, rfl⟩
        have hc : and (and (Chk.rotOK T (Chk.fld d 0 8) (Chk.fld d 8 33) (Nat.shiftRight d 41))
              (Chk.small 69 (Chk.rotRow (Chk.fld d 0 8))))
            (Chk.chk cs (Stk.cons T n (Chk.pushR R m (Int.mul (Int.ofNat (Nat.pow 2 23))
              (Chk.rotRow (Chk.fld d 0 8)))) (Nat.succ m) s)) = true := by
          subst hd
          unfold Chk.chk at hc ⊢
          dsimp only at hc
          rw [h4] at hc
          exact hc
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
        obtain ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h1
        refine ih _ ?_ h2
        rcases hs with ⟨hT, hR⟩ | hs
        · obtain ⟨x, hx, hN⟩ := rot_sound h hT h1
          exact .inl ⟨hT, smul_push hv h.e0 hR hN (by norm_num) hx 23 69 rfl h3⟩
        · exact .inr hs
      | k + 3 =>
        have hc : and (Chk.leafOK T R (Nat.shiftRight c 2)) (Chk.chk cs s) = true := by
          unfold Chk.chk at hc ⊢
          dsimp only at hc
          rw [h4] at hc
          exact hc
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
        rcases hs with ⟨hT, hR⟩ | hs
        · exact leaf_sound hv h.e0 h.w1 hT hR h1
        · exact ih _ hs h2

/-- Appending forms which are nonnegative at `v` to the table of linear forms. -/
private theorem pushes_sound (cs : List ℕ) : ∀ T n : ℕ, TabT v T n → (∀ c ∈ cs, 0 ≤ cval v c) →
    TabT v (Chk.pushes cs T n) (n + cs.length) := by
  induction cs with
  | nil => exact fun T n hT _ => hT
  | cons c cs ih =>
    intro T n hT hc
    have := ih _ _ (hT.push c (hc c List.mem_cons_self))
      fun d hd => hc d (List.mem_cons_of_mem _ hd)
    rw [List.length_cons, Nat.add_comm cs.length, ← Nat.add_assoc]
    exact this

/-- No solution of the system satisfies the linear inequalities with the given codes. -/
def Bad (path : List ℕ) : Prop :=
  ∀ v e, P2 (mass v) e → (∀ c ∈ path, 0 ≤ cval v c) → False

theorem run_sound {path cs : List ℕ} (h : Chk.run path cs = true) : Bad path := by
  intro v e hP hc
  refine chk_sound hP cs _ ?_ h
  exact Or.inl ⟨pushes_sound path _ _ (root_T hP) hc, root_R hP⟩

/-- `c'` is the code of the negative of the form with code `c`. -/
def negCode (c c' : ℕ) : Bool :=
  (List.range 13).all fun i => c >>> (12 * i) % 4096 + c' >>> (12 * i) % 4096 == 4096

theorem cval_neg {c c' : ℕ} (h : negCode c c' = true) (v : Fin 13 → ℝ) : cval v c' = -cval v c := by
  rw [cval, cval, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := List.all_eq_true.1 h i (List.mem_range.2 i.isLt)
  have hr : ((c >>> (12 * (i : ℕ)) % 4096 : ℕ) : ℝ) + (c' >>> (12 * (i : ℕ)) % 4096 : ℕ) =
      4096 := by exact_mod_cast beq_iff_eq.1 hi
  linear_combination (-v i) * hr

theorem Bad.split {path : List ℕ} (c c' : ℕ) (h : negCode c c' = true) (h1 : Bad (path ++ [c]))
    (h2 : Bad (path ++ [c'])) : Bad path := by
  intro v e hP hc
  rcases le_total 0 (cval v c) with h0 | h0
  · refine h1 v e hP fun d hd => ?_
    rcases List.mem_append.1 hd with hd | hd
    · exact hc d hd
    · rwa [List.mem_singleton.1 hd]
  · refine h2 v e hP fun d hd => ?_
    rcases List.mem_append.1 hd with hd | hd
    · exact hc d hd
    · rw [List.mem_singleton.1 hd, cval_neg h]
      exact neg_nonneg.2 h0

/-- The masses of the fourteen classes determine the thirteen variables. -/
theorem P2.exists_mass {w : Fin 14 → ℝ} (h : P2 w e) : ∃ v, mass v = w := by
  refine ⟨![w 0, w 1, w 2, w 3, w 4, w 6, w 7, w 8, w 9, w 10, w 11, w 12, w 13], ?_⟩
  have h5 : w 0 + w 1 + w 2 - w 3 - w 4 = w 5 := by linarith [h.bal]
  funext i
  match i with
  | 5 => exact h5
  | 0 | 1 | 2 | 3 | 4 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => rfl

end Erdos128.Vega

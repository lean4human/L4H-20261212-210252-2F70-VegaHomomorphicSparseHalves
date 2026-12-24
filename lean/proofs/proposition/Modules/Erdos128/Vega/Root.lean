import Erdos128.Vega.Half
import Erdos128.Vega.Combine

/-!
# The forms which are nonnegative everywhere, and the rotation inequality
-/

namespace Erdos128.Vega

open Finset

variable {v : Fin 13 → ℝ} {e : Fin 6 → ℝ}

/-- The thirteen variables are class masses. -/
private theorem P2.v0 (h : P2 (mass v) e) (i : Fin 13) : 0 ≤ v i := by
  have := h.w0
  fin_cases i
  exacts [this 0, this 1, this 2, this 3, this 4, this 6, this 7, this 8, this 9, this 10, this 11,
    this 12, this 13]

/-! ### The packed masses and the packed edge masses -/

seal Chk.w0 Chk.w1 Chk.w2 Chk.w3 Chk.w4 Chk.w5 Chk.w6 Chk.w7 Chk.w8 Chk.w9 Chk.w10 Chk.w11 Chk.w12
  Chk.w13 Chk.tot mass

private theorem lw0 : Lin v 1 Chk.w0 (mass v 0) := Lin.pw 0
private theorem lw1 : Lin v 1 Chk.w1 (mass v 1) := Lin.pw 1
private theorem lw2 : Lin v 1 Chk.w2 (mass v 2) := Lin.pw 2
private theorem lw3 : Lin v 1 Chk.w3 (mass v 3) := Lin.pw 3
private theorem lw4 : Lin v 1 Chk.w4 (mass v 4) := Lin.pw 4
private theorem lw5 : Lin v 1 Chk.w5 (mass v 5) := Lin.pw 5
private theorem lw6 : Lin v 1 Chk.w6 (mass v 6) := Lin.pw 6
private theorem lw7 : Lin v 1 Chk.w7 (mass v 7) := Lin.pw 7
private theorem lw8 : Lin v 1 Chk.w8 (mass v 8) := Lin.pw 8
private theorem lw9 : Lin v 1 Chk.w9 (mass v 9) := Lin.pw 9
private theorem lw10 : Lin v 1 Chk.w10 (mass v 10) := Lin.pw 10
private theorem lw11 : Lin v 1 Chk.w11 (mass v 11) := Lin.pw 11
private theorem lw12 : Lin v 1 Chk.w12 (mass v 12) := Lin.pw 12
private theorem lw13 : Lin v 1 Chk.w13 (mass v 13) := Lin.pw 13

/-- The edge mass `e t` as written in the checker. -/
private theorem edge (t : Fin 6) (k : ℕ) (h : 96 * epos t = k) :
    Quad v e 1 (Int.ofNat (Nat.pow 2 k)) (e t) := by
  subst h
  have h : Int.ofNat (Nat.pow 2 (96 * epos t)) = 2 ^ (96 * epos t) := Nat.cast_pow 2 _
  exact h ▸ Quad.edge t

/-- Multiples by natural numbers as written in the checker. -/
private theorem nsmul {B N : ℤ} {x : ℝ} (k : ℕ) (h : Quad v e B N x) :
    Quad v e (k * B) (Int.mul (Int.ofNat k) N) (k * x) := by
  simpa using h.smul k

/-- `K0` in the order of `Chk.kn`. -/
private theorem K0_eq (m : Fin 14 → ℝ) : K0 m =
    m 0 * (m 4 + (m 6 + m 9)) + (m 1 * (m 5 + (m 7 + m 10)) + (m 2 * (m 3 + (m 8 + m 11)) +
    (m 3 * (m 6 + m 9) + (m 4 * (m 7 + m 10) + (m 5 * (m 8 + m 11) +
    (m 6 * (m 10 + (m 11 + m 12)) + (m 7 * (m 9 + (m 11 + m 12)) + (m 8 * (m 9 + (m 10 + m 12)) +
    m 13 * (m 9 + (m 10 + (m 11 + m 12))))))))))) := by
  simp only [K0, known, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private theorem qee : Quad v e 6 Chk.ee (∑ t, e t) := by
  have h := (edge (v := v) (e := e) 0 96 rfl).add <| (edge 1 288 rfl).add <|
    (edge 2 576 rfl).add <| (edge 3 768 rfl).add <| (edge 4 864 rfl).add <| edge 5 1056 rfl
  have hs : e 0 + (e 1 + (e 2 + (e 3 + (e 4 + e 5)))) = ∑ t, e t := by
    simp only [Fin.sum_univ_six]; ring
  have ha (a b c d f g : ℕ) (h : Quad v e 6 (Int.ofNat a + (Int.ofNat b + (Int.ofNat c +
      (Int.ofNat d + (Int.ofNat f + Int.ofNat g))))) (∑ t, e t)) : Quad v e 6
      (Int.ofNat (Nat.add a (Nat.add b (Nat.add c (Nat.add d (Nat.add f g)))))) (∑ t, e t) := h
  rw [hs] at h
  exact ha _ _ _ _ _ _ (h.mono (by norm_num))

private theorem qk0 : Quad v e 62 Chk.k0 (K0 (mass v) + ∑ t, e t) := by
  have h1 := ((lw0 (v := v)).mul (lw4.add (lw6.add lw9)) (e := e)).add <|
    (lw1.mul (lw5.add (lw7.add lw10))).add <| (lw2.mul (lw3.add (lw8.add lw11))).add <|
    (lw3.mul (lw6.add lw9)).add <| (lw4.mul (lw7.add lw10)).add <|
    (lw5.mul (lw8.add lw11)).add <| (lw6.mul (lw10.add (lw11.add lw12))).add <|
    (lw7.mul (lw9.add (lw11.add lw12))).add <| (lw8.mul (lw9.add (lw10.add lw12))).add <|
    lw13.mul (lw9.add (lw10.add (lw11.add lw12)))
  rw [← K0_eq] at h1
  exact (h1.add qee).mono (by norm_num)

private theorem qsq (h : ∑ i, mass v i = 1) : Quad v e 8 Chk.sq 1 := by
  have := (Lin.tot (v := v)).mul Lin.tot (e := e)
  rw [h, mul_one] at this
  exact this.mono (by norm_num)

private theorem lcc : Lin v 2 Chk.cc (mass v 12 + mass v 13) := lw12.add lw13

private theorem qcc : Quad v e 8 (Int.mul Chk.cc Chk.cc) ((mass v 12 + mass v 13) ^ 2) := by
  have h := (lcc (v := v)).mul lcc (e := e)
  rw [← pow_two (mass v 12 + mass v 13)] at h
  exact h.mono (C := 8) (by norm_num)

private theorem qct (h : ∑ i, mass v i = 1) :
    Quad v e 8 (Int.mul Chk.cc Chk.tot) (mass v 12 + mass v 13) := by
  have := (lcc (v := v)).mul Lin.tot (e := e)
  rw [h, mul_one] at this
  exact this.mono (by norm_num)

/-- the mass of the pairs `X, x` and `Y, y` -/
private def gv (m : Fin 14 → ℝ) : ℝ :=
  m 12 * (m 6 + (m 7 + m 8)) + m 13 * (m 9 + (m 10 + m 11))

/-- the mass of the pairs inside `x` and inside `y` -/
private def dv (m : Fin 14 → ℝ) : ℝ :=
  m 6 * m 7 + (m 7 * m 8 + m 8 * m 6) + (m 9 * m 10 + (m 10 * m 11 + m 11 * m 9))

private theorem qgg : Quad v e 12 Chk.gg (gv (mass v)) := by
  have := ((lw12 (v := v)).mul (lw6.add (lw7.add lw8)) (e := e)).add
    (lw13.mul (lw9.add (lw10.add lw11)))
  exact this.mono (by norm_num)

private theorem qdd : Quad v e 12 Chk.dd (dv (mass v)) := by
  have := (((lw6 (v := v)).mul lw7 (e := e)).add ((lw7.mul lw8).add (lw8.mul lw6))).add
    ((lw9.mul lw10).add ((lw10.mul lw11).add (lw11.mul lw9)))
  exact this.mono (by norm_num)

private theorem qpq : Quad v e 2 Chk.pq (mass v 12 * mass v 13) := lw12.mul lw13

/-! ### Rotation -/

/-- The rotation inequality with the abbreviations `gv` and `dv`. -/
private theorem rot_ineq (h : P2 (mass v) e) {l : ℝ} (h1 : 1 / 10 ≤ l) (h2 : l < 1 / 5)
    (h3 : gv (mass v) + mass v 12 * mass v 13 ≤ 2 * l * (1 / 5 - l)) :
    1 / 5 + 3 / 10 * (mass v 12 + mass v 13) ≤
      K0 (mass v) + ∑ t, e t + (mass v 12 + mass v 13) ^ 2 / 2 + dv (mass v) / 2 +
      1 / (2 * l) * gv (mass v) + (1 / l - 1) * (mass v 12 * mass v 13) := by
  have := h.rot l h1 h2
  simp only [gv, dv, ← add_assoc] at h3 this ⊢
  exact this h3

/-- A certified rotation step adds a nonnegative quadratic form. -/
theorem rot_sound (h : P2 (mass v) e) {T n : ℕ} (hT : TabT v T n) {l K c : ℕ}
    (hc : Chk.rotOK T l K c = true) : ∃ x, 0 ≤ x ∧ Quad v e (2 ^ 92) (Chk.rotRow l) x := by
  simp only [Chk.rotOK, Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨⟨⟨hl, hl'⟩, hw⟩, ⟨hK, hK'⟩, hc⟩ := hc
  obtain ⟨y, hy, hq⟩ := groups_sound (e := e) hT (Chk.wid c) (Chk.num c) (Nat.shiftRight c 12)
    (Int.ofNat 0) 0 ⟨0, le_rfl, Quad.zero⟩
  have hk : Chk.num c ≤ 64 := (Nat.mod_lt c (by norm_num)).le
  replace hq := hq.mono (C := 2 ^ 78) (by
    have h1 : (2 : ℤ) ^ Chk.wid c ≤ 2 ^ 43 := pow_le_pow_right₀ (by norm_num) hw
    have h2 : ((Chk.num c : ℕ) : ℤ) ≤ 64 := mod_cast hk
    have h3 := mul_le_mul h2 h1 (by positivity) (by norm_num)
    linarith)
  change Quad v e _ (Chk.groups T (Chk.wid c) (Chk.num c) (Nat.shiftRight c 12)) y at hq
  generalize Chk.groups T (Chk.wid c) (Chk.num c) (Nat.shiftRight c 12) = G at hc hq
  -- the condition
  have h1 : Quad v e (2 ^ 25) (Chk.rotCond l) _ :=
    ((nsmul (Nat.mul (Nat.mul 2 l) (Nat.sub 200 l)) (qsq h.w1)).sub
      (nsmul 1000000 (qgg.add qpq))).mono (by
        have : ((2 * l * (200 - l) : ℕ) : ℤ) ≤ (2 * 199 * 100 : ℕ) := by
          exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left 2 hl') (by omega)
        change ((2 * l * (200 - l) : ℕ) : ℤ) * 8 + ((1000000 : ℕ) : ℤ) * (12 + 2) ≤ 2 ^ 25
        push_cast at this ⊢
        linarith)
  have h2 := ((nsmul K h1).mono (C := 2 ^ 57) (by
    have : (K : ℤ) ≤ 2 ^ 32 := by exact_mod_cast hK'
    linarith)).sub hq
  have h3 := h2.nonneg h.v0 h.e0 (by norm_num) hc
  -- the rotation inequality for `l / 1000`
  have hl0 : (100 : ℝ) ≤ l := by exact_mod_cast hl
  have hl1 : (l : ℝ) ≤ 199 := by exact_mod_cast hl'
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have c1 : ((Nat.mul (Nat.mul 2 l) (Nat.sub 200 l) : ℕ) : ℝ) = 2 * l * (200 - l) := by
    change ((2 * l * (200 - l) : ℕ) : ℝ) = _
    push_cast [Nat.cast_sub (show l ≤ 200 by omega)]
    ring
  have c2 : ((Nat.sub 10000 (Nat.mul 10 l) : ℕ) : ℝ) = 10000 - 10 * l := by
    change ((10000 - 10 * l : ℕ) : ℝ) = _
    push_cast [Nat.cast_sub (show 10 * l ≤ 10000 by omega)]
    ring
  have h4 := (mul_nonneg_iff_of_pos_left hK0).1 (hy.trans (sub_nonneg.1 h3))
  rw [c1] at h4
  push_cast at h4
  have h5 := rot_ineq h (l := l / 1000) (by linarith) (by linarith) (by linarith)
  have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 10 * l by linarith)
  have e1 (g : ℝ) : 10 * (l : ℝ) * (1 / (2 * (l / 1000)) * g) = 5000 * g := by
    field_simp; ring
  have e2 (p : ℝ) : 10 * (l : ℝ) * ((1 / (l / 1000) - 1) * p) = (10000 - 10 * l) * p := by
    field_simp; ring
  rw [mul_add _ (_ + 1 / _ * _), e2, mul_add _ _ (1 / _ * _), e1] at h6
  -- the packed form
  have h7 : Quad v e _ (Chk.rotRow l) _ :=
    nsmul (Nat.pow 2 54) (((nsmul (Nat.mul 10 l) qk0).add
      ((nsmul (Nat.mul 5 l) (qcc.add qdd)).add ((nsmul 5000 qgg).add
        (nsmul (Nat.sub 10000 (Nat.mul 10 l)) qpq)))).sub
      ((nsmul (Nat.mul 2 l) (qsq h.w1)).add (nsmul (Nat.mul 3 l) (qct h.w1))))
  refine ⟨_, mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 ?_), h7.mono ?_⟩
  · rw [c2]
    simp only [Nat.mul_eq]
    push_cast
    linarith
  · have h8 : ((Nat.sub 10000 (Nat.mul 10 l) : ℕ) : ℤ) ≤ 10000 := mod_cast Nat.sub_le _ _
    have h9 : (l : ℤ) ≤ 199 := mod_cast hl'
    simp only [Nat.mul_eq, Nat.pow_eq] at h8 ⊢
    push_cast at h8 ⊢
    linarith

/-! ### The linear forms of the root table -/

/-- Appending nonnegative forms to the table of linear forms. -/
private theorem pushes_sound (cs : List ℕ) : ∀ {T n : ℕ}, TabT v T n → (∀ c ∈ cs, 0 ≤ cval v c) →
    TabT v (Chk.pushes cs T n) (n + cs.length) := by
  induction cs with
  | nil => exact fun h _ => h
  | cons c cs ih =>
    intro T n h hc
    have := ih (h.push c (hc c (by simp))) fun c' h' => hc c' (by simp [h'])
    rwa [add_assoc, add_comm 1] at this

/-- The maximal independent sets of the class graph which are used. -/
private def indepSets : List (List (Fin 14)) :=
  [[1, 4, 6, 9], [2, 4, 6, 9], [2, 5, 6, 9], [0, 3, 7, 10], [0, 5, 7, 10], [2, 5, 7, 10],
   [0, 3, 8, 11], [1, 3, 8, 11], [1, 4, 8, 11], [2, 4, 9, 12], [0, 5, 10, 12], [2, 5, 9, 10, 12],
   [1, 3, 11, 12], [1, 4, 9, 11, 12], [0, 3, 10, 11, 12], [9, 10, 11, 12], [2, 4, 6, 13],
   [0, 5, 7, 13], [2, 5, 6, 7, 13], [1, 3, 8, 13], [1, 4, 6, 8, 13], [0, 3, 7, 8, 13],
   [6, 7, 8, 13]]

/-- The coefficients of the root forms as combinations of the fourteen class masses. -/
private def certs : List (Fin 14 → ℤ) :=
  (List.finRange 14).map (fun i j => if j = i then 256 else 0) ++ (fun _ => 256) ::
    indepSets.map (fun S j => 128 - if j ∈ S then 320 else 0) ++
    [![0, 0, 0, 0, 0, 0, 256, -256, 0, 256, -256, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 256, -256, 0, 256, -256, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, -256]]

/-- The coefficients of `∑ j, a j * mass v j` as a form in `v`. -/
private def coef (a : Fin 14 → ℤ) : Fin 13 → ℤ :=
  ![a 0 + a 5, a 1 + a 5, a 2 + a 5, a 3 - a 5, a 4 - a 5, a 6, a 7, a 8, a 9, a 10, a 11, a 12,
    a 13]

/-- Every root code is the code of one of the combinations `certs`. -/
private theorem base_certs : ∀ c ∈ Chk.base, ∃ a ∈ certs, ∀ i : Fin 13,
    2048 - ((c >>> (12 * (i : ℕ)) % 4096 : ℕ) : ℤ) = coef a i := by
  decide +kernel

private theorem indepSets_indep :
    ∀ S ∈ indepSets, ∀ i ∈ S, ∀ j ∈ S, adjMax i j = false := by
  decide +kernel

unseal mass in
/-- The combination of the class masses with coefficients `a` as a form in `v`. -/
private theorem sum_coef (a : Fin 14 → ℤ) :
    ∑ i, (coef a i : ℝ) * v i = ∑ j, (a j : ℝ) * mass v j := by
  simp [Fin.sum_univ_succ, coef, mass]
  ring

/-- The combinations `certs` are nonnegative. -/
private theorem certs_nonneg (h : P2 (mass v) e) {a : Fin 14 → ℤ} (ha : a ∈ certs) :
    0 ≤ ∑ j, (a j : ℝ) * mass v j := by
  simp only [certs, List.mem_append, List.mem_cons, List.mem_map, List.mem_finRange, true_and,
    List.not_mem_nil, or_false] at ha
  rcases ha with (⟨i, rfl⟩ | rfl | ⟨S, hS, rfl⟩) | rfl | rfl | rfl
  · simpa [Finset.sum_ite_eq] using h.w0 i
  · rw [← Finset.mul_sum, h.w1]; norm_num
  · have h1 := h.indep S.toFinset (by simpa using indepSets_indep S hS)
    have h2 : ∑ j, ((128 - if j ∈ S then 320 else 0 : ℤ) : ℝ) * mass v j =
        128 * ∑ j, mass v j - 320 * ∑ j ∈ S.toFinset, mass v j := by
      have : univ.filter (· ∈ S) = S.toFinset := by ext; simp
      rw [← this, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> push_cast <;> ring
    rw [h2, h.w1]
    linarith
  · have := h.z01
    simp [Fin.sum_univ_castSucc]
    linarith
  · have := h.z12
    simp [Fin.sum_univ_castSucc]
    linarith
  · have := h.xy
    simp [Fin.sum_univ_castSucc]
    linarith

/-- The linear forms of the root table: class masses, total mass, independent sets,
normalisation. -/
theorem root_T (h : P2 (mass v) e) : TabT v (Chk.pushes Chk.base 0 0) 41 := by
  refine pushes_sound Chk.base (TabT.zero h.v0) fun c hc => ?_
  obtain ⟨a, ha, hca⟩ := base_certs c hc
  have h1 : cval v c = ∑ i, (coef a i : ℝ) * v i :=
    Finset.sum_congr rfl fun i _ => by rw [← hca i]; push_cast; rfl
  rw [h1, sum_coef]
  exact certs_nonneg h ha

/-! ### The quadratic forms of the root table -/

/-- Appending nonnegative forms to the table of quadratic forms. -/
private theorem pushesR_sound (hv : ∀ i, 0 ≤ v i) (he : ∀ t, 0 ≤ e t) (rs : List ℤ) :
    ∀ {R m : ℕ}, TabR v e R m → (∀ N ∈ rs, ∃ x, 0 ≤ x ∧ Quad v e (2 ^ 92) N x) →
    (∀ N ∈ rs, Chk.small 68 N = true) → TabR v e (Chk.pushesR rs R m) (m + rs.length) := by
  induction rs with
  | nil => exact fun h _ _ => h
  | cons N rs ih =>
    intro R m h hN hs
    obtain ⟨x, hx, hq⟩ := hN N (by simp)
    have hq := (nsmul (Nat.pow 2 24) (hq.small (by norm_num) (by norm_num) (hs N (by simp)))).mono
      (C := 2 ^ 92) (by norm_num)
    have := ih (h.push hv he hq (by positivity)) (fun N' h' => hN N' (by simp [h']))
      fun N' h' => hs N' (by simp [h'])
    rwa [add_assoc, add_comm 1] at this

private theorem baseRows_small : ∀ N ∈ Chk.baseRows, Chk.small 68 N = true := by
  decide +kernel

/-- A row of the root table: `k * N` for a nonnegative form `N`. -/
private theorem row {B N : ℤ} {x : ℝ} (k : ℕ) (h : Quad v e B N x) (hx : 0 ≤ x)
    (hB : k * B ≤ 2 ^ 92) : ∃ x, 0 ≤ x ∧ Quad v e (2 ^ 92) (Int.mul (Int.ofNat k) N) x :=
  ⟨k * x, by positivity, (nsmul k h).mono hB⟩

/-- The upper bound for an edge mass. -/
private theorem row_edge {W W' : ℤ} {x x' : ℝ} (hW : Lin v 1 W x) (hW' : Lin v 1 W' x') (t : Fin 6)
    (k : ℕ) (hk : 96 * epos t = k) (h : e t ≤ x * x') :
    ∃ x, 0 ≤ x ∧ Quad v e (2 ^ 92) (Int.mul (Int.ofNat (Nat.pow 2 66))
      (Int.sub (Int.mul W W') (Int.ofNat (Nat.pow 2 k)))) x :=
  row _ ((hW.mul hW').sub (edge t k hk)) (sub_nonneg.2 h) (by decide)

/-- Mantel's theorem in one piece of the border. -/
private theorem row_mantel {W : ℤ} {x : ℝ} (hW : Lin v 3 W x) (t t' t'' : Fin 6)
    (k k' k'' : ℕ) (hk : 96 * epos t = k) (hk' : 96 * epos t' = k') (hk'' : 96 * epos t'' = k'')
    (h : e t + e t' + e t'' ≤ x ^ 2 / 4) :
    ∃ x, 0 ≤ x ∧ Quad v e (2 ^ 92) (Int.mul (Int.ofNat (Nat.pow 2 64)) (Int.sub (Int.mul W W)
      (Int.mul (Int.ofNat 4) (Int.add (Int.ofNat (Nat.pow 2 k))
        (Int.add (Int.ofNat (Nat.pow 2 k')) (Int.ofNat (Nat.pow 2 k''))))))) x :=
  row _ ((hW.mul hW).sub (nsmul 4 ((edge t k hk).add ((edge t' k' hk').add (edge t'' k'' hk'')))))
    (by push_cast; linarith) (by decide)

/-- The bound for the degrees of one border class. -/
private theorem row_deg (hs : ∑ i, mass v i = 1) {A B : ℤ} {a b c d : ℝ} (hA : Lin v 1 A a)
    (hB : Lin v 3 B (b + (c + d))) (t t' : Fin 6) (k k' : ℕ) (hk : 96 * epos t = k)
    (hk' : 96 * epos t' = k') (h : a * (b + c + d) + e t + e t' ≤ 2 / 5 * a) :
    ∃ x, 0 ≤ x ∧ Quad v e (2 ^ 92) (Int.mul (Int.ofNat (Nat.pow 2 64)) (Int.sub
      (Int.mul A (Int.sub (Int.mul (Int.ofNat 2) Chk.tot) (Int.mul (Int.ofNat 5) B)))
      (Int.mul (Int.ofNat 5) (Int.add (Int.ofNat (Nat.pow 2 k)) (Int.ofNat (Nat.pow 2 k')))))) x :=
  row _ ((hA.mul ((Lin.tot.smul 2).sub (hB.smul 5))).sub
      (nsmul 5 ((edge t k hk).add (edge t' k' hk'))))
    (by rw [hs]; push_cast; linarith) (by decide)

/-- The last row of the root table. -/
private theorem last_ineq (h : P2 (mass v) e) :
    4 + 6 * (mass v 12 + mass v 13) ≤ 20 * (K0 (mass v) + ∑ t, e t) +
      (10 * ((mass v 12 + mass v 13) ^ 2 + dv (mass v)) +
      (165 * gv (mass v) + 180 * (mass v 12 * mass v 13))) := by
  have w0 := h.w0
  have hg : 0 ≤ gv (mass v) := by
    have := fun i j => mul_nonneg (w0 i) (w0 j)
    simp only [gv, mul_add]
    linarith [this 12 6, this 12 7, this 12 8, this 13 9, this 13 10, this 13 11]
  have hp := mul_nonneg (w0 12) (w0 13)
  have hd : 0 ≤ dv (mass v) := by
    have := fun i j => mul_nonneg (w0 i) (w0 j)
    simp only [dv]
    linarith [this 6 7, this 7 8, this 8 6, this 9 10, this 10 11, this 11 9]
  rcases le_or_gt (gv (mass v) + mass v 12 * mass v 13) (1 / 50) with h1 | h1
  · have := rot_ineq h (l := 1 / 10) le_rfl (by norm_num) (by linarith)
    norm_num at this
    linarith
  · have h2 := h.half (fun _ => 1 / 2) (by norm_num) (by norm_num)
      (by rw [← Finset.mul_sum, h.w1]; norm_num)
    rw [← Finset.mul_sum, ← Finset.mul_sum, h.w1] at h2
    have h3 : K0 (fun i => 1 / 2 * mass v i) = 1 / 4 * K0 (mass v) := by
      simp only [K0_eq]; ring
    rw [h3] at h2
    nlinarith [sq_nonneg (mass v 12 + mass v 13 - 3 / 10)]

/-- The quadratic forms of the root table: bounds for the edge masses, Mantel's theorem, degrees,
density and rotation. -/
theorem root_R (h : P2 (mass v) e) : TabR v e (Chk.pushesR Chk.baseRows 0 0) 16 := by
  refine pushesR_sound h.v0 h.e0 Chk.baseRows (TabR.zero h.v0 h.e0) ?_ baseRows_small
  have hs := h.w1
  refine List.forall_mem_cons.2 ⟨row_edge lw0 lw1 0 96 rfl (h.eU 0), ?_⟩
  refine List.forall_mem_cons.2 ⟨row_edge lw1 lw2 1 288 rfl (h.eU 1), ?_⟩
  refine List.forall_mem_cons.2 ⟨row_edge lw2 lw0 2 576 rfl (h.eU 2), ?_⟩
  refine List.forall_mem_cons.2 ⟨row_edge lw3 lw4 3 768 rfl (h.eU 3), ?_⟩
  refine List.forall_mem_cons.2 ⟨row_edge lw4 lw5 4 864 rfl (h.eU 4), ?_⟩
  refine List.forall_mem_cons.2 ⟨row_edge lw5 lw3 5 1056 rfl (h.eU 5), ?_⟩
  refine List.forall_mem_cons.2 ⟨row_mantel (lw0.add (lw1.add lw2)) 0 1 2 96 288 576 rfl rfl rfl
    (by linarith [h.mantel0]), ?_⟩
  refine List.forall_mem_cons.2 ⟨row_mantel (lw3.add (lw4.add lw5)) 3 4 5 768 864 1056 rfl rfl rfl
    (by linarith [h.mantel1]), ?_⟩
  refine List.forall_mem_cons.2
    ⟨row_deg hs lw0 (lw4.add (lw6.add lw9)) 0 2 96 576 rfl rfl h.deg0, ?_⟩
  refine List.forall_mem_cons.2
    ⟨row_deg hs lw1 (lw5.add (lw7.add lw10)) 0 1 96 288 rfl rfl h.deg1, ?_⟩
  refine List.forall_mem_cons.2
    ⟨row_deg hs lw2 (lw3.add (lw8.add lw11)) 1 2 288 576 rfl rfl h.deg2, ?_⟩
  refine List.forall_mem_cons.2
    ⟨row_deg hs lw3 (lw2.add (lw6.add lw9)) 3 5 768 1056 rfl rfl h.deg3, ?_⟩
  refine List.forall_mem_cons.2
    ⟨row_deg hs lw4 (lw0.add (lw7.add lw10)) 3 4 768 864 rfl rfl h.deg4, ?_⟩
  refine List.forall_mem_cons.2
    ⟨row_deg hs lw5 (lw1.add (lw8.add lw11)) 4 5 864 1056 rfl rfl h.deg5, ?_⟩
  refine List.forall_mem_cons.2 ⟨row _ ((nsmul 99 (qsq hs)).sub (nsmul 500 qk0))
    (by push_cast; linarith [h.dens]) (by decide), ?_⟩
  refine List.forall_mem_singleton.2 (row _ (((nsmul 20 qk0).add ((nsmul 10 (qcc.add qdd)).add
    ((nsmul 165 qgg).add (nsmul 180 qpq)))).sub ((nsmul 4 (qsq hs)).add (nsmul 6 (qct hs))))
    (by push_cast; linarith [last_ineq h]) (by decide))

end Erdos128.Vega

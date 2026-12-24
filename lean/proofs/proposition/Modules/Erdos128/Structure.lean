import Erdos128.Pentagon

/-!
# Step 3: the five classes around a five-cycle of minimum deficit
-/

namespace Erdos128

open Finset
open scoped Classical

namespace WG

variable {V : Type*} [Fintype V] (W : WG V) (p : Fin 5 → V)

/-- Vertices adjacent to both `p (j-1)` and `p (j+1)`. -/
noncomputable def C (j : Fin 5) : Finset V :=
  univ.filter (fun v => W.G.Adj (p (j + 1)) v ∧ W.G.Adj (p (j + 4)) v)

/-- The vertices outside the five classes. -/
noncomputable def R : Finset V := univ.filter (fun v => ∀ j, v ∉ W.C p j)

/-- `2` minus the number of neighbours on the cycle. -/
noncomputable def q (v : V) : ℝ := 2 - ∑ i, if W.G.Adj (p i) v then (1 : ℝ) else 0

/-- The mass of the neighbours of `v` in class `j`. -/
noncomputable def a (v : V) (j : Fin 5) : ℝ := W.nb (ind (W.C p j)) v

variable {W p}

/-! ### Auxiliary facts: membership, sums over `Fin 5`, neighbours on the cycle -/

private theorem mem_C_iff {v : V} {j : Fin 5} :
    v ∈ W.C p j ↔ W.G.Adj (p (j + 1)) v ∧ W.G.Adj (p (j + 4)) v := by
  simp [C]

private theorem mem_R_iff {v : V} : v ∈ W.R p ↔ ∀ j, v ∉ W.C p j := by
  simp [R]

private theorem exists_mem_C {v : V} (hv : v ∉ W.R p) : ∃ j, v ∈ W.C p j := by
  rw [mem_R_iff] at hv
  push Not at hv
  exact hv

private theorem sum_shift (f : Fin 5 → ℝ) (j : Fin 5) :
    ∑ i, f i = f j + f (j + 1) + f (j + 2) + f (j + 3) + f (j + 4) := by
  rw [← Equiv.sum_comp (Equiv.addLeft j) f, Fin.sum_univ_five]
  simp

theorem not_adj_succ (hp : W.IsPent p) {v : V} {i : Fin 5} (h : W.G.Adj (p i) v) :
    ¬ W.G.Adj (p (i + 1)) v :=
  fun h' => W.tri _ _ _ (hp i) h' h

/-- Two consecutive vertices of the cycle have no common neighbour. -/
private theorem not_adj_both (hp : W.IsPent p) {v : V} {i j : Fin 5} (hij : j = i + 1 ∨ i = j + 1)
    (hi : W.G.Adj (p i) v) (hj : W.G.Adj (p j) v) : False := by
  rcases hij with rfl | rfl
  · exact not_adj_succ hp hi hj
  · exact not_adj_succ hp hj hi

/-- Lemma A.7 (a), first part: `C (j+1)` lies in the neighbourhood of `p j`. -/
theorem adj_of_mem_succ {v : V} {j : Fin 5} (h : v ∈ W.C p (j + 1)) : W.G.Adj (p j) v := by
  have h' := (mem_C_iff.1 h).2
  have e : ∀ j : Fin 5, j + 1 + 4 = j := by decide
  rwa [e] at h'

/-- Lemma A.7 (a), first part: `C (j-1)` lies in the neighbourhood of `p j`. -/
theorem adj_of_mem_pred {v : V} {j : Fin 5} (h : v ∈ W.C p (j + 4)) : W.G.Adj (p j) v := by
  have h' := (mem_C_iff.1 h).1
  have e : ∀ j : Fin 5, j + 4 + 1 = j := by decide
  rwa [e] at h'

theorem C_disj (hp : W.IsPent p) {v : V} {i j : Fin 5} (hi : v ∈ W.C p i) (hj : v ∈ W.C p j) :
    i = j := by
  obtain ⟨h1, h2⟩ := mem_C_iff.1 hi
  obtain ⟨h3, h4⟩ := mem_C_iff.1 hj
  have key : ∀ i j : Fin 5, i = j ∨ (j + 1 = i + 1 + 1 ∨ i + 1 = j + 1 + 1) ∨
      (j + 4 = i + 1 + 1 ∨ i + 1 = j + 4 + 1) ∨ (j + 1 = i + 4 + 1 ∨ i + 4 = j + 1 + 1) := by
    decide
  rcases key i j with h | h | h | h
  · exact h
  · exact (not_adj_both hp h h1 h3).elim
  · exact (not_adj_both hp h h1 h4).elim
  · exact (not_adj_both hp h h2 h3).elim

/-- Adjacent vertices of `C i` and `C j` have consecutive indices. -/
theorem C_adj (_hp : W.IsPent p) {u v : V} {i j : Fin 5} (hu : u ∈ W.C p i) (hv : v ∈ W.C p j)
    (h : W.G.Adj u v) : j = i + 1 ∨ j = i + 4 := by
  obtain ⟨h1, h2⟩ := mem_C_iff.1 hu
  obtain ⟨h3, h4⟩ := mem_C_iff.1 hv
  have key : ∀ i j : Fin 5, (j = i + 1 ∨ j = i + 4) ∨ j + 1 = i + 1 ∨ j + 4 = i + 1 ∨
      j + 1 = i + 4 := by decide
  rcases key i j with e | e | e | e
  · exact e
  · rw [e] at h3; exact (W.tri _ _ _ h1 h h3).elim
  · rw [e] at h4; exact (W.tri _ _ _ h1 h h4).elim
  · rw [e] at h3; exact (W.tri _ _ _ h2 h h3).elim

theorem q_of_mem_C (hp : W.IsPent p) {v : V} {j : Fin 5} (hv : v ∈ W.C p j) : W.q p v = 0 := by
  obtain ⟨h1, h4⟩ := mem_C_iff.1 hv
  have h0 : ¬ W.G.Adj (p j) v := fun h0 => not_adj_succ hp h0 h1
  have h2 : ¬ W.G.Adj (p (j + 2)) v := fun h2 =>
    not_adj_both hp (Or.inl ((by decide : ∀ j : Fin 5, j + 2 = j + 1 + 1) j)) h1 h2
  have h3 : ¬ W.G.Adj (p (j + 3)) v := fun h3 =>
    not_adj_both hp (Or.inl ((by decide : ∀ j : Fin 5, j + 4 = j + 3 + 1) j)) h3 h4
  rw [q, sum_shift _ j, ite_eq_right h0, ite_eq_left h1, ite_eq_right h2, ite_eq_right h3,
    ite_eq_left h4]
  norm_num

/-- A vertex outside the classes has at most one neighbour on the cycle. -/
theorem R_cases (hp : W.IsPent p) {v : V} (hv : v ∈ W.R p) :
    (W.q p v = 2 ∧ ∀ i, ¬ W.G.Adj (p i) v) ∨
      (∃ i, W.q p v = 1 ∧ W.G.Adj (p i) v ∧ ∀ j, W.G.Adj (p j) v → j = i) := by
  by_cases h : ∃ i, W.G.Adj (p i) v
  · obtain ⟨i, hi⟩ := h
    have huniq : ∀ j, W.G.Adj (p j) v → j = i := by
      intro j hj
      have key : ∀ i j : Fin 5, j = i ∨ (j = i + 1 ∨ i = j + 1) ∨ (∃ k, i = k + 1 ∧ j = k + 4) ∨
          (∃ k, j = k + 1 ∧ i = k + 4) := by decide
      rcases key i j with e | e | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
      · exact e
      · exact (not_adj_both hp e hi hj).elim
      · exact (mem_R_iff.1 hv k (mem_C_iff.2 ⟨hi, hj⟩)).elim
      · exact (mem_R_iff.1 hv k (mem_C_iff.2 ⟨hj, hi⟩)).elim
    refine Or.inr ⟨i, ?_, hi, huniq⟩
    rw [q, sum_eq_single i (fun j _ hj => ite_eq_right fun h => hj (huniq j h)) (by simp),
      ite_eq_left hi]
    norm_num
  · push Not at h
    exact Or.inl ⟨by simp [q, h], h⟩

/-- The indicators of the classes and of the rest add up to one. -/
theorem sum_ind (hp : W.IsPent p) (v : V) : ∑ j, ind (W.C p j) v + ind (W.R p) v = 1 := by
  by_cases hv : v ∈ W.R p
  · rw [ind_of_mem hv, sum_eq_zero fun j _ => ind_of_notMem (mem_R_iff.1 hv j), zero_add]
  · obtain ⟨j, hj⟩ := exists_mem_C hv
    rw [ind_of_notMem hv, sum_eq_single j
      (fun i _ hij => ind_of_notMem fun hi => hij (C_disj hp hi hj)) (by simp), ind_of_mem hj,
      add_zero]

private theorem sum_mass (hp : W.IsPent p) :
    ∑ j, W.mass (ind (W.C p j)) + W.mass (ind (W.R p)) = 1 := by
  have h : (fun v => ∑ j, ind (W.C p j) v + ind (W.R p) v) = fun _ => 1 := funext (sum_ind hp)
  rw [← mass_sum, ← mass_add, h, mass_const]

private theorem q_eq (v : V) : W.q p v = 2 - ∑ i, ind (W.N (p i)) v := by
  unfold q
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases h : W.G.Adj (p i) v
  · rw [ite_eq_left h, ind_of_mem (W.mem_N.2 h)]
  · rw [ite_eq_right h, ind_of_notMem fun h' => h (W.mem_N.1 h')]

theorem S_eq (hp : W.IsPent p) : ∑ i, W.D (p i) = W.mass (fun v => ind (W.R p) v * W.q p v) := by
  have h1 : (fun v => ind (W.R p) v * W.q p v) = fun v => 2 - ∑ i, ind (W.N (p i)) v := by
    funext v
    rw [← q_eq]
    by_cases hv : v ∈ W.R p
    · rw [ind_of_mem hv, one_mul]
    · obtain ⟨j, hj⟩ := exists_mem_C hv
      rw [q_of_mem_C hp hj, mul_zero]
  rw [h1, mass_sub, mass_const, mass_sum]
  simp only [← d_eq_mass, D, Fin.sum_univ_five]
  ring

/-- `C (j-1) ∪ C (j+1)` lies in the neighbourhood of `p j`. -/
theorem C_add_C_le (hp : W.IsPent p) (j : Fin 5) :
    W.mass (ind (W.C p (j + 1))) + W.mass (ind (W.C p (j + 4))) ≤ W.d (p j) := by
  rw [← mass_add, d_eq_mass]
  refine W.mass_mono fun v => ?_
  by_cases h1 : v ∈ W.C p (j + 1)
  · have h2 : v ∉ W.C p (j + 4) := fun h2 =>
      (by decide : ∀ j : Fin 5, j + 1 ≠ j + 4) j (C_disj hp h1 h2)
    rw [ind_of_mem h1, ind_of_notMem h2, ind_of_mem (W.mem_N.2 (adj_of_mem_succ h1)), add_zero]
  · by_cases h2 : v ∈ W.C p (j + 4)
    · rw [ind_of_notMem h1, ind_of_mem h2, ind_of_mem (W.mem_N.2 (adj_of_mem_pred h2)), zero_add]
    · rw [ind_of_notMem h1, ind_of_notMem h2, add_zero]
      exact ind_nonneg _ _

theorem C_ge (h : W.Dense) (hp : W.IsPent p) (j : Fin 5) :
    1 / 5 - W.mass (ind (W.R p)) ≤ W.mass (ind (W.C p j)) := by
  have h1 := C_add_C_le hp (j + 2)
  have h2 := C_add_C_le hp (j + 3)
  rw [(by decide : ∀ j : Fin 5, j + 2 + 1 = j + 3) j,
    (by decide : ∀ j : Fin 5, j + 2 + 4 = j + 1) j] at h1
  rw [(by decide : ∀ j : Fin 5, j + 3 + 1 = j + 4) j,
    (by decide : ∀ j : Fin 5, j + 3 + 4 = j + 2) j] at h2
  have h3 := W.d_lt h (p (j + 2))
  have h4 := W.d_lt h (p (j + 3))
  have h5 := sum_mass hp
  rw [sum_shift _ j] at h5
  linarith

theorem C_le (h : W.Dense) (hp : W.IsPent p) (j : Fin 5) :
    W.mass (ind (W.C p j)) ≤ 1 / 5 + W.mass (ind (W.R p)) := by
  have h1 := C_add_C_le hp (j + 1)
  rw [(by decide : ∀ j : Fin 5, j + 1 + 1 = j + 2) j,
    (by decide : ∀ j : Fin 5, j + 1 + 4 = j) j] at h1
  have h2 := W.d_lt h (p (j + 1))
  have h3 := C_ge h hp (j + 2)
  linarith

/-- Lemma A.7 (c): the strict form of `C_ge` and `C_le`. -/
theorem C_bounds (h : W.Dense) (hp : W.IsPent p) (j : Fin 5) :
    1 / 5 - W.mass (ind (W.R p)) < W.mass (ind (W.C p j)) ∧
      W.mass (ind (W.C p j)) < 1 / 5 + W.mass (ind (W.R p)) := by
  have low : ∀ i : Fin 5, 1 / 5 - W.mass (ind (W.R p)) < W.mass (ind (W.C p i)) := fun i => by
    have h1 := (C_add_C_le hp (i + 2)).trans_lt (W.d_lt h _)
    have h2 := (C_add_C_le hp (i + 3)).trans_lt (W.d_lt h _)
    rw [(by decide : ∀ i : Fin 5, i + 2 + 1 = i + 3) i,
      (by decide : ∀ i : Fin 5, i + 2 + 4 = i + 1) i] at h1
    rw [(by decide : ∀ i : Fin 5, i + 3 + 1 = i + 4) i,
      (by decide : ∀ i : Fin 5, i + 3 + 4 = i + 2) i] at h2
    have h3 := sum_mass hp
    rw [sum_shift _ i] at h3
    linarith
  have h1 := (C_add_C_le hp (j + 1)).trans_lt (W.d_lt h _)
  rw [(by decide : ∀ j : Fin 5, j + 1 + 1 = j + 2) j,
    (by decide : ∀ j : Fin 5, j + 1 + 4 = j) j] at h1
  exact ⟨low j, by linarith [low (j + 2)]⟩

/-- Replacing `p j` by another vertex of `C j` gives another closed walk. -/
private theorem isPent_update (hp : W.IsPent p) {j : Fin 5} {x : V} (hx : x ∈ W.C p j) :
    W.IsPent (Function.update p j x) := by
  obtain ⟨h1, h4⟩ := mem_C_iff.1 hx
  intro i
  by_cases hi : i = j
  · subst hi
    rw [Function.update_self, Function.update_of_ne ((by decide : ∀ i : Fin 5, i + 1 ≠ i) i)]
    exact h1.symm
  · rw [Function.update_of_ne hi]
    by_cases hi' : i + 1 = j
    · subst hi'
      rw [Function.update_self]
      rwa [(by decide : ∀ i : Fin 5, i + 1 + 4 = i) i] at h4
    · rw [Function.update_of_ne hi']
      exact hp i

/-- Minimality: replacing `p j` by another vertex of `C j` does not decrease the deficit. -/
theorem D_ge (hp : W.IsPent p)
    (hmin : ∀ p', W.IsPent p' → ∑ i, W.D (p i) ≤ ∑ i, W.D (p' i)) {j : Fin 5} {x : V}
    (hx : x ∈ W.C p j) : W.D (p j) ≤ W.D x := by
  have h := hmin _ (isPent_update hp hx)
  rw [sum_shift _ j, sum_shift _ j, Function.update_self,
    Function.update_of_ne ((by decide : ∀ j : Fin 5, j + 1 ≠ j) j),
    Function.update_of_ne ((by decide : ∀ j : Fin 5, j + 2 ≠ j) j),
    Function.update_of_ne ((by decide : ∀ j : Fin 5, j + 3 ≠ j) j),
    Function.update_of_ne ((by decide : ∀ j : Fin 5, j + 4 ≠ j) j)] at h
  linarith

/-- The neighbours of `x ∈ C j` lie in `C (j-1) ∪ C (j+1) ∪ R`, and none is a neighbour of `v`. -/
private theorem rect_pointwise (hp : W.IsPent p) {j : Fin 5} {x v : V} (hx : x ∈ W.C p j)
    (hv : W.G.Adj v x) (u : V) :
    ind (W.N x) u + ind (W.N v) u * ind (W.C p (j + 1)) u + ind (W.N v) u * ind (W.C p (j + 4)) u ≤
      ind (W.C p (j + 1)) u + ind (W.C p (j + 4)) u + ind (W.R p) u := by
  have n1 := ind_nonneg (W.C p (j + 1)) u
  have n2 := ind_nonneg (W.C p (j + 4)) u
  have n3 := ind_nonneg (W.R p) u
  by_cases hux : u ∈ W.N x
  · have huv : u ∉ W.N v := fun huv => W.tri v x u hv (W.mem_N.1 hux) (W.mem_N.1 huv)
    rw [ind_of_mem hux, ind_of_notMem huv]
    by_cases hR : u ∈ W.R p
    · rw [ind_of_mem hR]; linarith
    · obtain ⟨i, hi⟩ := exists_mem_C hR
      rcases C_adj hp hx hi (W.mem_N.1 hux) with rfl | rfl
      · rw [ind_of_mem hi]; linarith
      · rw [ind_of_mem hi]; linarith
  · rw [ind_of_notMem hux]
    have m1 := mul_le_of_le_one_left n1 (ind_le_one (W.N v) u)
    have m2 := mul_le_of_le_one_left n2 (ind_le_one (W.N v) u)
    linarith

/-- The rectangle inequality. -/
theorem rect (hp : W.IsPent p) {j : Fin 5} {x v : V} (hx : x ∈ W.C p j) (hv : W.G.Adj v x) :
    W.D (p j) + W.a p v (j + 1) + W.a p v (j + 4) - W.mass (ind (W.R p)) ≤ W.D x := by
  have h1 := C_add_C_le hp j
  have h2 := W.mass_mono (rect_pointwise hp hx hv)
  rw [mass_add, mass_add, mass_add, mass_add, ← d_eq_mass, ← nb_eq_mass, ← nb_eq_mass] at h2
  unfold D a
  linarith

theorem D_ge_sub (hp : W.IsPent p) (v : V) :
    2 / 5 - ∑ j, W.a p v j - W.mass (ind (W.R p)) ≤ W.D v := by
  have h1 : W.d v = ∑ j, W.a p v j + W.nb (ind (W.R p)) v := by
    have h : (fun _ => 1) = fun u => ∑ j, ind (W.C p j) u + ind (W.R p) u :=
      funext fun u => (sum_ind hp u).symm
    rw [d, h, nb_add, nb_sum]
    rfl
  have h2 := W.nb_le_mass (ind_nonneg (W.R p)) v
  unfold D
  linarith

/-- Pointwise form of `mass_D_ge`. -/
private theorem D_ge_pointwise (hp : W.IsPent p)
    (hmin : ∀ p', W.IsPent p' → ∑ i, W.D (p i) ≤ ∑ i, W.D (p' i)) (v x : V) :
    ∑ j, (W.D (p j) * ind (W.C p j) x +
        max 0 (W.a p v (j + 1) + W.a p v (j + 4) - W.mass (ind (W.R p))) *
          (ind (W.N v) x * ind (W.C p j) x)) + ind (W.R p) x * W.D x ≤ W.D x := by
  have h1 : ∀ j ∈ (univ : Finset (Fin 5)), W.D (p j) * ind (W.C p j) x +
      max 0 (W.a p v (j + 1) + W.a p v (j + 4) - W.mass (ind (W.R p))) *
        (ind (W.N v) x * ind (W.C p j) x) ≤ ind (W.C p j) x * W.D x := by
    intro j _
    by_cases hx : x ∈ W.C p j
    · have hd := D_ge hp hmin hx
      rw [ind_of_mem hx]
      by_cases hxv : x ∈ W.N v
      · have hr := rect hp hx (W.mem_N.1 hxv)
        have hm : max 0 (W.a p v (j + 1) + W.a p v (j + 4) - W.mass (ind (W.R p))) ≤
            W.D x - W.D (p j) := max_le (by linarith) (by linarith)
        rw [ind_of_mem hxv]
        linarith
      · rw [ind_of_notMem hxv]
        linarith
    · rw [ind_of_notMem hx]
      simp
  have h2 : ∑ j, ind (W.C p j) x * W.D x + ind (W.R p) x * W.D x = W.D x := by
    rw [← sum_mul, ← add_mul, sum_ind hp x, one_mul]
  have h3 := sum_le_sum h1
  linarith

/-- Lower bound for the total deficit, using an arbitrary vertex `v`. -/
theorem mass_D_ge (h : W.Dense) (hp : W.IsPent p)
    (hmin : ∀ p', W.IsPent p' → ∑ i, W.D (p i) ≤ ∑ i, W.D (p' i)) (v : V) :
    (1 / 5 - W.mass (ind (W.R p))) * ∑ i, W.D (p i)
      + ∑ j, W.a p v j * max 0 (W.a p v (j + 1) + W.a p v (j + 4) - W.mass (ind (W.R p)))
      + W.mass (fun u => ind (W.R p) u * W.D u) ≤ W.mass W.D := by
  have h1 := W.mass_mono (D_ge_pointwise hp hmin v)
  rw [mass_add, mass_sum] at h1
  have h2 : ∀ j ∈ (univ : Finset (Fin 5)),
      (1 / 5 - W.mass (ind (W.R p))) * W.D (p j) +
        W.a p v j * max 0 (W.a p v (j + 1) + W.a p v (j + 4) - W.mass (ind (W.R p))) ≤
      W.mass (fun x => W.D (p j) * ind (W.C p j) x +
        max 0 (W.a p v (j + 1) + W.a p v (j + 4) - W.mass (ind (W.R p))) *
          (ind (W.N v) x * ind (W.C p j) x)) := by
    intro j _
    have h3 := mul_le_mul_of_nonneg_right (C_ge h hp j) (W.D_pos h (p j)).le
    rw [mass_add, mass_smul, mass_smul, ← nb_eq_mass]
    change _ ≤ _ + _ * W.a p v j
    linarith
  have h4 := sum_le_sum h2
  rw [sum_add_distrib, ← mul_sum] at h4
  linarith

theorem r_le_S (hp : W.IsPent p) : W.mass (ind (W.R p)) ≤ ∑ i, W.D (p i) := by
  rw [S_eq hp]
  refine W.mass_mono fun v => ?_
  by_cases hv : v ∈ W.R p
  · rw [ind_of_mem hv, one_mul]
    rcases R_cases hp hv with ⟨h, _⟩ | ⟨_, h, _⟩
    · rw [h]; norm_num
    · rw [h]
  · rw [ind_of_notMem hv, zero_mul]

theorem S_lt (h : W.Dense) (he : W.mass W.D ≤ 1 / 250) (hp : W.IsPent p)
    (hS : ∑ i, W.D (p i) ≤ 79 / 500)
    (hmin : ∀ p', W.IsPent p' → ∑ i, W.D (p i) ≤ ∑ i, W.D (p' i)) :
    ∑ i, W.D (p i) < 113 / 5000 := by
  have h1 := mass_D_ge h hp hmin (p 0)
  have h2 : 0 ≤ ∑ j, W.a p (p 0) j *
      max 0 (W.a p (p 0) (j + 1) + W.a p (p 0) (j + 4) - W.mass (ind (W.R p))) :=
    sum_nonneg fun j _ => mul_nonneg (W.nb_nonneg (ind_nonneg _) _) (le_max_left _ _)
  have h3 : 0 ≤ W.mass (fun u => ind (W.R p) u * W.D u) :=
    W.mass_nonneg fun u => mul_nonneg (ind_nonneg _ _) (W.D_pos h u).le
  have h4 := r_le_S hp
  have h5 : 0 ≤ ∑ i, W.D (p i) := sum_nonneg fun i _ => (W.D_pos h (p i)).le
  by_contra hc
  push Not at hc
  -- `(1/5 - S) S ≤ (1/5 - r) S ≤ 1/250`, against the concavity of `t (1/5 - t)`
  have h6 := mul_le_mul_of_nonneg_right h4 h5
  nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hS)]

end WG

end Erdos128

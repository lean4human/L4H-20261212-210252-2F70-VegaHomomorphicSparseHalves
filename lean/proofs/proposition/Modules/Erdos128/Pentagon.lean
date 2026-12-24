import Erdos128.Bisection

/-!
# Step 2: a five-cycle of small total deficit
-/

namespace Erdos128

open Finset
open scoped Classical

namespace WG

variable {V : Type*} [Fintype V] (W : WG V)

/-! ### An edge of small deficit -/

/-- Jensen's inequality for the square. -/
theorem pentagon_sq_mass_le (f : V → ℝ) : W.mass f ^ 2 ≤ W.mass (fun v => f v ^ 2) := by
  have h : 0 ≤ W.mass (fun v => (f v - W.mass f) ^ 2) := W.mass_nonneg fun v => sq_nonneg _
  have e : (fun v => (f v - W.mass f) ^ 2) =
      fun v => (f v ^ 2 - 2 * W.mass f * f v) + W.mass f ^ 2 := funext fun v => by ring
  rw [e, mass_add, mass_sub, mass_smul, mass_const] at h
  linarith

/-- The sum of `D v + D u - 2 ∫ D` over the ordered adjacent pairs. -/
theorem pentagon_sum_edges :
    ∑ v, ∑ u, (if W.G.Adj v u then W.μ v * W.μ u * (W.D v + W.D u - 2 * W.mass W.D) else 0) =
      2 * W.mass (fun v => W.D v * W.d v) -
        2 * W.mass W.D * W.Q (fun _ => 1) (fun _ => 1) := by
  have h1 : W.mass (fun v => W.D v * W.d v) = W.Q W.D (fun _ => 1) := (W.Q_one_right _).symm
  have h2 : W.mass (fun v => W.D v * W.d v) = W.Q (fun _ => 1) W.D := (W.Q_one_left _).symm
  have h3 : 2 * W.mass (fun v => W.D v * W.d v) =
      W.Q W.D (fun _ => 1) + W.Q (fun _ => 1) W.D := by rw [← h1, ← h2]; ring
  rw [h3, Q_eq_sum, Q_eq_sum, Q_eq_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun u _ => by split_ifs <;> ring

/-- Averaging over the edges. -/
theorem exists_edge (_h : W.Dense) (he : W.mass W.D ≤ 1 / 250) :
    ∃ x y, W.G.Adj x y ∧ W.D x + W.D y ≤ 2 * W.mass W.D := by
  by_contra hc
  push Not at hc
  have hQ : W.Q (fun _ => 1) (fun _ => 1) = 2 / 5 - W.mass W.D := by linarith [W.mass_D]
  have hD : W.mass (fun v => W.D v * W.d v) =
      2 / 5 * W.mass W.D - W.mass (fun v => W.D v ^ 2) := by
    rw [← mass_smul, ← mass_sub]
    exact congrArg W.mass (funext fun v => by simp only [D]; ring)
  have hpos : ∀ v u, 0 ≤
      (if W.G.Adj v u then W.μ v * W.μ u * (W.D v + W.D u - 2 * W.mass W.D) else 0) := by
    intro v u
    split_ifs with hvu
    · exact mul_nonneg (mul_nonneg (W.μ_nonneg v) (W.μ_nonneg u)) (by linarith [hc v u hvu])
    · exact le_rfl
  have hle : ∑ v, ∑ u,
      (if W.G.Adj v u then W.μ v * W.μ u * (W.D v + W.D u - 2 * W.mass W.D) else 0) ≤ 0 := by
    rw [W.pentagon_sum_edges, hD, hQ]
    nlinarith [W.pentagon_sq_mass_le W.D]
  -- all the terms are nonnegative, so they vanish, and no edge has positive weight
  have hz := (sum_eq_zero_iff_of_nonneg fun v _ => sum_nonneg fun u _ => hpos v u).1
    (le_antisymm hle (sum_nonneg fun v _ => sum_nonneg fun u _ => hpos v u))
  have hQ0 : W.Q (fun _ => 1) (fun _ => 1) = 0 := by
    rw [Q_eq_sum]
    refine sum_eq_zero fun v hv => sum_eq_zero fun u hu => ?_
    have h0 := (sum_eq_zero_iff_of_nonneg fun u _ => hpos v u).1 (hz v hv) u hu
    split_ifs at h0 ⊢ with hvu
    · have h1 := (mul_eq_zero.1 h0).resolve_right (by linarith [hc v u hvu])
      linarith
    · rfl
  linarith

/-- A closed walk of length five. -/
def IsPent (p : Fin 5 → V) : Prop := ∀ i, W.G.Adj (p i) (p (i + 1))

/-! ### The half `N x + c g` -/

/-- Neighbourhoods are independent. -/
theorem pentagon_Q_N (x : V) : W.Q (ind (W.N x)) (ind (W.N x)) = 0 := by
  refine W.Q_eq_zero fun u v huv => ?_
  by_cases hu : W.G.Adj x u
  · exact Or.inr (ind_of_notMem fun hv => W.tri x u v hu huv (W.mem_N.1 hv))
  · exact Or.inl (ind_of_notMem fun hu' => hu (W.mem_N.1 hu'))

/-- If `g` vanishes on `N x` and has mass at least `1/2 - d x`, then `N x + c g` is a half for some
`c ∈ (0, 1]`. -/
theorem pentagon_half (h : W.Dense) {x : V} {g : V → ℝ} (hg0 : ∀ v, 0 ≤ g v)
    (hg1 : ∀ v, g v ≤ 1) (hgx : ∀ v, W.G.Adj x v → g v = 0)
    (hm : 1 / 2 - W.d x ≤ W.mass g) :
    ∃ c, 0 < c ∧ c ≤ 1 ∧ c * W.mass g = 1 / 2 - W.d x ∧
      1 / 25 < 2 * (c * W.Q (ind (W.N x)) g) + c ^ 2 * W.Q g g := by
  have hk : 0 < 1 / 2 - W.d x := by linarith [W.d_lt h x]
  have hmpos : 0 < W.mass g := hk.trans_le hm
  obtain ⟨c, hc⟩ : ∃ c, c = (1 / 2 - W.d x) / W.mass g := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ div_pos hk hmpos
  have hc1 : c ≤ 1 := hc ▸ (div_le_one hmpos).2 hm
  have hcm : c * W.mass g = 1 / 2 - W.d x := hc ▸ div_mul_cancel₀ _ hmpos.ne'
  refine ⟨c, hc0, hc1, hcm, ?_⟩
  have key := h (fun v => ind (W.N x) v + c * g v)
    (fun v => add_nonneg (ind_nonneg _ v) (mul_nonneg hc0.le (hg0 v)))
    (fun v => by
      by_cases hv : W.G.Adj x v
      · rw [hgx v hv]; linarith [ind_le_one (W.N x) v]
      · rw [ind_of_notMem fun hv' => hv (W.mem_N.1 hv')]
        linarith [mul_le_of_le_one_left (hg0 v) hc1, hg1 v])
    (by rw [mass_add, mass_smul, hcm, ← d_eq_mass]; ring)
  have e : W.Q (fun v => ind (W.N x) v + c * g v) (fun v => ind (W.N x) v + c * g v) =
      2 * (c * W.Q (ind (W.N x)) g) + c ^ 2 * W.Q g g := by
    simp only [Q_add_left, Q_add_right, Q_smul_left, Q_smul_right, pentagon_Q_N,
      W.Q_comm g (ind (W.N x))]
    ring
  rwa [e] at key

/-- The edges between `N x = P ∪ P'` and `A + B/2`, when there are none between `P'` and `A`. -/
theorem pentagon_cross {x : V} {A B P P' : Finset V} {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hD : ∀ v, 0 < W.D v) (hP : ∀ v, ind (W.N x) v = ind P v + ind P' v)
    (hA : ∀ v ∈ P', ∀ z ∈ A, ¬ W.G.Adj v z) :
    c * W.Q (ind (W.N x)) (fun v => ind A v + 1 / 2 * ind B v) ≤
      W.mass (ind P) * (c * W.mass (fun v => ind A v + 1 / 2 * ind B v)) +
        1 / 5 * W.mass (ind B) := by
  have hg0 : ∀ v, 0 ≤ ind A v + 1 / 2 * ind B v := fun v =>
    add_nonneg (ind_nonneg _ v) (mul_nonneg (by norm_num) (ind_nonneg _ v))
  have hN : ind (W.N x) = fun v => ind P v + ind P' v := funext hP
  have h1 : W.Q (ind P) (fun v => ind A v + 1 / 2 * ind B v) ≤
      W.mass (ind P) * W.mass (fun v => ind A v + 1 / 2 * ind B v) :=
    W.Q_le_mul (ind_nonneg P) hg0
  have h2 : W.Q (ind P') (ind A) = 0 := W.Q_eq_zero fun u v huv => by
    by_cases hu : u ∈ P'
    · exact Or.inr (ind_of_notMem fun hv => hA u hu v hv huv)
    · exact Or.inl (ind_of_notMem hu)
  have h3 : W.Q (ind P') (ind B) ≤ 2 / 5 * W.mass (ind B) := by
    have h4 : W.Q (ind P') (ind B) ≤ W.Q (fun _ => 1) (ind B) :=
      W.Q_mono (ind_nonneg _) (ind_nonneg _) (ind_le_one _) fun _ => le_rfl
    rw [Q_one_left] at h4
    refine h4.trans ?_
    rw [← mass_smul]
    refine W.mass_mono fun v => ?_
    have := hD v
    rw [D] at this
    nlinarith [ind_nonneg B v]
  have h5 : W.Q (ind P') (fun v => ind A v + 1 / 2 * ind B v) ≤ 1 / 5 * W.mass (ind B) := by
    rw [Q_add_right, Q_smul_right, h2]; linarith
  have h6 : c * W.Q (ind P') (fun v => ind A v + 1 / 2 * ind B v) ≤ 1 / 5 * W.mass (ind B) :=
    (mul_le_of_le_one_left (W.Q_nonneg (ind_nonneg _) hg0) hc1).trans h5
  rw [hN, Q_add_left, mul_add]
  have h7 := mul_le_mul_of_nonneg_left h1 hc0.le
  linarith

omit [Fintype V] in
/-- Splitting an indicator function by a predicate. -/
theorem pentagon_ind_filter (A : Finset V) (P : V → Prop) [DecidablePred P] (v : V) :
    ind A v = ind (A.filter P) v + ind (A.filter fun v => ¬ P v) v := by
  by_cases h1 : v ∈ A <;> by_cases h2 : P v <;> simp [ind, h1, h2]

/-- The asymmetric step.  Let `A` and `B` be sets of vertices outside `N x ∪ N y`.  Suppose that the
vertices of `A` have deficit at most `1/20` and no neighbours of deficit at most `1/20` in `N x`,
and that the vertices of `B` have deficit greater than `1/20`.  Then `A + B/2` does not complete
`N x` to a half. -/
theorem pentagon_side (h : W.Dense) (he : W.mass W.D ≤ 1 / 250) {x y : V} (hxy : W.G.Adj x y)
    (hη : W.D x + W.D y ≤ 2 * W.mass W.D) {A B : Finset V}
    (hAZ : ∀ z ∈ A, z ∈ W.Z x y) (hBZ : ∀ z ∈ B, z ∈ W.Z x y)
    (hA : ∀ z ∈ A, W.D z ≤ 1 / 20) (hB : ∀ z ∈ B, 1 / 20 < W.D z)
    (hAx : ∀ z ∈ A, ∀ v, W.G.Adj x v → W.D v ≤ 1 / 20 → ¬ W.G.Adj v z) :
    W.mass (ind A) + 1 / 2 * W.mass (ind B) < 1 / 2 - W.d x := by
  by_contra hc
  push Not at hc
  have hD := W.D_pos h
  have hg0 : ∀ v, 0 ≤ ind A v + 1 / 2 * ind B v := fun v =>
    add_nonneg (ind_nonneg _ v) (mul_nonneg (by norm_num) (ind_nonneg _ v))
  -- the function `A + B/2` is supported on `Z`
  have hgZ : ∀ v, ind A v + 1 / 2 * ind B v ≤ ind (W.Z x y) v := by
    intro v
    by_cases hvA : v ∈ A
    · have hvB : v ∉ B := fun hvB => absurd (hA v hvA) (not_le.2 (hB v hvB))
      rw [ind_of_mem hvA, ind_of_notMem hvB, ind_of_mem (hAZ v hvA)]; norm_num
    · by_cases hvB : v ∈ B
      · rw [ind_of_notMem hvA, ind_of_mem hvB, ind_of_mem (hBZ v hvB)]; norm_num
      · rw [ind_of_notMem hvA, ind_of_notMem hvB]; simpa using ind_nonneg (W.Z x y) v
  have hZx : ∀ v, W.G.Adj x v → v ∉ W.Z x y := fun v hv hvZ => (mem_filter.1 hvZ).2.1 hv
  have hgx : ∀ v, W.G.Adj x v → ind A v + 1 / 2 * ind B v = 0 := fun v hv =>
    le_antisymm ((hgZ v).trans (ind_of_notMem (hZx v hv)).le) (hg0 v)
  obtain ⟨c, hc0, hc1, hcm, hlt⟩ := W.pentagon_half h hg0
    (fun v => (hgZ v).trans (ind_le_one _ v)) hgx (by rw [mass_add, mass_smul]; exact hc)
  -- the edges between `N x` and `A + B/2`
  have hcross := W.pentagon_cross (A := A) (B := B) hc0 hc1 hD
    (pentagon_ind_filter (W.N x) fun v => 1 / 20 < W.D v) (fun v hv z hz =>
      hAx z hz v (W.mem_N.1 (mem_filter.1 hv).1) (not_lt.1 (mem_filter.1 hv).2))
  rw [hcm] at hcross
  -- the vertices of large deficit have small mass
  have hbad : W.mass (ind ((W.N x).filter fun v => 1 / 20 < W.D v)) + W.mass (ind B) ≤
      20 * W.mass W.D := by
    rw [← mass_add, ← mass_smul]
    refine W.mass_mono fun v => ?_
    have hDv := hD v
    by_cases hvB : v ∈ B
    · have hvP : v ∉ (W.N x).filter fun v => 1 / 20 < W.D v := fun hvP =>
        hZx v (W.mem_N.1 (mem_filter.1 hvP).1) (hBZ v hvB)
      rw [ind_of_mem hvB, ind_of_notMem hvP]; linarith [hB v hvB]
    · by_cases hvP : v ∈ (W.N x).filter fun v => 1 / 20 < W.D v
      · rw [ind_of_notMem hvB, ind_of_mem hvP]; linarith [(mem_filter.1 hvP).2]
      · rw [ind_of_notMem hvB, ind_of_notMem hvP]; linarith
  -- the edges inside `Z`
  have hZZ : W.Q (fun v => ind A v + 1 / 2 * ind B v) (fun v => ind A v + 1 / 2 * ind B v) ≤
      W.Q (ind (W.Z x y)) (ind (W.Z x y)) := W.Q_mono hg0 hg0 hgZ hgZ
  have hZD : 0 ≤ W.mass (fun v => ind (W.Z x y) v * W.D v) :=
    W.mass_nonneg fun v => mul_nonneg (ind_nonneg _ v) (hD v).le
  have hedge := W.edge_ineq h hxy
  have hc2 : c ^ 2 * W.Q (fun v => ind A v + 1 / 2 * ind B v)
      (fun v => ind A v + 1 / 2 * ind B v) ≤
      W.Q (fun v => ind A v + 1 / 2 * ind B v) (fun v => ind A v + 1 / 2 * ind B v) :=
    mul_le_of_le_one_left (W.Q_nonneg hg0 hg0) (pow_le_one₀ hc0.le hc1)
  have hk : 1 / 2 - W.d x ≤ 1 / 5 := by
    have h1 : W.D x = 2 / 5 - W.d x := rfl
    linarith [hD y]
  have h2 := mul_le_mul_of_nonneg_left hk
    (W.mass_nonneg (ind_nonneg ((W.N x).filter fun v => 1 / 20 < W.D v)))
  linarith

/-! ### The five-cycle -/

/-- For an edge `x y` of small deficit there is a vertex of small deficit outside `N x ∪ N y` with
neighbours of small deficit in `N x` and in `N y`. -/
theorem pentagon_exists_top (h : W.Dense) (he : W.mass W.D ≤ 1 / 250) {x y : V}
    (hxy : W.G.Adj x y) (hη : W.D x + W.D y ≤ 2 * W.mass W.D) :
    ∃ z v w, W.D z ≤ 1 / 20 ∧ (W.G.Adj x v ∧ W.D v ≤ 1 / 20 ∧ W.G.Adj v z) ∧
      (W.G.Adj y w ∧ W.D w ≤ 1 / 20 ∧ W.G.Adj w z) := by
  by_contra hc
  push Not at hc
  obtain ⟨A, hA⟩ : ∃ A : Finset V, ∀ z, z ∈ A ↔ z ∈ W.Z x y ∧ W.D z ≤ 1 / 20 ∧
      ∀ v, W.G.Adj x v → W.D v ≤ 1 / 20 → ¬ W.G.Adj v z :=
    ⟨univ.filter _, fun z => mem_filter_univ z⟩
  obtain ⟨A', hA'⟩ : ∃ A' : Finset V, ∀ z, z ∈ A' ↔ z ∈ W.Z x y ∧ W.D z ≤ 1 / 20 ∧
      ∀ v, W.G.Adj y v → W.D v ≤ 1 / 20 → ¬ W.G.Adj v z :=
    ⟨univ.filter _, fun z => mem_filter_univ z⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset V, ∀ z, z ∈ B ↔ z ∈ W.Z x y ∧ 1 / 20 < W.D z :=
    ⟨univ.filter _, fun z => mem_filter_univ z⟩
  have hsymm : ∀ z, z ∈ W.Z x y → z ∈ W.Z y x := fun z hz =>
    mem_filter.2 ⟨mem_univ z, (mem_filter.1 hz).2.symm⟩
  have h1 := W.pentagon_side h he hxy hη (A := A) (B := B)
    (fun z hz => ((hA z).1 hz).1) (fun z hz => ((hB z).1 hz).1)
    (fun z hz => ((hA z).1 hz).2.1) (fun z hz => ((hB z).1 hz).2) (fun z hz => ((hA z).1 hz).2.2)
  have h2 := W.pentagon_side h he hxy.symm (by linarith) (A := A') (B := B)
    (fun z hz => hsymm z ((hA' z).1 hz).1) (fun z hz => hsymm z ((hB z).1 hz).1)
    (fun z hz => ((hA' z).1 hz).2.1) (fun z hz => ((hB z).1 hz).2)
    (fun z hz => ((hA' z).1 hz).2.2)
  -- the sets `A`, `A'` and `B` cover `Z`
  have h3 : W.mass (ind (W.Z x y)) ≤ W.mass (ind A) + W.mass (ind A') + W.mass (ind B) := by
    rw [← mass_add, ← mass_add]
    refine W.mass_mono fun z => ?_
    have n1 := ind_nonneg A z
    have n2 := ind_nonneg A' z
    have n3 := ind_nonneg B z
    by_cases hz : z ∈ W.Z x y
    · rw [ind_of_mem hz]
      by_cases hzD : 1 / 20 < W.D z
      · linarith [ind_of_mem ((hB z).2 ⟨hz, hzD⟩)]
      · rw [not_lt] at hzD
        by_cases hzx : ∀ v, W.G.Adj x v → W.D v ≤ 1 / 20 → ¬ W.G.Adj v z
        · linarith [ind_of_mem ((hA z).2 ⟨hz, hzD, hzx⟩)]
        · push Not at hzx
          obtain ⟨v, hv⟩ := hzx
          linarith [ind_of_mem ((hA' z).2 ⟨hz, hzD, fun w hw hwD => hc z v w hzD hv hw hwD⟩)]
    · rw [ind_of_notMem hz]; linarith
  have h4 := W.mass_Z hxy
  have h5 : W.D x = 2 / 5 - W.d x := rfl
  have h6 : W.D y = 2 / 5 - W.d y := rfl
  linarith

/-- A five-cycle of small total deficit. -/
theorem exists_pentagon (h : W.Dense) (he : W.mass W.D ≤ 1 / 250) :
    ∃ p, W.IsPent p ∧ ∑ i, W.D (p i) ≤ 79 / 500 := by
  obtain ⟨x, y, hxy, hη⟩ := W.exists_edge h he
  obtain ⟨z, v, w, hz, ⟨hxv, hv, hvz⟩, hyw, hw, hwz⟩ := W.pentagon_exists_top h he hxy hη
  refine ⟨![x, v, z, w, y], fun i => ?_, ?_⟩
  · fin_cases i
    · exact hxv
    · exact hvz
    · exact hwz.symm
    · exact hyw.symm
    · exact hxy.symm
  · rw [Fin.sum_univ_five]
    change W.D x + W.D v + W.D z + W.D w + W.D y ≤ 79 / 500
    linarith

/-- A five-cycle of minimum total deficit. -/
theorem exists_min_pentagon (h : W.Dense) (he : W.mass W.D ≤ 1 / 250) :
    ∃ p, W.IsPent p ∧ ∑ i, W.D (p i) ≤ 79 / 500 ∧
      ∀ p', W.IsPent p' → ∑ i, W.D (p i) ≤ ∑ i, W.D (p' i) := by
  obtain ⟨p₀, hp₀, hS⟩ := W.exists_pentagon h he
  obtain ⟨p, hp, hmin⟩ := (univ.filter fun p : Fin 5 → V => W.IsPent p).exists_min_image
    (fun p => ∑ i, W.D (p i)) ⟨p₀, mem_filter.2 ⟨mem_univ _, hp₀⟩⟩
  exact ⟨p, (mem_filter.1 hp).2, (hmin p₀ (mem_filter.2 ⟨mem_univ _, hp₀⟩)).trans hS,
    fun p' hp' => hmin p' (mem_filter.2 ⟨mem_univ _, hp'⟩)⟩

end WG

end Erdos128

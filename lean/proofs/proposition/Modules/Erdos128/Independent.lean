import Erdos128.Basic

/-!
# Step 0: independent sets have mass less than `2/5`

If some independent set has mass at least `2/5`, there is a fractional half spanning at most `1/50`.
The argument follows the short elementary proof published by Fabio Italiano (`tanoy2k`,
repository `erdos-128-partial-bounds`, Apache-2.0); the statement goes back to Razborov.

Let `I` be an independent set of maximum mass `a`, suppose that `2/5 ≤ a < 1/2`, and put
`r = 1/2 - a` and `δ y = a/2 - nb (ind I) y`.  By `indep_reduction` it is enough to find a function
`g` with values in `[0,1]`, supported outside `I`, with `mass g = r` and `Q g g ≤ 2 ∫ g δ`.
Such a function exists by `indep_exists_g`, which distinguishes the three cases of the paper:
`indep_case_large`, `indep_case_star` and `indep_case_spread`.
-/

namespace Erdos128

open Finset
open scoped Classical

private theorem indep_smul_ind_le_one {V : Type*} {c : ℝ} (hc : c ≤ 1) (A : Finset V) (v : V) :
    c * ind A v ≤ 1 := by
  unfold ind; split_ifs <;> linarith

private theorem indep_ind_inter {V : Type*} (A B : Finset V) (v : V) :
    ind (A ∩ B) v = ind B v * ind A v := by
  by_cases h1 : v ∈ A <;> by_cases h2 : v ∈ B <;> simp [ind, h1, h2]

namespace WG

variable {V : Type*} [Fintype V] (W : WG V)

/-! ### Independent sets and the reduction to a cheap function outside `I` -/

/-- An independent set spans no edges. -/
private theorem indep_Q_self {I : Finset V} (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ W.G.Adj u v) :
    W.Q (ind I) (ind I) = 0 := by
  refine W.Q_eq_zero fun u v huv => ?_
  by_cases hu : u ∈ I
  · by_cases hv : v ∈ I
    · exact absurd huv (hI u hu v hv)
    · exact Or.inr (ind_of_notMem hv)
  · exact Or.inl (ind_of_notMem hu)

/-- The part of a set inside a neighbourhood is independent. -/
private theorem indep_star (M : Finset V) (i : V) :
    ∀ u ∈ M ∩ W.N i, ∀ v ∈ M ∩ W.N i, ¬ W.G.Adj u v := fun u hu v hv huv =>
  W.tri i u v (W.mem_N.1 (mem_inter.1 hu).2) huv (W.mem_N.1 (mem_inter.1 hv).2)

/-- Under `Dense` every independent set has mass less than `1/2`. -/
private theorem indep_lt_half (h : W.Dense) (I : Finset V)
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ W.G.Adj u v) : W.mass (ind I) < 1 / 2 := by
  by_contra hc
  push Not at hc
  have ha : 0 < W.mass (ind I) := by linarith
  have hc0 : 0 ≤ 1 / 2 / W.mass (ind I) := by positivity
  have hc1 : 1 / 2 / W.mass (ind I) ≤ 1 := (div_le_one ha).2 hc
  have hf := h (fun v => 1 / 2 / W.mass (ind I) * ind I v)
    (fun v => mul_nonneg hc0 (ind_nonneg I v)) (indep_smul_ind_le_one hc1 I)
    (by rw [mass_smul]; field_simp)
  rw [Q_smul_left, Q_smul_right, W.indep_Q_self hI] at hf
  norm_num at hf

/-- The reduction: it is enough to find a cheap function `g` outside `I`. -/
private theorem indep_reduction (h : W.Dense) (I : Finset V)
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ W.G.Adj u v)
    (ha : 2 / 5 ≤ W.mass (ind I)) (g : V → ℝ)
    (hg0 : ∀ v, 0 ≤ g v) (hg1 : ∀ v, g v ≤ 1) (hgI : ∀ v ∈ I, g v = 0)
    (hgm : W.mass g = 1 / 2 - W.mass (ind I))
    (hgQ : W.Q g g ≤ 2 * W.mass (fun v => g v * (W.mass (ind I) / 2 - W.nb (ind I) v))) :
    False := by
  have hf := h (fun v => ind I v + g v) (fun v => add_nonneg (ind_nonneg I v) (hg0 v))
    (fun v => by
      by_cases hv : v ∈ I
      · simp [ind_of_mem hv, hgI v hv]
      · simpa [ind_of_notMem hv] using hg1 v)
    (by rw [mass_add, hgm]; ring)
  have h1 : W.mass (fun v => g v * (W.mass (ind I) / 2 - W.nb (ind I) v)) =
      W.mass (ind I) / 2 * W.mass g - W.Q g (ind I) := by
    rw [Q_eq_mass, ← mass_smul, ← mass_sub]
    congr 1; funext v; ring
  simp only [Q_add_left, Q_add_right, W.indep_Q_self hI] at hf
  rw [W.Q_comm (ind I) g] at hf
  rw [h1, hgm] at hgQ
  nlinarith [sq_nonneg (W.mass (ind I) - 2 / 5)]

/-! ### The vertices with large `δ` -/

/-- First case: the vertices with `r ≤ δ` have mass at least `r`. -/
theorem indep_case_large (L : Finset V) (δ : V → ℝ) {r : ℝ} (hr : 0 < r)
    (hL : ∀ y ∈ L, r ≤ δ y) (hl : r ≤ W.mass (ind L)) :
    ∃ g : V → ℝ, (∀ v, 0 ≤ g v) ∧ (∀ v, g v ≤ 1) ∧ (∀ v, v ∉ L → g v = 0) ∧ W.mass g = r ∧
      W.Q g g ≤ 2 * W.mass (fun v => g v * δ v) := by
  have hl0 : 0 < W.mass (ind L) := hr.trans_le hl
  have hc0 : 0 ≤ r / W.mass (ind L) := (div_pos hr hl0).le
  have hc1 : r / W.mass (ind L) ≤ 1 := (div_le_one hl0).2 hl
  have hg0 : ∀ v, 0 ≤ r / W.mass (ind L) * ind L v := fun v => mul_nonneg hc0 (ind_nonneg L v)
  have hgm : W.mass (fun v => r / W.mass (ind L) * ind L v) = r := by
    rw [mass_smul]; field_simp
  refine ⟨fun v => r / W.mass (ind L) * ind L v, hg0, indep_smul_ind_le_one hc1 L,
    fun v hv => by simp [ind_of_notMem hv], hgm, ?_⟩
  have h1 := W.Q_le_mul hg0 hg0
  rw [hgm] at h1
  have h2 : W.mass (fun v => r * (r / W.mass (ind L) * ind L v)) ≤
      W.mass (fun v => r / W.mass (ind L) * ind L v * δ v) := by
    refine W.mass_mono fun v => ?_
    by_cases hv : v ∈ L
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hL v hv) (hg0 v)
    · simp [ind_of_notMem hv]
  rw [mass_smul, hgm] at h2
  nlinarith

/-- The vertices with `r ≤ δ` pay for all the edges that meet them. -/
theorem indep_add_large (L : Finset V) (δ h : V → ℝ) {r : ℝ}
    (hL : ∀ y ∈ L, r ≤ δ y) (h0 : ∀ v, 0 ≤ h v) (hm : W.mass (ind L) + W.mass h = r)
    (hQ : W.Q h h ≤ 2 * W.mass (fun v => h v * δ v)) :
    W.Q (fun v => ind L v + h v) (fun v => ind L v + h v) ≤
      2 * W.mass (fun v => (ind L v + h v) * δ v) := by
  have h1 : W.Q (ind L) (fun v => ind L v + h v) ≤ W.mass (ind L) * r := by
    have := W.Q_le_mul (f := ind L) (g := fun v => ind L v + h v) (ind_nonneg L)
      (fun v => add_nonneg (ind_nonneg L v) (h0 v))
    rwa [mass_add, hm] at this
  have h2 : r * W.mass (ind L) ≤ W.mass (fun v => ind L v * δ v) := by
    rw [← mass_smul]
    refine W.mass_mono fun v => ?_
    by_cases hv : v ∈ L
    · simpa [ind_of_mem hv] using hL v hv
    · simp [ind_of_notMem hv]
  have h3 : W.mass (fun v => (ind L v + h v) * δ v) =
      W.mass (fun v => ind L v * δ v) + W.mass (fun v => h v * δ v) := by
    rw [← mass_add]; congr 1; funext v; ring
  have h4 := W.Q_nonneg (ind_nonneg L) (ind_nonneg L)
  rw [h3]
  simp only [Q_add_left, Q_add_right] at h1 ⊢
  rw [W.Q_comm h (ind L)]
  nlinarith

/-! ### The vertices with small `δ` -/

/-- Second case: the part of `M` in some neighbourhood has mass at least `q`. -/
private theorem indep_case_star (M : Finset V) (δ : V → ℝ) {q : ℝ} (hq : 0 < q)
    (hδ : ∀ y ∈ M, 0 ≤ δ y) (i : V) (hi : q ≤ W.mass (ind (M ∩ W.N i))) :
    ∃ h : V → ℝ, (∀ v, 0 ≤ h v) ∧ (∀ v, h v ≤ 1) ∧ (∀ v, v ∉ M → h v = 0) ∧ W.mass h = q ∧
      W.Q h h ≤ 2 * W.mass (fun v => h v * δ v) := by
  have hz0 : 0 < W.mass (ind (M ∩ W.N i)) := hq.trans_le hi
  have hc0 : 0 ≤ q / W.mass (ind (M ∩ W.N i)) := (div_pos hq hz0).le
  have hc1 : q / W.mass (ind (M ∩ W.N i)) ≤ 1 := (div_le_one hz0).2 hi
  have hM : ∀ v, v ∉ M → ind (M ∩ W.N i) v = 0 := fun v hv =>
    ind_of_notMem fun h => hv (mem_inter.1 h).1
  refine ⟨fun v => q / W.mass (ind (M ∩ W.N i)) * ind (M ∩ W.N i) v,
    fun v => mul_nonneg hc0 (ind_nonneg _ v), indep_smul_ind_le_one hc1 _,
    fun v hv => by simp [hM v hv], by rw [mass_smul]; field_simp, ?_⟩
  rw [Q_smul_left, Q_smul_right, W.indep_Q_self (W.indep_star M i)]
  have : 0 ≤ W.mass (fun v => q / W.mass (ind (M ∩ W.N i)) * ind (M ∩ W.N i) v * δ v) := by
    refine W.mass_nonneg fun v => ?_
    by_cases hv : v ∈ M
    · exact mul_nonneg (mul_nonneg hc0 (ind_nonneg _ v)) (hδ v hv)
    · simp [hM v hv]
  linarith

/-- Third case: the part of `M` in some neighbourhood has mass less than `q`, but it carries enough
of `δ`. -/
private theorem indep_case_spread (M : Finset V) (δ : V → ℝ) {q : ℝ}
    (hδ : ∀ y ∈ M, 0 ≤ δ y) (hM : 2 * q ≤ W.mass (ind M)) (i : V)
    (hi : W.mass (ind (M ∩ W.N i)) < q)
    (hi' : q * (q - W.mass (ind (M ∩ W.N i))) ≤ W.mass (fun v => ind (M ∩ W.N i) v * δ v)) :
    ∃ h : V → ℝ, (∀ v, 0 ≤ h v) ∧ (∀ v, h v ≤ 1) ∧ (∀ v, v ∉ M → h v = 0) ∧ W.mass h = q ∧
      W.Q h h ≤ 2 * W.mass (fun v => h v * δ v) := by
  have hstar := W.indep_star M i
  have hsub : ∀ v, v ∉ M → ind (M ∩ W.N i) v = 0 := fun v hv =>
    ind_of_notMem fun h => hv (mem_inter.1 h).1
  generalize M ∩ W.N i = Z at hi hi' hstar hsub
  have hz0 : 0 ≤ W.mass (ind Z) := W.mass_nonneg (ind_nonneg Z)
  have hR : W.mass (fun v => ind M v - ind Z v) = W.mass (ind M) - W.mass (ind Z) :=
    W.mass_sub _ _
  have hR0 : ∀ v, 0 ≤ ind M v - ind Z v := fun v => by
    by_cases hv : v ∈ M
    · rw [ind_of_mem hv]; linarith [ind_le_one Z v]
    · rw [ind_of_notMem hv, hsub v hv]; linarith
  have hpos : 0 < W.mass (ind M) - W.mass (ind Z) := by linarith
  obtain ⟨c, hc⟩ : ∃ c, c = (q - W.mass (ind Z)) / (W.mass (ind M) - W.mass (ind Z)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; exact div_nonneg (by linarith) hpos.le
  have hc1 : c ≤ 1 := by rw [hc]; exact (div_le_one hpos).2 (by linarith)
  have hk0 : ∀ v, 0 ≤ c * (ind M v - ind Z v) := fun v => mul_nonneg hc0 (hR0 v)
  have hkm : W.mass (fun v => c * (ind M v - ind Z v)) = q - W.mass (ind Z) := by
    rw [mass_smul, hR, hc]; field_simp
  refine ⟨fun v => ind Z v + c * (ind M v - ind Z v),
    fun v => add_nonneg (ind_nonneg Z v) (hk0 v), fun v => ?_, fun v hv => ?_, ?_, ?_⟩
  · nlinarith [ind_le_one M v, hR0 v, ind_le_one Z v]
  · simp [ind_of_notMem hv, hsub v hv]
  · rw [mass_add, hkm]; ring
  · have h1 := W.Q_le_mul (ind_nonneg Z) hk0
    have h2 := W.Q_le_mul hk0 hk0
    rw [hkm] at h1 h2
    have h3 : W.mass (fun v => ind Z v * δ v) ≤
        W.mass (fun v => (ind Z v + c * (ind M v - ind Z v)) * δ v) := by
      refine W.mass_mono fun v => ?_
      by_cases hv : v ∈ M
      · exact mul_le_mul_of_nonneg_right (by linarith [hk0 v]) (hδ v hv)
      · simp [ind_of_notMem hv, hsub v hv]
    have h4 : W.Q (fun v => ind Z v + c * (ind M v - ind Z v))
        (fun v => ind Z v + c * (ind M v - ind Z v)) =
        2 * W.Q (ind Z) (fun v => c * (ind M v - ind Z v)) +
          W.Q (fun v => c * (ind M v - ind Z v)) (fun v => c * (ind M v - ind Z v)) := by
      rw [W.Q_add_left (ind Z) (fun v => c * (ind M v - ind Z v)),
        W.Q_add_right (ind Z) (ind Z), W.Q_add_right (fun v => c * (ind M v - ind Z v)) (ind Z),
        W.indep_Q_self hstar, W.Q_comm (fun v => c * (ind M v - ind Z v)) (ind Z)]
      ring
    rw [h4]
    nlinarith [mul_nonneg (sub_nonneg.2 hi.le) (sub_nonneg.2 hi.le)]

/-- Weighted averaging: if the integral of `w F` is nonnegative, so is `F` somewhere. -/
private theorem indep_exists_nonneg {w F : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hw0 : 0 < W.mass w)
    (hF : 0 ≤ W.mass (fun v => w v * F v)) : ∃ v, 0 ≤ F v := by
  by_contra hc
  push Not at hc
  obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero (hw0.ne' : ∑ v, W.μ v * w v ≠ 0)
  have h1 : ∀ v, 0 ≤ W.μ v * w v := fun v => mul_nonneg (W.μ_nonneg v) (hw v)
  have : W.mass (fun v => w v * F v) < 0 := by
    refine sum_neg' (fun u _ => ?_) ⟨v, mem_univ v, ?_⟩
    · rw [← mul_assoc]; exact mul_nonpos_of_nonneg_of_nonpos (h1 u) (hc u).le
    · rw [← mul_assoc]; exact mul_neg_of_pos_of_neg (lt_of_le_of_ne (h1 v) (Ne.symm hv)) (hc v)
  linarith

/-- Averaging over the independent set `I`: some neighbourhood carries enough of `δ`. -/
private theorem indep_average (I M : Finset V) (δ : V → ℝ) {q : ℝ} (hq : 0 < q)
    (ha : 0 < W.mass (ind I))
    (hδ : ∀ y ∈ M, 0 ≤ δ y) (hδq : ∀ y ∈ M, δ y + q ≤ W.mass (ind I) / 2)
    (hδb : ∀ y ∈ M, W.nb (ind I) y = W.mass (ind I) / 2 - δ y)
    (hM : 2 * q ≤ W.mass (ind M)) :
    ∃ i, q * (q - W.mass (ind (M ∩ W.N i))) ≤ W.mass (fun v => ind (M ∩ W.N i) v * δ v) := by
  obtain ⟨i, hi⟩ := W.indep_exists_nonneg (w := ind I)
    (F := fun i => W.nb (fun y => ind M y * (δ y + q)) i - q ^ 2) (ind_nonneg I) ha (by
      have h1 : W.mass (fun i => ind I i * (W.nb (fun y => ind M y * (δ y + q)) i - q ^ 2)) =
          W.Q (ind I) (fun y => ind M y * (δ y + q)) - q ^ 2 * W.mass (ind I) := by
        rw [Q_eq_mass, ← mass_smul, ← mass_sub]
        congr 1; funext v; ring
      have h2 : W.mass (fun y => W.mass (ind I) * q / 2 * ind M y) ≤
          W.Q (ind I) (fun y => ind M y * (δ y + q)) := by
        rw [Q_comm, Q_eq_mass]
        refine W.mass_mono fun y => ?_
        by_cases hy : y ∈ M
        · rw [ind_of_mem hy, hδb y hy]
          nlinarith [mul_nonneg (hδ y hy) (sub_nonneg.2 (hδq y hy))]
        · simp [ind_of_notMem hy]
      rw [mass_smul] at h2
      rw [h1]
      nlinarith [mul_le_mul_of_nonneg_left hM (mul_pos ha hq).le])
  refine ⟨i, ?_⟩
  have h1 : W.nb (fun y => ind M y * (δ y + q)) i =
      W.mass (fun v => ind (M ∩ W.N i) v * δ v) + q * W.mass (ind (M ∩ W.N i)) := by
    rw [nb_eq_mass, ← mass_smul, ← mass_add]
    congr 1; funext v
    rw [indep_ind_inter]; ring
  simp only [h1] at hi
  nlinarith

/-! ### Existence of the cheap function -/

/-- The four parts `I`, `δ < 0`, `r ≤ δ` and `0 ≤ δ < r` have total mass `1`. -/
private theorem indep_partition (I : Finset V) (δ : V → ℝ) {r : ℝ} (hr : 0 < r) :
    W.mass (ind I) + W.mass (ind (univ.filter fun y => y ∉ I ∧ δ y < 0)) +
      W.mass (ind (univ.filter fun y => y ∉ I ∧ r ≤ δ y)) +
      W.mass (ind (univ.filter fun y => y ∉ I ∧ 0 ≤ δ y ∧ δ y < r)) = 1 := by
  rw [← mass_add, ← mass_add, ← mass_add, ← W.mass_const 1]
  congr 1; funext v
  simp only [ind, mem_filter, mem_univ, true_and]
  by_cases h1 : v ∈ I
  · simp [h1]
  · by_cases h2 : δ v < 0
    · have h3 : ¬ r ≤ δ v := by linarith
      have h4 : ¬ 0 ≤ δ v := by linarith
      simp [h1, h2, h3, h4]
    · by_cases h3 : r ≤ δ v
      · have h4 : ¬ δ v < r := by linarith
        simp [h1, h2, h3, h4]
      · have h4 : 0 ≤ δ v := by linarith
        have h5 : δ v < r := by linarith
        simp [h1, h2, h3, h4, h5]

/-- The part of the argument on `M`, the vertices with `0 ≤ δ < r`. -/
theorem indep_exists_h (I M : Finset V) (δ : V → ℝ) {q : ℝ} (hq : 0 < q)
    (ha : 0 < W.mass (ind I))
    (hδ : ∀ y ∈ M, 0 ≤ δ y) (hδq : ∀ y ∈ M, δ y + q ≤ W.mass (ind I) / 2)
    (hδb : ∀ y ∈ M, W.nb (ind I) y = W.mass (ind I) / 2 - δ y)
    (hM : 2 * q ≤ W.mass (ind M)) :
    ∃ h : V → ℝ, (∀ v, 0 ≤ h v) ∧ (∀ v, h v ≤ 1) ∧ (∀ v, v ∉ M → h v = 0) ∧ W.mass h = q ∧
      W.Q h h ≤ 2 * W.mass (fun v => h v * δ v) := by
  obtain ⟨i, hi⟩ := W.indep_average I M δ hq ha hδ hδq hδb hM
  rcases le_or_gt q (W.mass (ind (M ∩ W.N i))) with h | h
  · exact W.indep_case_star M δ hq hδ i h
  · exact W.indep_case_spread M δ hδ hM i h hi

/-- If `I` has maximum mass among the independent sets, and this mass lies in `[2/5, 1/2)`, there is
a cheap function outside `I`. -/
theorem indep_exists_g (I : Finset V)
    (hmax : ∀ A : Finset V, (∀ u ∈ A, ∀ v ∈ A, ¬ W.G.Adj u v) → W.mass (ind A) ≤ W.mass (ind I))
    (ha : 2 / 5 ≤ W.mass (ind I)) (ha2 : W.mass (ind I) < 1 / 2) :
    ∃ g : V → ℝ, (∀ v, 0 ≤ g v) ∧ (∀ v, g v ≤ 1) ∧ (∀ v ∈ I, g v = 0) ∧
      W.mass g = 1 / 2 - W.mass (ind I) ∧
      W.Q g g ≤ 2 * W.mass (fun v => g v * (W.mass (ind I) / 2 - W.nb (ind I) v)) := by
  obtain ⟨δ, hδ⟩ : ∃ δ : V → ℝ, ∀ v, δ v = W.mass (ind I) / 2 - W.nb (ind I) v :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = 1 / 2 - W.mass (ind I) := ⟨_, rfl⟩
  have hr0 : 0 < r := by linarith
  have hpart := W.indep_partition I δ hr0
  -- two vertices with `δ < 0` have a common neighbour in `I`
  have hB : W.mass (ind (univ.filter fun y => y ∉ I ∧ δ y < 0)) ≤ W.mass (ind I) := by
    refine hmax _ fun u hu v hv huv => ?_
    have h1 := (mem_filter.1 hu).2.2
    have h2 := (mem_filter.1 hv).2.2
    have h3 := W.nb_add_nb_le (ind_nonneg I) huv
    rw [hδ] at h1 h2
    linarith
  have hL : ∀ y ∈ univ.filter (fun y => y ∉ I ∧ r ≤ δ y), y ∉ I ∧ r ≤ δ y := fun y hy =>
    (mem_filter.1 hy).2
  have hM : ∀ y ∈ univ.filter (fun y => y ∉ I ∧ 0 ≤ δ y ∧ δ y < r),
      y ∉ I ∧ 0 ≤ δ y ∧ δ y < r := fun y hy => (mem_filter.1 hy).2
  generalize (univ.filter fun y => y ∉ I ∧ r ≤ δ y) = L at hpart hL
  generalize (univ.filter fun y => y ∉ I ∧ 0 ≤ δ y ∧ δ y < r) = M at hpart hM
  simp only [← hδ, ← hr]
  rcases le_or_gt r (W.mass (ind L)) with hl | hl
  · obtain ⟨g, h0, h1, h2, h3, h4⟩ := W.indep_case_large L δ hr0 (fun y hy => (hL y hy).2) hl
    exact ⟨g, h0, h1, fun v hv => h2 v fun hvL => (hL v hvL).1 hv, h3, h4⟩
  · have hl0 : 0 ≤ W.mass (ind L) := W.mass_nonneg (ind_nonneg L)
    obtain ⟨k, h0, h1, h2, h3, h4⟩ := W.indep_exists_h I M δ (q := r - W.mass (ind L))
      (by linarith) (by linarith) (fun y hy => (hM y hy).2.1)
      (fun y hy => by have := (hM y hy).2.2; linarith) (fun y _ => by rw [hδ]; ring) (by linarith)
    have h5 : ∀ v, ind L v + k v ≤ 1 := fun v => by
      by_cases hvL : v ∈ L
      · have : v ∉ M := fun hvM => absurd (hL v hvL).2 (not_le.2 (hM v hvM).2.2)
        rw [h2 v this, add_zero]; exact ind_le_one L v
      · rw [ind_of_notMem hvL, zero_add]; exact h1 v
    have h6 : ∀ v ∈ I, ind L v + k v = 0 := fun v hv => by
      rw [ind_of_notMem fun hvL => (hL v hvL).1 hv, h2 v fun hvM => (hM v hvM).1 hv, add_zero]
    exact ⟨fun v => ind L v + k v, fun v => add_nonneg (ind_nonneg L v) (h0 v), h5, h6,
      by rw [mass_add, h3]; ring,
      W.indep_add_large L δ k (fun y hy => (hL y hy).2) h0 (by rw [h3]; ring) h4⟩

/-- Under `Dense`, every independent set has mass less than `2/5`. -/
theorem indep_lt (h : W.Dense) (I : Finset V) (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ W.G.Adj u v) :
    W.mass (ind I) < 2 / 5 := by
  obtain ⟨J, hJ, hmax⟩ := exists_max_image
    (univ.filter fun A : Finset V => ∀ u ∈ A, ∀ v ∈ A, ¬ W.G.Adj u v) (fun A => W.mass (ind A))
    ⟨I, mem_filter.2 ⟨mem_univ _, hI⟩⟩
  have hJ' := (mem_filter.1 hJ).2
  refine (hmax I (mem_filter.2 ⟨mem_univ _, hI⟩)).trans_lt ?_
  by_contra hc
  push Not at hc
  obtain ⟨g, h0, h1, h2, h3, h4⟩ := W.indep_exists_g J
    (fun A hA => hmax A (mem_filter.2 ⟨mem_univ _, hA⟩)) hc (W.indep_lt_half h J hJ')
  exact W.indep_reduction h J hJ' hc g h0 h1 h2 h3 h4

/-- Under `Dense`, every normalised degree is less than `2/5`. -/
theorem d_lt (h : W.Dense) (v : V) : W.d v < 2 / 5 := by
  rw [d_eq_mass]
  exact W.indep_lt h _ fun a ha b hb hab =>
    W.tri v a b (W.mem_N.1 ha) hab (W.mem_N.1 hb)

theorem D_pos (h : W.Dense) (v : V) : 0 < W.D v := sub_pos.2 (W.d_lt h v)

end WG

end Erdos128

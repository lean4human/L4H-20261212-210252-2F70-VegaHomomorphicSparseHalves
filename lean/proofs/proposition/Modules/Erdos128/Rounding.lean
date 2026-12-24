import Erdos128.Final
import Erdos128.Basic

/-!
# Rounding a fractional half to a set of `⌊n/2⌋` vertices
-/

namespace Erdos128

open Finset
open scoped Classical

namespace WG

section dir
variable {V : Type*}

/-- The direction `1_u - 1_v`, in which mass is moved from `v` to `u`. -/
private noncomputable def roundingDir (u v w : V) : ℝ := ind {u} w - ind {v} w

private theorem rounding_dir_left {u v : V} (h : u ≠ v) : roundingDir u v u = 1 := by
  simp [roundingDir, ind, h]

private theorem rounding_dir_right {u v : V} (h : u ≠ v) : roundingDir u v v = -1 := by
  simp [roundingDir, ind, h.symm]

private theorem rounding_dir_other {u v w : V} (hu : w ≠ u) (hv : w ≠ v) :
    roundingDir u v w = 0 := by
  simp [roundingDir, ind, hu, hv]

private theorem rounding_dir_swap (u v : V) :
    roundingDir v u = fun w => (-1) * roundingDir u v w :=
  funext fun w => by simp [roundingDir]

end dir

variable {V : Type*} [Fintype V] (W : WG V)

/-- The fractional coordinates of `f`, that is, those strictly between `0` and `1`. -/
private noncomputable def roundingFrac (f : V → ℝ) : Finset V :=
  univ.filter fun w => 0 < f w ∧ f w < 1

private theorem rounding_mem_frac {f : V → ℝ} {w : V} :
    w ∈ roundingFrac f ↔ 0 < f w ∧ f w < 1 := by
  simp [roundingFrac]

/-- A single vertex spans no edge. -/
private theorem rounding_Q_single (u : V) : W.Q (ind {u}) (ind {u}) = 0 := by
  refine W.Q_eq_zero fun a b hab => ?_
  by_cases ha : a = u
  · refine Or.inr (ind_of_notMem fun hb => hab.ne ?_)
    rw [ha, mem_singleton.1 hb]
  · exact Or.inl (ind_of_notMem fun h => ha (mem_singleton.1 h))

/-- The quadratic coefficient is nonpositive. -/
private theorem rounding_Q_dir (u v : V) : W.Q (roundingDir u v) (roundingDir u v) ≤ 0 := by
  have h1 : 0 ≤ W.Q (ind {u}) (ind {v}) := W.Q_nonneg (ind_nonneg _) (ind_nonneg _)
  have h2 : 0 ≤ W.Q (ind {v}) (ind {u}) := W.Q_nonneg (ind_nonneg _) (ind_nonneg _)
  have h3 : W.Q (roundingDir u v) (roundingDir u v) =
      W.Q (ind {u}) (ind {u}) - W.Q (ind {u}) (ind {v})
        - (W.Q (ind {v}) (ind {u}) - W.Q (ind {v}) (ind {v})) := by
    have : roundingDir u v = fun w => ind {u} w - ind {v} w := rfl
    rw [this, Q_sub_left, Q_sub_right, Q_sub_right]
  rw [h3, rounding_Q_single, rounding_Q_single]
  linarith

/-- Moving mass in a direction of nonpositive slope does not increase the edge form. -/
private theorem rounding_shift {f : V → ℝ} {u v : V} {t : ℝ} (ht : 0 ≤ t)
    (hL : W.Q f (roundingDir u v) ≤ 0) :
    W.Q (fun w => f w + t * roundingDir u v w) (fun w => f w + t * roundingDir u v w)
      ≤ W.Q f f := by
  have h := W.rounding_Q_dir u v
  simp only [Q_add_left, Q_add_right, Q_smul_left, Q_smul_right]
  rw [W.Q_comm (roundingDir u v) f]
  have h1 : t * W.Q f (roundingDir u v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hL
  have h2 : t * (t * W.Q (roundingDir u v) (roundingDir u v)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ht (mul_nonpos_of_nonneg_of_nonpos ht h)
  linarith

/-- With equal weights the direction `1_u - 1_v` has mass zero. -/
private theorem rounding_mass_dir (hμ : ∀ v, W.μ v = 1 / Fintype.card V) (u v : V) :
    W.mass (roundingDir u v) = 0 := by
  have : roundingDir u v = fun w => ind {u} w - ind {v} w := rfl
  rw [this, mass_sub, mass_ind, mass_ind, sum_singleton, sum_singleton, hμ, hμ, sub_self]

/-- One rounding step: two fractional coordinates can be replaced by at most one. -/
private theorem rounding_step (hμ : ∀ v, W.μ v = 1 / Fintype.card V) {f : V → ℝ}
    (h0 : ∀ v, 0 ≤ f v) (h1 : ∀ v, f v ≤ 1) {u v : V} (huv : u ≠ v)
    (hu : u ∈ roundingFrac f) (hv : v ∈ roundingFrac f) (hL : W.Q f (roundingDir u v) ≤ 0) :
    ∃ g : V → ℝ, (∀ w, 0 ≤ g w) ∧ (∀ w, g w ≤ 1) ∧ W.mass g = W.mass f ∧
      W.Q g g ≤ W.Q f f ∧ (roundingFrac g).card < (roundingFrac f).card := by
  have hu' := rounding_mem_frac.1 hu
  have hv' := rounding_mem_frac.1 hv
  set t : ℝ := min (1 - f u) (f v) with ht
  have ht0 : 0 ≤ t := le_min (by linarith [hu'.2]) hv'.1.le
  have htu : t ≤ 1 - f u := min_le_left _ _
  have htv : t ≤ f v := min_le_right _ _
  set g : V → ℝ := fun w => f w + t * roundingDir u v w with hg
  have gu : g u = f u + t := by simp only [hg, rounding_dir_left huv, mul_one]
  have gv : g v = f v - t := by simp only [hg, rounding_dir_right huv]; ring
  have gw : ∀ w, w ≠ u → w ≠ v → g w = f w := fun w hwu hwv => by
    simp only [hg, rounding_dir_other hwu hwv, mul_zero, add_zero]
  refine ⟨g, fun w => ?_, fun w => ?_, ?_, W.rounding_shift ht0 hL, ?_⟩
  · by_cases hwu : w = u
    · rw [hwu, gu]; linarith [h0 u]
    · by_cases hwv : w = v
      · rw [hwv, gv]; linarith
      · rw [gw w hwu hwv]; exact h0 w
  · by_cases hwu : w = u
    · rw [hwu, gu]; linarith
    · by_cases hwv : w = v
      · rw [hwv, gv]; linarith [h1 v]
      · rw [gw w hwu hwv]; exact h1 w
  · rw [hg, mass_add, mass_smul, W.rounding_mass_dir hμ, mul_zero, add_zero]
  · have hsub : roundingFrac g ⊆ roundingFrac f := fun w hw => by
      by_cases hwu : w = u
      · rw [hwu]; exact hu
      · by_cases hwv : w = v
        · rw [hwv]; exact hv
        · rw [rounding_mem_frac, gw w hwu hwv] at hw
          exact rounding_mem_frac.2 hw
    refine card_lt_card (hsub.ssubset_of_ne fun heq => ?_)
    rcases min_choice (1 - f u) (f v) with h | h
    · have hu2 := rounding_mem_frac.1 (heq ▸ hu)
      rw [gu, ht, h] at hu2
      linarith [hu2.2]
    · have hv2 := rounding_mem_frac.1 (heq ▸ hv)
      rw [gv, ht, h] at hv2
      linarith [hv2.1]

/-- A function with values in `[0, 1]` can be replaced by one of the same mass, with at most one
fractional coordinate, without increasing the edge form. -/
private theorem rounding_reduce (hμ : ∀ v, W.μ v = 1 / Fintype.card V) (k : ℕ) :
    ∀ f : V → ℝ, (∀ v, 0 ≤ f v) → (∀ v, f v ≤ 1) → (roundingFrac f).card ≤ k →
      ∃ g : V → ℝ, (∀ w, 0 ≤ g w) ∧ (∀ w, g w ≤ 1) ∧ W.mass g = W.mass f ∧
        W.Q g g ≤ W.Q f f ∧ (roundingFrac g).card ≤ 1 := by
  induction k with
  | zero => exact fun f h0 h1 hk => ⟨f, h0, h1, rfl, le_rfl, hk.trans zero_le_one⟩
  | succ k ih =>
    intro f h0 h1 hk
    by_cases hc : (roundingFrac f).card ≤ 1
    · exact ⟨f, h0, h1, rfl, le_rfl, hc⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (not_le.1 hc)
      obtain ⟨g, hg0, hg1, hgm, hgQ, hgc⟩ : ∃ g : V → ℝ, (∀ w, 0 ≤ g w) ∧ (∀ w, g w ≤ 1) ∧
          W.mass g = W.mass f ∧ W.Q g g ≤ W.Q f f ∧ (roundingFrac g).card < (roundingFrac f).card := by
        rcases le_total (W.Q f (roundingDir u v)) 0 with hL | hL
        · exact W.rounding_step hμ h0 h1 huv hu hv hL
        · refine W.rounding_step hμ h0 h1 huv.symm hv hu ?_
          rw [rounding_dir_swap, Q_smul_right]
          linarith
      obtain ⟨g', h0', h1', hm', hQ', hc'⟩ := ih g hg0 hg1 (by omega)
      exact ⟨g', h0', h1', hm'.trans hgm, hQ'.trans hgQ, hc'⟩

/-- With equal weights, a fractional half can be replaced by a set of `⌊n/2⌋` vertices without
increasing the number of edges. -/
theorem rounding (hμ : ∀ v, W.μ v = 1 / Fintype.card V) {f : V → ℝ} (h0 : ∀ v, 0 ≤ f v)
    (h1 : ∀ v, f v ≤ 1) (hf : W.mass f = 1 / 2) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧ W.Q (ind S) (ind S) ≤ W.Q f f := by
  obtain ⟨g, hg0, hg1, hgm, hgQ, hgc⟩ := W.rounding_reduce hμ _ f h0 h1 le_rfl
  rw [hf] at hgm
  -- the set of the coordinates equal to one
  set S : Finset V := univ.filter fun w => g w = 1 with hS
  have hSg : ∀ w, ind S w ≤ g w := fun w => by
    by_cases hw : w ∈ S
    · rw [ind_of_mem hw, (mem_filter.1 hw).2]
    · rw [ind_of_notMem hw]; exact hg0 w
  refine ⟨S, ?_, (W.Q_mono (ind_nonneg S) (ind_nonneg S) hSg hSg).trans hgQ⟩
  have hn : (0 : ℝ) < Fintype.card V := by
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card V)).lt_or_eq with h | h
    · exact h
    · have := W.μ_sum
      simp [hμ, ← h] at this
  have hsum : ∑ w, g w = Fintype.card V / 2 := by
    have : W.mass g = 1 / Fintype.card V * ∑ w, g w := by
      simp only [mass, hμ, mul_sum]
    rw [this] at hgm
    field_simp at hgm
    linarith
  have hcard : ∑ w, ind S w = S.card := by simp [ind]
  have hle : (S.card : ℝ) ≤ Fintype.card V / 2 := by
    rw [← hcard, ← hsum]; exact sum_le_sum fun w _ => hSg w
  have hrest : ∑ w, g w = S.card + ∑ w ∈ roundingFrac g, g w := by
    rw [← hcard, roundingFrac, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : w ∈ S
    · rw [ind_of_mem hw, (mem_filter.1 hw).2]; simp
    · rw [ind_of_notMem hw]
      have h2 : g w < 1 := (hg1 w).lt_of_ne fun h => hw (mem_filter.2 ⟨mem_univ w, h⟩)
      rcases (hg0 w).lt_or_eq with h3 | h3
      · simp [h2, h3]
      · simp [← h3]
  have hlt : ∑ w ∈ roundingFrac g, g w < 1 := by
    rcases (roundingFrac g).eq_empty_or_nonempty with h | h
    · rw [h, sum_empty]; exact one_pos
    · obtain ⟨a, ha⟩ := card_eq_one.1 (le_antisymm hgc h.card_pos)
      rw [ha, sum_singleton]
      exact (rounding_mem_frac.1 (ha ▸ mem_singleton_self a)).2
  have hlt' : (Fintype.card V : ℝ) / 2 < S.card + 1 := by rw [← hsum, hrest]; linarith
  have e1 : 2 * S.card ≤ Fintype.card V := by
    have : (2 * S.card : ℝ) ≤ Fintype.card V := by linarith
    exact_mod_cast this
  have e2 : Fintype.card V < 2 * S.card + 2 := by
    have : (Fintype.card V : ℝ) < 2 * S.card + 2 := by linarith
    exact_mod_cast this
  omega

end WG

end Erdos128

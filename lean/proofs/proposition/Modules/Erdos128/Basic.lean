import Erdos128.Vega.Check
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Weighted triangle-free graphs

A finite triangle-free graph with a probability weight `μ` on its vertices.
`mass f` is the integral of `f`, `nb g v` is the integral of `g` over the neighbourhood of `v`,
and `Q f g` is the *ordered* edge form, so that `Q f f` is twice the weighted number of edges
spanned by `f`.  `Dense` is the hypothesis that every fractional half spans more than `1/50`.
-/

namespace Erdos128

open Finset
open scoped Classical

/-- The indicator function of a finite set, with real values. -/
noncomputable def ind {V : Type*} (A : Finset V) (v : V) : ℝ := if v ∈ A then 1 else 0

/-- A finite triangle-free graph with a probability weight on its vertices. -/
structure WG (V : Type*) [Fintype V] where
  /-- the underlying graph -/
  G : SimpleGraph V
  /-- the vertex weight -/
  μ : V → ℝ
  μ_nonneg : ∀ v, 0 ≤ μ v
  μ_sum : ∑ v, μ v = 1
  tri : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj a c → False

section ind
variable {V : Type*} (A : Finset V)

theorem ind_nonneg (v : V) : 0 ≤ ind A v := by unfold ind; split_ifs <;> norm_num
theorem ind_le_one (v : V) : ind A v ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem ind_of_mem {A : Finset V} {v : V} (h : v ∈ A) : ind A v = 1 := by simp [ind, h]
theorem ind_of_notMem {A : Finset V} {v : V} (h : v ∉ A) : ind A v = 0 := by simp [ind, h]

end ind

namespace WG

variable {V : Type*} [Fintype V] (W : WG V)

/-- The integral of `f`. -/
noncomputable def mass (f : V → ℝ) : ℝ := ∑ v, W.μ v * f v

/-- The integral of `g` over the neighbourhood of `v`. -/
noncomputable def nb (g : V → ℝ) (v : V) : ℝ := ∑ u, if W.G.Adj v u then W.μ u * g u else 0

/-- The ordered edge form; `Q f f` is twice the weighted number of edges spanned by `f`. -/
noncomputable def Q (f g : V → ℝ) : ℝ := ∑ v, W.μ v * (f v * W.nb g v)

/-- Normalised degree. -/
noncomputable def d (v : V) : ℝ := W.nb (fun _ => 1) v

/-- Degree deficit with respect to `2/5`. -/
noncomputable def D (v : V) : ℝ := 2 / 5 - W.d v

/-- The neighbourhood of `v` as a finite set. -/
noncomputable def N (v : V) : Finset V := univ.filter (fun u => W.G.Adj v u)

/-- Every fractional half spans more than `1/50` (that is, `1/25` in the ordered count). -/
def Dense : Prop :=
  ∀ f : V → ℝ, (∀ v, 0 ≤ f v) → (∀ v, f v ≤ 1) → W.mass f = 1 / 2 → 1 / 25 < W.Q f f

/-! ### Mass -/

theorem mass_add (f g : V → ℝ) : W.mass (fun v => f v + g v) = W.mass f + W.mass g := by
  simp [mass, mul_add, sum_add_distrib]

theorem mass_sub (f g : V → ℝ) : W.mass (fun v => f v - g v) = W.mass f - W.mass g := by
  simp [mass, mul_sub, sum_sub_distrib]

theorem mass_smul (c : ℝ) (f : V → ℝ) : W.mass (fun v => c * f v) = c * W.mass f := by
  simp only [mass, mul_sum]; exact sum_congr rfl fun v _ => by ring

theorem mass_const (c : ℝ) : W.mass (fun _ => c) = c := by
  simp [mass, ← sum_mul, W.μ_sum]

theorem mass_mono {f g : V → ℝ} (h : ∀ v, f v ≤ g v) : W.mass f ≤ W.mass g :=
  sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (W.μ_nonneg v)

theorem mass_nonneg {f : V → ℝ} (h : ∀ v, 0 ≤ f v) : 0 ≤ W.mass f :=
  sum_nonneg fun v _ => mul_nonneg (W.μ_nonneg v) (h v)

theorem mass_sum {ι : Type*} (s : Finset ι) (f : ι → V → ℝ) :
    W.mass (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, W.mass (f i) := by
  simp only [mass, mul_sum]; rw [sum_comm]

theorem mass_ind (A : Finset V) : W.mass (ind A) = ∑ v ∈ A, W.μ v := by
  simp [mass, ind, sum_ite_mem]

theorem mass_ind_le_one (A : Finset V) : W.mass (ind A) ≤ 1 := by
  have := W.mass_mono (f := ind A) (g := fun _ => 1) (ind_le_one A)
  rwa [mass_const] at this

/-- Averaging: if the integral of `f` is positive, `f` is positive somewhere. -/
theorem exists_pos_of_mass_pos {f : V → ℝ} (h : 0 < W.mass f) : ∃ v, 0 < f v := by
  by_contra hc
  push Not at hc
  have : W.mass f ≤ W.mass (fun _ => 0) := W.mass_mono hc
  rw [mass_const] at this
  linarith

/-! ### Neighbourhood sums -/

theorem nb_add (f g : V → ℝ) (v : V) : W.nb (fun u => f u + g u) v = W.nb f v + W.nb g v := by
  simp only [nb, ← sum_add_distrib]; exact sum_congr rfl fun u _ => by split_ifs <;> ring

theorem nb_sub (f g : V → ℝ) (v : V) : W.nb (fun u => f u - g u) v = W.nb f v - W.nb g v := by
  simp only [nb, ← sum_sub_distrib]; exact sum_congr rfl fun u _ => by split_ifs <;> ring

theorem nb_smul (c : ℝ) (f : V → ℝ) (v : V) : W.nb (fun u => c * f u) v = c * W.nb f v := by
  simp only [nb, mul_sum]; exact sum_congr rfl fun u _ => by split_ifs <;> ring

theorem nb_sum {ι : Type*} (s : Finset ι) (f : ι → V → ℝ) (v : V) :
    W.nb (fun u => ∑ i ∈ s, f i u) v = ∑ i ∈ s, W.nb (f i) v := by
  simp only [nb]; rw [sum_comm]
  exact sum_congr rfl fun u _ => by split_ifs <;> simp [mul_sum]

theorem nb_mono {f g : V → ℝ} (h : ∀ v, f v ≤ g v) (v : V) : W.nb f v ≤ W.nb g v :=
  sum_le_sum fun u _ => by
    split_ifs
    · exact mul_le_mul_of_nonneg_left (h u) (W.μ_nonneg u)
    · exact le_rfl

theorem nb_nonneg {f : V → ℝ} (h : ∀ v, 0 ≤ f v) (v : V) : 0 ≤ W.nb f v :=
  sum_nonneg fun u _ => by
    split_ifs
    · exact mul_nonneg (W.μ_nonneg u) (h u)
    · exact le_rfl

theorem nb_le_mass {f : V → ℝ} (h : ∀ v, 0 ≤ f v) (v : V) : W.nb f v ≤ W.mass f :=
  sum_le_sum fun u _ => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (W.μ_nonneg u) (h u)

theorem nb_eq_mass (f : V → ℝ) (v : V) : W.nb f v = W.mass (fun u => ind (W.N v) u * f u) := by
  simp only [nb, mass, ind, N, mem_filter, mem_univ, true_and]
  exact sum_congr rfl fun u _ => by split_ifs <;> ring

theorem d_eq_mass (v : V) : W.d v = W.mass (ind (W.N v)) := by
  rw [d, nb_eq_mass]; simp

theorem mem_N {u v : V} : u ∈ W.N v ↔ W.G.Adj v u := by simp [N]

/-! ### The edge form -/

theorem Q_eq_mass (f g : V → ℝ) : W.Q f g = W.mass (fun v => f v * W.nb g v) := rfl

theorem Q_eq_sum (f g : V → ℝ) :
    W.Q f g = ∑ v, ∑ u, if W.G.Adj v u then W.μ v * f v * (W.μ u * g u) else 0 := by
  simp only [Q, nb, mul_sum]
  exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by split_ifs <;> ring

theorem Q_comm (f g : V → ℝ) : W.Q f g = W.Q g f := by
  rw [Q_eq_sum, Q_eq_sum, sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by
    simp only [W.G.adj_comm u v]; split_ifs <;> ring

theorem Q_add_left (f f' g : V → ℝ) : W.Q (fun v => f v + f' v) g = W.Q f g + W.Q f' g := by
  simp only [Q, ← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring

theorem Q_add_right (f g g' : V → ℝ) : W.Q f (fun v => g v + g' v) = W.Q f g + W.Q f g' := by
  rw [Q_comm, Q_add_left, Q_comm, W.Q_comm g']

theorem Q_sub_left (f f' g : V → ℝ) : W.Q (fun v => f v - f' v) g = W.Q f g - W.Q f' g := by
  simp only [Q, ← sum_sub_distrib]; exact sum_congr rfl fun v _ => by ring

theorem Q_sub_right (f g g' : V → ℝ) : W.Q f (fun v => g v - g' v) = W.Q f g - W.Q f g' := by
  rw [Q_comm, Q_sub_left, Q_comm, W.Q_comm g']

theorem Q_smul_left (c : ℝ) (f g : V → ℝ) : W.Q (fun v => c * f v) g = c * W.Q f g := by
  simp only [Q, mul_sum]; exact sum_congr rfl fun v _ => by ring

theorem Q_smul_right (c : ℝ) (f g : V → ℝ) : W.Q f (fun v => c * g v) = c * W.Q f g := by
  rw [Q_comm, Q_smul_left, Q_comm]

theorem Q_nonneg {f g : V → ℝ} (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 ≤ g v) : 0 ≤ W.Q f g :=
  W.mass_nonneg fun v => mul_nonneg (hf v) (W.nb_nonneg hg v)

theorem Q_mono {f f' g g' : V → ℝ} (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 ≤ g v)
    (hff : ∀ v, f v ≤ f' v) (hgg : ∀ v, g v ≤ g' v) : W.Q f g ≤ W.Q f' g' :=
  W.mass_mono fun v => mul_le_mul (hff v) (W.nb_mono hgg v) (W.nb_nonneg hg v)
    ((hf v).trans (hff v))

theorem Q_le_mul {f g : V → ℝ} (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 ≤ g v) :
    W.Q f g ≤ W.mass f * W.mass g := by
  have h : W.Q f g ≤ W.mass (fun v => W.mass g * f v) :=
    W.mass_mono fun v => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (W.nb_le_mass hg v) (hf v)
  rw [mass_smul] at h
  linarith

theorem Q_eq_zero {f g : V → ℝ} (h : ∀ u v, W.G.Adj u v → f u = 0 ∨ g v = 0) : W.Q f g = 0 := by
  rw [Q_eq_sum]
  refine sum_eq_zero fun v _ => sum_eq_zero fun u _ => ?_
  split_ifs with hvu
  · rcases h v u hvu with h0 | h0 <;> simp [h0]
  · rfl

theorem Q_one_right (f : V → ℝ) : W.Q f (fun _ => 1) = W.mass (fun v => f v * W.d v) := rfl

theorem Q_one_left (f : V → ℝ) : W.Q (fun _ => 1) f = W.mass (fun v => f v * W.d v) := by
  rw [Q_comm]; rfl

/-- `∫ D = 2/5 - 2e(G)`. -/
theorem mass_D : W.mass W.D = 2 / 5 - W.Q (fun _ => 1) (fun _ => 1) := by
  have : W.mass W.D = W.mass (fun _ => 2 / 5) - W.mass W.d := by
    rw [← mass_sub]; rfl
  rw [this, mass_const, Q_one_right]; simp

/-- Two adjacent vertices have disjoint neighbourhoods. -/
theorem nb_add_nb_le {g : V → ℝ} (hg : ∀ v, 0 ≤ g v) {u v : V} (h : W.G.Adj u v) :
    W.nb g u + W.nb g v ≤ W.mass g := by
  simp only [nb, mass, ← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  by_cases h1 : W.G.Adj u w
  · have h2 : ¬ W.G.Adj v w := fun h2 => W.tri u v w h h2 h1
    simp [h1, h2]
  · by_cases h2 : W.G.Adj v w
    · simp [h1, h2]
    · simpa [h1, h2] using mul_nonneg (W.μ_nonneg w) (hg w)

/-- Weighted Mantel inequality. -/
theorem mantel {g : V → ℝ} (hg : ∀ v, 0 ≤ g v) : W.Q g g ≤ W.mass g ^ 2 / 2 := by
  set X := W.mass g with hX
  have hX0 : 0 ≤ X := W.mass_nonneg hg
  -- `2 ∫ g (nb g)² ≤ X Q`
  have h1 : 2 * W.mass (fun v => g v * W.nb g v ^ 2) ≤ X * W.Q g g := by
    have hsym : W.mass (fun v => g v * W.nb g v ^ 2) =
        ∑ v, ∑ u, if W.G.Adj v u then W.μ v * g v * (W.μ u * g u) * W.nb g v else 0 := by
      simp only [mass]
      refine sum_congr rfl fun v _ => ?_
      have : W.μ v * (g v * W.nb g v ^ 2) = (W.μ v * g v * W.nb g v) * W.nb g v := by ring
      rw [this]
      conv_lhs => rw [nb, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      split_ifs <;> simp [nb]; ring
    have hsym' : W.mass (fun v => g v * W.nb g v ^ 2) =
        ∑ v, ∑ u, if W.G.Adj v u then W.μ v * g v * (W.μ u * g u) * W.nb g u else 0 := by
      rw [hsym, sum_comm]
      exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by
        simp only [W.G.adj_comm u v]; split_ifs <;> ring
    have : 2 * W.mass (fun v => g v * W.nb g v ^ 2) =
        ∑ v, ∑ u, if W.G.Adj v u then W.μ v * g v * (W.μ u * g u) * (W.nb g v + W.nb g u) else 0 := by
      rw [two_mul]; nth_rw 1 [hsym]; rw [hsym', ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun u _ => by split_ifs <;> ring
    rw [this, Q_eq_sum, mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun u _ => ?_
    split_ifs with h
    · have h0 : 0 ≤ W.μ v * g v * (W.μ u * g u) :=
        mul_nonneg (mul_nonneg (W.μ_nonneg v) (hg v)) (mul_nonneg (W.μ_nonneg u) (hg u))
      nlinarith [W.nb_add_nb_le hg h]
    · simp
  -- Cauchy–Schwarz: `Q² ≤ X ∫ g (nb g)²`
  have h2 : W.Q g g ^ 2 ≤ X * W.mass (fun v => g v * W.nb g v ^ 2) := by
    have := sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun v => Real.sqrt (W.μ v * g v))
      (fun v => Real.sqrt (W.μ v * g v) * W.nb g v)
    have e1 : ∀ v, Real.sqrt (W.μ v * g v) ^ 2 = W.μ v * g v := fun v =>
      Real.sq_sqrt (mul_nonneg (W.μ_nonneg v) (hg v))
    have e2 : ∑ v, Real.sqrt (W.μ v * g v) * (Real.sqrt (W.μ v * g v) * W.nb g v) = W.Q g g := by
      refine sum_congr rfl fun v _ => ?_
      rw [← mul_assoc, ← sq, e1]; ring
    have e3 : ∑ v, (Real.sqrt (W.μ v * g v) * W.nb g v) ^ 2 =
        W.mass (fun v => g v * W.nb g v ^ 2) := by
      refine sum_congr rfl fun v _ => ?_
      rw [mul_pow, e1]; ring
    rw [e2, e3] at this
    simpa [e1, mass, hX] using this
  have hQ0 : 0 ≤ W.Q g g := W.Q_nonneg hg hg
  by_contra hc
  push Not at hc
  have hQpos : 0 < W.Q g g := lt_of_le_of_lt (by positivity) hc
  have h3 : 2 * W.Q g g ^ 2 ≤ X ^ 2 * W.Q g g := by nlinarith
  nlinarith

end WG

end Erdos128

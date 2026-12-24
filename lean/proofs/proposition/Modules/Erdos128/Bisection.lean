import Erdos128.Independent

/-!
# Step 1: the bisection lemma, its edge form and the five-class inequality
-/

namespace Erdos128

open Finset
open scoped Classical

/-- Weight of an adjacent pair whose classes are `i` and `j`: `2` inside a class, `1` between
classes at distance two, `0` between consecutive classes. -/
def wt (i j : Fin 5) : ℝ := if i = j then 2 else if j = i + 2 ∨ j = i + 3 then 1 else 0

/-- The class `i` of a map `c : V → Fin 5`. -/
noncomputable def cls {V : Type*} [Fintype V] (c : V → Fin 5) (i : Fin 5) : Finset V :=
  univ.filter (fun v => c v = i)

/-- The arithmetic of the bisection lemma: the inequalities for the two halves, multiplied by
`(k + k') / k` and `(k + k') / k'`. -/
private theorem bisection_real {A B X Y T k k' : ℝ} (hk : 0 < k) (hk' : 0 < k')
    (h1 : 1 / 25 < A + 2 * (k / (k + k')) * X + (k / (k + k')) ^ 2 * T)
    (h2 : 1 / 25 < B + 2 * (k' / (k + k')) * Y + (k' / (k + k')) ^ 2 * T) :
    4 / 25 < A * ((k + k') / k) + B * ((k + k') / k') + 2 * X + 2 * Y + T := by
  have hM : 0 < k + k' := add_pos hk hk'
  have e1 : (k + k') / k * (A + 2 * (k / (k + k')) * X + (k / (k + k')) ^ 2 * T)
      = A * ((k + k') / k) + 2 * X + k / (k + k') * T := by
    field_simp
  have e2 : (k + k') / k' * (B + 2 * (k' / (k + k')) * Y + (k' / (k + k')) ^ 2 * T)
      = B * ((k + k') / k') + 2 * Y + k' / (k + k') * T := by
    field_simp
  have g1 := mul_lt_mul_of_pos_left h1 (div_pos hM hk)
  have g2 := mul_lt_mul_of_pos_left h2 (div_pos hM hk')
  rw [e1] at g1
  rw [e2] at g2
  have e3 : k / (k + k') * T + k' / (k + k') * T = T := by
    rw [← add_mul, ← add_div, div_self hM.ne', one_mul]
  have e4 : 4 ≤ (k + k') / k + (k + k') / k' := by
    rw [div_add_div _ _ hk.ne' hk'.ne', le_div_iff₀ (mul_pos hk hk')]
    nlinarith [sq_nonneg (k - k')]
  linarith

namespace WG

variable {V : Type*} [Fintype V] (W : WG V)

/-- The edge form of `f + t g`. -/
private theorem Q_add_smul_self (f g : V → ℝ) (t : ℝ) :
    W.Q (fun v => f v + t * g v) (fun v => f v + t * g v)
      = W.Q f f + 2 * t * W.Q f g + t ^ 2 * W.Q g g := by
  simp only [Q_add_left, Q_add_right, Q_smul_left, Q_smul_right]
  rw [W.Q_comm g f]
  ring

/-- `Dense` for the fractional half `a + t z`. -/
private theorem half_ineq (h : W.Dense) {a z : V → ℝ} {t : ℝ} (ha : ∀ v, 0 ≤ a v)
    (hz : ∀ v, 0 ≤ z v) (haz : ∀ v, a v + z v ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hm : W.mass a + t * W.mass z = 1 / 2) :
    1 / 25 < W.Q a a + 2 * t * W.Q a z + t ^ 2 * W.Q z z := by
  rw [← Q_add_smul_self]
  refine h _ (fun v => add_nonneg (ha v) (mul_nonneg ht0 (hz v))) (fun v => ?_) ?_
  · have := mul_le_of_le_one_left (hz v) ht1
    linarith [haz v]
  · rw [mass_add, mass_smul, hm]

/-- Two complementary halves `a + τ z` and `b + (1-τ) z`, added with weights `1/τ`, `1/(1-τ)`. -/
theorem bisection (h : W.Dense) {a b z : V → ℝ} (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, 0 ≤ b v)
    (hz : ∀ v, 0 ≤ z v) (habz : ∀ v, a v + b v + z v = 1) (hma : W.mass a < 1 / 2)
    (hmb : W.mass b < 1 / 2) :
    4 / 25 < W.Q a a * (W.mass z / (1 / 2 - W.mass a)) + W.Q b b * (W.mass z / (1 / 2 - W.mass b))
      + 2 * W.Q a z + 2 * W.Q b z + W.Q z z := by
  have hsum : W.mass a + W.mass b + W.mass z = 1 := by
    rw [← mass_add, ← mass_add, show (fun v => a v + b v + z v) = fun _ => (1 : ℝ) from
      funext habz, mass_const]
  have hM : W.mass z = (1 / 2 - W.mass a) + (1 / 2 - W.mass b) := by linarith
  have hk : 0 < 1 / 2 - W.mass a := sub_pos.2 hma
  have hk' : 0 < 1 / 2 - W.mass b := sub_pos.2 hmb
  have h1 := W.half_ineq h (t := (1 / 2 - W.mass a) / ((1 / 2 - W.mass a) + (1 / 2 - W.mass b)))
    ha hz (fun v => by linarith [habz v, hb v]) (by positivity)
    ((div_le_one (add_pos hk hk')).2 (by linarith))
    (by rw [hM, div_mul_cancel₀ _ (add_pos hk hk').ne']; ring)
  have h2 := W.half_ineq h (t := (1 / 2 - W.mass b) / ((1 / 2 - W.mass a) + (1 / 2 - W.mass b)))
    hb hz (fun v => by linarith [habz v, ha v]) (by positivity)
    ((div_le_one (add_pos hk hk')).2 (by linarith))
    (by rw [hM, div_mul_cancel₀ _ (add_pos hk hk').ne']; ring)
  rw [hM]
  exact bisection_real hk hk' h1 h2

/-- Lemma A.2, first assertion: `|z| = k + k'`. -/
theorem bisection_mass {a b z : V → ℝ} (habz : ∀ v, a v + b v + z v = 1) :
    W.mass z = (1 / 2 - W.mass a) + (1 / 2 - W.mass b) := by
  have h1 : W.mass a + W.mass b + W.mass z = 1 := by
    rw [← mass_add, ← mass_add, show (fun v => a v + b v + z v) = fun _ => (1 : ℝ) from
      funext habz, mass_const]
  linarith

/-- The vertices adjacent neither to `x` nor to `y`. -/
noncomputable def Z (x y : V) : Finset V :=
  univ.filter (fun v => ¬ W.G.Adj x v ∧ ¬ W.G.Adj y v)

/-- The neighbourhoods of the ends of an edge and the rest form a partition. -/
private theorem ind_split {x y : V} (hxy : W.G.Adj x y) (v : V) :
    ind (W.N x) v + ind (W.N y) v + ind (W.Z x y) v = 1 := by
  by_cases h1 : W.G.Adj x v
  · have h2 : ¬ W.G.Adj y v := fun h2 => W.tri x y v hxy h2 h1
    simp [ind, N, Z, h1, h2]
  · by_cases h2 : W.G.Adj y v <;> simp [ind, N, Z, h1, h2]

theorem mass_Z {x y : V} (hxy : W.G.Adj x y) : W.mass (ind (W.Z x y)) = 1 / 5 + W.D x + W.D y := by
  have hsum : W.d x + W.d y + W.mass (ind (W.Z x y)) = 1 := by
    rw [d_eq_mass, d_eq_mass, ← mass_add, ← mass_add,
      show (fun v => ind (W.N x) v + ind (W.N y) v + ind (W.Z x y) v) = fun _ => (1 : ℝ) from
        funext (W.ind_split hxy), mass_const]
  unfold D
  linarith

/-- A neighbourhood spans no edges. -/
private theorem Q_N_self (x : V) : W.Q (ind (W.N x)) (ind (W.N x)) = 0 := by
  refine W.Q_eq_zero fun u v huv => ?_
  by_cases hu : W.G.Adj x u
  · exact Or.inr (ind_of_notMem fun hv => W.tri x u v hu huv (W.mem_N.1 hv))
  · exact Or.inl (ind_of_notMem fun h => hu (W.mem_N.1 h))

/-- Outside the neighbourhoods of an edge there is little deficit and there are few edges. -/
theorem edge_ineq (h : W.Dense) {x y : V} (hxy : W.G.Adj x y) :
    W.mass (fun v => ind (W.Z x y) v * W.D v) + W.Q (ind (W.Z x y)) (ind (W.Z x y)) / 2
      < 2 / 5 * (W.D x + W.D y) := by
  have hx := W.d_lt h x
  have hy := W.d_lt h y
  have hb := W.bisection h (ind_nonneg (W.N x)) (ind_nonneg (W.N y)) (ind_nonneg (W.Z x y))
    (W.ind_split hxy) (by rw [← d_eq_mass]; linarith) (by rw [← d_eq_mass]; linarith)
  rw [Q_N_self, Q_N_self, zero_mul, zero_mul] at hb
  -- the degrees over `Z`
  have hdeg : W.mass (fun v => ind (W.Z x y) v * W.d v) = W.Q (ind (W.N x)) (ind (W.Z x y))
      + W.Q (ind (W.N y)) (ind (W.Z x y)) + W.Q (ind (W.Z x y)) (ind (W.Z x y)) := by
    rw [← Q_one_left, ← Q_add_left, ← Q_add_left,
      show (fun v => ind (W.N x) v + ind (W.N y) v + ind (W.Z x y) v) = fun _ => (1 : ℝ) from
        funext (W.ind_split hxy)]
  have hD : W.mass (fun v => ind (W.Z x y) v * W.D v) =
      2 / 5 * W.mass (ind (W.Z x y)) - W.mass (fun v => ind (W.Z x y) v * W.d v) := by
    rw [← mass_smul, ← mass_sub]
    exact congrArg W.mass (funext fun v => by unfold D; ring)
  rw [hD, hdeg, W.mass_Z hxy]
  linarith

/-- The weighted number of (ordered) bad adjacent pairs of a five-class map. -/
noncomputable def Bad (c : V → Fin 5) : ℝ :=
  ∑ u, ∑ v, if W.G.Adj u v then W.μ u * W.μ v * wt (c u) (c v) else 0

private theorem ind_cls (c : V → Fin 5) (i : Fin 5) (v : V) :
    ind (cls c i) v = if c v = i then 1 else 0 := by
  simp [ind, cls]

/-- The indicator of the union of the classes `m + 1` and `m + 4`. -/
private noncomputable def pr (c : V → Fin 5) (m : Fin 5) (v : V) : ℝ :=
  ind (cls c (m + 1)) v + ind (cls c (m + 4)) v

private theorem pr_nonneg (c : V → Fin 5) (m : Fin 5) (v : V) : 0 ≤ pr c m v :=
  add_nonneg (ind_nonneg _ v) (ind_nonneg _ v)

private theorem mass_pr (c : V → Fin 5) (m : Fin 5) :
    W.mass (pr c m) = W.mass (ind (cls c (m + 1))) + W.mass (ind (cls c (m + 4))) :=
  W.mass_add _ _

/-- The two pairs `m`, `m + 1` and the class `m + 3` form a partition. -/
private theorem pr_split (c : V → Fin 5) (m : Fin 5) (v : V) :
    pr c m v + pr c (m + 1) v + ind (cls c (m + 3)) v = 1 := by
  have key : ∀ i m : Fin 5, ((if i = m + 1 then 1 else 0) + (if i = m + 4 then 1 else 0))
      + ((if i = m + 1 + 1 then 1 else 0) + (if i = m + 1 + 4 then 1 else 0))
      + (if i = m + 3 then 1 else 0) = (1 : ℕ) := by decide
  have := congrArg (Nat.cast : ℕ → ℝ) (key (c v) m)
  simp only [pr, ind_cls]
  exact_mod_cast this

/-- Every ordered pair of classes lies in as many pairs `{m + 1, m + 4}` as its weight says. -/
private theorem sum_pr_mul_pr (c : V → Fin 5) (u v : V) :
    ∑ m, pr c m u * pr c m v = wt (c u) (c v) := by
  have key : ∀ i j : Fin 5,
      ∑ m : Fin 5, ((if i = m + 1 then 1 else 0) + (if i = m + 4 then 1 else 0))
        * ((if j = m + 1 then 1 else 0) + (if j = m + 4 then 1 else 0))
      = (if i = j then 2 else if j = i + 2 ∨ j = i + 3 then 1 else 0 : ℕ) := by decide
  have := congrArg (Nat.cast : ℕ → ℝ) (key (c u) (c v))
  simp only [pr, ind_cls, wt]
  exact_mod_cast this

private theorem sum_Q_pr (c : V → Fin 5) : ∑ m, W.Q (pr c m) (pr c m) = W.Bad c := by
  simp only [Q_eq_sum, Bad]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with h
  · rw [← sum_pr_mul_pr, mul_sum]
    exact sum_congr rfl fun m _ => by ring
  · simp

private theorem sum_Q_cls (c : V → Fin 5) :
    ∑ m : Fin 5, W.Q (fun _ => 1) (ind (cls c (m + 3))) = W.Q (fun _ => 1) (fun _ => 1) := by
  have hperm : ∑ m : Fin 5, W.Q (fun _ => 1) (ind (cls c (m + 3)))
      = ∑ i, W.Q (fun _ => 1) (ind (cls c i)) :=
    Equiv.sum_comp (Equiv.addRight (3 : Fin 5)) fun i => W.Q (fun _ => 1) (ind (cls c i))
  rw [hperm]
  simp only [Q_one_left]
  rw [← mass_sum]
  refine congrArg W.mass (funext fun v => ?_)
  rw [← sum_mul]
  simp [ind_cls]

/-- The bisection lemma for the pairs `m` and `m + 1`. -/
private theorem five_step (h : W.Dense) (c : V → Fin 5)
    (hs : ∀ m, W.mass (pr c m) < 1 / 2) (m : Fin 5) :
    4 / 25 < W.Q (pr c m) (pr c m) * (W.mass (ind (cls c (m + 3))) / (1 / 2 - W.mass (pr c m)))
      + W.Q (pr c (m + 1)) (pr c (m + 1))
        * (W.mass (ind (cls c (m + 3))) / (1 / 2 - W.mass (pr c (m + 1))))
      + 2 * W.Q (fun _ => 1) (ind (cls c (m + 3))) := by
  have hb := W.bisection h (pr_nonneg c m) (pr_nonneg c (m + 1)) (ind_nonneg (cls c (m + 3)))
    (pr_split c m) (hs m) (hs (m + 1))
  have h1 : W.Q (fun _ => 1) (ind (cls c (m + 3))) = W.Q (pr c m) (ind (cls c (m + 3)))
      + W.Q (pr c (m + 1)) (ind (cls c (m + 3)))
      + W.Q (ind (cls c (m + 3))) (ind (cls c (m + 3))) := by
    rw [← Q_add_left, ← Q_add_left,
      show (fun v => pr c m v + pr c (m + 1) v + ind (cls c (m + 3)) v) = fun _ => (1 : ℝ) from
        funext (pr_split c m)]
  have h0 : 0 ≤ W.Q (ind (cls c (m + 3))) (ind (cls c (m + 3))) :=
    W.Q_nonneg (ind_nonneg _) (ind_nonneg _)
  rw [h1]
  linarith

/-- The five-class inequality. -/
theorem five_class (h : W.Dense) (c : V → Fin 5) {Ω : ℝ}
    (hs : ∀ m, W.mass (ind (cls c (m + 1))) + W.mass (ind (cls c (m + 4))) < 1 / 2)
    (hΩ : ∀ m, W.mass (ind (cls c (m + 2))) + W.mass (ind (cls c (m + 3))) ≤
      Ω * (1 / 2 - W.mass (ind (cls c (m + 1))) - W.mass (ind (cls c (m + 4))))) :
    2 * W.mass W.D < Ω * W.Bad c := by
  have hs' : ∀ m, W.mass (pr c m) < 1 / 2 := fun m => by rw [mass_pr]; exact hs m
  -- the sum of the five bisection inequalities
  have hsum := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin 5)) fun m _ => W.five_step h c hs' m
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_Q_cls] at hsum
  -- each pair occurs for `m` and for `m + 1`
  have hshift : ∑ m : Fin 5, W.Q (pr c (m + 1)) (pr c (m + 1))
        * (W.mass (ind (cls c (m + 3))) / (1 / 2 - W.mass (pr c (m + 1))))
      = ∑ m : Fin 5, W.Q (pr c m) (pr c m)
        * (W.mass (ind (cls c (m + 2))) / (1 / 2 - W.mass (pr c m))) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 5)) fun m => W.Q (pr c m) (pr c m)
        * (W.mass (ind (cls c (m + 2))) / (1 / 2 - W.mass (pr c m)))]
    refine sum_congr rfl fun m _ => ?_
    have : m + 3 = m + 1 + 2 := by revert m; decide
    simp only [Equiv.coe_addRight, this]
  have hle : ∑ m : Fin 5, W.Q (pr c m) (pr c m)
          * (W.mass (ind (cls c (m + 3))) / (1 / 2 - W.mass (pr c m)))
        + ∑ m : Fin 5, W.Q (pr c m) (pr c m)
          * (W.mass (ind (cls c (m + 2))) / (1 / 2 - W.mass (pr c m)))
      ≤ Ω * W.Bad c := by
    rw [← sum_Q_pr, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun m _ => ?_
    have hk : 0 < 1 / 2 - W.mass (pr c m) := sub_pos.2 (hs' m)
    have hc : W.mass (ind (cls c (m + 3))) / (1 / 2 - W.mass (pr c m))
        + W.mass (ind (cls c (m + 2))) / (1 / 2 - W.mass (pr c m)) ≤ Ω := by
      rw [← add_div, div_le_iff₀ hk, mass_pr]
      linarith [hΩ m]
    rw [← mul_add, mul_comm Ω]
    exact mul_le_mul_of_nonneg_left hc (W.Q_nonneg (pr_nonneg c m) (pr_nonneg c m))
  have hcard : ∑ _m : Fin 5, (4 / 25 : ℝ) = 4 / 5 := by
    simp; norm_num
  rw [hshift, hcard] at hsum
  have hD := W.mass_D
  linarith

end WG

end Erdos128

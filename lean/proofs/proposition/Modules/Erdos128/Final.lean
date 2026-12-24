import Erdos128.Structure

/-!
# Step 4: every remaining vertex has a cheap class, and the final contradiction
-/

namespace Erdos128

open Finset
open scoped Classical

/-- `(1 - 10 r) / 4`, the inverse of the factor `Ω` of the five-class inequality. -/
noncomputable def lam (r : ℝ) : ℝ := (1 - 10 * r) / 4

/-- The admissible cost per unit of deficit. -/
noncomputable def bet (r : ℝ) : ℝ := (1 / 5 - r) * lam r - r / 2

/-! ### Polynomial inequalities on `0 ≤ r ≤ 113/5000`

These are (P1)-(P4) of the paper.  Every polynomial is written as a positive number plus a
combination, with positive rational coefficients, of the products `r^i * t^(n-i)`, where
`t = 113/5000 - r`. -/

private theorem lam_pos {r : ℝ} (hr : r ≤ 113 / 5000) : 0 < lam r := by
  unfold lam; linarith

/-- (P1), first part. -/
theorem two_bet {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 113 / 5000) : r < 2 * bet r := by
  have key : ∀ t : ℝ, 0 ≤ t → 0 < 1/100 + 2250000/12769 * t^2 + 2522500/12769 * (r * t)
      + 336345/12769 * r^2 := fun t ht => by positivity
  have := key (113 / 5000 - r) (by linarith)
  unfold bet lam; linarith

/-- (P1), second part. -/
theorem ineq_P1 {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 113 / 5000) :
    2 * (1 / 250 - (1 / 5 - r) * r) + r ^ 2 < (1 / 10 - r) * (2 * bet r - r) := by
  have key : ∀ t : ℝ, 0 ≤ t → 0 < 1/2000 + 187500000/1442897 * t^3 + 421250000/1442897 * (r * t^2)
      + 343845000/1442897 * (r^2 * t) + 102880515/1442897 * r^3 := fun t ht => by positivity
  have := key (113 / 5000 - r) (by linarith)
  unfold bet lam; linarith

/-- (P2), first part. -/
theorem two_m {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 113 / 5000) :
    r < 2 * (bet r + lam r * (1 / 10 - 2 * r)) := by
  have key : ∀ t : ℝ, 0 ≤ t → 0 < 1/50 + 3250000/12769 * t^2 + 3675000/12769 * (r * t)
      + 616535/12769 * r^2 := fun t ht => by positivity
  have := key (113 / 5000 - r) (by linarith)
  unfold bet lam; linarith

/-- (P2), second part. -/
theorem ineq_P2 {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 113 / 5000) :
    2 * (1 / 250 - (1 / 5 - r) * r) + r ^ 2 <
      (2 * (bet r + lam r * (1 / 10 - 2 * r)) - r) ^ 2 := by
  have key : ∀ t : ℝ, 0 ≤ t → 0 < 1/2000 + 8750000000000/163047361 * t^4
      + 19462500000000/163047361 * (r * t^3) + 14346962500000/163047361 * (r^2 * t^2)
      + 4224252250000/163047361 * (r^3 * t) + 626475406225/163047361 * r^4 :=
    fun t ht => by positivity
  have := key (113 / 5000 - r) (by linarith)
  unfold bet lam; linarith

/-- (P3), first part, multiplied by `1/10 - r`. -/
theorem four_bet {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 113 / 5000) :
    3 * (1 / 250 - (1 / 5 - r) * r + r / 20) < 4 * bet r * (1 / 10 - r) := by
  have key : ∀ t : ℝ, 0 ≤ t → 0 < 3/2000 + 812500000/1442897 * t^3
      + 1731250000/1442897 * (r * t^2) + 1216535000/1442897 * (r^2 * t)
      + 283356030/1442897 * r^3 := fun t ht => by positivity
  have := key (113 / 5000 - r) (by linarith)
  unfold bet lam; linarith

/-- (P3), second part, multiplied by `1/10 - r`. -/
theorem two_bet_theta {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 113 / 5000) :
    1 / 250 - (1 / 5 - r) * r + r / 20 < (2 * bet r - r) * (1 / 10 - r) := by
  have key : ∀ t : ℝ, 0 ≤ t → 0 < 3/10000 + 712500000/1442897 * t^3
      + 1290000000/1442897 * (r * t^2) + 634035000/1442897 * (r^2 * t)
      + 49320515/1442897 * r^3 := fun t ht => by positivity
  have := key (113 / 5000 - r) (by linarith)
  unfold bet lam; linarith

/-- (P3), third part, multiplied by `(1/10 - r)²`. -/
theorem ineq_P3 {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 113 / 5000) :
    (1 / 250 - (1 / 5 - r) * r) * (1 / 10 - r) ^ 2 <
      (4 * bet r * (1 / 10 - r) - 3 * (1 / 250 - (1 / 5 - r) * r + r / 20)) *
        ((2 * bet r - r) * (1 / 10 - r) - (1 / 250 - (1 / 5 - r) * r + r / 20)) := by
  have key : ∀ t : ℝ, 0 ≤ t → 0 < 1/2000000 + 117187500000000000/2081951752609 * t^6
      + 314687500000000000/2081951752609 * (r * t^5)
      + 318404375000000000/2081951752609 * (r^2 * t^4)
      + 227003631250000000/2081951752609 * (r^3 * t^3)
      + 209580398056250000/2081951752609 * (r^4 * t^2)
      + 137309423209075000/2081951752609 * (r^5 * t)
      + 33932378990455450/2081951752609 * r^6 := fun t ht => by positivity
  have := key (113 / 5000 - r) (by linarith)
  unfold bet lam; linarith

/-- (P4), first part. -/
theorem b_gt {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 113 / 5000) :
    r < bet r + lam r * (3 / 20 - r) / 2 := by
  have key : ∀ t : ℝ, 0 ≤ t → 0 < 1/200 + 1593750/12769 * t^2 + 3479375/25538 * (r * t)
      + 775285/51076 * r^2 := fun t ht => by positivity
  have := key (113 / 5000 - r) (by linarith)
  unfold bet lam; linarith

/-- (P4), second part. -/
theorem ineq_P4 {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 113 / 5000) :
    1 / 250 - (1 / 5 - r) * r <
      (bet r + lam r * (3 / 20 - r) / 2) * (bet r + lam r * (3 / 20 - r) / 2 - r) := by
  have key : ∀ t : ℝ, 0 ≤ t → 0 < 1/25000 + 429101562500/163047361 * t^4
      + 535644531250/163047361 * (r * t^3) + 623386328125/652189444 * (r^2 * t^2)
      + 1238267021875/652189444 * (r^3 * t) + 4200895931225/2608757776 * r^4 :=
    fun t ht => by positivity
  have := key (113 / 5000 - r) (by linarith)
  unfold bet lam; linarith

/-! ### The numerical inequalities for a vertex outside the classes -/

private theorem le_mul_max {x s : ℝ} (hx : 0 ≤ x) : x * s ≤ x * max 0 s :=
  mul_le_mul_of_nonneg_left (le_max_right _ _) hx

private theorem mul_max_nonneg {x s : ℝ} (hx : 0 ≤ x) : 0 ≤ x * max 0 s :=
  mul_nonneg hx (le_max_left _ _)

/-- Numerical inequality for a vertex with one neighbour on the cycle. -/
theorem numeric_one {r A B ah D : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 113 / 5000) (_hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hX : A * (B - r) + B * (A - r) ≤ 1 / 250 - (1 / 5 - r) * r) (hD0 : 0 ≤ D)
    (hD : 2 / 5 - (ah + A + B) - r ≤ D) (hah : ah ≤ 1 / 5 + r) :
    A ≤ bet r + lam r * D ∨ B ≤ bet r + lam r * D := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have hl := lam_pos hr
  have hb := two_bet hr0 hr
  have hlD : 0 ≤ lam r * D := mul_nonneg hl.le hD0
  -- `(2A - r)(2B - r) ≤ 2K + r²`
  have hAB : (2 * A - r) * (2 * B - r) ≤ 2 * (1 / 250 - (1 / 5 - r) * r) + r ^ 2 := by
    linarith
  -- `A, B < 1/20` by (P1)
  have hP1 := ineq_P1 hr0 hr
  have hA' : A < 1 / 20 := by
    by_contra h
    push Not at h
    have : (1 / 10 - r) * (2 * bet r - r) ≤ (2 * A - r) * (2 * B - r) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  have hB' : B < 1 / 20 := by
    by_contra h
    push Not at h
    have : (1 / 10 - r) * (2 * bet r - r) ≤ (2 * B - r) * (2 * A - r) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  -- so `D ≥ 1/10 - 2r` and `A, B > m`, against (P2)
  have hD' : 1 / 10 - 2 * r ≤ D := by linarith
  have hm : lam r * (1 / 10 - 2 * r) ≤ lam r * D := mul_le_mul_of_nonneg_left hD' hl.le
  have hm0 := two_m hr0 hr
  have hP2 := ineq_P2 hr0 hr
  have : (2 * (bet r + lam r * (1 / 10 - 2 * r)) - r) * (2 * (bet r + lam r * (1 / 10 - 2 * r)) - r)
      ≤ (2 * A - r) * (2 * B - r) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  rw [← sq] at this
  linarith

/-- No neighbour on the cycle: the case `a₀ ≥ 1/20`, up to rotation. -/
private theorem zero_big {r a0 a1 a2 a3 a4 : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 113 / 5000)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hX : a0 * max 0 (a1 + a4 - r) + a1 * max 0 (a2 + a0 - r) + a2 * max 0 (a3 + a1 - r)
      + a3 * max 0 (a4 + a2 - r) + a4 * max 0 (a0 + a3 - r) ≤ 1 / 250 - (1 / 5 - r) * r)
    (h1 : 2 * bet r < 2 * a1 + a3 + a4) (h4 : 2 * bet r < 2 * a4 + a1 + a2)
    (h0 : 1 / 20 ≤ a0) : False := by
  set K := 1 / 250 - (1 / 5 - r) * r with hK
  have hX0 := mul_max_nonneg (s := a1 + a4 - r) ha0
  have hX1 := mul_max_nonneg (s := a2 + a0 - r) ha1
  have hX2 := mul_max_nonneg (s := a3 + a1 - r) ha2
  have hX3 := mul_max_nonneg (s := a4 + a2 - r) ha3
  have hX4 := mul_max_nonneg (s := a0 + a3 - r) ha4
  have hK0 : 0 ≤ K := by linarith
  have hd : 0 < 1 / 10 - r := by linarith
  -- `t₀ ≤ θ`, where `t₀ = a₁ + a₄`
  have ht0 : (a1 + a4) * (1 / 10 - r) ≤ K + r / 20 := by
    by_cases h : 2 * (a1 + a4) ≤ r
    · nlinarith
    · push Not at h
      have e0 := le_mul_max (s := a1 + a4 - r) ha0
      have e1 : a1 * (a0 - r) ≤ a1 * max 0 (a2 + a0 - r) :=
        (mul_le_mul_of_nonneg_left (by linarith) ha1).trans (le_mul_max ha1)
      have e4 : a4 * (a0 - r) ≤ a4 * max 0 (a0 + a3 - r) :=
        (mul_le_mul_of_nonneg_left (by linarith) ha4).trans (le_mul_max ha4)
      have e5 : 0 ≤ (a0 - 1 / 20) * (2 * (a1 + a4) - r) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
  have e2 := le_mul_max (s := a3 + a1 - r) ha2
  have e3 := le_mul_max (s := a4 + a2 - r) ha3
  have hX23 : a2 * (a3 + a1 - r) + a3 * (a4 + a2 - r) ≤ K := by linarith
  have h4b := four_bet hr0 hr
  have h2b := two_bet_theta hr0 hr
  have hP3 := ineq_P3 hr0 hr
  rw [← hK] at h4b h2b hP3
  -- `u = (2β - θ - r)(1/10 - r)` and `w = (4β - 3θ)(1/10 - r)`
  set u := (2 * bet r - r) * (1 / 10 - r) - (K + r / 20) with hu
  set w := 4 * bet r * (1 / 10 - r) - 3 * (K + r / 20) with hw
  have hu0 : 0 < u := by linarith
  have hd1 := mul_lt_mul_of_pos_right h1 hd
  have hd4 := mul_lt_mul_of_pos_right h4 hd
  have g2 : u ≤ (a3 + a1 - r) * (1 / 10 - r) := by rw [hu]; linarith
  have g3 : u ≤ (a4 + a2 - r) * (1 / 10 - r) := by rw [hu]; linarith
  have g23 : w ≤ (a2 + a3) * (1 / 10 - r) := by rw [hw]; linarith
  have f2 := mul_le_mul_of_nonneg_left g2 ha2
  have f3 := mul_le_mul_of_nonneg_left g3 ha3
  have f4 : (a2 + a3) * u ≤ K * (1 / 10 - r) := by
    have := mul_le_mul_of_nonneg_right hX23 hd.le
    linarith
  have f5 : w * u ≤ (a2 + a3) * (1 / 10 - r) * u := mul_le_mul_of_nonneg_right g23 hu0.le
  have f6 : (a2 + a3) * u * (1 / 10 - r) ≤ K * (1 / 10 - r) * (1 / 10 - r) :=
    mul_le_mul_of_nonneg_right f4 hd.le
  linarith

/-- No neighbour on the cycle: three consecutive large sums `t₄, t₀, t₁`, up to rotation. -/
private theorem zero_small {r a0 a1 a2 a3 a4 : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 113 / 5000)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hX : a0 * max 0 (a1 + a4 - r) + a1 * max 0 (a2 + a0 - r) + a2 * max 0 (a3 + a1 - r)
      + a3 * max 0 (a4 + a2 - r) + a4 * max 0 (a0 + a3 - r) ≤ 1 / 250 - (1 / 5 - r) * r)
    (h0 : bet r + lam r * (3 / 20 - r) / 2 < a1 + a4)
    (h1 : bet r + lam r * (3 / 20 - r) / 2 < a2 + a0)
    (h4 : bet r + lam r * (3 / 20 - r) / 2 < a0 + a3) : False := by
  have hb := b_gt hr0 hr
  have hP4 := ineq_P4 hr0 hr
  set b := bet r + lam r * (3 / 20 - r) / 2
  have hX0 := mul_max_nonneg (s := a1 + a4 - r) ha0
  have hX2 := mul_max_nonneg (s := a3 + a1 - r) ha2
  have hX3 := mul_max_nonneg (s := a4 + a2 - r) ha3
  have e1 : a1 * (b - r) ≤ a1 * max 0 (a2 + a0 - r) :=
    (mul_le_mul_of_nonneg_left (by linarith) ha1).trans (le_mul_max ha1)
  have e4 : a4 * (b - r) ≤ a4 * max 0 (a0 + a3 - r) :=
    (mul_le_mul_of_nonneg_left (by linarith) ha4).trans (le_mul_max ha4)
  have e5 : b * (b - r) ≤ (a1 + a4) * (b - r) :=
    mul_le_mul_of_nonneg_right h0.le (by linarith)
  linarith

/-- `numeric_zero` in terms of five real numbers. -/
private theorem zero_aux {r D a0 a1 a2 a3 a4 : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 113 / 5000)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hX : a0 * max 0 (a1 + a4 - r) + a1 * max 0 (a2 + a0 - r) + a2 * max 0 (a3 + a1 - r)
      + a3 * max 0 (a4 + a2 - r) + a4 * max 0 (a0 + a3 - r) ≤ 1 / 250 - (1 / 5 - r) * r)
    (hD0 : 0 ≤ D) (hD : 2 / 5 - (a0 + a1 + a2 + a3 + a4) - r ≤ D)
    (h0 : 2 * bet r + lam r * D < 2 * a0 + a2 + a3)
    (h1 : 2 * bet r + lam r * D < 2 * a1 + a3 + a4)
    (h2 : 2 * bet r + lam r * D < 2 * a2 + a4 + a0)
    (h3 : 2 * bet r + lam r * D < 2 * a3 + a0 + a1)
    (h4 : 2 * bet r + lam r * D < 2 * a4 + a1 + a2) : False := by
  have hl := lam_pos hr
  have hlD : 0 ≤ lam r * D := mul_nonneg hl.le hD0
  by_cases s0 : 1 / 20 ≤ a0
  · exact zero_big hr0 hr ha0 ha1 ha2 ha3 ha4 (by linarith) (by linarith) (by linarith) s0
  by_cases s1 : 1 / 20 ≤ a1
  · exact zero_big hr0 hr ha1 ha2 ha3 ha4 ha0 (by linarith) (by linarith) (by linarith) s1
  by_cases s2 : 1 / 20 ≤ a2
  · exact zero_big hr0 hr ha2 ha3 ha4 ha0 ha1 (by linarith) (by linarith) (by linarith) s2
  by_cases s3 : 1 / 20 ≤ a3
  · exact zero_big hr0 hr ha3 ha4 ha0 ha1 ha2 (by linarith) (by linarith) (by linarith) s3
  by_cases s4 : 1 / 20 ≤ a4
  · exact zero_big hr0 hr ha4 ha0 ha1 ha2 ha3 (by linarith) (by linarith) (by linarith) s4
  push Not at s0 s1 s2 s3 s4
  have hD' : lam r * (3 / 20 - r) ≤ lam r * D := mul_le_mul_of_nonneg_left (by linarith) hl.le
  -- the indices `j` with `t_j ≤ b` lie in a set of two consecutive indices
  by_cases t0 : bet r + lam r * (3 / 20 - r) / 2 < a1 + a4
  · by_cases t1 : bet r + lam r * (3 / 20 - r) / 2 < a2 + a0
    · by_cases t2 : bet r + lam r * (3 / 20 - r) / 2 < a3 + a1
      · exact zero_small hr0 hr ha1 ha2 ha3 ha4 ha0 (by linarith) (by linarith) (by linarith)
          (by linarith)
      · push Not at t2
        exact zero_small hr0 hr ha0 ha1 ha2 ha3 ha4 (by linarith) (by linarith) (by linarith)
          (by linarith)
    · push Not at t1
      exact zero_small hr0 hr ha4 ha0 ha1 ha2 ha3 (by linarith) (by linarith) (by linarith)
        (by linarith)
  · push Not at t0
    by_cases t1 : bet r + lam r * (3 / 20 - r) / 2 < a2 + a0
    · exact zero_small hr0 hr ha2 ha3 ha4 ha0 ha1 (by linarith) (by linarith) (by linarith)
        (by linarith)
    · push Not at t1
      exact zero_small hr0 hr ha3 ha4 ha0 ha1 ha2 (by linarith) (by linarith) (by linarith)
        (by linarith)

/-- Numerical inequality for a vertex with no neighbour on the cycle. -/
theorem numeric_zero {r D : ℝ} {a : Fin 5 → ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 113 / 5000)
    (ha : ∀ j, 0 ≤ a j)
    (hX : ∑ j, a j * max 0 (a (j + 1) + a (j + 4) - r) ≤ 1 / 250 - (1 / 5 - r) * r) (hD0 : 0 ≤ D)
    (hD : 2 / 5 - ∑ j, a j - r ≤ D) :
    ∃ j, 2 * a j + a (j + 2) + a (j + 3) ≤ 2 * bet r + lam r * D := by
  by_contra hc
  push Not at hc
  rw [Fin.sum_univ_five] at hX hD
  exact zero_aux hr0 hr (ha 0) (ha 1) (ha 2) (ha 3) (ha 4) hX hD0 hD (hc 0) (hc 1) (hc 2) (hc 3)
    (hc 4)

/-! ### Sums over the five classes -/

/-- A sum over the five classes, starting at the class `m`. -/
private theorem sum_rot (f : Fin 5 → ℝ) (m : Fin 5) :
    ∑ j, f j = f m + f (m + 1) + f (m + 2) + f (m + 3) + f (m + 4) := by
  rw [← Equiv.sum_comp (Equiv.addLeft m) f, Fin.sum_univ_five]
  simp

/-- `numeric_one` for a function on the classes that vanishes on the classes `i ± 1`. -/
private theorem one_aux {r D : ℝ} {a : Fin 5 → ℝ} {i : Fin 5} (hr0 : 0 ≤ r) (hr : r ≤ 113 / 5000)
    (ha : ∀ j, 0 ≤ a j)
    (hX : ∑ j, a j * max 0 (a (j + 1) + a (j + 4) - r) ≤ 1 / 250 - (1 / 5 - r) * r) (hD0 : 0 ≤ D)
    (hD : 2 / 5 - ∑ j, a j - r ≤ D) (h1 : a (i + 1) = 0) (h4 : a (i + 4) = 0)
    (hi : a i ≤ 1 / 5 + r) :
    ∃ j, 2 * a j + a (j + 2) + a (j + 3) ≤ bet r + lam r * D := by
  have ix : ∀ i : Fin 5, i + 1 + 2 = i + 3 ∧ i + 1 + 3 = i + 4 ∧ i + 4 + 2 = i + 1 ∧
      i + 4 + 3 = i + 2 ∧ i + 2 + 1 = i + 3 ∧ i + 2 + 4 = i + 1 ∧ i + 3 + 1 = i + 4 ∧
      i + 3 + 4 = i + 2 := by decide
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := ix i
  rw [sum_rot _ i] at hX hD
  simp only [e5, e6, e7, e8, h1, h4, zero_mul, add_zero, zero_add] at hX hD
  have f0 := mul_max_nonneg (s := 0 - r) (ha i)
  have f2 := le_mul_max (s := a (i + 3) - r) (ha (i + 2))
  have f3 := le_mul_max (s := a (i + 2) - r) (ha (i + 3))
  have hX' : a (i + 2) * (a (i + 3) - r) + a (i + 3) * (a (i + 2) - r) ≤
      1 / 250 - (1 / 5 - r) * r := by linarith
  rcases numeric_one hr0 hr (ha (i + 2)) (ha (i + 3)) (D := D) (ah := a i) hX' hD0
    (by linarith) hi with h | h
  · exact ⟨i + 4, by rw [e3, e4, h1, h4]; linarith⟩
  · exact ⟨i + 1, by rw [e1, e2, h1, h4]; linarith⟩

private theorem sum_wt (i : Fin 5) (x : Fin 5 → ℝ) :
    ∑ j, wt i j * x j = 2 * x i + x (i + 2) + x (i + 3) := by
  have h1 : ∀ i : Fin 5, i ≠ i + 1 ∧ i ≠ i + 2 ∧ i ≠ i + 3 ∧ i ≠ i + 4 ∧
      ¬ (i + 1 = i + 2 ∨ i + 1 = i + 3) ∧ ¬ (i + 4 = i + 2 ∨ i + 4 = i + 3) := by decide
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h1 i
  rw [sum_rot _ i]
  simp only [wt, ite_true, ite_eq_right e1, ite_eq_right e2, ite_eq_right e3, ite_eq_right e4,
    ite_eq_right e5, ite_eq_right e6, true_or, or_true]
  ring

private theorem wt_nonneg (i j : Fin 5) : 0 ≤ wt i j := by
  unfold wt; split_ifs <;> norm_num

private theorem wt_le_two (i j : Fin 5) : wt i j ≤ 2 := by
  unfold wt; split_ifs <;> norm_num

private theorem wt_comm (i j : Fin 5) : wt i j = wt j i := by
  have h1 : ∀ i j : Fin 5,
      (i = j ↔ j = i) ∧ ((j = i + 2 ∨ j = i + 3) ↔ (i = j + 2 ∨ i = j + 3)) := by decide
  unfold wt
  simp only [(h1 i j).1, (h1 i j).2]

private theorem wt_succ {i j : Fin 5} (h : j = i + 1 ∨ j = i + 4) : wt i j = 0 := by
  have h1 : ∀ i j : Fin 5, (j = i + 1 ∨ j = i + 4) → ¬ i = j ∧ ¬ (j = i + 2 ∨ j = i + 3) := by
    decide
  unfold wt
  rw [ite_eq_right (h1 i j h).1, ite_eq_right (h1 i j h).2]

namespace WG

variable {V : Type*} [Fintype V] {W : WG V} {p : Fin 5 → V}

/-! ### Every vertex of `R` has a cheap class -/

/-- A neighbour of `p i` has no neighbour in a class contained in the neighbourhood of `p i`. -/
private theorem a_eq_zero {i j : Fin 5} {v : V} (hi : W.G.Adj (p i) v)
    (hj : ∀ u ∈ W.C p j, W.G.Adj (p i) u) : W.a p v j = 0 := by
  unfold a nb
  refine sum_eq_zero fun u _ => ?_
  split_ifs with hvu
  · rw [ind_of_notMem fun hu => W.tri _ _ _ hi hvu (hj u hu), mul_zero]
  · rfl

/-- Every vertex outside the classes can be added to some class at small cost. -/
theorem exists_class (h : W.Dense) (he : W.mass W.D ≤ 1 / 250) (hp : W.IsPent p)
    (hS : ∑ i, W.D (p i) ≤ 79 / 500)
    (hmin : ∀ p', W.IsPent p' → ∑ i, W.D (p i) ≤ ∑ i, W.D (p' i)) {v : V} (hv : v ∈ W.R p) :
    ∃ j, 2 * W.a p v j + W.a p v (j + 2) + W.a p v (j + 3) ≤
      bet (W.mass (ind (W.R p))) * W.q p v + lam (W.mass (ind (W.R p))) * W.D v := by
  have hr0 : 0 ≤ W.mass (ind (W.R p)) := W.mass_nonneg (ind_nonneg _)
  have hrS := r_le_S hp
  have hS' := S_lt h he hp hS hmin
  have hD0 : 0 ≤ W.D v := (W.D_pos h v).le
  have ha : ∀ j, 0 ≤ W.a p v j := fun j => W.nb_nonneg (ind_nonneg _) v
  have hD := D_ge_sub hp v
  have hRD : 0 ≤ W.mass (fun u => ind (W.R p) u * W.D u) :=
    W.mass_nonneg fun u => mul_nonneg (ind_nonneg _ u) (W.D_pos h u).le
  have hm := mass_D_ge h hp hmin v
  have hle := C_le h hp
  set r := W.mass (ind (W.R p))
  have hr1 : r ≤ 113 / 5000 := by linarith
  have hX : ∑ j, W.a p v j * max 0 (W.a p v (j + 1) + W.a p v (j + 4) - r) ≤
      1 / 250 - (1 / 5 - r) * r := by
    have : (1 / 5 - r) * r ≤ (1 / 5 - r) * ∑ i, W.D (p i) :=
      mul_le_mul_of_nonneg_left hrS (by linarith)
    linarith
  rcases R_cases hp hv with ⟨hq, _⟩ | ⟨i, hq, hi, _⟩
  · obtain ⟨j, hj⟩ := numeric_zero hr0 hr1 ha hX hD0 hD
    exact ⟨j, by rw [hq]; linarith⟩
  · have ix : ∀ i : Fin 5, i + 1 + 4 = i ∧ i + 4 + 1 = i := by decide
    have h1 : W.a p v (i + 1) = 0 := a_eq_zero hi fun u hu => by
      have := (mem_filter.1 hu).2.2
      rwa [(ix i).1] at this
    have h4 : W.a p v (i + 4) = 0 := a_eq_zero hi fun u hu => by
      have := (mem_filter.1 hu).2.1
      rwa [(ix i).2] at this
    obtain ⟨j, hj⟩ := one_aux hr0 hr1 ha hX hD0 hD h1 h4
      ((W.nb_le_mass (ind_nonneg _) v).trans (hle i))
    exact ⟨j, by rw [hq]; linarith⟩

/-! ### Counting the bad pairs -/

/-- A vertex lies in some class or in `R`. -/
private theorem mem_C_or_R (W : WG V) (p : Fin 5 → V) (v : V) :
    (∃ i, v ∈ W.C p i) ∨ v ∈ W.R p := by
  by_cases h : ∃ i, v ∈ W.C p i
  · exact Or.inl h
  · push Not at h
    exact Or.inr (mem_filter.2 ⟨mem_univ _, h⟩)

/-- The classes do not meet `R`. -/
private theorem notMem_R {v : V} {i : Fin 5} (h : v ∈ W.C p i) : v ∉ W.R p :=
  fun hR => (mem_filter.1 hR).2 i h

private theorem sum_wt_C (hp : W.IsPent p) {v : V} {i : Fin 5} (hv : v ∈ W.C p i) (k : Fin 5) :
    ∑ j, wt k j * ind (W.C p j) v = wt k i := by
  rw [sum_eq_single i]
  · rw [ind_of_mem hv, mul_one]
  · intro j _ hj
    rw [ind_of_notMem fun h => hj (C_disj hp h hv), mul_zero]
  · intro h; exact absurd (mem_univ _) h

/-- Pointwise bound for the weight of an adjacent pair: pairs inside the classes do not count. -/
private theorem wt_le (hp : W.IsPent p) (c : V → Fin 5) (hc : ∀ j, ∀ v ∈ W.C p j, c v = j)
    {u v : V} (huv : W.G.Adj u v) :
    wt (c u) (c v) ≤ ind (W.R p) u * (∑ j, wt (c u) j * ind (W.C p j) v)
      + ind (W.R p) v * (∑ j, wt (c v) j * ind (W.C p j) u)
      + 2 * (ind (W.R p) u * ind (W.R p) v) := by
  rcases mem_C_or_R W p u with ⟨i, hi⟩ | hu
  · rcases mem_C_or_R W p v with ⟨j, hj⟩ | hv
    · rw [ind_of_notMem (notMem_R hi), ind_of_notMem (notMem_R hj), hc i u hi, hc j v hj,
        wt_succ (C_adj hp hi hj huv)]
      simp
    · rw [ind_of_notMem (notMem_R hi), ind_of_mem hv, sum_wt_C hp hi, hc i u hi, wt_comm]
      simp
  · rcases mem_C_or_R W p v with ⟨j, hj⟩ | hv
    · rw [ind_of_notMem (notMem_R hj), ind_of_mem hu, sum_wt_C hp hj, hc j v hj]
      simp
    · rw [ind_of_mem hu, ind_of_mem hv]
      have h1 : 0 ≤ ∑ j, wt (c u) j * ind (W.C p j) v :=
        sum_nonneg fun j _ => mul_nonneg (wt_nonneg _ _) (ind_nonneg _ _)
      have h2 : 0 ≤ ∑ j, wt (c v) j * ind (W.C p j) u :=
        sum_nonneg fun j _ => mul_nonneg (wt_nonneg _ _) (ind_nonneg _ _)
      have h3 := wt_le_two (c u) (c v)
      linarith

/-- The weight of the ordered pairs from `R` to the classes. -/
private theorem sum_R_C (c : V → Fin 5) :
    (∑ u, ∑ v, if W.G.Adj u v then
        W.μ u * W.μ v * (ind (W.R p) u * ∑ j, wt (c u) j * ind (W.C p j) v) else 0) =
      W.mass (fun v => ind (W.R p) v *
        (2 * W.a p v (c v) + W.a p v (c v + 2) + W.a p v (c v + 3))) := by
  unfold mass
  refine sum_congr rfl fun u _ => ?_
  have h1 : W.nb (fun v => ∑ j, wt (c u) j * ind (W.C p j) v) u =
      2 * W.a p u (c u) + W.a p u (c u + 2) + W.a p u (c u + 3) := by
    rw [W.nb_sum univ (fun j v => wt (c u) j * ind (W.C p j) v) u,
      ← sum_wt (c u) (fun j => W.a p u j)]
    exact sum_congr rfl fun j _ => W.nb_smul _ _ _
  beta_reduce
  rw [← h1, nb, mul_sum, mul_sum]
  exact sum_congr rfl fun v _ => by split_ifs <;> ring

/-- Number of bad pairs of a map that extends the five classes. -/
theorem bad_le (hp : W.IsPent p) (c : V → Fin 5) (hc : ∀ j, ∀ v ∈ W.C p j, c v = j) :
    W.Bad c ≤ 2 * W.mass (fun v => ind (W.R p) v *
      (2 * W.a p v (c v) + W.a p v (c v + 2) + W.a p v (c v + 3))) + W.mass (ind (W.R p)) ^ 2 := by
  have h2 : (∑ u, ∑ v, if W.G.Adj u v then
        W.μ u * W.μ v * (ind (W.R p) v * ∑ j, wt (c v) j * ind (W.C p j) u) else 0) =
      W.mass (fun v => ind (W.R p) v *
        (2 * W.a p v (c v) + W.a p v (c v + 2) + W.a p v (c v + 3))) := by
    rw [← sum_R_C, sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp only [W.G.adj_comm v u, mul_comm (W.μ v) (W.μ u)]
  have h3 : (∑ u, ∑ v, if W.G.Adj u v then
        W.μ u * W.μ v * (2 * (ind (W.R p) u * ind (W.R p) v)) else 0) =
      2 * W.Q (ind (W.R p)) (ind (W.R p)) := by
    rw [Q_eq_sum, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun v _ => by split_ifs <;> ring
  have hM := W.mantel (ind_nonneg (W.R p))
  have hB : W.Bad c ≤ (∑ u, ∑ v, if W.G.Adj u v then
        W.μ u * W.μ v * (ind (W.R p) u * ∑ j, wt (c u) j * ind (W.C p j) v) else 0)
      + (∑ u, ∑ v, if W.G.Adj u v then
        W.μ u * W.μ v * (ind (W.R p) v * ∑ j, wt (c v) j * ind (W.C p j) u) else 0)
      + (∑ u, ∑ v, if W.G.Adj u v then
        W.μ u * W.μ v * (2 * (ind (W.R p) u * ind (W.R p) v)) else 0) := by
    simp only [Bad, ← sum_add_distrib]
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    split_ifs with huv
    · rw [← mul_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (wt_le hp c hc huv)
        (mul_nonneg (W.μ_nonneg u) (W.μ_nonneg v))
    · simp
  rw [sum_R_C, h2, h3] at hB
  linarith

/-! ### The final contradiction -/

/-- The classes of a map to `Fin 5` have total mass one. -/
private theorem sum_mass_cls (c : V → Fin 5) : ∑ j, W.mass (ind (cls c j)) = 1 := by
  rw [← W.mass_sum, ← W.mass_const 1]
  congr 1
  funext v
  rw [sum_eq_single (c v)]
  · exact ind_of_mem (by simp [cls])
  · intro j _ hj
    exact ind_of_notMem fun h => hj (mem_filter.1 h).2.symm
  · intro h; exact absurd (mem_univ _) h

/-- The five classes and `R` have total mass one. -/
private theorem sum_mass_C (hp : W.IsPent p) :
    ∑ j, W.mass (ind (W.C p j)) + W.mass (ind (W.R p)) = 1 := by
  rw [← W.mass_sum, ← W.mass_add, ← W.mass_const 1]
  congr 1
  funext v
  exact sum_ind hp v

/-- The masses of the classes of a map that extends the classes of the pentagon. -/
private theorem cls_bounds (h : W.Dense) (hp : W.IsPent p) (c : V → Fin 5)
    (hc : ∀ j, ∀ v ∈ W.C p j, c v = j) (m : Fin 5) :
    1 / 5 - W.mass (ind (W.R p)) ≤ W.mass (ind (cls c m)) ∧
      W.mass (ind (cls c (m + 1))) + W.mass (ind (cls c (m + 4))) <
        2 / 5 + W.mass (ind (W.R p)) := by
  have hle : ∀ j, W.mass (ind (W.C p j)) ≤ W.mass (ind (cls c j)) := fun j =>
    W.mass_mono fun v => by
      by_cases hv : v ∈ W.C p j
      · rw [ind_of_mem hv, ind_of_mem (show v ∈ cls c j from mem_filter.2 ⟨mem_univ _, hc j v hv⟩)]
      · rw [ind_of_notMem hv]; exact ind_nonneg _ _
  refine ⟨(C_ge h hp m).trans (hle m), ?_⟩
  have h1 := sum_mass_cls (W := W) c
  have h2 := sum_mass_C hp
  rw [sum_rot _ m] at h1 h2
  have h3 := C_add_C_le hp m
  have h4 := W.d_lt h (p m)
  linarith [hle m, hle (m + 2), hle (m + 3)]

/-- The weighted theorem: total deficit at most `1/250` is incompatible with `Dense`. -/
theorem not_dense (he : W.mass W.D ≤ 1 / 250) : ¬ W.Dense := by
  intro h
  obtain ⟨p, hp, hS, hmin⟩ := W.exists_min_pentagon h he
  -- the class map: `C p j` goes to `j`, a vertex of `R` goes to a cheap class
  have hcl : ∀ v, ∃ j, (∀ i, v ∈ W.C p i → j = i) ∧ (v ∈ W.R p →
      2 * W.a p v j + W.a p v (j + 2) + W.a p v (j + 3) ≤
        bet (W.mass (ind (W.R p))) * W.q p v + lam (W.mass (ind (W.R p))) * W.D v) := by
    intro v
    rcases mem_C_or_R W p v with ⟨i, hi⟩ | hv
    · exact ⟨i, fun i' hi' => C_disj hp hi hi', fun hv => absurd hv (notMem_R hi)⟩
    · obtain ⟨j, hj⟩ := exists_class h he hp hS hmin hv
      exact ⟨j, fun i hi => absurd hv (notMem_R hi), fun _ => hj⟩
  choose c hcC hcR using hcl
  have hc : ∀ j, ∀ v ∈ W.C p j, c v = j := fun j v hv => hcC v j hv
  have hr0 : 0 ≤ W.mass (ind (W.R p)) := W.mass_nonneg (ind_nonneg _)
  have hrS := r_le_S hp
  have hS' := S_lt h he hp hS hmin
  -- upper bound for the weight of the bad pairs
  have hbad := bad_le hp c hc
  have hcost : W.mass (fun v => ind (W.R p) v *
      (2 * W.a p v (c v) + W.a p v (c v + 2) + W.a p v (c v + 3))) ≤
      bet (W.mass (ind (W.R p))) * ∑ i, W.D (p i) +
        lam (W.mass (ind (W.R p))) * W.mass (fun u => ind (W.R p) u * W.D u) := by
    rw [S_eq hp, ← W.mass_smul, ← W.mass_smul, ← W.mass_add]
    refine W.mass_mono fun v => ?_
    by_cases hv : v ∈ W.R p
    · rw [ind_of_mem hv]
      have := hcR v hv
      linarith
    · rw [ind_of_notMem hv]; simp
  -- lower bound for the total deficit
  have hm := mass_D_ge h hp hmin (p 0)
  have hX : 0 ≤ ∑ j, W.a p (p 0) j *
      max 0 (W.a p (p 0) (j + 1) + W.a p (p 0) (j + 4) - W.mass (ind (W.R p))) :=
    sum_nonneg fun j _ => mul_max_nonneg (W.nb_nonneg (ind_nonneg _) _)
  -- the five-class inequality with `Ω = 1 / λ`
  have hcls := cls_bounds h hp c hc
  have hone : ∀ m, W.mass (ind (cls c m)) + W.mass (ind (cls c (m + 1))) +
      W.mass (ind (cls c (m + 2))) + W.mass (ind (cls c (m + 3))) +
      W.mass (ind (cls c (m + 4))) = 1 := fun m => by
    rw [← sum_rot (fun j => W.mass (ind (cls c j))) m]; exact sum_mass_cls c
  set r := W.mass (ind (W.R p))
  set S := ∑ i, W.D (p i)
  have hd : 0 < 1 / 10 - r := by linarith
  have h5 := W.five_class h c (Ω := (2 / 5) / (1 / 10 - r))
    (fun m => by linarith [(hcls m).2]) (fun m => by
      obtain ⟨g1, g2⟩ := hcls m
      have g3 := hone m
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]
      have g4 : 0 ≤ (1 / 2 - W.mass (ind (cls c (m + 1))) - W.mass (ind (cls c (m + 4)))
          - (1 / 10 - r)) * (2 / 5 - (1 / 10 - r)) :=
        mul_nonneg (by linarith) (by linarith)
      have g5 : (W.mass (ind (cls c (m + 2))) + W.mass (ind (cls c (m + 3)))) * (1 / 10 - r) ≤
          (4 / 5 + r - W.mass (ind (cls c (m + 1))) - W.mass (ind (cls c (m + 4)))) *
            (1 / 10 - r) := mul_le_mul_of_nonneg_right (by linarith) hd.le
      linarith)
  rw [div_mul_eq_mul_div, lt_div_iff₀ hd] at h5
  -- the two bounds contradict each other, because `β + r/2 = λ (1/5 - r)` and `r ≤ S`
  have hl : 0 < lam r := lam_pos (by linarith)
  have h6 : lam r * ((1 / 5 - r) * S + W.mass (fun u => ind (W.R p) u * W.D u)) ≤
      lam r * W.mass W.D := mul_le_mul_of_nonneg_left (by linarith) hl.le
  have h7 : 2 * (lam r * W.mass W.D) < W.Bad c := by unfold lam; linarith
  have h8 : r * r ≤ r * S := mul_le_mul_of_nonneg_left hrS hr0
  have h9 : bet r * S = lam r * ((1 / 5 - r) * S) - r * S / 2 := by unfold bet; ring
  linarith

end WG

end Erdos128

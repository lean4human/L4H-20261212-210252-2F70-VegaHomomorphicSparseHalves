import Erdos128.Vega.Finite
import Target
import Erdos128.Vega.Line
import Erdos128.Rounding
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Set.Card

/-!
# Reduction of the sparse half theorem to the line model

If no weighted graph over the line model is `Dense`, then every finite graph with a homomorphism to
the line model has a set of `⌊n/2⌋` vertices spanning at most `n²/50` edges
(`sparse_half_of_line`).  The finite Vega graphs map to the line model, which gives the statement
of the target (`target_of_line`).
-/

namespace Erdos128.Vega

open Finset
open scoped Classical

/-- The number of ordered adjacent pairs is twice the number of edges. -/
private theorem line_sum_adj {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∑ v, ∑ u, (if G.Adj v u then (1 : ℝ) else 0) = 2 * G.edgeSet.ncard := by
  have h1 : G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  have h2 : ∀ v, ∑ u, (if G.Adj v u then (1 : ℝ) else 0) = G.degree v := fun v => by
    rw [sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter]
  simp only [h2, h1]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- For the uniform weight, `Q (ind S) (ind S)` is twice the number of edges of the graph induced
on `S`, divided by `n²`. -/
private theorem line_Q_ind {V : Type*} [Fintype V] (W : WG V)
    (hμ : ∀ v, W.μ v = 1 / Fintype.card V) (S : Finset V) :
    W.Q (ind S) (ind S) =
      2 * (W.G.induce (S : Set V)).edgeSet.ncard / (Fintype.card V : ℝ) ^ 2 := by
  have h : ∑ v ∈ S, ∑ u ∈ S, (if W.G.Adj v u then (1 : ℝ) else 0) =
      2 * (W.G.induce (S : Set V)).edgeSet.ncard := by
    rw [← line_sum_adj, ← sum_coe_sort S]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_coe_sort S]
    rfl
  rw [← h, W.Q_eq_sum, sum_div]
  refine (sum_subset_zero_on_sdiff (subset_univ S) (fun v hv => ?_) fun v hv => ?_).symm
  · rw [ind_of_notMem (mem_sdiff.1 hv).2]
    simp
  · rw [sum_div]
    refine sum_subset_zero_on_sdiff (subset_univ S) (fun u hu => ?_) fun u hu => ?_
    · rw [ind_of_notMem (mem_sdiff.1 hu).2]
      simp
    · rw [ind_of_mem hv, ind_of_mem hu, hμ, hμ]
      split_ifs <;> ring

/-- A subgraph has at most as many edges on every set of vertices. -/
private theorem line_ncard_mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (h : G ≤ H)
    (S : Set V) : (G.induce S).edgeSet.ncard ≤ (H.induce S).edgeSet.ncard :=
  Set.ncard_le_ncard (SimpleGraph.edgeSet_mono (SimpleGraph.comap_monotone _ h)) (Set.toFinite _)

/-- If no weighted graph over the line model is `Dense`, every graph on `n` vertices that maps to
the line model has a set of `⌊n/2⌋` vertices spanning at most `n²/50` edges. -/
theorem sparse_half_of_line {V : Type*} [Fintype V]
    (h : ∀ (f : V → LV) (W : WG V), Full W f → ¬ W.Dense) (G : SimpleGraph V) (f : V → LV)
    (hf : ∀ u v, G.Adj u v → LV.Adj (f u) (f v)) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      50 * (G.induce (S : Set V)).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨∅, by simp, ?_⟩
    have h0 : (G.induce ((∅ : Finset V) : Set V)).edgeSet = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun e => ?_
      induction e with
      | _ a b => exact hV.elim a.1
    rw [h0, Set.ncard_empty]
    exact Nat.zero_le _
  · obtain ⟨g, h0, h1, hg, hQ⟩ : ∃ g : V → ℝ, (∀ v, 0 ≤ g v) ∧ (∀ v, g v ≤ 1) ∧
        (pull f).mass g = 1 / 2 ∧ (pull f).Q g g ≤ 1 / 25 := by
      have h := h f (pull f) (full_pull f)
      unfold WG.Dense at h
      push Not at h
      exact h
    obtain ⟨S, hS, hSQ⟩ := (pull f).rounding (fun _ => rfl) h0 h1 hg
    refine ⟨S, hS, ?_⟩
    have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    have h2 : 2 * (((pull f).G.induce (S : Set V)).edgeSet.ncard : ℝ) /
        (Fintype.card V : ℝ) ^ 2 ≤ 1 / 25 :=
      (line_Q_ind (pull f) (fun _ => rfl) S).symm.le.trans (hSQ.trans hQ)
    rw [div_le_iff₀ (by positivity)] at h2
    have h3 : 50 * (((pull f).G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤
        (Fintype.card V : ℝ) ^ 2 := by linarith
    have h4 : 50 * ((pull f).G.induce (S : Set V)).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
      exact_mod_cast h3
    have h5 : G ≤ (pull f).G := fun u v huv => hf u v huv
    exact (Nat.mul_le_mul_left 50 (line_ncard_mono h5 S)).trans h4

end Erdos128.Vega

namespace Erdos128.Vega

/-- The three colours as elements of `ZMod 3`. -/
private def lineColor : VegaColor → ZMod 3
  | .red => 0
  | .blue => 1
  | .green => 2

/-- Different colours have different images. -/
private theorem lineColor_ne {c d : VegaColor} (h : c ≠ d) : lineColor c ≠ lineColor d := by
  revert h
  cases c <;> cases d <;> decide

/-- The map from a finite Vega graph to the line model. -/
private def lineMap {i : ℕ} : VegaVertex i → LV
  | .red j => .J (3 * j.val)
  | .blue j => .J (3 * j.val + 1)
  | .green j => .J (3 * j.val + 2)
  | .cycleX c => .x (lineColor c)
  | .cycleY c => .y (lineColor c)
  | .apexX => .X
  | .apexY => .Y

/-- The colour of `J (3 * j + c)` is `c`. -/
private theorem line_cast (j : ℕ) (c : ZMod 3) : 3 * (j : ZMod 3) + c = c := by
  rw [show (3 : ZMod 3) = 0 by decide, zero_mul, zero_add]

/-- `lineMap` maps the edges of a finite Vega graph to edges of the line model. -/
private theorem lineMap_forward {i : ℕ} {u v : VegaVertex i} (h : VegaForward u v) :
    LV.Adj (lineMap u) (lineMap v) := by
  have h0 : ∀ j : ℕ, ((3 * j : ℤ) : ZMod 3) = 0 := fun j => by simpa using line_cast j 0
  have h1 : ∀ j : ℕ, ((3 * j + 1 : ℤ) : ZMod 3) = 1 := fun j => by simpa using line_cast j 1
  have h2 : ∀ j : ℕ, ((3 * j + 2 : ℤ) : ZMod 3) = 2 := fun j => by simpa using line_cast j 2
  cases u with
  | red j =>
    cases v with
    | blue k =>
      have h : j.val ≤ k.val := h
      exact Or.inl ⟨by omega, by rw [h0, h1]; decide⟩
    | cycleX c => cases (show c = .red from h); exact h0 j
    | cycleY c => cases (show c = .red from h); exact h0 j
    | _ => exact h.elim
  | blue k =>
    cases v with
    | green l =>
      have h : k.val ≤ l.val := h
      exact Or.inl ⟨by omega, by rw [h1, h2]; decide⟩
    | cycleX c => cases (show c = .blue from h); exact h1 k
    | cycleY c => cases (show c = .blue from h); exact h1 k
    | _ => exact h.elim
  | green l =>
    cases v with
    | red j =>
      have h : l.val < j.val := h
      exact Or.inl ⟨by omega, by rw [h2, h0]; decide⟩
    | cycleX c => cases (show c = .green from h); exact h2 l
    | cycleY c => cases (show c = .green from h); exact h2 l
    | _ => exact h.elim
  | cycleX c =>
    cases v with
    | cycleY d => exact lineColor_ne h
    | _ => exact h.elim
  | cycleY c => cases v <;> exact h.elim
  | apexX =>
    cases v with
    | cycleX d => exact trivial
    | apexY => exact trivial
    | _ => exact h.elim
  | apexY =>
    cases v with
    | cycleY d => exact trivial
    | _ => exact h.elim

/-- `lineMap` is a graph homomorphism, for every choice of the deleted vertices. -/
private theorem lineMap_adj {i : ℕ} {dY dR : Bool} {u v : VegaVertex i} (h : VegaAdj dY dR u v) :
    LV.Adj (lineMap u) (lineMap v) :=
  h.2.2.elim lineMap_forward fun h => (LV.adj_comm _ _).1 (lineMap_forward h)

/-- Weighted form.  If no weighted graph over the line model is `Dense`, then every weighted graph with a homomorphism
to a finite Vega graph has a fractional half of weight at most `1/50`. -/
theorem weighted_of_line {V : Type*} [Fintype V]
    (h : ∀ (f : V → LV) (W : WG V), Full W f → ¬ W.Dense) (W : WG V) {i : ℕ} {dY dR : Bool}
    (f : V → VegaVertex i) (hf : ∀ u v, W.G.Adj u v → VegaAdj dY dR (f u) (f v)) :
    ∃ g : V → ℝ, (∀ v, 0 ≤ g v) ∧ (∀ v, g v ≤ 1) ∧ W.mass g = 1 / 2 ∧ W.Q g g / 2 ≤ 1 / 50 := by
  let W' : WG V :=
    { W with
      G :=
        { Adj := fun u v => LV.Adj (lineMap (f u)) (lineMap (f v))
          symm := ⟨fun _ _ h => (LV.adj_comm _ _).1 h⟩
          loopless := ⟨fun _ h => LV.adj_irrefl _ h⟩ }
      tri := fun _ _ _ => LV.no_triangle _ _ _ }
  have h1 := h (fun u => lineMap (f u)) W' fun _ _ => Iff.rfl
  unfold WG.Dense at h1
  push Not at h1
  obtain ⟨g, h0, h1, hg, hQ⟩ := h1
  refine ⟨g, h0, h1, hg, ?_⟩
  have h2 : W.Q g g ≤ W'.Q g g := by
    rw [W.Q_eq_sum, W'.Q_eq_sum]
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => ?_
    have h3 : 0 ≤ W.μ v * g v * (W.μ u * g u) :=
      mul_nonneg (mul_nonneg (W.μ_nonneg v) (h0 v)) (mul_nonneg (W.μ_nonneg u) (h0 u))
    by_cases huv : W.G.Adj v u
    · rw [ite_eq_left huv, ite_eq_left (show W'.G.Adj v u from lineMap_adj (hf v u huv))]
    · rw [ite_eq_right huv]
      split_ifs
      · exact h3
      · exact le_rfl
  linarith

/-- The external statement follows from the theorem on the line model. -/
theorem target_of_line
    (h : ∀ (n : ℕ) (f : Fin n → LV) (W : WG (Fin n)), Full W f → ¬ W.Dense) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (i : ℕ), 2 ≤ i →
      ∀ (dY dR : Bool) (f : Fin n → VegaVertex i),
        (∀ u, VegaAllowed dY dR (f u)) →
        (∀ u v, G.Adj u v → VegaAdj dY dR (f u) (f v)) →
        HasSparseHalf G := by
  intro n G i _ dY dR f _ hf
  obtain ⟨S, hS, hle⟩ := sparse_half_of_line (h n) G (fun u => lineMap (f u))
    fun u v huv => lineMap_adj (hf u v huv)
  rw [Fintype.card_fin] at hS hle
  exact ⟨S, hS, hle⟩

end Erdos128.Vega

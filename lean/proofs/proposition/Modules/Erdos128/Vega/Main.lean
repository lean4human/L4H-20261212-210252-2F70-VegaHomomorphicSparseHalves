import Erdos128.Vega.Cut
import Erdos128.Vega.Finite
import Erdos128.Vega.Reduction
import Erdos128.Vega.Rotation

/-!
# Sparse halves in graphs which are homomorphic to a Vega graph

Every graph on `n` vertices with a homomorphism to a Vega graph has a set of `⌊n/2⌋` vertices which
spans at most `n² / 50` edges.  `sparse_half` is the statement for the line model `LV`, and
`vega_sparse_half` the statement for the finite Vega graphs.
-/

namespace Erdos128.Vega

/-- Every weighted graph over the line model has a half of weight at most `1/50`. -/
theorem not_dense {V : Type*} [Fintype V] (f : V → LV) (W : WG V) (hf : Full W f) : ¬ W.Dense := by
  intro hD
  obtain ⟨w, e, h⟩ := exists_P2 W hD f hf fun g hg => rotation_row W hD g hg
  exact not_P2 h

/-- A graph with a homomorphism to the line model has a sparse half. -/
theorem sparse_half {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → LV)
    (hf : ∀ u v, G.Adj u v → LV.Adj (f u) (f v)) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      50 * (G.induce (S : Set V)).edgeSet.ncard ≤ Fintype.card V ^ 2 :=
  sparse_half_of_line (fun f W hf => not_dense f W hf) G f hf

/-- A graph with a homomorphism to a Vega graph has a sparse half. -/
theorem vega_sparse_half :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (i : ℕ), 2 ≤ i →
      ∀ (dY dR : Bool) (f : Fin n → VegaVertex i),
        (∀ u, VegaAllowed dY dR (f u)) →
        (∀ u v, G.Adj u v → VegaAdj dY dR (f u) (f v)) →
        HasSparseHalf G :=
  target_of_line fun _ f W hf => not_dense f W hf

/-- Weighted form: a weighted graph with a homomorphism to a Vega graph has a fractional half of weight at most
`1/50`.  Here `W.Q g g / 2` is the sum over the unordered edges. -/
theorem vega_weighted_sparse_half {V : Type*} [Fintype V] (W : WG V) {i : ℕ} {dY dR : Bool}
    (f : V → VegaVertex i) (hf : ∀ u v, W.G.Adj u v → VegaAdj dY dR (f u) (f v)) :
    ∃ g : V → ℝ, (∀ v, 0 ≤ g v) ∧ (∀ v, g v ≤ 1) ∧ W.mass g = 1 / 2 ∧ W.Q g g / 2 ≤ 1 / 50 :=
  weighted_of_line (fun f W hf => not_dense f W hf) W f hf

end Erdos128.Vega

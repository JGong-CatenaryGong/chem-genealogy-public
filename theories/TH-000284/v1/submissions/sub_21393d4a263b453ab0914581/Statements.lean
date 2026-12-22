import Proofs

/-!
# Main statements for Fiedler Laplacian quadratic form and algebraic connectivity (TH-000284)

All main theorems are stated in `namespace FIEDLER` over an arbitrary finite undirected
simple graph `G : SimpleGraph V` (`[Fintype V]`, `DecidableEq V`, `DecidableRel G.Adj`).

* `laplacian G = degreeMatrix G - adjacencyMatrix G = D - A` (unnormalized, unit edge weights).
* `lapEigenvalue G` lists the real eigenvalues in increasing order `λ₁ ≤ λ₂ ≤ ⋯ ≤ λₙ` with
  multiplicity (`k = 0` is `λ₁`, `k = 1` is `λ₂`).
* For `λ₁` (`k = 0`) we assume `0 < Fintype.card V` (`n ≥ 1`); for `λ₂` (`k = 1`) we assume
  `2 ≤ Fintype.card V` (`n ≥ 2`), so the indices lie in `Fin (Fintype.card V)`.
-/

noncomputable section

open Matrix SimpleGraph

namespace FIEDLER

section MainStatements

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

/-- Main result 1: for every `x ∈ ℝ^V`, `xᵀ L x = ∑_{{u,v} ∈ E} (x_u - x_v)^2 ≥ 0`. -/
theorem quadraticForm_main :
    ∀ x : V → ℝ, quadraticForm G x = edgeQuadraticSum G x ∧ 0 ≤ quadraticForm G x := by
  intro x
  exact ⟨quadraticForm_eq_edgeSum G x, quadraticForm_nonneg G x⟩

/-- Main result 2: the all-ones vector is in `ker L`, and for `n ≥ 1` the smallest eigenvalue
`λ₁` equals `0`. -/
theorem ones_kernel_lambda1_main (hpos : 0 < Fintype.card V) :
    onesVector V ∈ kernelL G ∧ lapEigenvalue G ⟨0, hpos⟩ = 0 :=
  ⟨onesVector_mem_kernelL G, lapEigenvalue_min_eq_zero G hpos⟩

/-- Main result 3: `x ∈ ker L` iff `x` is constant on each connected component, and
`dim ker L` equals the number of connected components. -/
theorem kernel_components_main :
    (∀ x : V → ℝ, x ∈ kernelL G ↔ IsComponentConstant G x) ∧
      Module.finrank ℝ (kernelL G) = Fintype.card G.ConnectedComponent :=
  ⟨fun x => mem_kernelL_iff_componentConstant G (x := x), finrank_kernel_eq_card_components G⟩

/-- Main result 4 (Fiedler's criterion): for `n ≥ 2`, `G` is connected iff `λ₂ > 0`. -/
theorem connected_lambda2_main (hn : 2 ≤ Fintype.card V) :
    G.Connected ↔ lapEigenvalue G ⟨1, by omega⟩ > 0 :=
  fiedler_criterion G hn

/-- **Primary main theorem (TH-000284).** For a finite undirected simple graph with unit edge
weights and unnormalized `L = D - A`, with `n = |V| ≥ 2`:

1. the eigenvalue list `List.ofFn (lapEigenvalue G)` is nondecreasing and its underlying
   multiset equals `charpoly.roots` (real eigenvalues `λ₁ ≤ ⋯ ≤ λₙ` counted with multiplicity);
2. for every `x`, `xᵀ L x = ∑_{{u,v} ∈ E} (x_u - x_v)^2` and `xᵀ L x ≥ 0`;
3. the all-ones vector lies in `ker L` and `λ₁ = 0`;
4. `x ∈ ker L` iff `x` is constant on every connected component, and `dim ker L` equals the
   number of connected components;
5. `G` is connected if and only if `λ₂ > 0`. -/
theorem fiedler_main (hn : 2 ≤ Fintype.card V) :
    (List.ofFn (lapEigenvalue G)).SortedLE ∧
    (↑(List.ofFn (lapEigenvalue G)) : Multiset ℝ) = (laplacian G).charpoly.roots ∧
    (∀ x : V → ℝ, quadraticForm G x = edgeQuadraticSum G x ∧ 0 ≤ quadraticForm G x) ∧
    (onesVector V ∈ kernelL G ∧ lapEigenvalue G ⟨0, by omega⟩ = 0) ∧
    ((∀ x : V → ℝ, x ∈ kernelL G ↔ IsComponentConstant G x) ∧
      Module.finrank ℝ (kernelL G) = Fintype.card G.ConnectedComponent) ∧
    (G.Connected ↔ lapEigenvalue G ⟨1, by omega⟩ > 0) := by
  have hpos : 0 < Fintype.card V := by omega
  exact ⟨lapEigenvalue_sortedLE G, lapEigenvalue_list_multiset G, quadraticForm_main G,
    ones_kernel_lambda1_main G hpos, kernel_components_main G, connected_lambda2_main G hn⟩

/-- `Fin n`-indexed specialization on `x : Fin n → ℝ` (literal `ℝ^n`) with `λ = lapEigenvalueFin G`
indexed by `Fin n`, for `n ≥ 2`. -/
theorem fiedler_fin_main {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 2 ≤ n) :
    Monotone (lapEigenvalueFin G) ∧
    (∀ x : Fin n → ℝ, quadraticForm G x = edgeQuadraticSum G x ∧ 0 ≤ quadraticForm G x) ∧
    (onesVector (Fin n) ∈ kernelL G ∧ lapEigenvalueFin G ⟨0, by omega⟩ = 0) ∧
    ((∀ x : Fin n → ℝ, x ∈ kernelL G ↔ IsComponentConstant G x) ∧
      Module.finrank ℝ (kernelL G) = Fintype.card G.ConnectedComponent) ∧
    (G.Connected ↔ lapEigenvalueFin G ⟨1, by omega⟩ > 0) :=
  ⟨lapEigenvalueFin_monotone G, quadraticForm_main G,
    ⟨onesVector_mem_kernelL G, lapEigenvalueFin_lambda1_eq_zero G (by omega)⟩,
    kernel_components_main G, fiedler_criterion_fin G hn⟩

end MainStatements

end FIEDLER

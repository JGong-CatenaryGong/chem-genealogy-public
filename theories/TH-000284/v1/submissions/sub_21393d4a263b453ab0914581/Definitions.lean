import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.Rev
import Mathlib.Data.List.Sort

/-!
# Definitions for Fiedler Laplacian quadratic form and algebraic connectivity (TH-000284)

For a finite undirected simple graph `G : SimpleGraph V` on `V` with `[Fintype V]`,
this file defines dimensionless adjacency, degree, and unnormalized Laplacian matrices
`L = D - A`, the edge-difference quadratic form and edge-indexed sum, the kernel
submodule `ker L`, the component-constancy predicate, and increasing real eigenvalues
`eigenvaluesIncreasing` (reversing Mathlib's decreasing `Matrix.IsHermitian.eigenvalues₀`
with `Fin.rev`, counted with multiplicity via the characteristic polynomial roots).

The shared ChemLean kernel (`ChemLean.Kernel.*`) provides physical dimensions/units,
thermodynamics, kinetics, and an abstract ℕ-indexed energy `SpectralModel`, but no graph
Laplacian or Hermitian matrix ordered-eigenvalue interface. Hence these definitions are
local provisional definitions built directly on Mathlib's `SimpleGraph.lapMatrix` and
`Matrix.IsHermitian.eigenvalues₀`, with `kernel_imports = []`.
-/

noncomputable section

open Matrix

namespace FIEDLER

/-- Dimensionless adjacency matrix `A` of a simple graph with unit edge weights. -/
def adjacencyMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  G.adjMatrix ℝ

/-- Diagonal degree matrix `D = diag(deg v)` of a finite simple graph. -/
def degreeMatrix {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] : Matrix V V ℝ :=
  G.degMatrix ℝ

/-- Unnormalized Laplacian matrix `L = D - A` (unit edge weights, dimensionless). -/
def laplacian {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] : Matrix V V ℝ :=
  degreeMatrix G - adjacencyMatrix G

/-- Edge-difference square `(x_u - x_v)^2` on an unordered vertex pair `{u, v} : Sym2 V`. -/
def edgeDiffTerm {V : Type*} (x : V → ℝ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => (x u - x v) ^ 2, fun u v => by ring⟩ e

/-- Sum of `(x_u - x_v)^2` over the undirected edge set `∑_{{u,v} ∈ E} (x_u - x_v)^2`. -/
def edgeQuadraticSum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, edgeDiffTerm x e

/-- Quadratic form `xᵀ L x` for a real vector `x : V → ℝ`. -/
def quadraticForm {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (x : V → ℝ) : ℝ :=
  x ⬝ᵥ (laplacian G *ᵥ x)

/-- Kernel of the Laplacian as a submodule of `V → ℝ`, `ker L = {x | L x = 0}`. -/
def kernelL {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] : Submodule ℝ (V → ℝ) :=
  LinearMap.ker (Matrix.toLin' (laplacian G))

/-- The all-ones vector `1 = (1, ..., 1)` on `V`. -/
def onesVector (V : Type*) : V → ℝ := fun _ => 1

/-- Real eigenvalues of a real symmetric (Hermitian) matrix listed in increasing order
`λ₁ ≤ λ₂ ≤ ⋯ ≤ λₙ` on indices `k : Fin (Fintype.card V)` (`k = 0` is `λ₁`).
Mathlib's `eigenvalues₀` is antitone (decreasing), so precomposing with `Fin.rev` makes it
increasing while preserving characteristic-polynomial multiplicities. -/
def eigenvaluesIncreasing {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (k : Fin (Fintype.card V)) : ℝ :=
  hA.eigenvalues₀ (Fin.rev k)

/-- Increasing Laplacian eigenvalues `λ₁, …, λₙ` indexed by `Fin (Fintype.card V)`
(`k = 0` gives `λ₁`, `k = 1` gives `λ₂`). -/
def lapEigenvalue {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (k : Fin (Fintype.card V)) : ℝ :=
  eigenvaluesIncreasing (G.isHermitian_lapMatrix ℝ) k

/-- Increasing Laplacian eigenvalues for a graph on `Fin n`, indexed by `Fin n` directly
so that `x : Fin n → ℝ` and `λ : Fin n → ℝ` both live on `Fin n`. -/
def lapEigenvalueFin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : Fin n) : ℝ :=
  lapEigenvalue G (k.cast (Fintype.card_fin n).symm)

/-- `x` is constant on each connected component: there is a function `c` on the connected
components `G.ConnectedComponent` such that `x v = c (componentOf v)` for every vertex `v`. -/
def IsComponentConstant {V : Type*} (G : SimpleGraph V) (x : V → ℝ) : Prop :=
  ∃ c : G.ConnectedComponent → ℝ, ∀ v : V, x v = c (G.connectedComponentMk v)

/-- Witness 3-vertex non-complete connected path graph `0 - 1 - 2`. -/
def witnessPathGraph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨by intro i j h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all⟩
  loopless := ⟨by
    intro i h
    rcases h with ⟨rfl, h⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

instance : DecidableRel witnessPathGraph.Adj := fun i j =>
  inferInstanceAs
    (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))

/-- Witness 3-vertex disconnected graph: single edge `{0,1}` plus isolated vertex `2`. -/
def witnessDisconnectedGraph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
  symm := ⟨by intro i j h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all⟩
  loopless := ⟨by intro i h; rcases h with ⟨rfl, h⟩ | ⟨h, rfl⟩ <;> exact absurd h (by decide)⟩

instance : DecidableRel witnessDisconnectedGraph.Adj := fun i j =>
  inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)))

/-- Nonconstant test vector `(1, 0, 0)` on `Fin 3` for the quadratic-form witness. -/
def witnessPointVec : Fin 3 → ℝ := fun i => if i = 0 then 1 else 0

end FIEDLER

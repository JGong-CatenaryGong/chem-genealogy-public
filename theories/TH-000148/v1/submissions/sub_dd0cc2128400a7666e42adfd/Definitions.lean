/-
Formalization package for TH-000148 (PFAFF).
Kasteleyn orientations and perfect-matching enumeration: definitions.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Count
import ChemLean.Kernel.Symmetry

namespace PFAFF

open Matrix

/-- Integer matrices on `Fin n`: carrier of a signed adjacency matrix. -/
abbrev Mat (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℤ

/-- Skew symmetry `Aᵀ = -A` of a signed adjacency matrix. -/
def IsSkew {n : ℕ} (A : Mat n) : Prop := Aᵀ = -A

/-- Pfaffian of a `2 × 2` matrix: its single upper entry. -/
def pfaffian2 (A : Mat 2) : ℤ := A 0 1

/-- Pfaffian of a `4 × 4` matrix: `a₁₂a₃₄ - a₁₃a₂₄ + a₁₄a₂₃`. -/
def pfaffian4 (A : Mat 4) : ℤ := A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2

/-- Number of edges of a cyclic face listed as `u → v` (i.e. with `A u v = 1`). -/
def clockwiseCount {n : ℕ} (A : Mat n) (f : List (Fin n)) : ℕ :=
  (f.zip (f.rotate 1)).countP (fun p => A p.1 p.2 == 1)

/-- Kasteleyn face condition: each listed face has an odd number of clockwise edges. -/
def IsKasteleyn {n : ℕ} (faces : List (List (Fin n))) (A : Mat n) : Prop :=
  ∀ f ∈ faces, clockwiseCount A f % 2 = 1

instance {n : ℕ} (faces : List (List (Fin n))) (A : Mat n) : Decidable (IsKasteleyn faces A) := by
  unfold IsKasteleyn; infer_instance

/-- `M` is the edge set of a perfect matching of the graph with edge set `G`:
contained in `G`, no loops (every edge written with its smaller endpoint first),
and every vertex covered exactly once. -/
def IsPerf {n : ℕ} (G M : Finset (Fin n × Fin n)) : Prop :=
  M ⊆ G ∧ (∀ e ∈ M, e.1 < e.2) ∧
    (∀ v : Fin n, (M.filter (fun e => e.1 = v ∨ e.2 = v)).card = 1)

instance {n : ℕ} (G M : Finset (Fin n × Fin n)) : Decidable (IsPerf G M) := by
  unfold IsPerf; infer_instance

/-- The set of all perfect matchings of a graph, as a finite set. -/
def matchings {n : ℕ} (G : Finset (Fin n × Fin n)) : Finset (Finset (Fin n × Fin n)) :=
  G.powerset.filter (fun M => decide (IsPerf G M))

/-- `K(G)`: the number of perfect matchings of `G`. -/
def K {n : ℕ} (G : Finset (Fin n × Fin n)) : ℕ := (matchings G).card

/-- The single square face of the 4-cycle, in cyclic order. -/
def faceC4 : List (Fin 4) := [0, 1, 2, 3]

/-- Edge set of the 4-cycle on `Fin 4`. -/
def c4Edges : Finset (Fin 4 × Fin 4) := {(0, 1), (1, 2), (2, 3), (0, 3)}

/-- Signed adjacency matrix of the 4-cycle in a Kasteleyn orientation. -/
def C4 : Mat 4 := !![(0 : ℤ), -1, 0, -1; 1, 0, 1, 0; 0, -1, 0, 1; 1, 0, -1, 0]

/-- Edge set of the graph with one edge on `Fin 2`. -/
def s2Edges : Finset (Fin 2 × Fin 2) := {(0, 1)}

/-- Signed adjacency matrix of a single edge. -/
def singleEdge : Mat 2 := !![(0 : ℤ), 1; -1, 0]

end PFAFF

import Definitions

open Matrix SimpleGraph

namespace FIEDLER

/-- On a concrete pair `s(u, v)`, the unordered edge term is `(x u - x v)^2`. -/
lemma edgeDiffTerm_mk {V : Type*} (x : V → ℝ) (u v : V) :
    edgeDiffTerm x s(u, v) = (x u - x v) ^ 2 := rfl

/-- Every edge term `(x_u - x_v)^2` is nonnegative. -/
lemma edgeDiffTerm_nonneg {V : Type*} (x : V → ℝ) (e : Sym2 V) : 0 ≤ edgeDiffTerm x e := by
  induction e using Sym2.ind with
  | _ u v => rw [edgeDiffTerm_mk]; exact sq_nonneg _

section AdjDeg

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Adjacency matrix entries are `1` on adjacent pairs and `0` otherwise. -/
lemma adjacencyMatrix_apply (i j : V) :
    adjacencyMatrix G i j = if G.Adj i j then 1 else 0 := rfl

/-- The adjacency matrix is symmetric (undirected graph). -/
lemma adjacencyMatrix_isSymm : (adjacencyMatrix G).IsSymm := G.isSymm_adjMatrix

/-- The adjacency matrix is Hermitian over ℝ. -/
lemma adjacencyMatrix_isHermitian : (adjacencyMatrix G).IsHermitian := G.isHermitian_adjMatrix ℝ

end AdjDeg

section LaplacianDefs

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

/-- Degree matrix is the diagonal matrix of vertex degrees `D = diag(deg v)`. -/
lemma degreeMatrix_eq_diagonal :
    degreeMatrix G = Matrix.diagonal (fun i => (G.degree i : ℝ)) := rfl

/-- Local Laplacian definition equals Mathlib's `SimpleGraph.lapMatrix ℝ`. -/
lemma laplacian_eq_lapMatrix : laplacian G = G.lapMatrix ℝ := rfl

/-- Local Laplacian definition unfolds to `D - A` via `degreeMatrix` and `adjacencyMatrix`. -/
lemma laplacian_eq_degree_sub_adj : laplacian G = G.degMatrix ℝ - G.adjMatrix ℝ := rfl

/-- `L` is symmetric. -/
lemma laplacian_isSymm : (laplacian G).IsSymm := by
  rw [laplacian_eq_lapMatrix]
  exact G.isSymm_lapMatrix ℝ

/-- `L` is Hermitian over ℝ. -/
lemma laplacian_isHermitian : (laplacian G).IsHermitian := by
  rw [laplacian_eq_lapMatrix]
  exact G.isHermitian_lapMatrix ℝ

/-- `L` is positive semidefinite (real symmetric Laplacian). -/
lemma laplacian_posSemidef : (laplacian G).PosSemidef := by
  rw [laplacian_eq_lapMatrix]
  exact G.posSemidef_lapMatrix ℝ

/-- `L * 1 = 0`: the all-ones vector is annihilated by `L` (not necessarily injectively). -/
lemma laplacian_mulVec_onesVector : laplacian G *ᵥ onesVector V = 0 := by
  have h := G.lapMatrix_mulVec_one_eq_zero ℝ
  rw [← laplacian_eq_lapMatrix] at h
  exact h

/-- Ordered-pair double-sum form of the Laplacian quadratic form:
`xᵀ L x = (1/2) ∑_{i} ∑_{j} (if i ~ j then (x_i - x_j)^2 else 0)`. -/
lemma quadraticForm_eq_double_sum (x : V → ℝ) :
    quadraticForm G x = (∑ i : V, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0) / 2 := by
  have h := G.lapMatrix_toLinearMap₂' ℝ x
  rw [Matrix.toLinearMap₂'_apply', ← laplacian_eq_lapMatrix] at h
  exact h

/-- Twice the sum over undirected edges equals the ordered-pair double sum (each edge
contributes its two orientations `(u,v)` and `(v,u)`). -/
lemma two_mul_edgeQuadraticSum (x : V → ℝ) :
    2 * edgeQuadraticSum G x =
      ∑ i : V, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0 := by
  classical
  rw [edgeQuadraticSum]
  let f : V × V → ℝ := fun p => if G.Adj p.1 p.2 then (x p.1 - x p.2) ^ 2 else 0
  let g : V × V → Sym2 V := fun p => s(p.1, p.2)
  have hmaps : ∀ p ∈ (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)), g p ∈ G.edgeFinset := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact hp.2
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)) (g := g) hmaps f
  have hinner : ∀ e ∈ G.edgeFinset,
      (∑ p ∈ (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).filter (fun p => g p = e), f p) =
        2 * edgeDiffTerm x e := by
    intro e he
    obtain ⟨u, v⟩ := e
    have huv : G.Adj u v := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      exact he
    have huvne : (u, v) ≠ (v, u) := by
      intro h
      exact G.ne_of_adj huv (congrArg Prod.fst h)
    have hset : ((Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).filter (fun p => g p = s(u, v))) =
        {(u, v), (v, u)} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact Prod.ext h1 h2
        · right; exact Prod.ext h1 h2
      · rintro (rfl | rfl)
        · exact ⟨huv, rfl⟩
        · exact ⟨huv.symm, Sym2.eq_swap⟩
    rw [hset, Finset.sum_pair huvne]
    have e1 : f (u, v) = (x u - x v) ^ 2 := by simp [f, huv]
    have e2 : f (v, u) = (x u - x v) ^ 2 := by
      have e2' : f (v, u) = (x v - x u) ^ 2 := by simp [f, huv.symm]
      rw [e2']
      ring
    rw [e1, e2, edgeDiffTerm_mk]
    ring
  calc
    2 * (∑ e ∈ G.edgeFinset, edgeDiffTerm x e)
        = ∑ e ∈ G.edgeFinset, 2 * edgeDiffTerm x e := by rw [Finset.mul_sum]
    _ = ∑ p ∈ (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)), f p := by
        rw [← hfib]
        exact (Finset.sum_congr rfl hinner).symm
    _ = ∑ p : V × V, if G.Adj p.1 p.2 then (x p.1 - x p.2) ^ 2 else 0 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : G.Adj p.1 p.2 <;> simp [f, hp]
    _ = ∑ i : V, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0 := by
        rw [Fintype.sum_prod_type]

/-- **Fiedler edge-difference quadratic form identity**: for every `x : V → ℝ`,
`xᵀ L x = ∑_{{u,v} ∈ E} (x_u - x_v)^2`. -/
lemma quadraticForm_eq_edgeSum (x : V → ℝ) :
    quadraticForm G x = edgeQuadraticSum G x := by
  have h1 := quadraticForm_eq_double_sum G x
  have h2 := two_mul_edgeQuadraticSum G x
  linarith

omit [DecidableEq V] in
/-- Sum over edges of squares is nonnegative. -/
lemma edgeQuadraticSum_nonneg (x : V → ℝ) : 0 ≤ edgeQuadraticSum G x :=
  Finset.sum_nonneg fun e _ => edgeDiffTerm_nonneg x e

/-- For every `x : V → ℝ`, `xᵀ L x ≥ 0`. -/
lemma quadraticForm_nonneg (x : V → ℝ) : 0 ≤ quadraticForm G x := by
  rw [quadraticForm_eq_edgeSum]
  exact edgeQuadraticSum_nonneg G x

end LaplacianDefs

end FIEDLER

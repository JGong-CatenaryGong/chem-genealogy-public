/-
  ChemLean — Imaginary-Time Ground-State Projection (TH-000084), ground-state manifold and orthogonal projection.

  虚时基态投影：基态流形与正交投影.

  `ChemLean.ITSP.SpectralSystem.*`: the closed ground manifold `groundManifold S` is complete
  (so it admits an orthogonal projection), and the ground component of a normalizable initial
  state is exactly the orthogonal projection of the initial state onto that manifold.

  Theory Card: TH-000084 v3, discipline v2.
  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.Basic

open Filter Topology
open scoped Classical

namespace ChemLean.ITSP.SpectralSystem

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


/-- The closed ground manifold is complete, hence admits an orthogonal projection. -/
instance groundManifold_hasOrthogonalProjection (S : SpectralSystem H) :
    (groundManifold S).HasOrthogonalProjection :=
  have : CompleteSpace (groundManifold S) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- The ground component lies in the closed ground manifold. -/
theorem groundComponent_mem_groundManifold (S : SpectralSystem H) (c : ℕ → ℂ) :
    groundComponent S c ∈ groundManifold S := by
  refine tsum_mem (s := groundManifold S) (Submodule.isClosed_topologicalClosure _) fun n => ?_
  split_ifs with h
  · exact (groundManifold S).smul_mem (c n) ((groundSpan S).le_topologicalClosure
      (Submodule.subset_span (s := {x : H | ∃ n, S.isGroundLevel n ∧ S.eigenfunction n = x})
        ⟨n, h, rfl⟩))
  · simp

/-- The initial state minus its ground component is orthogonal to the span of the ground-level
eigenfunctions. -/
theorem sub_groundComponent_mem_orthogonal (S : SpectralSystem H) {c : ℕ → ℂ}
    (hc : Normalizable c) :
    (∑' n, c n • S.eigenfunction n) - groundComponent S c ∈ (groundSpan S)ᗮ := by
  rw [groundSpan, Submodule.mem_orthogonal]
  intro w hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨n, hn, rfl⟩
      rw [show groundComponent S c = ∑' m, (if S.isGroundLevel m then c m else 0) •
        S.eigenfunction m from rfl, inner_sub_right, S.inner_smul (S.summable_smul hc) n,
        S.inner_smul (S.summable_groundComponent hc) n, ite_eq_left hn, sub_self]
  | zero => simp
  | add x y hx hy hpx hpy => rw [inner_add_left, hpx, hpy]; ring
  | smul a x hx hpx => rw [inner_smul_left, hpx, mul_zero]

/-- The ground component is the orthogonal projection of the initial state onto the closed
ground manifold. -/
theorem starProjection_eq_groundComponent (S : SpectralSystem H) {c : ℕ → ℂ}
    (hc : Normalizable c) :
    (groundManifold S).starProjection (∑' n, c n • S.eigenfunction n) = groundComponent S c := by
  refine Submodule.eq_starProjection_of_mem_orthogonal (S.groundComponent_mem_groundManifold c) ?_
  rw [groundManifold, Submodule.mem_orthogonal]
  intro z hz
  rw [← Submodule.orthogonal_orthogonal_eq_closure] at hz
  have h0 := hz _ (S.sub_groundComponent_mem_orthogonal hc)
  rw [← inner_conj_symm, h0]
  simp

omit [CompleteSpace H] in
/-- The evolved state at `τ = 0` is the initial state, for every reference energy. -/
theorem imaginaryTimeState_eq_initial (S : SpectralSystem H) (c : ℕ → ℂ) (V : ℝ) :
    imaginaryTimeState S c V 0 = ∑' n, c n • S.eigenfunction n := by
  rw [imaginaryTimeState]
  refine tsum_congr fun n => ?_
  rw [imaginaryTimeAmplitude]
  simp

end

end ChemLean.ITSP.SpectralSystem

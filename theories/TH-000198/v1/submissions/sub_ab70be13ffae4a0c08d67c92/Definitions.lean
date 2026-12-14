/-
  Definitions for TH-000198: Degenerate Stationary Perturbation Theory
  and Good States (DPT).

  The model is a finite-dimensional complex Hilbert space `E` with two
  Hermitian (symmetric) linear operators `H0` and `V`.  A degenerate
  unperturbed eigenvalue `E0 : ℝ` determines the eigenspace
  `D = ker (H0 - E0)`.  The orthogonal projector onto `D` is Mathlib's
  `Submodule.starProjection`, and the projected perturbation on `D` is the
  compression `P V P`.

  The kernel module `ChemLean.Kernel.Spectral` supplies
  `PerturbationInterface` (coefficients `E0`, `E1`, `E2` and the truncated
  energy `approxEnergy`); `QuantityConvention` supplies the units convention.
-/

import ChemLean.Kernel.Spectral
import ChemLean.Kernel.Units
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open scoped InnerProductSpace
open ComplexConjugate

namespace DPT

noncomputable section

section Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The unperturbed degenerate eigenspace `D = ker (H0 - E0 I)` for a real
    eigenvalue `E0` of an operator `H0`. -/
def degEigenspace (H0 : E →ₗ[ℂ] E) (E0 : ℝ) : Submodule ℂ E :=
  Module.End.eigenspace H0 (E0 : ℂ)

/-- The compression `P V P`, where `P` is the orthogonal projection onto a
    closed subspace `D`.  It is an endomorphism of the full space `E`. -/
def compressedOperator (D : Submodule ℂ E) [D.HasOrthogonalProjection]
    (V : E →ₗ[ℂ] E) : E →ₗ[ℂ] E :=
  (D.starProjection : E →ₗ[ℂ] E) ∘ₗ V ∘ₗ (D.starProjection : E →ₗ[ℂ] E)

/-- The projected perturbation `P V P` restricted to the subspace `D` itself. -/
def projectedPerturbation (D : Submodule ℂ E) [D.HasOrthogonalProjection]
    (V : E →ₗ[ℂ] E) : D →ₗ[ℂ] D where
  toFun g := ⟨D.starProjection (V (g : E)), D.starProjection_apply_mem _⟩
  map_add' g h := by
    ext
    simp
  map_smul' c g := by
    ext
    simp

/-- A good zeroth-order state for the projected perturbation: a nonzero
    vector in `D` that is an eigenvector of `P V P` with real eigenvalue
    `v_a`. -/
def IsGoodState (D : Submodule ℂ E) [D.HasOrthogonalProjection]
    (V : E →ₗ[ℂ] E) (v_a : ℝ) (g : E) : Prop :=
  g ∈ D ∧ g ≠ 0 ∧ compressedOperator D V g = (v_a : ℂ) • g

/-- A basis of `D` consisting of good states with first-order shifts `v`. -/
def IsGoodStateBasis (D : Submodule ℂ E) [D.HasOrthogonalProjection]
    (V : E →ₗ[ℂ] E) {n : ℕ} (g : OrthonormalBasis (Fin n) ℂ D)
    (v : Fin n → ℝ) : Prop :=
  ∀ a : Fin n, projectedPerturbation D V (g a) = (v a : ℂ) • g a

/-- The perturbed operator `H(λ) = H0 + λ V` for real `λ`. -/
def perturbedOp (H0 V : E →ₗ[ℂ] E) (lam : ℝ) : E →ₗ[ℂ] E :=
  H0 + (lam : ℂ) • V

/-- A (possibly non-analytic) eigenbranch: for every real `λ`, the vector
    `ψ λ` solves `H(λ) ψ(λ) = E(λ) ψ(λ)`. -/
def IsEigenbranch (H0 V : E →ₗ[ℂ] E) (Efun : ℝ → ℝ) (ψ : ℝ → E) : Prop :=
  ∀ lam : ℝ, perturbedOp H0 V lam (ψ lam) = (Efun lam : ℂ) • ψ lam

/-- An analytic eigenbranch near `λ = 0`: the eigenvalue function and the
    eigenvector function are both analytic at `0` and satisfy the eigenvalue
    equation for all real `λ`. -/
def IsAnalyticEigenbranch (H0 V : E →ₗ[ℂ] E) (Efun : ℝ → ℝ) (ψ : ℝ → E) : Prop :=
  IsEigenbranch H0 V Efun ψ ∧ AnalyticAt ℝ Efun 0 ∧ AnalyticAt ℝ ψ 0

/-- Residual of the eigenvalue equation:
    `H(λ) ψ(λ) - E(λ) ψ(λ)`.  It vanishes identically along an eigenbranch. -/
def branchResidual (H0 V : E →ₗ[ℂ] E) (Efun : ℝ → ℝ) (ψ : ℝ → E) : ℝ → E :=
  fun lam => perturbedOp H0 V lam (ψ lam) - (Efun lam : ℂ) • ψ lam

/-- Positive gap separating the degenerate eigenvalue `E0` from every other
    eigenvalue of `H0`.  Eigenvalues are compared through the complex scalar
    spectrum; for Hermitian `H0` they are real. -/
def HasPositiveOutsideGap (H0 : E →ₗ[ℂ] E) (E0 : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ μ : ℂ, Module.End.HasEigenvalue H0 μ → μ ≠ (E0 : ℂ) →
      δ ≤ ‖μ - (E0 : ℂ)‖

/-- Second-order energy coefficient
    `∑_m |⟨m|V|g⟩|² / (E0 - E_m)` for an orthonormal family `b` of
    eigenstates of `H0` outside `D` with eigenvalues `Eout`. -/
def secondOrderEnergyCoefficient {ι : Type*} [Fintype ι]
    (E0 : ℝ) (Eout : ι → ℝ) (V : E →ₗ[ℂ] E) (g : E) (b : ι → E) : ℝ :=
  ∑ m : ι, ‖inner ℂ (b m) (V g)‖ ^ 2 / (E0 - Eout m)

/-- The first-order outside-space correction vector
    `-∑_m (⟨m|V|g⟩ / (E_m - E0)) |m⟩`. -/
def outsideCorrection {ι : Type*} [Fintype ι]
    (E0 : ℝ) (Eout : ι → ℝ) (V : E →ₗ[ℂ] E) (g : E) (b : ι → E) : E :=
  -∑ m : ι, (inner ℂ (b m) (V g) / ((Eout m : ℂ) - (E0 : ℂ))) • b m

/-- The truncated second-order perturbation interface from the shared kernel
    `ChemLean.Kernel.Spectral`, instantiated with the branch coefficients. -/
def branchInterface (E0 E1 E2 : ℝ) : ChemLean.Kernel.PerturbationInterface where
  E0 := E0
  E1 := E1
  E2 := E2

/-- Units and sign conventions for the finite-dimensional perturbation model. -/
def perturbationConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "E(λ)"
    unit := "coherent energy units (real scalar)"
    reference := "unperturbed degenerate level E0 with H(λ) = H0 + λ V" }

/-- The kernel `PerturbationInterface.approxEnergy` specializes to the
    truncated second-order expansion from the branch coefficients. -/
lemma branchInterface_approxEnergy (E0 E1 E2 lam : ℝ) :
    (branchInterface E0 E1 E2).approxEnergy lam =
      E0 + lam * E1 + lam ^ 2 * E2 := rfl

/-! ### Elementary inner-product and projection lemmas -/

/-- Inner product with an orthogonal projection on the right reduces to the
    original vector when the left vector lies in the subspace. -/
lemma inner_starProjection_eq_self {D : Submodule ℂ E} [D.HasOrthogonalProjection]
    (x y : E) (hy : y ∈ D) : inner ℂ (D.starProjection x) y = inner ℂ x y := by
  have h : inner ℂ (x - D.starProjection x) y = 0 :=
    D.starProjection_inner_eq_zero x y hy
  rw [inner_sub_left] at h
  exact (sub_eq_zero.mp h).symm

/-- Inner product with an orthogonal projection on the right reduces to the
    original vector when the left vector lies in the subspace (right
    projection version). -/
lemma inner_eq_starProjection {D : Submodule ℂ E} [D.HasOrthogonalProjection]
    (x y : E) (hx : x ∈ D) : inner ℂ x (D.starProjection y) = inner ℂ x y := by
  calc
    inner ℂ x (D.starProjection y) = conj (inner ℂ (D.starProjection y) x) := by
      rw [inner_conj_symm]
    _ = conj (inner ℂ y x) := by rw [inner_starProjection_eq_self y x hx]
    _ = inner ℂ x y := by rw [inner_conj_symm]

/-- The orthogonal projection of a vector in the subspace is the vector itself. -/
@[simp] lemma starProjection_eq_self_of_mem {D : Submodule ℂ E} [D.HasOrthogonalProjection]
    {x : E} (hx : x ∈ D) : D.starProjection x = x :=
  D.starProjection_eq_self_iff.mpr hx

/-- The orthogonal projection vanishes on the orthogonal complement. -/
lemma starProjection_eq_zero_of_mem_orthogonal {D : Submodule ℂ E} [D.HasOrthogonalProjection]
    {x : E} (hx : x ∈ Dᗮ) : D.starProjection x = 0 := by
  have h : D.orthogonalProjectionOnto x = 0 := D.orthogonalProjectionOnto_eq_zero_iff.mpr hx
  calc
    D.starProjection x = D.subtypeL (D.orthogonalProjectionOnto x) := rfl
    _ = D.subtypeL 0 := by rw [h]
    _ = 0 := rfl

/-- `P (H0 - E0) x = 0` for a symmetric `H0` and the eigenspace `D = ker (H0 - E0)`. -/
lemma starProjection_H0_sub_e0_eq_zero
    {H0 : E →ₗ[ℂ] E} (hH0 : H0.IsSymmetric) (E0 : ℝ) (x : E) :
    let D := degEigenspace H0 E0
    D.starProjection (H0 x - (E0 : ℂ) • x) = 0 := by
  let D := degEigenspace H0 E0
  have hmem : H0 x - (E0 : ℂ) • x ∈ Dᗮ := by
    change H0 x - (E0 : ℂ) • x ∈ (degEigenspace H0 E0)ᗮ
    rw [Submodule.mem_orthogonal']
    intro w hw
    have hHw : H0 w = (E0 : ℂ) • w := by
      simpa [D, degEigenspace] using (Module.End.mem_eigenspace_iff.mp hw)
    have hsymm : inner ℂ (H0 x - (E0 : ℂ) • x) w = 0 := by
      rw [inner_sub_left, inner_smul_left]
      have h1 : inner ℂ (H0 x) w = inner ℂ x (H0 w) := hH0 x w
      rw [h1, hHw, inner_smul_right]
      simp [Complex.conj_ofReal]
    exact hsymm
  exact starProjection_eq_zero_of_mem_orthogonal hmem

/-- `P H0 x = E0 * P x` on the eigenspace `D = ker (H0 - E0)`. -/
lemma starProjection_H0_apply
    {H0 : E →ₗ[ℂ] E} (hH0 : H0.IsSymmetric) (E0 : ℝ) (x : E) :
    let D := degEigenspace H0 E0
    D.starProjection (H0 x) = (E0 : ℂ) • D.starProjection x := by
  let D := degEigenspace H0 E0
  have hkill : D.starProjection (H0 x - (E0 : ℂ) • x) = 0 :=
    starProjection_H0_sub_e0_eq_zero hH0 E0 x
  have hlin : D.starProjection (H0 x) - (E0 : ℂ) • D.starProjection x = 0 := by
    simpa [map_sub, map_smul] using hkill
  exact sub_eq_zero.mp hlin

/-- A projected perturbation is symmetric on the degenerate subspace. -/
lemma projectedPerturbation_isSymmetric
    {D : Submodule ℂ E} [D.HasOrthogonalProjection]
    {V : E →ₗ[ℂ] E} (hV : V.IsSymmetric) :
    (projectedPerturbation D V).IsSymmetric := by
  intro x y
  rw [projectedPerturbation, LinearMap.coe_mk, AddHom.coe_mk]
  change inner ℂ (D.starProjection (V (x : E))) (y : E) =
    inner ℂ (x : E) (D.starProjection (V (y : E)))
  rw [inner_starProjection_eq_self _ _ y.prop]
  rw [inner_eq_starProjection _ _ x.prop]
  exact hV x y

/-- Coercion of the projected perturbation to `E` agrees with `P V` on `D`. -/
lemma projectedPerturbation_coe
    {D : Submodule ℂ E} [D.HasOrthogonalProjection]
    (V : E →ₗ[ℂ] E) (g : D) :
    ((projectedPerturbation D V g : D) : E) = D.starProjection (V (g : E)) := rfl

/-- On `D`, the compressed operator `P V P` agrees with the projected
    perturbation. -/
lemma compressedOperator_apply_of_mem
    {D : Submodule ℂ E} [D.HasOrthogonalProjection]
    (V : E →ₗ[ℂ] E) {g : E} (hg : g ∈ D) :
    compressedOperator D V g = D.starProjection (V g) := by
  simp [compressedOperator, LinearMap.comp_apply, hg]

/-- A good-state basis gives eigenvectors of the compressed operator on the
    ambient space `E`. -/
lemma goodEq_of_isGoodStateBasis
    {D : Submodule ℂ E} [D.HasOrthogonalProjection]
    {V : E →ₗ[ℂ] E} {n : ℕ} {g : OrthonormalBasis (Fin n) ℂ D}
    {v : Fin n → ℝ} (hgood : IsGoodStateBasis D V g v) (a : Fin n) :
    compressedOperator D V (g a : E) = (v a : ℂ) • (g a : E) := by
  have h := congrArg (fun x : D => (x : E)) (hgood a)
  rw [compressedOperator_apply_of_mem V (g a).prop]
  simpa [projectedPerturbation_coe] using h

/-- Every eigenspace of a symmetric operator is invariant under the operator
    when indexed by a real eigenvalue. -/
lemma degEigenspaceInvar
    {H0 : E →ₗ[ℂ] E} (E0 : ℝ) :
    ∀ v ∈ degEigenspace H0 E0, H0 v ∈ degEigenspace H0 E0 := by
  intro v hv
  have hv' : H0 v = (E0 : ℂ) • v := by
    simpa [degEigenspace] using (Module.End.mem_eigenspace_iff.mp hv)
  simpa [degEigenspace, Module.End.mem_eigenspace_iff, hv', smul_smul]

/-- The orthogonal complement of the eigenspace `D` is invariant under a
    symmetric `H0`. -/
lemma orthogonalComplement_degEigenspace_invariant
    {H0 : E →ₗ[ℂ] E} (hH0 : H0.IsSymmetric) (E0 : ℝ) :
    ∀ v ∈ (degEigenspace H0 E0)ᗮ, H0 v ∈ (degEigenspace H0 E0)ᗮ := by
  intro v hv
  have hEq : degEigenspace H0 E0 = Module.End.eigenspace H0 (E0 : ℂ) := rfl
  rw [hEq] at hv ⊢
  exact hH0.invariant_orthogonalComplement_eigenspace (E0 : ℂ) v hv

end Basic

end

end DPT

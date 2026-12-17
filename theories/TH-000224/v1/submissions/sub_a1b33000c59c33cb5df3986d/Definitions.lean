import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FunProp

/-!
# SGM — Excited-state SCF stationarity and squared-gradient minimization

Orbital-rotation model: `κ : Fin K → ℝ` parameterizes independent orbital
rotations, `E(κ)` is the electronic energy, `G(κ)` is the orbital gradient and
`H κ v = vᵀ Hess E(κ) v` is the orbital Hessian quadratic form.  The chain rule
along every line `s ↦ E(κ + s v)` is carried as explicit fields:

* `hasLineDeriv`: `d/ds E(κ + s v) = ∑ᵢ G(κ + s v)ᵢ vᵢ`;
* `hasLineDeriv2`: `d/ds ∑ᵢ G(κ + s v)ᵢ vᵢ = H(κ + s v) v`.

The squared-gradient objective is `J(κ) = ∑ᵢ G(κ)ᵢ²` (squared Frobenius norm).
Units: `E` and `H κ v` in joules (`Dimension.energy`), rotation parameters
dimensionless (so `G` is J per radian).
-/

namespace SGM

open scoped BigOperators

/-- Orbital-rotation coordinates: finitely many independent dimensionless angles. -/
abbrev Rot (K : ℕ) := Fin K → ℝ

/-- Finite-dimensional orbital-rotation energy model with its gradient map and
Hessian quadratic form, carrying the line chain rules explicitly. -/
structure RotationModel (K : ℕ) where
  /-- Electronic energy on the orbital-rotation manifold. -/
  E : Rot K → ℝ
  /-- Orbital gradient `G_μ = ∂E/∂κ_μ`. -/
  G : Rot K → Rot K
  /-- Orbital Hessian quadratic form `v ↦ vᵀ Hess(κ) v`. -/
  H : Rot K → Rot K → ℝ
  /-- Directional derivative of `E` along every line `κ + s v`. -/
  hasLineDeriv : ∀ (κ v : Rot K) (t : ℝ),
    HasDerivAt (fun s : ℝ => E (κ + s • v)) (∑ i, G (κ + t • v) i * v i) t
  /-- Directional derivative of `s ↦ ∑ᵢ G(κ + s v)ᵢ vᵢ` along every line. -/
  hasLineDeriv2 : ∀ (κ v : Rot K) (t : ℝ),
    HasDerivAt (fun s : ℝ => ∑ i, G (κ + s • v) i * v i) (H (κ + t • v) v) t

/-- Squared-gradient objective `J(κ) = ‖G(κ)‖_F² = ∑ᵢ Gᵢ(κ)²`. -/
noncomputable def gradSq {K : ℕ} (M : RotationModel K) (κ : Rot K) : ℝ :=
  ∑ i, (M.G κ i) ^ 2

/-- An SCF solution: a stationary point of `E` in orbital-rotation space. -/
def IsSCF {K : ℕ} (M : RotationModel K) (κ : Rot K) : Prop :=
  M.G κ = 0

/-- A global energy minimum. -/
def IsGlobalMin {K : ℕ} (M : RotationModel K) (κ : Rot K) : Prop :=
  ∀ κ' : Rot K, M.E κ ≤ M.E κ'

/-- A second-order saddle: the orbital Hessian has a positive and a negative
direction at `κ`. -/
def IsSaddle {K : ℕ} (M : RotationModel K) (κ : Rot K) : Prop :=
  (∃ v : Rot K, 0 < M.H κ v) ∧ (∃ w : Rot K, M.H κ w < 0)

/-- Coordinate direction `e_i` of the orbital-rotation space. -/
def coordDir {K : ℕ} (i : Fin K) : Rot K :=
  fun j => if j = i then (1 : ℝ) else 0

/-- Diagonal quadratic energy `E(κ) = ∑ᵢ (cᵢ/2) κᵢ²`. -/
noncomputable def quadE {K : ℕ} (c : Fin K → ℝ) (κ : Rot K) : ℝ :=
  ∑ i, (c i / 2) * (κ i) ^ 2

/-- Gradient of `quadE`: `G(κ)ᵢ = cᵢ κᵢ`. -/
def quadG {K : ℕ} (c : Fin K → ℝ) (κ : Rot K) : Rot K :=
  fun i => c i * κ i

/-- Hessian form of `quadE`: `H v = ∑ᵢ cᵢ vᵢ²`. -/
def quadH {K : ℕ} (c : Fin K → ℝ) (v : Rot K) : ℝ :=
  ∑ i, c i * (v i) ^ 2

/-- Diagonal quadratic energy model `E(κ) = ∑ᵢ (cᵢ/2) κᵢ²`, gradient
`G(κ)ᵢ = cᵢ κᵢ`, Hessian form `H(κ) v = ∑ᵢ cᵢ vᵢ²`. -/
noncomputable def quadModel {K : ℕ} (c : Fin K → ℝ) : RotationModel K where
  E := quadE c
  G := quadG c
  H := fun _ v => quadH c v
  hasLineDeriv := by
    intro κ v t
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin K)),
        HasDerivAt (fun s : ℝ => (c i / 2) * (κ i + s * v i) ^ 2)
          (c i * (κ i + t * v i) * v i) t := by
      intro i _
      have hlin : HasDerivAt (fun s : ℝ => κ i + s * v i) (v i) t := by
        have h1 : HasDerivAt (fun s : ℝ => s * v i) (v i) t := by
          simpa using (hasDerivAt_id t).mul_const (v i)
        simpa using h1.const_add (κ i)
      have hpow : HasDerivAt (fun s : ℝ => (κ i + s * v i) ^ 2)
          (2 * (κ i + t * v i) ^ (2 - 1) * v i) t := hlin.pow 2
      have hmul : HasDerivAt (fun s : ℝ => (c i / 2) * (κ i + s * v i) ^ 2)
          ((c i / 2) * (2 * (κ i + t * v i) ^ (2 - 1) * v i)) t :=
        hpow.const_mul (c i / 2)
      convert hmul using 1
      ring
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) hterm
    have hfun : (fun s : ℝ => quadE c (κ + s • v)) =
        fun s : ℝ => ∑ i ∈ (Finset.univ : Finset (Fin K)), (c i / 2) * (κ i + s * v i) ^ 2 := by
      funext s
      unfold quadE
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    convert hsum using 1
    unfold quadG
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  hasLineDeriv2 := by
    intro κ v t
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin K)),
        HasDerivAt (fun s : ℝ => c i * (κ i + s * v i) * v i) (c i * v i * v i) t := by
      intro i _
      have hlin : HasDerivAt (fun s : ℝ => κ i + s * v i) (v i) t := by
        have h1 : HasDerivAt (fun s : ℝ => s * v i) (v i) t := by
          simpa using (hasDerivAt_id t).mul_const (v i)
        simpa using h1.const_add (κ i)
      have hmul1 : HasDerivAt (fun s : ℝ => c i * (κ i + s * v i)) (c i * v i) t :=
        hlin.const_mul (c i)
      exact hmul1.mul_const (v i)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) hterm
    have hfun : (fun s : ℝ => ∑ i, quadG c (κ + s • v) i * v i) =
        fun s : ℝ => ∑ i ∈ (Finset.univ : Finset (Fin K)), c i * (κ i + s * v i) * v i := by
      funext s
      unfold quadG
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    convert hsum using 1
    unfold quadH
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring

/-- One-dimensional definite quadratic model `E(x) = x²/2` (K = 1, c = 1). -/
noncomputable def minModel : RotationModel 1 := quadModel (fun _ => 1)

/-- Two-dimensional indefinite quadratic model `E(x,y) = (x² − y²)/2`
(K = 2, c = (1, −1)); the origin is an SCF saddle with `H = x² − y²`. -/
noncomputable def saddleModel : RotationModel 2 :=
  quadModel (fun i => if i = 0 then (1 : ℝ) else -1)

/-- Negative-definite quadratic model `E(x,y) = −(x² + y²)/2`
(K = 2, c = (−1, −1)); the origin is an SCF local maximum. -/
noncomputable def negModel : RotationModel 2 := quadModel (fun _ => -1)

/-- Energy dimension `M L² T⁻²` (`J`). -/
def energyDimension : ChemLean.Kernel.Dimension := ChemLean.Kernel.Dimension.energy

def energyConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "E", unit := "J", reference := "electronic energy in orbital-rotation space" }

end SGM

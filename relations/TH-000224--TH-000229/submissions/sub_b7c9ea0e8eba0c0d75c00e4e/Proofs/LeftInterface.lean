/-
  Accepted interface copy (declaration names and signatures verbatim).
  theory_no: TH-000224
  version: 1
  submission_id: sub_a1b33000c59c33cb5df3986d
  repo_commit: 113a14501e8f4c245606216c1176a7b5958d51c7

  Source: accepted formalization of "Excited-State SCF Stationarity and Squared-Gradient Minimization".  Import lines removed and the
  source files concatenated in dependency order, so the union compiles as one
  module.  Declaration names and signatures are unchanged.
-/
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
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/- ===== Definitions.lean ===== -/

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

/- ===== Statements.lean ===== -/

/-!
# SGM — statements
-/

namespace SGM

open scoped BigOperators

/-- Squared-gradient objective is nonnegative. -/
def gradSqNonnegStatement : Prop :=
  ∀ (K : ℕ) (M : RotationModel K) (κ : Rot K), 0 ≤ gradSq M κ

/-- `J(κ) = 0` iff `κ` is an SCF stationary point (`G(κ) = 0`). -/
def gradSqEqZeroIffStatement : Prop :=
  ∀ (K : ℕ) (M : RotationModel K) (κ : Rot K), gradSq M κ = 0 ↔ IsSCF M κ

/-- Every local energy minimum is an SCF stationary point. -/
def localMinSCFStatement : Prop :=
  ∀ (K : ℕ) (M : RotationModel K) (κ : Rot K), IsLocalMin M.E κ → IsSCF M κ

/-- Every global energy minimum is an SCF stationary point. -/
def globalMinSCFStatement : Prop :=
  ∀ (K : ℕ) (M : RotationModel K) (κ : Rot K), IsGlobalMin M κ → IsSCF M κ

/-- Every local energy minimum is a zero of `J`. -/
def localMinGradSqZeroStatement : Prop :=
  ∀ (K : ℕ) (M : RotationModel K) (κ : Rot K), IsLocalMin M.E κ → gradSq M κ = 0

/-- Every global energy minimum is a zero of `J`. -/
def globalMinGradSqZeroStatement : Prop :=
  ∀ (K : ℕ) (M : RotationModel K) (κ : Rot K), IsGlobalMin M κ → gradSq M κ = 0

/-- At a stationary point with a negative Hessian direction, the point is not a
local energy minimum. -/
def saddleNotLocalMinStatement : Prop :=
  ∀ (K : ℕ) (M : RotationModel K) (κ : Rot K), IsSCF M κ →
    (∃ w : Rot K, M.H κ w < 0) → ¬ IsLocalMin M.E κ

/-- At a stationary point with a positive Hessian direction, the point is not a
local energy maximum. -/
def saddleNotLocalMaxStatement : Prop :=
  ∀ (K : ℕ) (M : RotationModel K) (κ : Rot K), IsSCF M κ →
    (∃ v : Rot K, 0 < M.H κ v) → ¬ IsLocalMax M.E κ

/-- A second-order saddle SCF solution is neither a local minimum nor a local
maximum of the energy. -/
def saddleNotExtremumStatement : Prop :=
  ∀ (K : ℕ) (M : RotationModel K) (κ : Rot K), IsSCF M κ → IsSaddle M κ →
    ¬ IsLocalMin M.E κ ∧ ¬ IsLocalMax M.E κ

/-- Stationarity alone does not fix a universal saddle order: there are SCF
stationary points whose Hessian is indefinite (one positive and one negative
direction) and SCF stationary points whose Hessian is negative semidefinite in
every direction. -/
def saddleOrderNotUniversalStatement : Prop :=
  (∃ (M : RotationModel 2) (κ : Rot 2),
      IsSCF M κ ∧ (∃ v : Rot 2, 0 < M.H κ v) ∧ (∃ w : Rot 2, M.H κ w < 0)) ∧
  (∃ (M : RotationModel 2) (κ : Rot 2),
      IsSCF M κ ∧ (∃ w : Rot 2, M.H κ w < 0) ∧ (∀ v : Rot 2, M.H κ v ≤ 0))

/-- Composite result. -/
def ResultStatement : Prop :=
  gradSqNonnegStatement ∧ gradSqEqZeroIffStatement ∧ localMinSCFStatement ∧
  globalMinSCFStatement ∧ localMinGradSqZeroStatement ∧ globalMinGradSqZeroStatement ∧
  saddleNotLocalMinStatement ∧ saddleNotLocalMaxStatement ∧
  saddleNotExtremumStatement ∧ saddleOrderNotUniversalStatement

/-- Concrete witness: the `K = 1` definite quadratic model has its global minimum
at the origin with `J = 0`; the `K = 2` indefinite model has an SCF saddle at the
origin with `J = 0` (`H(x,y) = x² − y²`), not a local energy minimum/maximum,
whose `J`-zero set is exactly the origin; the negative-definite model has an SCF
local maximum with `J = 0` and `H ≤ 0` everywhere. -/
def witnessStatement : Prop :=
  IsSCF minModel 0 ∧ IsGlobalMin minModel 0 ∧ gradSq minModel 0 = 0 ∧
  IsSCF saddleModel 0 ∧ IsSaddle saddleModel 0 ∧
  (¬ IsLocalMin saddleModel.E 0) ∧ (¬ IsLocalMax saddleModel.E 0) ∧
  gradSq saddleModel 0 = 0 ∧
  (∀ κ : Rot 2, gradSq saddleModel κ = 0 ↔ κ = 0) ∧
  saddleModel.H 0 (coordDir 0) = 1 ∧ saddleModel.H 0 (coordDir 1) = -1 ∧
  IsSCF negModel 0 ∧ gradSq negModel 0 = 0 ∧
  (∀ v : Rot 2, negModel.H 0 v ≤ 0) ∧
  (∃ w : Rot 2, negModel.H 0 w < 0)

end SGM

/- ===== Proofs.lean ===== -/

set_option linter.unusedVariables false

/-!
# SGM — proofs
-/

namespace SGM

open scoped BigOperators Topology
open Filter

/-! ## `J ≥ 0` and its zero set vs SCF stationarity -/

theorem gradSq_nonneg {K : ℕ} (M : RotationModel K) (κ : Rot K) : 0 ≤ gradSq M κ :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (M.G κ i))

theorem gradSq_eq_zero_iff {K : ℕ} (M : RotationModel K) (κ : Rot K) :
    gradSq M κ = 0 ↔ IsSCF M κ := by
  unfold gradSq IsSCF
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (M.G κ i))]
  constructor
  · intro h
    funext i
    exact sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
  · intro h i _
    rw [h]
    simp

theorem scf_gradSq_zero {K : ℕ} (M : RotationModel K) (κ : Rot K) (h : IsSCF M κ) :
    gradSq M κ = 0 :=
  (gradSq_eq_zero_iff M κ).mpr h

theorem gradSq_zero_scf {K : ℕ} (M : RotationModel K) (κ : Rot K) (h : gradSq M κ = 0) :
    IsSCF M κ :=
  (gradSq_eq_zero_iff M κ).mp h

/-! ## First-order stationarity: local/global minima are SCF solutions -/

lemma sum_mul_coordDir {K : ℕ} (g : Rot K) (i : Fin K) :
    ∑ j, g j * coordDir i j = g i := by
  unfold coordDir
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

lemma isLocalMin_line {K : ℕ} (M : RotationModel K) (κ v : Rot K)
    (hmin : IsLocalMin M.E κ) :
    IsLocalMin (fun s : ℝ => M.E (κ + s • v)) 0 := by
  have hcont : ContinuousAt (fun s : ℝ => κ + s • v) 0 := by
    have hc : Continuous (fun s : ℝ => κ + s • v) := by
      refine continuous_pi (fun i => ?_)
      change Continuous (fun s : ℝ => κ i + s * v i)
      exact continuous_const.add (continuous_id.mul continuous_const)
    exact hc.continuousAt
  have hmin' : IsLocalMin M.E ((fun s : ℝ => κ + s • v) 0) := by
    simpa using hmin
  have hcomp : IsLocalMin (M.E ∘ (fun s : ℝ => κ + s • v)) 0 :=
    hmin'.comp_continuous (g := fun s : ℝ => κ + s • v) (b := 0) hcont
  convert hcomp using 1
  funext s
  rfl

lemma isLocalMax_line {K : ℕ} (M : RotationModel K) (κ v : Rot K)
    (hmax : IsLocalMax M.E κ) :
    IsLocalMax (fun s : ℝ => M.E (κ + s • v)) 0 := by
  have hcont : ContinuousAt (fun s : ℝ => κ + s • v) 0 := by
    have hc : Continuous (fun s : ℝ => κ + s • v) := by
      refine continuous_pi (fun i => ?_)
      change Continuous (fun s : ℝ => κ i + s * v i)
      exact continuous_const.add (continuous_id.mul continuous_const)
    exact hc.continuousAt
  have hmax' : IsLocalMax M.E ((fun s : ℝ => κ + s • v) 0) := by
    simpa using hmax
  have hcomp : IsLocalMax (M.E ∘ (fun s : ℝ => κ + s • v)) 0 :=
    hmax'.comp_continuous (g := fun s : ℝ => κ + s • v) (b := 0) hcont
  convert hcomp using 1
  funext s
  rfl

theorem localMin_isSCF {K : ℕ} (M : RotationModel K) (κ : Rot K)
    (hmin : IsLocalMin M.E κ) : IsSCF M κ := by
  funext i
  show M.G κ i = 0
  have hline : IsLocalMin (fun s : ℝ => M.E (κ + s • coordDir i)) 0 :=
    isLocalMin_line M κ (coordDir i) hmin
  have hderiv : HasDerivAt (fun s : ℝ => M.E (κ + s • coordDir i)) (M.G κ i) 0 := by
    have h := M.hasLineDeriv κ (coordDir i) 0
    simpa [zero_smul, add_zero, sum_mul_coordDir] using h
  exact hline.hasDerivAt_eq_zero hderiv

theorem globalMin_isSCF {K : ℕ} (M : RotationModel K) (κ : Rot K)
    (h : IsGlobalMin M κ) : IsSCF M κ := by
  have hloc : IsLocalMin M.E κ :=
    Filter.Eventually.of_forall (fun x => h x)
  exact localMin_isSCF M κ hloc

theorem localMin_gradSq_zero {K : ℕ} (M : RotationModel K) (κ : Rot K)
    (h : IsLocalMin M.E κ) : gradSq M κ = 0 :=
  scf_gradSq_zero M κ (localMin_isSCF M κ h)

theorem globalMin_gradSq_zero {K : ℕ} (M : RotationModel K) (κ : Rot K)
    (h : IsGlobalMin M κ) : gradSq M κ = 0 :=
  scf_gradSq_zero M κ (globalMin_isSCF M κ h)

/-! ## One-dimensional second-order sign lemmas -/

theorem not_localMin_of_second_deriv_neg {φ φ' : ℝ → ℝ} {c : ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt φ (φ' t) t)
    (hsecond : HasDerivAt φ' c 0) (h0 : φ' 0 = 0) (hc : c < 0) :
    ¬ IsLocalMin φ 0 := by
  intro hmin
  have htend : Tendsto (fun t : ℝ => t⁻¹ • (φ' (0 + t) - φ' 0)) (𝓝[>] (0 : ℝ)) (𝓝 c) :=
    hsecond.tendsto_slope_zero_right
  have hmem : Set.Iio (c / 2) ∈ 𝓝 c := by
    apply isOpen_Iio.mem_nhds
    show c < c / 2
    linarith
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (φ' (0 + t) - φ' 0) < c / 2 :=
    htend.eventually hmem
  have hev' : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * φ' t < c / 2 := by
    filter_upwards [hev] with t ht
    simpa [h0] using ht
  obtain ⟨ε, hε, hsub⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hev'
  have hderivneg : ∀ t ∈ Set.Ioo (0 : ℝ) ε, φ' t < 0 := by
    intro t ht
    have hP : t⁻¹ * φ' t < c / 2 := hsub ht
    have htpos : 0 < t := ht.1
    have hhalf : c / 2 < 0 := by linarith
    have hcalc : φ' t = t * (t⁻¹ * φ' t) := by
      field_simp [ne_of_gt htpos]
    rw [hcalc]
    simpa using mul_lt_mul_of_pos_left (lt_trans hP hhalf) htpos
  have hanti : StrictAntiOn φ (Set.Icc (0 : ℝ) (ε / 2)) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := φ') (D := Set.Icc (0 : ℝ) (ε / 2))
      (convex_Icc _ _) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr (fun x => (hderiv x).continuousAt)).continuousOn
    · intro x _
      exact (hderiv x).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact hderivneg x ⟨hx.1, by linarith [hx.2]⟩
  have hmin' : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ 0 ≤ φ t :=
    hmin.filter_mono nhdsWithin_le_nhds
  have hevIoo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) (ε / 2) :=
    (nhdsGT_basis (0 : ℝ)).mem_iff.mpr ⟨ε / 2, by linarith, subset_rfl⟩
  have hboth : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ t < φ 0 ∧ φ 0 ≤ φ t := by
    filter_upwards [hevIoo, hmin'] with t ht hle
    refine ⟨?_, hle⟩
    exact hanti ⟨le_rfl, by linarith [ht.2]⟩ ⟨le_of_lt ht.1, le_of_lt ht.2⟩ ht.1
  obtain ⟨t, ht⟩ := hboth.exists
  exact absurd ht.2 (not_le.mpr ht.1)

theorem not_localMax_of_second_deriv_pos {φ φ' : ℝ → ℝ} {c : ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt φ (φ' t) t)
    (hsecond : HasDerivAt φ' c 0) (h0 : φ' 0 = 0) (hc : 0 < c) :
    ¬ IsLocalMax φ 0 := by
  intro hmax
  have htend : Tendsto (fun t : ℝ => t⁻¹ • (φ' (0 + t) - φ' 0)) (𝓝[>] (0 : ℝ)) (𝓝 c) :=
    hsecond.tendsto_slope_zero_right
  have hmem : Set.Ioi (c / 2) ∈ 𝓝 c := by
    apply isOpen_Ioi.mem_nhds
    show c / 2 < c
    linarith
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), c / 2 < t⁻¹ • (φ' (0 + t) - φ' 0) :=
    htend.eventually hmem
  have hev' : ∀ᶠ t in 𝓝[>] (0 : ℝ), c / 2 < t⁻¹ * φ' t := by
    filter_upwards [hev] with t ht
    simpa [h0] using ht
  obtain ⟨ε, hε, hsub⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hev'
  have hderivpos : ∀ t ∈ Set.Ioo (0 : ℝ) ε, 0 < φ' t := by
    intro t ht
    have hP : c / 2 < t⁻¹ * φ' t := hsub ht
    have htpos : 0 < t := ht.1
    have hhalf : 0 < c / 2 := by linarith
    have hcalc : φ' t = t * (t⁻¹ * φ' t) := by
      field_simp [ne_of_gt htpos]
    rw [hcalc]
    exact mul_pos htpos (lt_trans hhalf hP)
  have hmono : StrictMonoOn φ (Set.Icc (0 : ℝ) (ε / 2)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := φ') (D := Set.Icc (0 : ℝ) (ε / 2))
      (convex_Icc _ _) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr (fun x => (hderiv x).continuousAt)).continuousOn
    · intro x _
      exact (hderiv x).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact hderivpos x ⟨hx.1, by linarith [hx.2]⟩
  have hmax' : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ t ≤ φ 0 :=
    hmax.filter_mono nhdsWithin_le_nhds
  have hevIoo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) (ε / 2) :=
    (nhdsGT_basis (0 : ℝ)).mem_iff.mpr ⟨ε / 2, by linarith, subset_rfl⟩
  have hboth : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ 0 < φ t ∧ φ t ≤ φ 0 := by
    filter_upwards [hevIoo, hmax'] with t ht hle
    refine ⟨?_, hle⟩
    exact hmono ⟨le_rfl, by linarith [ht.2]⟩ ⟨le_of_lt ht.1, le_of_lt ht.2⟩ ht.1
  obtain ⟨t, ht⟩ := hboth.exists
  exact absurd ht.2 (not_le.mpr ht.1)

/-! ## Saddle SCF solutions are not extrema -/

theorem not_localMin_of_H_neg {K : ℕ} (M : RotationModel K) (κ : Rot K)
    (hscf : IsSCF M κ) (hneg : ∃ w : Rot K, M.H κ w < 0) :
    ¬ IsLocalMin M.E κ := by
  obtain ⟨w, hw⟩ := hneg
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => M.E (κ + s • w))
      (∑ i, M.G (κ + t • w) i * w i) t := fun t => M.hasLineDeriv κ w t
  have hsecond : HasDerivAt (fun t : ℝ => ∑ i, M.G (κ + t • w) i * w i) (M.H κ w) 0 := by
    have h := M.hasLineDeriv2 κ w 0
    simpa using h
  have h0 : (∑ i, M.G (κ + (0 : ℝ) • w) i * w i) = 0 := by
    simp only [zero_smul, add_zero]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [show M.G κ i = 0 from congrFun hscf i, zero_mul]
  exact fun hmin =>
    not_localMin_of_second_deriv_neg hderiv hsecond h0 hw (isLocalMin_line M κ w hmin)

theorem not_localMax_of_H_pos {K : ℕ} (M : RotationModel K) (κ : Rot K)
    (hscf : IsSCF M κ) (hpos : ∃ v : Rot K, 0 < M.H κ v) :
    ¬ IsLocalMax M.E κ := by
  obtain ⟨v, hv⟩ := hpos
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => M.E (κ + s • v))
      (∑ i, M.G (κ + t • v) i * v i) t := fun t => M.hasLineDeriv κ v t
  have hsecond : HasDerivAt (fun t : ℝ => ∑ i, M.G (κ + t • v) i * v i) (M.H κ v) 0 := by
    have h := M.hasLineDeriv2 κ v 0
    simpa using h
  have h0 : (∑ i, M.G (κ + (0 : ℝ) • v) i * v i) = 0 := by
    simp only [zero_smul, add_zero]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [show M.G κ i = 0 from congrFun hscf i, zero_mul]
  exact fun hmax =>
    not_localMax_of_second_deriv_pos hderiv hsecond h0 hv (isLocalMax_line M κ v hmax)

theorem saddle_not_extremum {K : ℕ} (M : RotationModel K) (κ : Rot K)
    (hscf : IsSCF M κ) (hs : IsSaddle M κ) :
    ¬ IsLocalMin M.E κ ∧ ¬ IsLocalMax M.E κ :=
  ⟨not_localMin_of_H_neg M κ hscf hs.2, not_localMax_of_H_pos M κ hscf hs.1⟩

/-! ## Saddle order is not universal -/

theorem saddle_order_not_universal : saddleOrderNotUniversalStatement := by
  constructor
  · refine ⟨saddleModel, 0, ?_, ?_, ?_⟩
    · funext i
      fin_cases i <;> simp [saddleModel, quadModel, quadG]
    · refine ⟨coordDir 0, ?_⟩
      simp [saddleModel, quadModel, quadH, coordDir, Fin.sum_univ_two]
    · refine ⟨coordDir 1, ?_⟩
      simp [saddleModel, quadModel, quadH, coordDir, Fin.sum_univ_two]
  · refine ⟨negModel, 0, ?_, ?_, ?_⟩
    · funext i
      fin_cases i <;> simp [negModel, quadModel, quadG]
    · refine ⟨coordDir 0, ?_⟩
      simp [negModel, quadModel, quadH, coordDir, Fin.sum_univ_two]
    · intro v
      simp only [negModel, quadModel, quadH, Fin.sum_univ_two]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- Composite result. -/
theorem Result : ResultStatement := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K M κ
    exact gradSq_nonneg M κ
  · intro K M κ
    exact gradSq_eq_zero_iff M κ
  · intro K M κ h
    exact localMin_isSCF M κ h
  · intro K M κ h
    exact globalMin_isSCF M κ h
  · intro K M κ h
    exact localMin_gradSq_zero M κ h
  · intro K M κ h
    exact globalMin_gradSq_zero M κ h
  · intro K M κ hscf hneg
    exact not_localMin_of_H_neg M κ hscf hneg
  · intro K M κ hscf hpos
    exact not_localMax_of_H_pos M κ hscf hpos
  · intro K M κ hscf hs
    exact saddle_not_extremum M κ hscf hs
  · exact saddle_order_not_universal

/-! ## Concrete witness -/

theorem witness : witnessStatement := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- IsSCF minModel 0
    funext i
    fin_cases i
    simp [minModel, quadModel, quadG]
  · -- IsGlobalMin minModel 0
    intro κ
    simp [minModel, quadModel, quadE]
    positivity
  · -- gradSq minModel 0 = 0
    simp [gradSq, minModel, quadModel, quadG]
  · -- IsSCF saddleModel 0
    funext i
    fin_cases i <;> simp [saddleModel, quadModel, quadG]
  · -- IsSaddle saddleModel 0
    constructor
    · refine ⟨coordDir 0, ?_⟩
      simp [saddleModel, quadModel, quadH, coordDir, Fin.sum_univ_two]
    · refine ⟨coordDir 1, ?_⟩
      simp [saddleModel, quadModel, quadH, coordDir, Fin.sum_univ_two]
  · -- not local min
    have hscf : IsSCF saddleModel 0 := by
      funext i
      fin_cases i <;> simp [saddleModel, quadModel, quadG]
    have hneg : ∃ w : Rot 2, saddleModel.H 0 w < 0 := by
      refine ⟨coordDir 1, ?_⟩
      simp [saddleModel, quadModel, quadH, coordDir, Fin.sum_univ_two]
    exact not_localMin_of_H_neg saddleModel 0 hscf hneg
  · -- not local max
    have hscf : IsSCF saddleModel 0 := by
      funext i
      fin_cases i <;> simp [saddleModel, quadModel, quadG]
    have hpos : ∃ v : Rot 2, 0 < saddleModel.H 0 v := by
      refine ⟨coordDir 0, ?_⟩
      simp [saddleModel, quadModel, quadH, coordDir, Fin.sum_univ_two]
    exact not_localMax_of_H_pos saddleModel 0 hscf hpos
  · -- gradSq saddleModel 0 = 0
    simp [gradSq, saddleModel, quadModel, quadG]
  · -- J-zero set of saddleModel is {0}
    intro κ
    constructor
    · intro h
      have hsum : κ 0 ^ 2 + κ 1 ^ 2 = 0 := by
        have h' := h
        simp only [gradSq, saddleModel, quadModel, quadG, Fin.sum_univ_two] at h'
        simpa using h'
      have h0 : κ 0 = 0 := by nlinarith [sq_nonneg (κ 0), sq_nonneg (κ 1)]
      have h1 : κ 1 = 0 := by nlinarith [sq_nonneg (κ 0), sq_nonneg (κ 1)]
      funext i
      fin_cases i <;> simp [h0, h1]
    · intro hk
      subst hk
      simp [gradSq, saddleModel, quadModel, quadG]
  · -- H saddleModel 0 (coordDir 0) = 1
    simp [saddleModel, quadModel, quadH, coordDir, Fin.sum_univ_two]
  · -- H saddleModel 0 (coordDir 1) = -1
    simp [saddleModel, quadModel, quadH, coordDir, Fin.sum_univ_two]
  · -- IsSCF negModel 0
    funext i
    fin_cases i <;> simp [negModel, quadModel, quadG]
  · -- gradSq negModel 0 = 0
    simp [gradSq, negModel, quadModel, quadG]
  · -- H negModel 0 ≤ 0
    intro v
    simp only [negModel, quadModel, quadH, Fin.sum_univ_two]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  · -- ∃ w, H negModel 0 w < 0
    refine ⟨coordDir 0, ?_⟩
    simp [negModel, quadModel, quadH, coordDir, Fin.sum_univ_two]

end SGM

/- ===== Theory.lean ===== -/

/-!
# SGM — theory document
-/

namespace SGM

/-- Bundle of the proved statements. -/
structure Bundle where
  gradSq_nonneg : gradSqNonnegStatement
  gradSq_eq_zero_iff : gradSqEqZeroIffStatement
  localMin_isSCF : localMinSCFStatement
  globalMin_isSCF : globalMinSCFStatement
  localMin_gradSq_zero : localMinGradSqZeroStatement
  globalMin_gradSq_zero : globalMinGradSqZeroStatement
  not_localMin_of_H_neg : saddleNotLocalMinStatement
  not_localMax_of_H_pos : saddleNotLocalMaxStatement
  saddle_not_extremum : saddleNotExtremumStatement
  saddle_order_not_universal : saddleOrderNotUniversalStatement

theorem composed_bundle : Bundle :=
  { gradSq_nonneg := fun K M κ => gradSq_nonneg M κ
    gradSq_eq_zero_iff := fun K M κ => gradSq_eq_zero_iff M κ
    localMin_isSCF := fun K M κ h => localMin_isSCF M κ h
    globalMin_isSCF := fun K M κ h => globalMin_isSCF M κ h
    localMin_gradSq_zero := fun K M κ h => localMin_gradSq_zero M κ h
    globalMin_gradSq_zero := fun K M κ h => globalMin_gradSq_zero M κ h
    not_localMin_of_H_neg := fun K M κ hscf hneg => not_localMin_of_H_neg M κ hscf hneg
    not_localMax_of_H_pos := fun K M κ hscf hpos => not_localMax_of_H_pos M κ hscf hpos
    saddle_not_extremum := fun K M κ hscf hs => saddle_not_extremum M κ hscf hs
    saddle_order_not_universal := saddle_order_not_universal }

def theory_summary : String :=
  "SGM（激发态SCF驻点与平方梯度极小化）：在有限维轨道转动空间 `Fin K → ℝ` 上给定电子能量 " ++
  "`E`、轨道梯度 `G` 与 Hessian 二次型 `H κ v`，沿每条直线的链式法则作为显式字段；" ++
  "`J(κ) = ∑ᵢ G(κ)ᵢ²`。证明：`J ≥ 0`；`J(κ)=0 ↔ G(κ)=0`（SCF 驻点恰为 `J` 的零点）；" ++
  "每个局部/全局能量极小点是 SCF 驻点且 `J=0`（沿坐标直线用 Fermat 定理 `IsLocalMin.hasDerivAt_eq_zero`）；" ++
  "在驻点处若 `H κ w<0`（负方向），由一维二阶导数符号引理（`tendsto_slope_zero_right` + `StrictAntiOn`）" ++
  "得该点非局部极小；若 `H κ v>0` 则非局部极大；二阶鞍点既非极小也非极大。驻点性不决定统一鞍点阶数：" ++
  "存在 Hessian 不定（正、负方向并存）的 SCF 驻点，也存在 Hessian 负半定的 SCF 驻点。具体见证：" ++
  "`E(x)=x²/2` 原点为全局极小且 `J=0`；`E(x,y)=(x²−y²)/2` 原点为 SCF 鞍点，`J` 零点集恰为原点，" ++
  "故极小化 `J` 可收敛到非极小的激发态型 SCF 驻点而无需极小化 `E`；`E(x,y)=−(x²+y²)/2` 原点为 SCF 局部极大。" ++
  "不保证选择特定激发态、不保留基态变分上界、不涉及核坐标势能面鞍点分类。" ++
  " / SGM (excited-state SCF stationarity and squared-gradient minimization): on the " ++
  "finite-dimensional orbital-rotation space `Fin K → ℝ` an electronic energy `E`, orbital gradient " ++
  "`G` and Hessian quadratic form `H κ v` are given with the line chain rules as explicit fields; " ++
  "`J(κ) = ∑ᵢ G(κ)ᵢ²`. Proved: `J ≥ 0`; `J(κ)=0 ↔ G(κ)=0` (SCF stationary points are exactly the " ++
  "zeros of `J`); every local/global energy minimum is an SCF stationary point with `J=0` (Fermat's " ++
  "theorem `IsLocalMin.hasDerivAt_eq_zero` along coordinate lines); at a stationary point, `H κ w<0` " ++
  "for some `w` (negative direction) implies the point is not a local minimum, and `H κ v>0` implies " ++
  "it is not a local maximum — both by a one-dimensional second-derivative sign lemma " ++
  "(`tendsto_slope_zero_right` plus `StrictAntiOn`/`StrictMonoOn`); a second-order saddle is neither " ++
  "a local minimum nor a local maximum. Stationarity does not fix a universal saddle order: there " ++
  "are SCF stationary points with indefinite Hessian (positive and negative directions) and SCF " ++
  "stationary points with negative semidefinite Hessian. Concrete witness: for `E(x)=x²/2` the origin " ++
  "is a global minimum with `J=0`; for `E(x,y)=(x²−y²)/2` the origin is an SCF saddle whose `J`-zero " ++
  "set is exactly the origin, so minimizing `J` can converge to a non-minimal excited-type SCF " ++
  "stationary point without minimizing `E`; for `E(x,y)=−(x²+y²)/2` the origin is an SCF local " ++
  "maximum. No guarantee of selecting a particular excited state, no ground-state variational " ++
  "upper-bound property, and no nuclear-coordinate potential-energy-surface saddle classification " ++
  "is claimed."

end SGM

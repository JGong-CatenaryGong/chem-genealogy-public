import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace NPFLUX

/-- Three-dimensional position vector, represented by three real coordinates in the
    standard basis. -/
abbrev Point : Type := Fin 3 → ℝ

/-- Standard coordinate-axis unit vector `e_i`. -/
def axis (i : Fin 3) : Point := Pi.single i 1

/-- Coordinate partial derivative `∂_i f = (∇f)_i` in the standard basis. -/
noncomputable def coordDeriv (i : Fin 3) (f : Point → ℝ) (x : Point) : ℝ :=
  fderiv ℝ f x (axis i)

/-- Coordinate gradient `∇f = (∂_0 f, ∂_1 f, ∂_2 f)`. -/
noncomputable def gradient (f : Point → ℝ) (x : Point) : Fin 3 → ℝ :=
  fun i => coordDeriv i f x

/-- Coordinate divergence `∇·F = ∑_i ∂_i F_i` of a vector field. -/
noncomputable def divergence (F : Point → Fin 3 → ℝ) (x : Point) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun y => F y i) x (axis i)

/-- Model data for `ι` ideal dilute ionic species in an electrostatic potential:
    positive temperature and diffusivities, signed charge numbers, spatial fields
    `φ` and `c_i(x,t)`, production rates `R_i(x,t)`, and the differentiability
    hypotheses needed for the local and divergence-theorem arguments. -/
structure NernstPlanckSystem (ι : Type*) where
  constants : ChemLean.Kernel.PhysicalConstants
  T : ℝ
  T_pos : 0 < T
  D : ι → ℝ
  D_pos : ∀ i, 0 < D i
  z : ι → ℤ
  potential : Point → ℝ
  concentration : ι → Point → ℝ → ℝ
  production : ι → Point → ℝ → ℝ
  potential_differentiable : ∀ x, DifferentiableAt ℝ potential x
  potential_twice_differentiable :
    ∀ k x, DifferentiableAt ℝ (fun y => coordDeriv k potential y) x
  time_differentiable :
    ∀ i x t, DifferentiableAt ℝ (fun s => concentration i x s) t
  space_differentiable :
    ∀ i t x, DifferentiableAt ℝ (fun y => concentration i y t) x
  space_twice_differentiable :
    ∀ i t k x, DifferentiableAt ℝ
      (fun y => coordDeriv k (fun z => concentration i z t) y) x
  convention : ChemLean.Kernel.QuantityConvention := {
    symbol := "c_i, J_i, φ"
    unit := "mol m^-3, mol m^-2 s^-1, V"
    reference := "ideal dilute electrostatic Nernst–Planck model"
  }

variable {ι : Type*}

/-- The dimensionless coefficient `z_i F/(R T)` multiplying `c_i ∇φ` in the
    Nernst–Planck migration flux and `φ` in the electrochemical potential. -/
noncomputable def electrochemicalCoefficient (M : NernstPlanckSystem ι) (i : ι) : ℝ :=
  (M.z i : ℝ) * M.constants.F / (M.constants.R * M.T)

/-- Coefficient `D_i z_i F/(R T)` multiplying `c_i ∇φ` in the migration flux. -/
noncomputable def migrationCoefficient (M : NernstPlanckSystem ι) (i : ι) : ℝ :=
  M.D i * electrochemicalCoefficient M i

/-- Concentration-gradient diffusive flux `J_i^diff = -D_i ∇c_i`. -/
noncomputable def diffusiveFlux (M : NernstPlanckSystem ι) (i : ι)
    (x : Point) (t : ℝ) : Fin 3 → ℝ :=
  fun k => -M.D i * coordDeriv k (fun y => M.concentration i y t) x

/-- Electrostatic migration flux `J_i^mig = -(D_i z_i F/(R T)) c_i ∇φ`. -/
noncomputable def migrationFlux (M : NernstPlanckSystem ι) (i : ι)
    (x : Point) (t : ℝ) : Fin 3 → ℝ :=
  fun k => (-migrationCoefficient M i) *
    (M.concentration i x t * coordDeriv k M.potential x)

/-- Nernst–Planck molar flux `J_i = -D_i ∇c_i - (D_i z_i F/(R T)) c_i ∇φ`. -/
noncomputable def speciesFlux (M : NernstPlanckSystem ι) (i : ι)
    (x : Point) (t : ℝ) : Fin 3 → ℝ :=
  fun k => diffusiveFlux M i x t k + migrationFlux M i x t k

lemma speciesFlux_apply (M : NernstPlanckSystem ι) (i : ι) (x : Point) (t : ℝ) (k : Fin 3) :
    speciesFlux M i x t k =
      -M.D i * coordDeriv k (fun y => M.concentration i y t) x
        - migrationCoefficient M i * M.concentration i x t *
            coordDeriv k M.potential x := by
  simp [speciesFlux, diffusiveFlux, migrationFlux, migrationCoefficient, sub_eq_add_neg]
  ring

lemma speciesFlux_eq_diffusive_add_migration (M : NernstPlanckSystem ι) (i : ι)
    (x : Point) (t : ℝ) :
    speciesFlux M i x t = diffusiveFlux M i x t + migrationFlux M i x t := rfl

/-- Molar production rate balance `∂_t c_i + ∇·J_i = R_i` for every species. -/
def SatisfiesSpeciesBalance (M : NernstPlanckSystem ι) : Prop :=
  ∀ i x t,
    deriv (fun s => M.concentration i x s) t +
      divergence (fun y => speciesFlux M i y t) x = M.production i x t

/-- No production for any species at any position and time. -/
def SourceFree (M : NernstPlanckSystem ι) : Prop :=
  ∀ i x t, M.production i x t = 0

/-- Electric charge density `ρ = F ∑_i z_i c_i`. -/
noncomputable def chargeDensity [Fintype ι] (M : NernstPlanckSystem ι)
    (x : Point) (t : ℝ) : ℝ :=
  M.constants.F * ∑ i, (M.z i : ℝ) * M.concentration i x t

/-- Electric current density `i = F ∑_i z_i J_i`. -/
noncomputable def currentDensity [Fintype ι] (M : NernstPlanckSystem ι)
    (x : Point) (t : ℝ) : Fin 3 → ℝ :=
  M.constants.F • (∑ i, (M.z i : ℝ) • speciesFlux M i x t)

/-- The local electrochemical log-potential `ln c_i + z_i F φ/(R T)`. -/
noncomputable def logPotential (M : NernstPlanckSystem ι) (i : ι) (t : ℝ) : Point → ℝ :=
  fun x => Real.log (M.concentration i x t) + electrochemicalCoefficient M i * M.potential x

/-- A smooth Nernst–Planck system: the base system plus spatial `C²` regularity,
    joint `C¹` regularity of `c_i(t, x)` and `R_i(t, x)`, and `C²` potential.
    These explicit regularity fields support the divergence theorem and
    differentiation under the spatial integral. -/
structure SmoothNernstPlanckSystem (ι : Type*) where
  system : NernstPlanckSystem ι
  potential_smooth : ContDiff ℝ 2 system.potential
  space_smooth : ∀ i t, ContDiff ℝ 2 (fun x => system.concentration i x t)
  concentration_joint_smooth :
    ∀ i, ContDiff ℝ 1 (fun p : ℝ × Point => system.concentration i p.2 p.1)
  production_joint_smooth :
    ∀ i, ContDiff ℝ 1 (fun p : ℝ × Point => system.production i p.2 p.1)

/-- Bounded smooth-boundary control-volume interface. The boundary-flux functional
    and the divergence theorem for the region are explicit fields, so the
    smooth-domain balance law is conditional on them. -/
structure SmoothDomain where
  region : Set Point
  closure_compact : IsCompact (closure region)
  boundaryFlux : (Point → Fin 3 → ℝ) → ℝ
  divergence_theorem : ∀ (F : Point → Fin 3 → ℝ),
    (∀ x, DifferentiableAt ℝ F x) →
    ContinuousOn F region →
    IntegrableOn (fun x => divergence F x) region volume →
    (∫ x in region, divergence F x) = boundaryFlux F

/-- Closed axis-aligned box `[a,b]` in `ℝ³`. -/
abbrev Box (a b : Point) : Set Point := Set.Icc a b

/-- Outward boundary flux through the six faces of the box `[a,b]`:
    the front face `x_i = b_i` with outward normal `+e_i` contributes positively
    and the back face `x_i = a_i` with outward normal `-e_i` negatively. -/
noncomputable def boxBoundaryFlux (a b : Point) (F : Point → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3,
    ((∫ y : Fin 2 → ℝ in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        F (i.insertNth (b i) y) i) -
     (∫ y : Fin 2 → ℝ in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        F (i.insertNth (a i) y) i))

/-- Total molar amount of species `i` in the box `[a,b]` at time `t`. -/
noncomputable def boxAmount [Fintype ι] (M : NernstPlanckSystem ι) (i : ι)
    (a b : Point) (t : ℝ) : ℝ :=
  ∫ x in Set.Icc a b, M.concentration i x t

/-- Total molar amount of species `i` in a smooth domain at time `t`. -/
noncomputable def domainAmount [Fintype ι] (M : NernstPlanckSystem ι) (i : ι)
    (D : SmoothDomain) (t : ℝ) : ℝ :=
  ∫ x in D.region, M.concentration i x t

/-- Total electric charge in a box at time `t`. -/
noncomputable def boxCharge [Fintype ι] (M : NernstPlanckSystem ι)
    (a b : Point) (t : ℝ) : ℝ :=
  ∫ x in Set.Icc a b, chargeDensity M x t

/-- Total electric charge in a smooth domain at time `t`. -/
noncomputable def domainCharge [Fintype ι] (M : NernstPlanckSystem ι)
    (D : SmoothDomain) (t : ℝ) : ℝ :=
  ∫ x in D.region, chargeDensity M x t

/-- The Boltzmann concentration profile at reference point `x∞`,
    `c_{i,∞} exp[-z_i F (φ(x) - φ_∞)/(R T)]`. -/
noncomputable def boltzmannProfile (M : NernstPlanckSystem ι) (i : ι)
    (cInf φInf : ℝ) (x : Point) : ℝ :=
  cInf * Real.exp (-(electrochemicalCoefficient M i * (M.potential x - φInf)))

end NPFLUX

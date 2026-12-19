/-
  Right interface: Nernst–Planck Electrodiffusion and Current Conservation (TH-000201, version 1)

  theory_no: TH-000201
  version: 1
  submission_id: sub_83adbd69b963236cc0e5f705
  This file is a copy of the accepted right formalization (definitions, theorems
  and concrete witnesses), with only the local `import` lines removed so that the
  declarations can be imported together with the other interface.
  Declaration names and signatures are unchanged.
-/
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
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add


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



noncomputable section
open scoped BigOperators
open MeasureTheory

namespace NPFLUX

/-! ## Linearity of divergence -/

lemma divergence_const_smul (a : ℝ) (G : Point → Fin 3 → ℝ) (x : Point)
    (hG : DifferentiableAt ℝ G x) :
    divergence (fun y => a • G y) x = a * divergence G x := by
  unfold divergence
  have hcomp : ∀ k : Fin 3,
      fderiv ℝ (fun y => (a • G y) k) x (axis k) =
        a * fderiv ℝ (fun y => G y k) x (axis k) := by
    intro k
    have hfun : (fun y => (a • G y) k) = fun y => a * G y k := rfl
    rw [hfun]
    have hGk : DifferentiableAt ℝ (fun y => G y k) x :=
      (differentiableAt_pi.mp hG) k
    rw [fderiv_const_mul hGk a]
    simp
  simp_rw [hcomp]
  rw [← Finset.mul_sum]

lemma divergence_finset_sum {κ : Type*} (u : Finset κ) (a : κ → ℝ)
    (F : κ → Point → Fin 3 → ℝ) (x : Point)
    (hF : ∀ j ∈ u, DifferentiableAt ℝ (F j) x) :
    divergence (fun y => ∑ j ∈ u, a j • F j y) x =
      ∑ j ∈ u, a j * divergence (F j) x := by
  unfold divergence
  have hcomp : ∀ k : Fin 3,
      fderiv ℝ (fun y => (∑ j ∈ u, a j • F j y) k) x (axis k) =
        ∑ j ∈ u, a j * fderiv ℝ (fun y => F j y k) x (axis k) := by
    intro k
    have hfun : (fun y => (∑ j ∈ u, a j • F j y) k) =
        fun y => ∑ j ∈ u, a j * F j y k := by
      funext y
      simp [Finset.sum_apply, smul_eq_mul]
    rw [hfun]
    have hdiff : ∀ j ∈ u, DifferentiableAt ℝ (fun y => a j * F j y k) x := by
      intro j hj
      have hFjk : DifferentiableAt ℝ (fun y => F j y k) x :=
        (differentiableAt_pi.mp (hF j hj)) k
      exact hFjk.const_mul (a j)
    rw [fderiv_fun_sum hdiff]
    have hsumapply :
        (∑ j ∈ u, fderiv ℝ (fun y => a j * F j y k) x) (axis k) =
          ∑ j ∈ u, (fderiv ℝ (fun y => a j * F j y k) x) (axis k) := by
      simp [ContinuousLinearMap.sum_apply]
    rw [hsumapply]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hFjk : DifferentiableAt ℝ (fun y => F j y k) x :=
      (differentiableAt_pi.mp (hF j hj)) k
    rw [fderiv_const_mul hFjk (a j)]
    simp
  simp_rw [hcomp]
  calc
    (∑ k : Fin 3, ∑ j ∈ u, a j * fderiv ℝ (fun y => F j y k) x (axis k)) =
        ∑ j ∈ u, ∑ k : Fin 3, a j * fderiv ℝ (fun y => F j y k) x (axis k) := by
      rw [Finset.sum_comm]
    _ = ∑ j ∈ u, a j * ∑ k : Fin 3,
          fderiv ℝ (fun y => F j y k) x (axis k) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [Finset.mul_sum]

/-! ## Differentiability of Nernst–Planck fluxes -/

lemma speciesFlux_differentiableAt (M : NernstPlanckSystem ι) (i : ι)
    (t : ℝ) (x : Point) :
    DifferentiableAt ℝ (fun y => speciesFlux M i y t) x := by
  rw [differentiableAt_pi]
  intro k
  unfold speciesFlux diffusiveFlux migrationFlux
  have h1 : DifferentiableAt ℝ
      (fun y => -M.D i * coordDeriv k (fun z => M.concentration i z t) y) x :=
    (M.space_twice_differentiable i t k x).const_mul (-M.D i)
  have h2 : DifferentiableAt ℝ
      (fun y => M.concentration i y t * coordDeriv k M.potential y) x :=
    (M.space_differentiable i t x).mul (M.potential_twice_differentiable k x)
  exact h1.add (h2.const_mul (-migrationCoefficient M i))

lemma currentDensity_differentiableAt [Fintype ι] (M : NernstPlanckSystem ι)
    (t : ℝ) (x : Point) :
    DifferentiableAt ℝ (fun y => currentDensity M y t) x := by
  unfold currentDensity
  have hsum : DifferentiableAt ℝ
      (fun y => ∑ i : ι, (M.z i : ℝ) • speciesFlux M i y t) x := by
    have h := DifferentiableAt.sum (u := Finset.univ)
      (A := fun (i : ι) (y : Point) => (M.z i : ℝ) • speciesFlux M i y t)
      (fun i _ => (speciesFlux_differentiableAt M i t x).const_smul ((M.z i : ℝ)))
    simpa [Finset.sum_apply] using h
  exact hsum.const_smul M.constants.F

lemma chargeDensity_hasDerivAt [Fintype ι] (M : NernstPlanckSystem ι)
    (x : Point) (t : ℝ) :
    HasDerivAt (fun s => chargeDensity M x s)
      (M.constants.F * ∑ i, (M.z i : ℝ) *
        deriv (fun s => M.concentration i x s) t) t := by
  unfold chargeDensity
  have hsum : HasDerivAt
      (fun s => ∑ i : ι, (M.z i : ℝ) * M.concentration i x s)
      (∑ i : ι, (M.z i : ℝ) * deriv (fun s => M.concentration i x s) t) t := by
    exact HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun (i : ι) (s : ℝ) => (M.z i : ℝ) * M.concentration i x s)
      (A' := fun (i : ι) => (M.z i : ℝ) * deriv (fun s => M.concentration i x s) t)
      (fun i _ => (M.time_differentiable i x t).hasDerivAt.const_mul ((M.z i : ℝ)))
  exact hsum.const_mul M.constants.F

lemma chargeDensity_deriv [Fintype ι] (M : NernstPlanckSystem ι)
    (x : Point) (t : ℝ) :
    deriv (fun s => chargeDensity M x s) t =
      M.constants.F * ∑ i, (M.z i : ℝ) *
        deriv (fun s => M.concentration i x s) t :=
  (chargeDensity_hasDerivAt M x t).deriv

lemma currentDensity_divergence [Fintype ι] (M : NernstPlanckSystem ι)
    (x : Point) (t : ℝ) :
    divergence (fun y => currentDensity M y t) x =
      M.constants.F * ∑ i, (M.z i : ℝ) *
        divergence (fun y => speciesFlux M i y t) x := by
  have hsum_diff : DifferentiableAt ℝ
      (fun y => ∑ i : ι, (M.z i : ℝ) • speciesFlux M i y t) x := by
    have h := DifferentiableAt.sum (u := Finset.univ)
      (A := fun (i : ι) (y : Point) => (M.z i : ℝ) • speciesFlux M i y t)
      (fun i _ => (speciesFlux_differentiableAt M i t x).const_smul ((M.z i : ℝ)))
    simpa [Finset.sum_apply] using h
  have h1 := divergence_const_smul M.constants.F
    (fun y => ∑ i : ι, (M.z i : ℝ) • speciesFlux M i y t) x hsum_diff
  have h2 := divergence_finset_sum Finset.univ (fun i : ι => (M.z i : ℝ))
    (fun i y => speciesFlux M i y t) x
    (fun i _ => speciesFlux_differentiableAt M i t x)
  change divergence (fun y => M.constants.F •
      (∑ i : ι, (M.z i : ℝ) • speciesFlux M i y t)) x = _
  rw [h1, h2]

/-! ## Charge-current conservation from species flux balance -/

theorem charge_current_conservation [Fintype ι] (M : NernstPlanckSystem ι)
    (hbal : SatisfiesSpeciesBalance M) (x : Point) (t : ℝ) :
    deriv (fun s => chargeDensity M x s) t +
      divergence (fun y => currentDensity M y t) x =
        M.constants.F * ∑ i, (M.z i : ℝ) * M.production i x t := by
  rw [chargeDensity_deriv M x t, currentDensity_divergence M x t]
  have hsum : ∀ i : ι,
      deriv (fun s => M.concentration i x s) t +
        divergence (fun y => speciesFlux M i y t) x = M.production i x t :=
    fun i => hbal i x t
  calc
    M.constants.F * (∑ i, (M.z i : ℝ) *
          deriv (fun s => M.concentration i x s) t) +
        M.constants.F * (∑ i, (M.z i : ℝ) *
          divergence (fun y => speciesFlux M i y t) x)
      = M.constants.F * ((∑ i, (M.z i : ℝ) *
            deriv (fun s => M.concentration i x s) t) +
          (∑ i, (M.z i : ℝ) *
            divergence (fun y => speciesFlux M i y t) x)) := by
        rw [← mul_add]
    _ = M.constants.F * (∑ i, ((M.z i : ℝ) *
            deriv (fun s => M.concentration i x s) t +
          (M.z i : ℝ) * divergence (fun y => speciesFlux M i y t) x)) := by
        rw [← Finset.sum_add_distrib]
    _ = M.constants.F * (∑ i, (M.z i : ℝ) *
          (deriv (fun s => M.concentration i x s) t +
            divergence (fun y => speciesFlux M i y t) x)) := by
        congr 1
        refine Finset.sum_congr rfl ?_
        intro i _
        ring
    _ = M.constants.F * (∑ i, (M.z i : ℝ) * M.production i x t) := by
        congr 1
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [hsum i]

theorem charge_conservation_no_production [Fintype ι] (M : NernstPlanckSystem ι)
    (hbal : SatisfiesSpeciesBalance M) (x : Point) (t : ℝ)
    (hprod : ∀ i, M.production i x t = 0) :
    deriv (fun s => chargeDensity M x s) t +
      divergence (fun y => currentDensity M y t) x = 0 := by
  rw [charge_current_conservation M hbal x t]
  simp [hprod]

/-! ## Zero-flux differential condition and Boltzmann profile -/

lemma flux_zero_component_relation (M : NernstPlanckSystem ι) (i : ι) (t : ℝ)
    (hcpos : ∀ x, 0 < M.concentration i x t)
    (hzero : ∀ x, speciesFlux M i x t = 0) (x : Point) (k : Fin 3) :
    (M.concentration i x t)⁻¹ *
        fderiv ℝ (fun y => M.concentration i y t) x (axis k) +
      electrochemicalCoefficient M i * fderiv ℝ M.potential x (axis k) = 0 := by
  have hzero_k : speciesFlux M i x t k = 0 := by
    rw [hzero x]
    rfl
  rw [speciesFlux_apply] at hzero_k
  simp only [coordDeriv] at hzero_k
  have hDne : M.D i ≠ 0 := ne_of_gt (M.D_pos i)
  have hcne : M.concentration i x t ≠ 0 := ne_of_gt (hcpos x)
  have hfac : M.D i * (fderiv ℝ (fun y => M.concentration i y t) x (axis k) +
        electrochemicalCoefficient M i * M.concentration i x t *
          fderiv ℝ M.potential x (axis k)) = 0 := by
    have h := hzero_k
    rw [migrationCoefficient] at h
    have hring : M.D i * (fderiv ℝ (fun y => M.concentration i y t) x (axis k) +
        electrochemicalCoefficient M i * M.concentration i x t *
          fderiv ℝ M.potential x (axis k)) =
        -(-M.D i * fderiv ℝ (fun y => M.concentration i y t) x (axis k) -
          (M.D i * electrochemicalCoefficient M i) * M.concentration i x t *
            fderiv ℝ M.potential x (axis k)) := by ring
    rw [hring, h, neg_zero]
  have hinner : fderiv ℝ (fun y => M.concentration i y t) x (axis k) +
        electrochemicalCoefficient M i * M.concentration i x t *
          fderiv ℝ M.potential x (axis k) = 0 :=
    (mul_eq_zero.mp hfac).resolve_left hDne
  have h3 : (M.concentration i x t)⁻¹ *
      (fderiv ℝ (fun y => M.concentration i y t) x (axis k) +
        electrochemicalCoefficient M i * M.concentration i x t *
          fderiv ℝ M.potential x (axis k)) = 0 := by
    rw [hinner, mul_zero]
  have h4 : (M.concentration i x t)⁻¹ *
      (fderiv ℝ (fun y => M.concentration i y t) x (axis k) +
        electrochemicalCoefficient M i * M.concentration i x t *
          fderiv ℝ M.potential x (axis k)) =
      (M.concentration i x t)⁻¹ *
          fderiv ℝ (fun y => M.concentration i y t) x (axis k) +
        electrochemicalCoefficient M i * fderiv ℝ M.potential x (axis k) := by
    field_simp [hcne]
  rw [h4] at h3
  exact h3

lemma fderiv_eq_zero_of_axis_eq_zero {f : Point → ℝ} {x : Point}
    (_hf : DifferentiableAt ℝ f x)
    (h : ∀ i : Fin 3, fderiv ℝ f x (axis i) = 0) :
    fderiv ℝ f x = 0 := by
  ext v
  have hv : v = ∑ i : Fin 3, v i • axis i := by
    funext j
    simp [axis, Finset.sum_apply, Pi.single_apply]
  rw [hv]
  have hsplit : (fderiv ℝ f x) (∑ i : Fin 3, v i • axis i) =
      ∑ i : Fin 3, v i * (fderiv ℝ f x) (axis i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_smul]
    simp [smul_eq_mul]
  rw [hsplit]
  simp [h]

lemma fderiv_eq_zero_of_gradient_eq_zero {f : Point → ℝ} {x : Point}
    (hf : DifferentiableAt ℝ f x) (hgrad : gradient f x = 0) :
    fderiv ℝ f x = 0 := by
  apply fderiv_eq_zero_of_axis_eq_zero hf
  intro k
  have hk : gradient f x k = 0 := by
    rw [hgrad]
    rfl
  simpa [gradient, coordDeriv] using hk

theorem zero_flux_log_potential_gradient (M : NernstPlanckSystem ι) (i : ι) (t : ℝ)
    (hcpos : ∀ x, 0 < M.concentration i x t)
    (hzero : ∀ x, speciesFlux M i x t = 0) (x : Point) :
    gradient (logPotential M i t) x = 0 := by
  funext k
  have hrel := flux_zero_component_relation M i t hcpos hzero x k
  have hc_diff : DifferentiableAt ℝ
      (fun y => M.concentration i y t) x := M.space_differentiable i t x
  have hlog : HasFDerivAt (fun y => Real.log (M.concentration i y t))
      ((M.concentration i x t)⁻¹ •
        fderiv ℝ (fun y => M.concentration i y t) x) x :=
    hc_diff.hasFDerivAt.log (ne_of_gt (hcpos x))
  have hphi : HasFDerivAt
      (fun y => electrochemicalCoefficient M i * M.potential y)
      (electrochemicalCoefficient M i • fderiv ℝ M.potential x) x :=
    (M.potential_differentiable x).hasFDerivAt.const_mul
      (electrochemicalCoefficient M i)
  have hsum : HasFDerivAt (logPotential M i t)
      ((M.concentration i x t)⁻¹ •
          fderiv ℝ (fun y => M.concentration i y t) x +
        electrochemicalCoefficient M i • fderiv ℝ M.potential x) x := by
    change HasFDerivAt
      (fun y => Real.log (M.concentration i y t) +
        electrochemicalCoefficient M i * M.potential y)
      ((M.concentration i x t)⁻¹ •
          fderiv ℝ (fun y => M.concentration i y t) x +
        electrochemicalCoefficient M i • fderiv ℝ M.potential x) x
    exact hlog.add hphi
  have hfderiv : fderiv ℝ (logPotential M i t) x =
      (M.concentration i x t)⁻¹ •
          fderiv ℝ (fun y => M.concentration i y t) x +
        electrochemicalCoefficient M i • fderiv ℝ M.potential x :=
    hsum.fderiv
  have hk : (fderiv ℝ (logPotential M i t) x) (axis k) = 0 := by
    rw [hfderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    exact hrel
  simpa [gradient, coordDeriv] using hk

lemma logPotential_differentiable (M : NernstPlanckSystem ι) (i : ι) (t : ℝ)
    (hcpos : ∀ x, 0 < M.concentration i x t) :
    Differentiable ℝ (logPotential M i t) := by
  intro x
  have hlog : DifferentiableAt ℝ
      (fun y => Real.log (M.concentration i y t)) x :=
    (M.space_differentiable i t x).log (ne_of_gt (hcpos x))
  have hphi : DifferentiableAt ℝ
      (fun y => electrochemicalCoefficient M i * M.potential y) x :=
    (M.potential_differentiable x).const_mul (electrochemicalCoefficient M i)
  change DifferentiableAt ℝ
    (fun y => Real.log (M.concentration i y t) +
      electrochemicalCoefficient M i * M.potential y) x
  exact hlog.add hphi

theorem boltzmann_profile_of_zero_flux (M : NernstPlanckSystem ι) (i : ι) (t : ℝ)
    (xInf : Point)
    (hcpos : ∀ x, 0 < M.concentration i x t)
    (hzero : ∀ x, speciesFlux M i x t = 0) (x : Point) :
    M.concentration i x t =
      boltzmannProfile M i (M.concentration i xInf t) (M.potential xInf) x := by
  let f := logPotential M i t
  have hdiff : Differentiable ℝ f := logPotential_differentiable M i t hcpos
  have hfderiv0 : ∀ z, fderiv ℝ f z = 0 := by
    intro z
    exact fderiv_eq_zero_of_gradient_eq_zero (hdiff z)
      (zero_flux_log_potential_gradient M i t hcpos hzero z)
  have hconst : f x = f xInf := is_const_of_fderiv_eq_zero hdiff hfderiv0 x xInf
  have hlog : Real.log (M.concentration i x t) +
        electrochemicalCoefficient M i * M.potential x =
      Real.log (M.concentration i xInf t) +
        electrochemicalCoefficient M i * M.potential xInf := hconst
  have hc1 : 0 < M.concentration i x t := hcpos x
  have hc2 : 0 < M.concentration i xInf t := hcpos xInf
  have htarget : M.concentration i x t =
      M.concentration i xInf t *
        Real.exp (-(electrochemicalCoefficient M i *
          (M.potential x - M.potential xInf))) := by
    calc
      M.concentration i x t = Real.exp (Real.log (M.concentration i x t)) :=
        (Real.exp_log hc1).symm
      _ = Real.exp (Real.log (M.concentration i xInf t) +
            (-(electrochemicalCoefficient M i *
              (M.potential x - M.potential xInf)))) := by
        rw [show Real.log (M.concentration i x t) =
            Real.log (M.concentration i xInf t) +
              (-(electrochemicalCoefficient M i *
                (M.potential x - M.potential xInf))) from by linarith]
      _ = Real.exp (Real.log (M.concentration i xInf t)) *
            Real.exp (-(electrochemicalCoefficient M i *
              (M.potential x - M.potential xInf))) := by
        rw [Real.exp_add]
      _ = M.concentration i xInf t *
            Real.exp (-(electrochemicalCoefficient M i *
              (M.potential x - M.potential xInf))) := by
        rw [Real.exp_log hc2]
  simpa [boltzmannProfile] using htarget

/-! ## Divergence theorem on boxes and integral balance laws -/

lemma sum_fderiv_apply_eq_divergence (F : Point → Fin 3 → ℝ) (x : Point)
    (hF : DifferentiableAt ℝ F x) :
    (∑ i : Fin 3, (fderiv ℝ F x) (axis i) i) = divergence F x := by
  unfold divergence
  refine Finset.sum_congr rfl ?_
  intro i _
  have h := fderiv_apply hF i
  rw [h]
  rfl

theorem box_divergence_identity
    (a b : Point) (hle : a ≤ b)
    (F : Point → Fin 3 → ℝ)
    (hFdiff : ∀ x, DifferentiableAt ℝ F x)
    (hFcont : ContinuousOn F (Set.Icc a b))
    (hdivint : IntegrableOn (fun x => divergence F x) (Set.Icc a b) volume) :
    ∫ x in Set.Icc a b, divergence F x = boxBoundaryFlux a b F := by
  have hsum : (fun x : Point => ∑ i : Fin 3,
      (fderiv ℝ F x) (Pi.single i 1) i) = divergence F := by
    funext x
    simpa [axis] using sum_fderiv_apply_eq_divergence F x (hFdiff x)
  have hdim := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable
    (n := 2) a b hle F (fun x => fderiv ℝ F x) ∅ Set.countable_empty hFcont ?_ ?_
  · simpa [hsum, boxBoundaryFlux, axis] using hdim
  · intro x _
    exact (hFdiff x).hasFDerivAt
  · simpa [hsum] using hdivint

lemma continuous_coordDeriv_of_contDiff {f : Point → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    Continuous (fun x => coordDeriv i f x) := by
  have happly := hf.continuous_fderiv_apply (by norm_num)
  have hmap : Continuous (fun x : Point => (x, axis i)) :=
    continuous_id.prodMk continuous_const
  have hcomp := happly.comp hmap
  convert hcomp using 1
  ext x
  rfl

lemma continuous_speciesFlux_of_smooth (S : SmoothNernstPlanckSystem ι) (i : ι) (t : ℝ) :
    Continuous (fun x => speciesFlux S.system i x t) := by
  rw [continuous_pi_iff]
  intro k
  have hc : Continuous (fun x => S.system.concentration i x t) :=
    (S.space_smooth i t).continuous
  have hdc : Continuous
      (fun x => coordDeriv k (fun y => S.system.concentration i y t) x) :=
    continuous_coordDeriv_of_contDiff (S.space_smooth i t) k
  have hdphi : Continuous (fun x => coordDeriv k S.system.potential x) :=
    continuous_coordDeriv_of_contDiff S.potential_smooth k
  simp only [speciesFlux, diffusiveFlux, migrationFlux]
  exact (continuous_const.mul hdc).add
    (continuous_const.mul (hc.mul hdphi))

lemma deriv_fixed_fst_eq_fderiv_prod {F : ℝ × Point → ℝ} {t : ℝ} {x : Point}
    (hF : DifferentiableAt ℝ F (t, x)) :
    deriv (fun τ => F (τ, x)) t = fderiv ℝ F (t, x) (1, 0) := by
  have hγ : HasDerivAt (fun τ : ℝ => (τ, x)) (1, (0 : Point)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hcomp : HasDerivAt (fun τ : ℝ => F (τ, x))
      (fderiv ℝ F (t, x) (1, (0 : Point))) t :=
    hF.hasFDerivAt.comp_hasDerivAt t hγ
  exact hcomp.deriv

lemma continuous_deriv_fixed_of_contDiff_one {F : ℝ × Point → ℝ}
    (hF : ContDiff ℝ 1 F) (t : ℝ) :
    Continuous (fun x : Point => deriv (fun τ => F (τ, x)) t) := by
  have hcf : Continuous (fun p : ℝ × Point => fderiv ℝ F p) :=
    hF.continuous_fderiv (by norm_num)
  have hcf' : Continuous (fun x : Point => fderiv ℝ F (t, x)) :=
    hcf.comp (continuous_const.prodMk continuous_id)
  have hcomp : Continuous (fun x : Point =>
      (fderiv ℝ F (t, x) : (ℝ × Point) →L[ℝ] ℝ) (1, (0 : Point))) :=
    (ContinuousLinearMap.apply ℝ ℝ (1, (0 : Point))).continuous.comp hcf'
  have hEq : (fun x : Point => deriv (fun τ => F (τ, x)) t) =
      (fun x : Point => fderiv ℝ F (t, x) (1, (0 : Point))) := by
    funext x
    exact deriv_fixed_fst_eq_fderiv_prod
      ((hF.differentiable (by norm_num)) (t, x))
  rw [hEq]
  convert hcomp using 1

lemma continuous_production_of_smooth (S : SmoothNernstPlanckSystem ι) (i : ι) (t : ℝ) :
    Continuous (fun x => S.system.production i x t) := by
  have h := (S.production_joint_smooth i).continuous
  have hmap : Continuous (fun x : Point => (t, x)) :=
    continuous_const.prodMk continuous_id
  exact h.comp hmap

lemma continuous_divergence_speciesFlux (S : SmoothNernstPlanckSystem ι)
    (hbal : SatisfiesSpeciesBalance S.system) (i : ι) (t : ℝ) :
    Continuous (fun x => divergence (fun y => speciesFlux S.system i y t) x) := by
  have hprod := continuous_production_of_smooth S i t
  have hder := continuous_deriv_fixed_of_contDiff_one
    (S.concentration_joint_smooth i) t
  have hEq : (fun x => divergence (fun y => speciesFlux S.system i y t) x) =
      fun x => S.system.production i x t -
        deriv (fun τ => S.system.concentration i x τ) t := by
    funext x
    have h := hbal i x t
    linarith
  rw [hEq]
  exact hprod.sub hder

lemma boxParametricDerivative (S : SmoothNernstPlanckSystem ι) (i : ι)
    (a b : Point) (t : ℝ) :
    HasFDerivAt (fun τ => ∫ x in Set.Icc a b, S.system.concentration i x τ)
      (∫ x in Set.Icc a b,
        fderiv ℝ (fun τ => S.system.concentration i x τ) t) t := by
  have hk : IsCompact (Set.Icc a b) := isCompact_Icc
  have hfin : volume (Set.Icc a b) ≠ ⊤ := hk.measure_lt_top.ne
  have hF : ContDiff ℝ 1 (Function.uncurry
      (fun (τ : ℝ) (x : Point) => S.system.concentration i x τ)) := by
    convert S.concentration_joint_smooth i using 1
    ext p
    rfl
  have hFon : ContDiffOn ℝ 1 (Function.uncurry
      (fun (τ : ℝ) (x : Point) => S.system.concentration i x τ))
      (Set.univ ×ˢ Set.Icc a b) := by
    exact hF.contDiffOn.mono (by intro p hp; exact Set.mem_univ p)
  exact hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (f := fun (τ : ℝ) (x : Point) => S.system.concentration i x τ)
    (x₀ := t) (u := Set.univ) (k := Set.Icc a b) (s := Set.Icc a b)
    Filter.univ_mem hk hfin (subset_rfl) hFon

lemma boxConcentrationHasDerivAt (S : SmoothNernstPlanckSystem ι) (i : ι)
    (a b : Point) (t : ℝ) :
    HasDerivAt (fun τ => ∫ x in Set.Icc a b, S.system.concentration i x τ)
      (∫ x in Set.Icc a b,
        deriv (fun τ => S.system.concentration i x τ) t) t := by
  let g : Point → ℝ := fun x => deriv (fun τ => S.system.concentration i x τ) t
  have hgcont : Continuous g :=
    continuous_deriv_fixed_of_contDiff_one (S.concentration_joint_smooth i) t
  let L : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingletonCLE
  have hφ_eq : (fun x : Point =>
        fderiv ℝ (fun τ => S.system.concentration i x τ) t) =
      (fun x : Point => L (g x)) := by
    funext x
    change fderiv ℝ (fun τ => S.system.concentration i x τ) t =
      ContinuousLinearMap.toSpanSingleton ℝ (g x)
    exact (toSpanSingleton_deriv (𝕜 := ℝ)
      (f := fun τ => S.system.concentration i x τ) (x := t)).symm
  have hLval : (∫ x in Set.Icc a b,
        fderiv ℝ (fun τ => S.system.concentration i x τ) t) 1 =
      ∫ x in Set.Icc a b, g x := by
    change (∫ x : Point, (fun x : Point =>
        fderiv ℝ (fun τ => S.system.concentration i x τ) t) x
        ∂(volume.restrict (Set.Icc a b))) 1 = _
    rw [hφ_eq]
    rw [ContinuousLinearEquiv.integral_comp_comm (μ := volume.restrict (Set.Icc a b)) L g]
    change (ContinuousLinearMap.toSpanSingleton ℝ (∫ x in Set.Icc a b, g x)) 1 = _
    simp [ContinuousLinearMap.toSpanSingleton]
  have hfd := boxParametricDerivative S i a b t
  have hderiv := hfd.hasDerivAt
  rwa [hLval] at hderiv

theorem box_balance_law (S : SmoothNernstPlanckSystem ι) [Fintype ι]
    (hbal : SatisfiesSpeciesBalance S.system) (i : ι)
    (a b : Point) (hle : a ≤ b) (t : ℝ) :
    HasDerivAt (fun τ => ∫ x in Set.Icc a b, S.system.concentration i x τ)
      ((∫ x in Set.Icc a b, S.system.production i x t) -
        boxBoundaryFlux a b (fun x => speciesFlux S.system i x t)) t := by
  have hder := boxConcentrationHasDerivAt S i a b t
  have hpt : ∀ x : Point,
      deriv (fun τ => S.system.concentration i x τ) t =
        S.system.production i x t -
          divergence (fun y => speciesFlux S.system i y t) x := by
    intro x
    have h := hbal i x t
    linarith
  have hprod_cont := continuous_production_of_smooth S i t
  have hdiv_cont := continuous_divergence_speciesFlux S hbal i t
  have hprod_int : IntegrableOn (fun x => S.system.production i x t)
      (Set.Icc a b) volume :=
    hprod_cont.continuousOn.integrableOn_compact isCompact_Icc
  have hdiv_int : IntegrableOn
      (fun x => divergence (fun y => speciesFlux S.system i y t) x)
      (Set.Icc a b) volume :=
    hdiv_cont.continuousOn.integrableOn_compact isCompact_Icc
  have hint_eq :
      (∫ x in Set.Icc a b, deriv (fun τ => S.system.concentration i x τ) t) =
        (∫ x in Set.Icc a b, S.system.production i x t) -
          ∫ x in Set.Icc a b, divergence (fun y => speciesFlux S.system i y t) x := by
    have hEq : (fun x => deriv (fun τ => S.system.concentration i x τ) t) =
        fun x => S.system.production i x t -
          divergence (fun y => speciesFlux S.system i y t) x := by
      funext x
      exact hpt x
    rw [hEq, integral_sub hprod_int hdiv_int]
  have hFdiff : ∀ x : Point,
      DifferentiableAt ℝ (fun y => speciesFlux S.system i y t) x :=
    fun x => speciesFlux_differentiableAt S.system i t x
  have hFcont : ContinuousOn (fun y => speciesFlux S.system i y t) (Set.Icc a b) :=
    (continuous_speciesFlux_of_smooth S i t).continuousOn
  have hdivthm := box_divergence_identity a b hle
    (fun y => speciesFlux S.system i y t) hFdiff hFcont hdiv_int
  have hder' := hder
  rw [hint_eq, hdivthm] at hder'
  exact hder'

theorem box_balance_law_conserved (S : SmoothNernstPlanckSystem ι) [Fintype ι]
    (hbal : SatisfiesSpeciesBalance S.system) (i : ι)
    (a b : Point) (hle : a ≤ b) (t : ℝ)
    (hprod : ∀ x, S.system.production i x t = 0)
    (hflux : boxBoundaryFlux a b (fun x => speciesFlux S.system i x t) = 0) :
    HasDerivAt (fun τ => ∫ x in Set.Icc a b, S.system.concentration i x τ) 0 t := by
  have h := box_balance_law S hbal i a b hle t
  have hprod_int : (∫ x in Set.Icc a b, S.system.production i x t) = 0 := by
    have hEq : (fun x => S.system.production i x t) = fun _ => 0 := by
      funext x
      exact hprod x
    rw [hEq, integral_zero]
  rw [hprod_int, hflux] at h
  simpa using h

theorem box_total_amount_conserved (S : SmoothNernstPlanckSystem ι) [Fintype ι]
    (hbal : SatisfiesSpeciesBalance S.system) (i : ι)
    (a b : Point) (hle : a ≤ b)
    (hprod : ∀ x t, S.system.production i x t = 0)
    (hflux : ∀ t, boxBoundaryFlux a b (fun x => speciesFlux S.system i x t) = 0)
    (t₁ t₂ : ℝ) :
    boxAmount S.system i a b t₁ = boxAmount S.system i a b t₂ := by
  let f : ℝ → ℝ := fun τ => boxAmount S.system i a b τ
  have hdiff : Differentiable ℝ f := by
    intro t
    exact (box_balance_law S hbal i a b hle t).differentiableAt
  have hderiv : ∀ t, deriv f t = 0 := by
    intro t
    have h := box_balance_law_conserved S hbal i a b hle t
      (fun x => hprod x t) (hflux t)
    exact h.deriv
  exact is_const_of_deriv_eq_zero hdiff hderiv t₁ t₂

/-! ## General smooth-domain control volume -/

lemma box_closed_compact (a b : Point) : IsCompact (closure (Set.Icc a b)) := by
  rw [closure_Icc]
  exact isCompact_Icc

def boxDomain (a b : Point) (hle : a ≤ b) : SmoothDomain where
  region := Set.Icc a b
  closure_compact := box_closed_compact a b
  boundaryFlux := boxBoundaryFlux a b
  divergence_theorem := fun F hFdiff hFcont hdivint =>
    box_divergence_identity a b hle F hFdiff hFcont hdivint

lemma domainParametricDerivative (S : SmoothNernstPlanckSystem ι) (i : ι)
    (D : SmoothDomain) (t : ℝ) :
    HasFDerivAt (fun τ => ∫ x in D.region, S.system.concentration i x τ)
      (∫ x in D.region,
        fderiv ℝ (fun τ => S.system.concentration i x τ) t) t := by
  have hk : IsCompact (closure D.region) := D.closure_compact
  have hsk : D.region ⊆ closure D.region := subset_closure
  have hvol : volume D.region ≠ ⊤ :=
    ((measure_mono hsk).trans_lt hk.measure_lt_top).ne
  have hF : ContDiff ℝ 1 (Function.uncurry
      (fun (τ : ℝ) (x : Point) => S.system.concentration i x τ)) := by
    convert S.concentration_joint_smooth i using 1
    ext p
    rfl
  have hFon : ContDiffOn ℝ 1 (Function.uncurry
      (fun (τ : ℝ) (x : Point) => S.system.concentration i x τ))
      (Set.univ ×ˢ closure D.region) := by
    exact hF.contDiffOn.mono (by intro p hp; exact Set.mem_univ p)
  exact hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (f := fun (τ : ℝ) (x : Point) => S.system.concentration i x τ)
    (x₀ := t) (u := Set.univ) (k := closure D.region) (s := D.region)
    Filter.univ_mem hk hvol hsk hFon

lemma domainConcentrationHasDerivAt (S : SmoothNernstPlanckSystem ι) (i : ι)
    (D : SmoothDomain) (t : ℝ) :
    HasDerivAt (fun τ => ∫ x in D.region, S.system.concentration i x τ)
      (∫ x in D.region,
        deriv (fun τ => S.system.concentration i x τ) t) t := by
  let g : Point → ℝ := fun x => deriv (fun τ => S.system.concentration i x τ) t
  have hgcont : Continuous g :=
    continuous_deriv_fixed_of_contDiff_one (S.concentration_joint_smooth i) t
  let L : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingletonCLE
  have hφ_eq : (fun x : Point =>
        fderiv ℝ (fun τ => S.system.concentration i x τ) t) =
      (fun x : Point => L (g x)) := by
    funext x
    change fderiv ℝ (fun τ => S.system.concentration i x τ) t =
      ContinuousLinearMap.toSpanSingleton ℝ (g x)
    exact (toSpanSingleton_deriv (𝕜 := ℝ)
      (f := fun τ => S.system.concentration i x τ) (x := t)).symm
  have hLval : (∫ x in D.region,
        fderiv ℝ (fun τ => S.system.concentration i x τ) t) 1 =
      ∫ x in D.region, g x := by
    change (∫ x : Point, (fun x : Point =>
        fderiv ℝ (fun τ => S.system.concentration i x τ) t) x
        ∂(volume.restrict D.region)) 1 = _
    rw [hφ_eq]
    rw [ContinuousLinearEquiv.integral_comp_comm (μ := volume.restrict D.region) L g]
    change (ContinuousLinearMap.toSpanSingleton ℝ (∫ x in D.region, g x)) 1 = _
    simp [ContinuousLinearMap.toSpanSingleton]
  have hfd := domainParametricDerivative S i D t
  have hderiv := hfd.hasDerivAt
  rwa [hLval] at hderiv

theorem smooth_domain_balance_law (S : SmoothNernstPlanckSystem ι) [Fintype ι]
    (hbal : SatisfiesSpeciesBalance S.system) (i : ι)
    (D : SmoothDomain) (t : ℝ) :
    HasDerivAt (fun τ => ∫ x in D.region, S.system.concentration i x τ)
      ((∫ x in D.region, S.system.production i x t) -
        D.boundaryFlux (fun x => speciesFlux S.system i x t)) t := by
  have hder := domainConcentrationHasDerivAt S i D t
  have hpt : ∀ x : Point,
      deriv (fun τ => S.system.concentration i x τ) t =
        S.system.production i x t -
          divergence (fun y => speciesFlux S.system i y t) x := by
    intro x
    have h := hbal i x t
    linarith
  have hprod_cont := continuous_production_of_smooth S i t
  have hdiv_cont := continuous_divergence_speciesFlux S hbal i t
  have hprod_int_closure : IntegrableOn (fun x => S.system.production i x t)
      (closure D.region) volume :=
    hprod_cont.continuousOn.integrableOn_compact D.closure_compact
  have hprod_int : IntegrableOn (fun x => S.system.production i x t)
      D.region volume := hprod_int_closure.mono_set subset_closure
  have hdiv_int_closure : IntegrableOn
      (fun x => divergence (fun y => speciesFlux S.system i y t) x)
      (closure D.region) volume :=
    hdiv_cont.continuousOn.integrableOn_compact D.closure_compact
  have hdiv_int : IntegrableOn
      (fun x => divergence (fun y => speciesFlux S.system i y t) x)
      D.region volume := hdiv_int_closure.mono_set subset_closure
  have hint_eq :
      (∫ x in D.region, deriv (fun τ => S.system.concentration i x τ) t) =
        (∫ x in D.region, S.system.production i x t) -
          ∫ x in D.region, divergence (fun y => speciesFlux S.system i y t) x := by
    have hEq : (fun x => deriv (fun τ => S.system.concentration i x τ) t) =
        fun x => S.system.production i x t -
          divergence (fun y => speciesFlux S.system i y t) x := by
      funext x
      exact hpt x
    rw [hEq, integral_sub hprod_int hdiv_int]
  have hFdiff : ∀ x : Point,
      DifferentiableAt ℝ (fun y => speciesFlux S.system i y t) x :=
    fun x => speciesFlux_differentiableAt S.system i t x
  have hFcont : ContinuousOn (fun y => speciesFlux S.system i y t) D.region :=
    (continuous_speciesFlux_of_smooth S i t).continuousOn
  have hdivthm := D.divergence_theorem
    (fun y => speciesFlux S.system i y t) hFdiff hFcont hdiv_int
  have hder' := hder
  rw [hint_eq, hdivthm] at hder'
  exact hder'

theorem smooth_domain_balance_law_conserved (S : SmoothNernstPlanckSystem ι) [Fintype ι]
    (hbal : SatisfiesSpeciesBalance S.system) (i : ι)
    (D : SmoothDomain) (t : ℝ)
    (hprod : ∀ x, S.system.production i x t = 0)
    (hflux : D.boundaryFlux (fun x => speciesFlux S.system i x t) = 0) :
    HasDerivAt (fun τ => ∫ x in D.region, S.system.concentration i x τ) 0 t := by
  have h := smooth_domain_balance_law S hbal i D t
  have hprod_int : (∫ x in D.region, S.system.production i x t) = 0 := by
    have hEq : (fun x => S.system.production i x t) = fun _ => 0 := by
      funext x
      exact hprod x
    rw [hEq, integral_zero]
  rw [hprod_int, hflux] at h
  simpa using h

theorem smooth_domain_total_amount_conserved (S : SmoothNernstPlanckSystem ι) [Fintype ι]
    (hbal : SatisfiesSpeciesBalance S.system) (i : ι)
    (D : SmoothDomain)
    (hprod : ∀ x t, S.system.production i x t = 0)
    (hflux : ∀ t, D.boundaryFlux (fun x => speciesFlux S.system i x t) = 0)
    (t₁ t₂ : ℝ) :
    domainAmount S.system i D t₁ = domainAmount S.system i D t₂ := by
  let f : ℝ → ℝ := fun τ => domainAmount S.system i D τ
  have hdiff : Differentiable ℝ f := by
    intro t
    exact (smooth_domain_balance_law S hbal i D t).differentiableAt
  have hderiv : ∀ t, deriv f t = 0 := by
    intro t
    have h := smooth_domain_balance_law_conserved S hbal i D t
      (fun x => hprod x t) (hflux t)
    exact h.deriv
  exact is_const_of_deriv_eq_zero hdiff hderiv t₁ t₂

theorem boxDomain_total_amount_conserved (S : SmoothNernstPlanckSystem ι) [Fintype ι]
    (hbal : SatisfiesSpeciesBalance S.system) (i : ι)
    (a b : Point) (hle : a ≤ b)
    (hprod : ∀ x t, S.system.production i x t = 0)
    (hflux : ∀ t, boxBoundaryFlux a b (fun x => speciesFlux S.system i x t) = 0)
    (t₁ t₂ : ℝ) :
    boxAmount S.system i a b t₁ = boxAmount S.system i a b t₂ :=
  box_total_amount_conserved S hbal i a b hle hprod hflux t₁ t₂

lemma integral_chargeDensity_box (S : SmoothNernstPlanckSystem ι) [Fintype ι]
    (a b : Point) (t : ℝ) :
    (∫ x in Set.Icc a b, chargeDensity S.system x t) =
      S.system.constants.F * ∑ i : ι, (S.system.z i : ℝ) *
        ∫ x in Set.Icc a b, S.system.concentration i x t := by
  unfold chargeDensity
  have hcont : ∀ i : ι, Continuous (fun x => S.system.concentration i x t) :=
    fun i => (S.space_smooth i t).continuous
  have hint : ∀ i : ι,
      IntegrableOn (fun x => S.system.concentration i x t) (Set.Icc a b) volume :=
    fun i => (hcont i).continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_const_mul]
  congr 1
  have hsum_int :
      (∫ x in Set.Icc a b,
          ∑ i : ι, (S.system.z i : ℝ) * S.system.concentration i x t) =
        ∑ i : ι, ∫ x in Set.Icc a b,
          (S.system.z i : ℝ) * S.system.concentration i x t := by
    have h := integral_finsetSum (μ := volume.restrict (Set.Icc a b))
      (s := Finset.univ)
      (f := fun (i : ι) (x : Point) => (S.system.z i : ℝ) * S.system.concentration i x t)
      (fun i _ => (hint i).const_mul (S.system.z i : ℝ))
    simpa using h
  rw [hsum_int]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact integral_const_mul (S.system.z i : ℝ)
    (fun x => S.system.concentration i x t)

theorem box_charge_conserved (S : SmoothNernstPlanckSystem ι) [Fintype ι]
    (hbal : SatisfiesSpeciesBalance S.system)
    (a b : Point) (hle : a ≤ b)
    (hprod : ∀ i x t, S.system.production i x t = 0)
    (hflux : ∀ i t, boxBoundaryFlux a b (fun x => speciesFlux S.system i x t) = 0)
    (t₁ t₂ : ℝ) :
    boxCharge S.system a b t₁ = boxCharge S.system a b t₂ := by
  unfold boxCharge
  rw [integral_chargeDensity_box S a b t₁, integral_chargeDensity_box S a b t₂]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  have h := box_total_amount_conserved S hbal i a b hle
    (fun x t => hprod i x t) (fun t => hflux i t) t₁ t₂
  simpa [boxAmount] using congrArg (fun v => (S.system.z i : ℝ) * v) h

lemma integral_chargeDensity_domain (S : SmoothNernstPlanckSystem ι) [Fintype ι]
    (D : SmoothDomain) (t : ℝ) :
    (∫ x in D.region, chargeDensity S.system x t) =
      S.system.constants.F * ∑ i : ι, (S.system.z i : ℝ) *
        ∫ x in D.region, S.system.concentration i x t := by
  unfold chargeDensity
  have hcont : ∀ i : ι, Continuous (fun x => S.system.concentration i x t) :=
    fun i => (S.space_smooth i t).continuous
  have hint : ∀ i : ι,
      IntegrableOn (fun x => S.system.concentration i x t) D.region volume := by
    intro i
    have hclosure : IntegrableOn (fun x => S.system.concentration i x t)
        (closure D.region) volume :=
      (hcont i).continuousOn.integrableOn_compact D.closure_compact
    exact hclosure.mono_set subset_closure
  rw [integral_const_mul]
  congr 1
  have hsum_int :
      (∫ x in D.region,
          ∑ i : ι, (S.system.z i : ℝ) * S.system.concentration i x t) =
        ∑ i : ι, ∫ x in D.region,
          (S.system.z i : ℝ) * S.system.concentration i x t := by
    have h := integral_finsetSum (μ := volume.restrict D.region)
      (s := Finset.univ)
      (f := fun (i : ι) (x : Point) => (S.system.z i : ℝ) * S.system.concentration i x t)
      (fun i _ => (hint i).const_mul (S.system.z i : ℝ))
    simpa using h
  rw [hsum_int]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact integral_const_mul (S.system.z i : ℝ)
    (fun x => S.system.concentration i x t)

theorem smooth_domain_charge_conserved (S : SmoothNernstPlanckSystem ι) [Fintype ι]
    (hbal : SatisfiesSpeciesBalance S.system)
    (D : SmoothDomain)
    (hprod : ∀ i x t, S.system.production i x t = 0)
    (hflux : ∀ i t, D.boundaryFlux (fun x => speciesFlux S.system i x t) = 0)
    (t₁ t₂ : ℝ) :
    domainCharge S.system D t₁ = domainCharge S.system D t₂ := by
  unfold domainCharge
  rw [integral_chargeDensity_domain S D t₁, integral_chargeDensity_domain S D t₂]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  have h := smooth_domain_total_amount_conserved S hbal i D
    (fun x t => hprod i x t) (fun t => hflux i t) t₁ t₂
  simpa [domainAmount] using congrArg (fun v => (S.system.z i : ℝ) * v) h


end NPFLUX


/-
  Concrete non-vacuity and non-triviality witnesses for TH-000201 (NPFLUX).

  * `zeroFluxSystem` has linear potential `φ(x) = x₀` and Boltzmann profile
    `c(x,t) = 2 exp(-x₀)`. Its Nernst–Planck flux vanishes identically, while
    the concentration and potential are spatially non-constant.
  * `transportSystem` has `c(x,t) = 1 + t²`, `R = 2t`, and nonzero flux/current,
    witnessing that the flux balance and charge-current balance are non-vacuous.
  * `constantSystem` has constant positive concentration `2`, zero potential,
    zero production and zero flux, witnessing positive conserved box amounts.
-/


noncomputable section
open scoped BigOperators
open MeasureTheory

namespace NPFLUX

def witnessConstants : ChemLean.Kernel.PhysicalConstants where
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num

/-- Linear coordinate projection `x ↦ x₀`. -/
noncomputable def coord0Map : Point →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (0 : Fin 3)

noncomputable def witnessPotential (x : Point) : ℝ := coord0Map x

lemma witnessPotential_fderiv (x : Point) :
    fderiv ℝ witnessPotential x = coord0Map := by
  unfold witnessPotential
  exact coord0Map.fderiv

lemma coord0Map_axis (k : Fin 3) :
    coord0Map (axis k) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [coord0Map, axis]
  · have h0k : (0 : Fin 3) ≠ k := fun h => hk h.symm
    simp [coord0Map, axis, hk, h0k]

lemma witnessPotential_coordDeriv (k : Fin 3) (x : Point) :
    coordDeriv k witnessPotential x = if k = 0 then (1 : ℝ) else 0 := by
  unfold coordDeriv
  rw [witnessPotential_fderiv]
  exact coord0Map_axis k

lemma witnessPotential_differentiable (x : Point) :
    DifferentiableAt ℝ witnessPotential x := by
  unfold witnessPotential
  exact coord0Map.differentiableAt

lemma witnessPotential_twice_differentiable (k : Fin 3) (x : Point) :
    DifferentiableAt ℝ (fun y => coordDeriv k witnessPotential y) x := by
  have hfun : (fun y : Point => coordDeriv k witnessPotential y) =
      fun _ => if k = 0 then (1 : ℝ) else 0 := by
    funext y
    exact witnessPotential_coordDeriv k y
  rw [hfun]
  exact differentiableAt_const _

lemma witnessPotential_contDiff : ContDiff ℝ 2 witnessPotential := by
  unfold witnessPotential
  exact coord0Map.contDiff

/-- Boltzmann witness profile `c(x) = 2 exp(-x₀)`. -/
noncomputable def witnessExp (x : Point) : ℝ :=
  2 * Real.exp (-x 0)

lemma witnessExp_pos (x : Point) : 0 < witnessExp x := by
  unfold witnessExp
  positivity

lemma witnessExp_contDiff : ContDiff ℝ 2 witnessExp := by
  have hlin : ContDiff ℝ 2 (fun y : Point => -(y 0)) := by
    have h : ContDiff ℝ 2 (fun y : Point => coord0Map y) := coord0Map.contDiff
    have hneg := h.neg
    simpa [coord0Map] using hneg
  have hexp : ContDiff ℝ 2 (fun y : Point => Real.exp (-(y 0))) :=
    Real.contDiff_exp.comp hlin
  have h2 : ContDiff ℝ 2 (fun y : Point => (2 : ℝ) * Real.exp (-(y 0))) := by
    have hsmul := hexp.const_smul (2 : ℝ)
    simpa [smul_eq_mul] using hsmul
  change ContDiff ℝ 2 (fun y : Point => 2 * Real.exp (-(y 0)))
  exact h2

lemma witnessExp_hasFDerivAt (x : Point) :
    HasFDerivAt witnessExp ((-witnessExp x) • coord0Map) x := by
  have hlin : HasFDerivAt (fun y : Point => -(coord0Map y)) (-coord0Map) x :=
    (coord0Map.hasFDerivAt (x := x)).neg
  have hexp : HasFDerivAt (fun y : Point => Real.exp (-(coord0Map y)))
      (Real.exp (-(coord0Map x)) • (-coord0Map)) x := hlin.exp
  have hmul : HasFDerivAt (fun y : Point => 2 * Real.exp (-(coord0Map y)))
      ((2 : ℝ) • (Real.exp (-(coord0Map x)) • (-coord0Map))) x :=
    hexp.const_mul (2 : ℝ)
  convert hmul using 1
  · ext y
    simp [witnessExp, coord0Map]
  · ext v
    simp only [smul_apply, neg_apply, smul_eq_mul]
    simp [witnessExp, coord0Map]
    ring

lemma witnessExp_coordDeriv (k : Fin 3) (x : Point) :
    coordDeriv k witnessExp x = if k = 0 then -witnessExp x else 0 := by
  unfold coordDeriv
  rw [(witnessExp_hasFDerivAt x).fderiv]
  simp only [smul_apply, smul_eq_mul]
  rw [coord0Map_axis k]
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk]

lemma coordDeriv_const (k : Fin 3) (c : ℝ) (x : Point) :
    coordDeriv k (fun _ : Point => c) x = 0 := by
  unfold coordDeriv
  simp [fderiv_const]

/-- Zero-flux Boltzmann system with one species, `D = 1`, `z = 1`,
    `φ(x) = x₀`, `c(x,t) = 2 exp(-x₀)`, and zero production. -/
noncomputable def zeroFluxSystem : NernstPlanckSystem Unit where
  constants := witnessConstants
  T := 1
  T_pos := by norm_num
  D := fun _ => 1
  D_pos := by intro i; norm_num
  z := fun _ => 1
  potential := witnessPotential
  concentration := fun _ x _ => witnessExp x
  production := fun _ _ _ => 0
  potential_differentiable := witnessPotential_differentiable
  potential_twice_differentiable := witnessPotential_twice_differentiable
  time_differentiable := by
    intro i x t
    exact differentiableAt_const _
  space_differentiable := by
    intro i t x
    exact (witnessExp_contDiff.differentiable (by norm_num)) x
  space_twice_differentiable := by
    intro i t k x
    change DifferentiableAt ℝ
      (fun y : Point => coordDeriv k (fun z : Point => witnessExp z) y) x
    have hEq : (fun y : Point => coordDeriv k (fun z : Point => witnessExp z) y) =
        fun y => if k = 0 then -witnessExp y else 0 := by
      funext y
      change coordDeriv k witnessExp y = (if k = 0 then -witnessExp y else 0)
      exact witnessExp_coordDeriv k y
    rw [hEq]
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]
      exact ((witnessExp_contDiff.differentiable (by norm_num)) x).neg
    · simp only [hk, ↓reduceIte]
      exact differentiableAt_const _

lemma zeroFluxSystem_flux_zero (x : Point) (t : ℝ) :
    speciesFlux zeroFluxSystem () x t = 0 := by
  funext k
  rw [speciesFlux_apply]
  simp only [zeroFluxSystem, migrationCoefficient, electrochemicalCoefficient,
    witnessConstants, witnessExp_coordDeriv, witnessPotential_coordDeriv]
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk]

lemma zeroFluxSystem_balance : SatisfiesSpeciesBalance zeroFluxSystem := by
  intro i x t
  have hder : deriv (fun s : ℝ => witnessExp x) t = 0 :=
    deriv_const t (witnessExp x)
  have hflux : (fun y : Point => speciesFlux zeroFluxSystem i y t) =
      fun _ => 0 := by
    funext y
    exact zeroFluxSystem_flux_zero y t
  have hdiv : divergence (fun y : Point => speciesFlux zeroFluxSystem i y t) x = 0 := by
    rw [hflux]
    unfold divergence
    simp
  have hprod : zeroFluxSystem.production i x t = 0 := rfl
  change deriv (fun s : ℝ => witnessExp x) t +
    divergence (fun y : Point => speciesFlux zeroFluxSystem i y t) x = 0
  rw [hder, hdiv]
  simp

lemma zeroFluxSystem_profile (x : Point) :
    witnessExp x =
      boltzmannProfile zeroFluxSystem () (witnessExp 0) (witnessPotential 0) x := by
  unfold boltzmannProfile
  simp only [zeroFluxSystem, electrochemicalCoefficient, witnessConstants,
    witnessPotential, coord0Map, witnessExp]
  simp

lemma witness_zeroFlux_nonconstant :
    witnessExp (0 : Point) ≠ witnessExp (axis 0) := by
  have h0 : witnessExp (0 : Point) = 2 := by
    simp [witnessExp]
  have h1 : witnessExp (axis 0) = 2 * Real.exp (-1) := by
    simp [witnessExp, axis]
  intro h
  rw [h0, h1] at h
  have hexp : Real.exp (-1 : ℝ) = 1 := by
    have h2 : (2 : ℝ) * Real.exp (-1) = 2 * 1 := by simpa using h
    exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h2
  have hlt : Real.exp (-1 : ℝ) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  linarith

lemma zeroFluxSystem_joint_smooth :
    ContDiff ℝ 1 (fun p : ℝ × Point => witnessExp p.2) := by
  have h1 : ContDiff ℝ 1 (fun x : Point => witnessExp x) :=
    witnessExp_contDiff.of_le (by norm_num)
  exact h1.comp contDiff_snd

noncomputable def zeroFluxSmooth : SmoothNernstPlanckSystem Unit where
  system := zeroFluxSystem
  potential_smooth := witnessPotential_contDiff
  space_smooth := by
    intro i t
    simpa [zeroFluxSystem] using witnessExp_contDiff
  concentration_joint_smooth := by
    intro i
    simpa [zeroFluxSystem] using zeroFluxSystem_joint_smooth
  production_joint_smooth := by
    intro i
    simpa [zeroFluxSystem] using
      (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ × Point => (0 : ℝ)))

theorem witness_zeroFlux_bundle :
    (∀ x, speciesFlux zeroFluxSystem () x 0 = 0) ∧
    (∀ x, witnessExp x =
      boltzmannProfile zeroFluxSystem () (witnessExp 0) (witnessPotential 0) x) ∧
    witnessExp (0 : Point) ≠ witnessExp (axis 0) := by
  refine ⟨fun x => zeroFluxSystem_flux_zero x 0, zeroFluxSystem_profile, ?_⟩
  exact witness_zeroFlux_nonconstant

/-! ## Nonzero transport/current witness -/

noncomputable def transportConcentration (_x : Point) (t : ℝ) : ℝ :=
  1 + t ^ 2

noncomputable def transportProduction (_x : Point) (t : ℝ) : ℝ :=
  2 * t

lemma transportConcentration_hasDerivAt (x : Point) (t : ℝ) :
    HasDerivAt (fun s : ℝ => transportConcentration x s) (2 * t) t := by
  have hpow : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    convert hasDerivAt_pow 2 t using 1
    norm_num
  have h := hpow.const_add 1
  simpa [transportConcentration] using h

lemma transportConcentration_differentiable_time (x : Point) (t : ℝ) :
    DifferentiableAt ℝ (fun s : ℝ => transportConcentration x s) t :=
  (transportConcentration_hasDerivAt x t).differentiableAt

lemma transportConcentration_coordDeriv (k : Fin 3) (t : ℝ) (x : Point) :
    coordDeriv k (fun y : Point => transportConcentration y t) x = 0 := by
  have hfun : (fun y : Point => transportConcentration y t) =
      fun _ : Point => 1 + t ^ 2 := by
    funext y
    rfl
  rw [hfun]
  exact coordDeriv_const k (1 + t ^ 2) x

noncomputable def transportSystem : NernstPlanckSystem Unit where
  constants := witnessConstants
  T := 1
  T_pos := by norm_num
  D := fun _ => 1
  D_pos := by intro i; norm_num
  z := fun _ => 1
  potential := witnessPotential
  concentration := fun _ x t => transportConcentration x t
  production := fun _ x t => transportProduction x t
  potential_differentiable := witnessPotential_differentiable
  potential_twice_differentiable := witnessPotential_twice_differentiable
  time_differentiable := by
    intro i x t
    exact transportConcentration_differentiable_time x t
  space_differentiable := by
    intro i t x
    have hfun : (fun y : Point => transportConcentration y t) =
        fun _ : Point => 1 + t ^ 2 := by
      funext y
      rfl
    rw [hfun]
    exact differentiableAt_const _
  space_twice_differentiable := by
    intro i t k x
    have hfun : (fun y : Point =>
        coordDeriv k (fun z => transportConcentration z t) y) =
        fun _ : Point => 0 := by
      funext y
      exact transportConcentration_coordDeriv k t y
    rw [hfun]
    exact differentiableAt_const _

lemma transportFlux_component (k : Fin 3) (x : Point) (t : ℝ) :
    speciesFlux transportSystem () x t k =
      if k = 0 then -(1 + t ^ 2) else 0 := by
  rw [speciesFlux_apply]
  simp only [transportSystem, migrationCoefficient, electrochemicalCoefficient,
    witnessConstants, witnessPotential_coordDeriv]
  have hdc : coordDeriv k (fun y : Point => transportConcentration y t) x = 0 :=
    transportConcentration_coordDeriv k t x
  rw [hdc]
  by_cases hk : k = 0
  · simp [hk, transportConcentration]
  · simp [hk]

lemma transportFlux_eq_const (t : ℝ) :
    (fun y : Point => speciesFlux transportSystem () y t) =
      fun _ => fun k : Fin 3 => if k = 0 then -(1 + t ^ 2) else 0 := by
  funext y k
  exact transportFlux_component k y t

lemma transportSystem_balance : SatisfiesSpeciesBalance transportSystem := by
  intro i x t
  have hder : deriv (fun s : ℝ => transportConcentration x s) t = 2 * t :=
    (transportConcentration_hasDerivAt x t).deriv
  have hflux : (fun y : Point => speciesFlux transportSystem i y t) =
      fun _ => fun k : Fin 3 => if k = 0 then -(1 + t ^ 2) else 0 := by
    funext y k
    exact transportFlux_component k y t
  have hdiv : divergence (fun y : Point => speciesFlux transportSystem i y t) x = 0 := by
    rw [hflux]
    unfold divergence
    simp
  have hprod : transportSystem.production i x t = 2 * t := rfl
  change deriv (fun s : ℝ => transportConcentration x s) t +
    divergence (fun y : Point => speciesFlux transportSystem i y t) x = 2 * t
  rw [hder, hdiv]
  ring

lemma transport_current_nonzero :
    ∃ (x : Point) (t : ℝ) (k : Fin 3),
      currentDensity transportSystem x t k ≠ 0 := by
  refine ⟨0, 0, 0, ?_⟩
  have hflux : speciesFlux transportSystem () (0 : Point) 0 0 = -1 := by
    rw [transportFlux_component]
    norm_num
  have hcurrent : currentDensity transportSystem (0 : Point) 0 0 =
      speciesFlux transportSystem () (0 : Point) 0 0 := by
    unfold currentDensity
    simp [transportSystem, witnessConstants]
  change currentDensity transportSystem (0 : Point) 0 0 ≠ 0
  rw [hcurrent, hflux]
  norm_num

theorem witness_transport_bundle :
    (∀ x t, deriv (fun s => transportSystem.concentration () x s) t +
      divergence (fun y => speciesFlux transportSystem () y t) x =
        transportSystem.production () x t) ∧
    (∃ (x : Point) (t : ℝ) (k : Fin 3),
      currentDensity transportSystem x t k ≠ 0) := by
  refine ⟨fun x t => transportSystem_balance () x t, ?_⟩
  exact transport_current_nonzero

/-! ## Positive conserved box amount witness -/

noncomputable def zeroPotential (x : Point) : ℝ := 0

lemma zeroPotential_coordDeriv (k : Fin 3) (x : Point) :
    coordDeriv k zeroPotential x = 0 := by
  change coordDeriv k (fun _ : Point => (0 : ℝ)) x = 0
  exact coordDeriv_const k 0 x

noncomputable def constantSystem : NernstPlanckSystem Unit where
  constants := witnessConstants
  T := 1
  T_pos := by norm_num
  D := fun _ => 1
  D_pos := by intro i; norm_num
  z := fun _ => 1
  potential := zeroPotential
  concentration := fun _ _ _ => 2
  production := fun _ _ _ => 0
  potential_differentiable := by
    intro x
    change DifferentiableAt ℝ (fun _ : Point => (0 : ℝ)) x
    exact differentiableAt_const _
  potential_twice_differentiable := by
    intro k x
    have hfun : (fun y : Point => coordDeriv k zeroPotential y) =
        fun _ => (0 : ℝ) := by
      funext y
      exact zeroPotential_coordDeriv k y
    rw [hfun]
    exact differentiableAt_const _
  time_differentiable := by
    intro i x t
    change DifferentiableAt ℝ (fun _ : ℝ => (2 : ℝ)) t
    exact differentiableAt_const _
  space_differentiable := by
    intro i t x
    change DifferentiableAt ℝ (fun _ : Point => (2 : ℝ)) x
    exact differentiableAt_const _
  space_twice_differentiable := by
    intro i t k x
    change DifferentiableAt ℝ
      (fun y : Point => coordDeriv k (fun _ : Point => (2 : ℝ)) y) x
    have hfun : (fun y : Point => coordDeriv k (fun _ : Point => (2 : ℝ)) y) =
        fun _ => (0 : ℝ) := by
      funext y
      exact coordDeriv_const k 2 y
    rw [hfun]
    exact differentiableAt_const _

lemma constantSystem_flux_zero (x : Point) (t : ℝ) :
    speciesFlux constantSystem () x t = 0 := by
  funext k
  rw [speciesFlux_apply]
  simp only [constantSystem, migrationCoefficient, electrochemicalCoefficient,
    witnessConstants]
  have hc : coordDeriv k (fun y : Point => (2 : ℝ)) x = 0 :=
    coordDeriv_const k 2 x
  have hp : coordDeriv k zeroPotential x = 0 := zeroPotential_coordDeriv k x
  rw [hc, hp]
  simp

lemma constantSystem_balance : SatisfiesSpeciesBalance constantSystem := by
  intro i x t
  have hder : deriv (fun _ : ℝ => (2 : ℝ)) t = 0 := deriv_const t 2
  have hflux : (fun y : Point => speciesFlux constantSystem i y t) =
      fun _ => 0 := by
    funext y
    exact constantSystem_flux_zero y t
  have hdiv : divergence (fun y : Point => speciesFlux constantSystem i y t) x = 0 := by
    rw [hflux]
    unfold divergence
    simp
  have hprod : constantSystem.production i x t = 0 := rfl
  rw [hprod]
  change deriv (fun _ : ℝ => (2 : ℝ)) t +
    divergence (fun y : Point => speciesFlux constantSystem i y t) x = 0
  rw [hder, hdiv]
  simp

lemma volume_unitBox :
    volume.real (Set.Icc (0 : Point) (1 : Point)) = 1 := by
  change (volume (Set.Icc (0 : Point) (1 : Point))).toReal = 1
  have hle : (0 : Point) ≤ (1 : Point) := by
    intro i
    norm_num
  rw [Real.volume_Icc_pi_toReal hle]
  simp

lemma constant_box_amount (t : ℝ) :
    boxAmount constantSystem () (0 : Point) (1 : Point) t = 2 := by
  unfold boxAmount
  change (∫ _ in Set.Icc (0 : Point) (1 : Point), (2 : ℝ)) = 2
  rw [setIntegral_const]
  simp [volume_unitBox]

lemma constant_boundary_flux_zero (t : ℝ) :
    boxBoundaryFlux (0 : Point) (1 : Point)
      (fun x => speciesFlux constantSystem () x t) = 0 := by
  unfold boxBoundaryFlux
  simp [constantSystem_flux_zero]

noncomputable def constantSmooth : SmoothNernstPlanckSystem Unit where
  system := constantSystem
  potential_smooth := by
    change ContDiff ℝ 2 (fun _ : Point => (0 : ℝ))
    exact contDiff_const
  space_smooth := by
    intro i t
    change ContDiff ℝ 2 (fun _ : Point => (2 : ℝ))
    exact contDiff_const
  concentration_joint_smooth := by
    intro i
    change ContDiff ℝ 1 (fun _ : ℝ × Point => (2 : ℝ))
    exact contDiff_const
  production_joint_smooth := by
    intro i
    change ContDiff ℝ 1 (fun _ : ℝ × Point => (0 : ℝ))
    exact contDiff_const

theorem witness_box_amount_bundle :
    0 < boxAmount constantSystem () (0 : Point) (1 : Point) 0 ∧
    (∀ t₁ t₂ : ℝ,
      boxAmount constantSystem () (0 : Point) (1 : Point) t₁ =
        boxAmount constantSystem () (0 : Point) (1 : Point) t₂) := by
  refine ⟨?_, ?_⟩
  · rw [constant_box_amount]
    norm_num
  · intro t₁ t₂
    exact box_total_amount_conserved constantSmooth constantSystem_balance ()
      (0 : Point) (1 : Point) (by intro i; norm_num)
      (fun x t => by change (0 : ℝ) = 0; rfl)
      (fun t => constant_boundary_flux_zero t) t₁ t₂

lemma constant_box_charge (t : ℝ) :
    boxCharge constantSystem (0 : Point) (1 : Point) t = 2 := by
  have hval : ∀ x : Point,
      chargeDensity constantSystem x t = (2 : ℝ) := by
    intro x
    unfold chargeDensity
    simp [constantSystem, witnessConstants]
  unfold boxCharge
  have hfun : (fun x : Point => chargeDensity constantSystem x t) = fun _ => (2 : ℝ) := by
    funext x
    exact hval x
  rw [hfun, setIntegral_const]
  simp [volume_unitBox]

theorem witness_box_charge_bundle :
    0 < boxCharge constantSystem (0 : Point) (1 : Point) 0 ∧
    (∀ t₁ t₂ : ℝ,
      boxCharge constantSystem (0 : Point) (1 : Point) t₁ =
        boxCharge constantSystem (0 : Point) (1 : Point) t₂) := by
  refine ⟨?_, ?_⟩
  · rw [constant_box_charge]
    norm_num
  · intro t₁ t₂
    exact box_charge_conserved constantSmooth constantSystem_balance
      (0 : Point) (1 : Point) (by intro i; norm_num)
      (fun i x t => by change (0 : ℝ) = 0; rfl)
      (fun i t => constant_boundary_flux_zero t) t₁ t₂

theorem witness_smooth_system_nonempty : Nonempty (SmoothNernstPlanckSystem Unit) :=
  ⟨zeroFluxSmooth⟩

theorem witness_domain_nonempty : Nonempty SmoothDomain :=
  ⟨boxDomain (0 : Point) (1 : Point) (by intro i; norm_num)⟩


end NPFLUX


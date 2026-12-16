/-
  Definitions for TH-000234 (RIMCONF): Restriction of Intramolecular Motion
  by Accessible-Configuration Confinement.

  Hard-confinement working model:
    Q nuclear-configuration space,
    F : Q → ℝ free-energy function,
    Dagg ⊆ Dsol ⊆ Q accessible domains,
    C ⊆ Q selected nonradiative funnel,
    FR ∈ ℝ common reactant reference with F(q) ≥ FR on Dsol,
    B(D) = inf_{q ∈ D ∩ C} (F(q) - FR), with B(D) = +∞ when D ∩ C = ∅,
    k(D) = A exp(-B(D)/(kB T)) for finite B(D), and 0 when B(D) = +∞.
-/
import ChemLean.Kernel.Units
import Mathlib.Order.ConditionallyCompleteLattice.WithTop
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section

open Classical

namespace RIMCONF

/-- Intramolecular coordinate class selected in the confinement model.
    Choosing torsional coordinates gives RIR; choosing vibrational coordinates
    gives RIV. -/
inductive MotionCoordinate where
  | torsional
  | vibrational
  deriving DecidableEq, Repr

namespace MotionCoordinate

/-- Standard acronym associated with each coordinate class:
    `torsional ↦ RIR`, `vibrational ↦ RIV`. -/
def acronym : MotionCoordinate → String
  | torsional => "RIR"
  | vibrational => "RIV"

end MotionCoordinate

/-- Activation barrier `B(D)` for a nonradiative funnel `C` over an accessible
    domain `D`, relative to the common reactant reference `FR`:
    `B(D) = inf_{q ∈ D ∩ C} (F(q) - FR)` when `D ∩ C` is nonempty, and
    `B(D) = +∞` when `D ∩ C = ∅`. The infimum is taken in `WithTop ℝ`, where
    `sInf ∅ = ⊤`, so the empty-intersection convention is built into the
    definition. -/
noncomputable def barrier {Q : Type*} (F : Q → ℝ) (FR : ℝ) (D C : Set Q) :
    WithTop ℝ :=
  sInf ((fun q => (F q - FR : WithTop ℝ)) '' (D ∩ C))

/-- Data and explicit assumptions of the hard-confinement working model.
    `Q` is the nuclear-configuration space, `coordinate` the selected
    intramolecular coordinate class, `F` the free-energy function, `FR` the
    common reactant reference, `Dsol` and `Dagg` the solution and aggregate
    accessible domains with `Dagg ⊆ Dsol`, and `C` the selected nonradiative
    funnel. `energy_ge_reference` records the stated assumption `F(q) ≥ FR`
    on the relevant accessible set `Dsol`. -/
structure ConfinementModel (Q : Type*) where
  coordinate : MotionCoordinate
  F : Q → ℝ
  FR : ℝ
  Dsol : Set Q
  Dagg : Set Q
  C : Set Q
  Dagg_subset_Dsol : Dagg ⊆ Dsol
  energy_ge_reference : ∀ q ∈ Dsol, FR ≤ F q

/-- Barrier `B(D)` of a model on a chosen accessible domain `D`. -/
noncomputable def domainBarrier {Q : Type*} (M : ConfinementModel Q) (D : Set Q) :
    WithTop ℝ :=
  barrier M.F M.FR D M.C

/-- Arrhenius-type rate constant associated with an extended barrier `B`:
    `k = A * exp(-B / (k_B * T))` for finite `B`, and `k = 0` for
    `B = +∞`. The positive-parameter conditions `A > 0`, `k_B > 0`, `T > 0`
    are stated explicitly on the theorems. -/
noncomputable def rateConstant (A kB T : ℝ) (B : WithTop ℝ) : ℝ :=
  if h : B = ⊤ then 0 else A * Real.exp (-(B.untop h) / (kB * T))

/-- Rate constant `k(D)` of a model on domain `D`:
    `k(D) = A * exp(-B(D) / (k_B * T))` when `B(D)` is finite and `0` when
    `B(D) = +∞`. -/
noncomputable def domainRate {Q : Type*} (M : ConfinementModel Q) (A kB T : ℝ)
    (D : Set Q) : ℝ :=
  rateConstant A kB T (domainBarrier M D)

/-- Unit and reference convention for the hard-confinement model. -/
def rimconfConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "B(D), k(D), F, F_R, A, k_B, T"
  unit := "F, F_R and B(D) are energies; A and k(D) are rate constants (inverse time); k_B T is an energy with k_B > 0 and T > 0"
  reference := "common reactant reference F_R for the selected nonradiative funnel C; no additional thermodynamic standard state is introduced"

end RIMCONF

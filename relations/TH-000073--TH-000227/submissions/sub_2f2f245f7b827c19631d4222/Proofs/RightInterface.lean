import ChemLean.Kernel.Units
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Right interface copy for the relation task.

Source theory: TH-000227 (Adiabatic-Connection Correlation-Energy Integral),
version 1.  Source submission: sub_33f971e7eee6f288563fca32.
The declarations below are copied from that accepted submission's
`Definitions.lean`, `Proofs/Core.lean`, `Proofs/Witness.lean`, and
`Statements.lean` with only the local import lines removed; declaration names
and signatures are unchanged.
-/

/-!
Right interface copy for the relation task.

Source theory: TH-000227 (Adiabatic-Connection Correlation-Energy Integral),
version 1.  Source submission: sub_33f971e7eee6f288563fca32.
The declarations below are copied from that accepted submission's
`Definitions.lean`, `Proofs/Core.lean`, `Proofs/Witness.lean`, and
`Statements.lean` with only the local import lines removed; declaration names
and signatures are unchanged.
-/


/-!
# Adiabatic-connection correlation energy: definitions

This module provides the local interface for the density-fixed adiabatic
connection of `TH-000227`.  The shared kernel supplies the quantity-convention
record; the path, its energy integrals, and the endpoint combinations are local
definitions recorded in `manifest.json`.
-/

namespace ChemLean.ACHYB

open MeasureTheory Set
open ChemLean.Kernel
open scoped Interval

noncomputable section

/-- A density-fixed adiabatic-connection path `λ ↦ Ψ_λ`, `0 ≤ λ ≤ 1`.

`groundState λ` is an admissible minimizer of the model energy functional
`kinetic + λ * electron-electron repulsion + externalPotential lam` over all
admissible states, and every `groundState λ` on the path has the same density
`referenceDensity`.  `hartreeEnergy` is the fixed classical Hartree repulsion
`U[ρ]` for that density.  `integrability_W` records integrability of the
adiabatic-connection integrand on `[0, 1]`. -/
structure AdiabaticConnectionPath where
  State : Type
  Density : Type
  densityOf : State → Density
  admissible : State → Prop
  kineticExpectation : State → ℝ
  eeInteractionExpectation : State → ℝ
  externalPotential : ℝ → State → ℝ
  referenceDensity : Density
  groundState : ℝ → State
  groundState_admissible :
    ∀ lam ∈ Set.Icc (0 : ℝ) 1, admissible (groundState lam)
  density_fixed :
    ∀ lam ∈ Set.Icc (0 : ℝ) 1, densityOf (groundState lam) = referenceDensity
  groundState_minimizes :
    ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ ψ, admissible ψ →
      kineticExpectation (groundState lam) +
          lam * eeInteractionExpectation (groundState lam) +
          externalPotential lam (groundState lam) ≤
        kineticExpectation ψ + lam * eeInteractionExpectation ψ + externalPotential lam ψ
  hartreeEnergy : ℝ
  integrability_W :
    IntervalIntegrable
      (fun lam : ℝ => eeInteractionExpectation (groundState lam) - hartreeEnergy)
      volume 0 1
  convention : QuantityConvention := {
    symbol := "W_λ, E_xc, E_x, E_c"
    unit := "coherent-SI or Hartree"
    reference := "density-fixed path from lam = 0 Kohn–Sham to lam = 1 fully interacting"
  }

/-- Model energy expectation along a path at coupling strength `λ`. -/
def energyAt (P : AdiabaticConnectionPath) (lam : ℝ) (ψ : P.State) : ℝ :=
  P.kineticExpectation ψ + lam * P.eeInteractionExpectation ψ +
    P.externalPotential lam ψ

/-- Electron–electron repulsion expectation `⟨Ψ_λ | V_ee | Ψ_λ⟩` at coupling `λ`. -/
def couplingEE (P : AdiabaticConnectionPath) (lam : ℝ) : ℝ :=
  P.eeInteractionExpectation (P.groundState lam)

/-- The adiabatic-connection exchange–correlation integrand
`W_lam = ⟨Ψ_λ | V_ee | Ψ_λ⟩ - U[ρ]`. -/
def W (P : AdiabaticConnectionPath) (lam : ℝ) : ℝ :=
  couplingEE P lam - P.hartreeEnergy

/-- Exact exchange–correlation energy `E_xc = ∫₀¹ W_λ dλ`. -/
def xcEnergy (P : AdiabaticConnectionPath) : ℝ :=
  ∫ lam in (0 : ℝ)..1, W P lam

/-- Exact exchange energy `E_x = W_0`. -/
def exactExchange (P : AdiabaticConnectionPath) : ℝ :=
  W P 0

/-- Correlation energy `E_c = E_xc - E_x`. -/
def correlationEnergy (P : AdiabaticConnectionPath) : ℝ :=
  xcEnergy P - exactExchange P

/-- Integrand of the correlation-only integral,
`⟨Ψ_λ | V_ee | Ψ_λ⟩ - ⟨Ψ_0 | V_ee | Ψ_0⟩`. -/
def correlationIntegrand (P : AdiabaticConnectionPath) (lam : ℝ) : ℝ :=
  couplingEE P lam - couplingEE P 0

/-- The noninteracting Kohn–Sham endpoint `Ψ_0`. -/
def ksState (P : AdiabaticConnectionPath) : P.State :=
  P.groundState 0

/-- The fully interacting endpoint `Ψ_1`. -/
def fullyInteractingState (P : AdiabaticConnectionPath) : P.State :=
  P.groundState 1

end

end ChemLean.ACHYB

/-!
# Core adiabatic-connection identities

The proofs here use only interval-integral linearity on `[0, 1]`.  They keep
the density-fixed ground-state path and integrability assumptions visible as
fields of `AdiabaticConnectionPath`.
-/

namespace ChemLean.ACHYB

open MeasureTheory Set
open scoped Interval

noncomputable section

/-- Unpacking theorem for the assumptions carried by `AdiabaticConnectionPath`. -/
theorem adiabaticConnectionPath_unpack (P : AdiabaticConnectionPath) :
    (∀ lam ∈ Set.Icc (0 : ℝ) 1, P.admissible (P.groundState lam)) ∧
      (∀ lam ∈ Set.Icc (0 : ℝ) 1,
        P.densityOf (P.groundState lam) = P.referenceDensity) ∧
      (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ ψ, P.admissible ψ →
        energyAt P lam (P.groundState lam) ≤ energyAt P lam ψ) ∧
      IntervalIntegrable (fun lam : ℝ => W P lam) volume 0 1 := by
  refine ⟨P.groundState_admissible, P.density_fixed, ?_, P.integrability_W⟩
  intro lam hlam ψ hψ
  exact P.groundState_minimizes lam hlam ψ hψ

/-- Pointwise cancellation of the fixed Hartree energy between two couplings. -/
theorem W_sub_W_zero (P : AdiabaticConnectionPath) (lam : ℝ) :
    W P lam - W P 0 = correlationIntegrand P lam := by
  simp only [W, couplingEE, correlationIntegrand]
  ring

/-- Integral of the correlation integrand equals the exchange–correlation
integral minus the zero-coupling endpoint `W_0`. -/
theorem integral_correlationIntegrand_eq_sub (P : AdiabaticConnectionPath) :
    (∫ lam in (0 : ℝ)..1, correlationIntegrand P lam) =
      (∫ lam in (0 : ℝ)..1, W P lam) - W P 0 := by
  have hcongr :
      (∫ lam in (0 : ℝ)..1, correlationIntegrand P lam) =
        ∫ lam in (0 : ℝ)..1, (W P lam - W P 0) := by
    apply intervalIntegral.integral_congr
    intro lam _hlam
    exact (W_sub_W_zero P lam).symm
  rw [hcongr]
  have hsub := intervalIntegral.integral_sub (f := W P)
    (g := fun _ : ℝ => W P 0) P.integrability_W intervalIntegrable_const
  rw [hsub]
  simp

/-- The correlation energy is the integral of the correlation integrand. -/
theorem correlationEnergy_eq_integral_correlationIntegrand
    (P : AdiabaticConnectionPath) :
    correlationEnergy P = ∫ lam in (0 : ℝ)..1, correlationIntegrand P lam := by
  rw [correlationEnergy, xcEnergy, exactExchange, ← integral_correlationIntegrand_eq_sub]

/-- The integrated exact exchange–correlation energy splits into correlation
energy plus the zero-coupling endpoint (exact exchange). -/
theorem xcEnergy_eq_correlationEnergy_add_exactExchange
    (P : AdiabaticConnectionPath) :
    xcEnergy P = correlationEnergy P + exactExchange P := by
  unfold correlationEnergy
  ring

/-- Equality of the full exchange–correlation integral with the correlation
integral occurs exactly when the exact-exchange endpoint vanishes. -/
theorem xcEnergy_eq_correlationEnergy_iff_exactExchange_eq_zero
    (P : AdiabaticConnectionPath) :
    xcEnergy P = correlationEnergy P ↔ exactExchange P = 0 := by
  have hsub : xcEnergy P - correlationEnergy P = exactExchange P := by
    unfold correlationEnergy
    ring
  rw [← hsub, sub_eq_zero]

/-- If the zero-coupling exchange endpoint is nonzero, the full
exchange–correlation integral is not the correlation-energy integral. -/
theorem xcEnergy_ne_correlationEnergy_of_exactExchange_ne_zero
    (P : AdiabaticConnectionPath) (hx : exactExchange P ≠ 0) :
    xcEnergy P ≠ correlationEnergy P := by
  intro heq
  exact hx ((xcEnergy_eq_correlationEnergy_iff_exactExchange_eq_zero P).mp heq)

/-- Explicit-component form of the correlation-energy integral identity:
the statement does not depend on naming the path structure. -/
theorem correlationEnergy_integral_of_components
    {State : Type}
    (eeInteractionExpectation : State → ℝ)
    (groundState : ℝ → State)
    (hartreeEnergy : ℝ)
    (hInt : IntervalIntegrable
      (fun lam : ℝ => eeInteractionExpectation (groundState lam) - hartreeEnergy)
      volume 0 1) :
    ((∫ lam in (0 : ℝ)..1,
        (eeInteractionExpectation (groundState lam) - hartreeEnergy)) -
      (eeInteractionExpectation (groundState 0) - hartreeEnergy)) =
      ∫ lam in (0 : ℝ)..1,
        (eeInteractionExpectation (groundState lam) -
          eeInteractionExpectation (groundState 0)) := by
  have hcongr :
      (∫ lam in (0 : ℝ)..1,
          (eeInteractionExpectation (groundState lam) -
            eeInteractionExpectation (groundState 0))) =
        ∫ lam in (0 : ℝ)..1,
          ((eeInteractionExpectation (groundState lam) - hartreeEnergy) -
            (eeInteractionExpectation (groundState 0) - hartreeEnergy)) := by
    apply intervalIntegral.integral_congr
    intro lam _hlam
    ring
  rw [hcongr]
  have hsub := intervalIntegral.integral_sub
    (f := fun lam : ℝ => eeInteractionExpectation (groundState lam) - hartreeEnergy)
    (g := fun _ : ℝ => eeInteractionExpectation (groundState 0) - hartreeEnergy)
    hInt intervalIntegrable_const
  rw [hsub]
  simp

end

end ChemLean.ACHYB

/-!
# Non-degeneracy and separation witness

A concrete linear adiabatic-connection model with `U[ρ] = 1` and
`⟨Ψ_λ | V_ee | Ψ_λ⟩ = 3 + 2λ`.  It satisfies the density-fixed ground-state
path fields of `AdiabaticConnectionPath`, has `E_x = 2`, `E_xc = 3`, and
`E_c = 1`, so the correlation integral is strictly nonzero and differs from the
full exchange–correlation integral.
-/

namespace ChemLean.ACHYB

open MeasureTheory Set
open scoped Interval

noncomputable section

/-- Concrete linear adiabatic path: state and coupling coordinate coincide,
`ee` expectation is `3 + 2λ`, external potential cancels the state-dependent
part of the coupling energy, and the Hartree energy is `1`. -/
def linearWitness : AdiabaticConnectionPath where
  State := ℝ
  Density := Unit
  densityOf := fun _ => ()
  admissible := fun _ => True
  kineticExpectation := fun _ => 0
  eeInteractionExpectation := fun ψ => 3 + 2 * ψ
  externalPotential := fun lam ψ => -(2 * lam * ψ)
  referenceDensity := ()
  groundState := fun lam => lam
  groundState_admissible := by
    intro lam _hlam
    trivial
  density_fixed := by
    intro lam _hlam
    rfl
  groundState_minimizes := by
    intro lam _hlam ψ _hψ
    have hEq :
        (0 : ℝ) + lam * (3 + 2 * lam) + -(2 * lam * lam) =
          (0 : ℝ) + lam * (3 + 2 * ψ) + -(2 * lam * ψ) := by
      ring
    exact le_of_eq hEq
  hartreeEnergy := 1
  integrability_W := by
    show IntervalIntegrable (fun lam : ℝ => (3 + 2 * lam) - 1) volume 0 1
    have hcont : Continuous (fun lam : ℝ => (3 + 2 * lam) - 1) :=
      (continuous_const.add (continuous_const.mul continuous_id)).sub continuous_const
    exact hcont.intervalIntegrable 0 1

/-- The witness has exact exchange–correlation integral `E_xc = 3`. -/
theorem linearWitness_xcEnergy : xcEnergy linearWitness = 3 := by
  unfold xcEnergy
  have hfun :
      (fun lam : ℝ => W linearWitness lam) = fun lam : ℝ => 2 + 2 * lam := by
    funext lam
    simp only [W, couplingEE, linearWitness]
    ring
  rw [hfun]
  have hconst : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume 0 1 :=
    intervalIntegrable_const
  have hlin : IntervalIntegrable (fun lam : ℝ => 2 * lam) volume 0 1 := by
    have hcont : Continuous (fun lam : ℝ => 2 * lam) :=
      continuous_const.mul continuous_id
    exact hcont.intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hconst hlin]
  rw [intervalIntegral.integral_const_mul]
  norm_num [integral_id]

/-- The witness has exact exchange `E_x = W_0 = 2`. -/
theorem linearWitness_exactExchange : exactExchange linearWitness = 2 := by
  simp [exactExchange, W, couplingEE, linearWitness]
  norm_num

/-- The witness has nonzero correlation energy `E_c = 1`. -/
theorem linearWitness_correlationEnergy : correlationEnergy linearWitness = 1 := by
  unfold correlationEnergy
  rw [linearWitness_xcEnergy, linearWitness_exactExchange]
  norm_num

/-- The witness exact exchange is nonzero. -/
theorem linearWitness_exactExchange_ne_zero : exactExchange linearWitness ≠ 0 := by
  rw [linearWitness_exactExchange]
  norm_num

/-- The witness separates the full exchange–correlation integral from the
correlation integral. -/
theorem linearWitness_xcEnergy_ne_correlationEnergy :
    xcEnergy linearWitness ≠ correlationEnergy linearWitness := by
  rw [linearWitness_xcEnergy, linearWitness_correlationEnergy]
  norm_num

/-- Bundled nontriviality check for the witness. -/
theorem linearWitness_values :
    xcEnergy linearWitness = 3 ∧
      exactExchange linearWitness = 2 ∧
      correlationEnergy linearWitness = 1 ∧
      0 < correlationEnergy linearWitness ∧
      xcEnergy linearWitness ≠ correlationEnergy linearWitness := by
  refine ⟨linearWitness_xcEnergy, linearWitness_exactExchange,
    linearWitness_correlationEnergy, ?_, linearWitness_xcEnergy_ne_correlationEnergy⟩
  rw [linearWitness_correlationEnergy]
  norm_num

end

end ChemLean.ACHYB

/-!
# Adiabatic-connection correlation-energy statements

The central theorem isolates the correlation part by subtracting the
zero-coupling exchange endpoint from the density-fixed exchange–correlation
integral.  The same module records the separation between the full
exchange–correlation integral and the correlation integral and assembles the
endpoint/subtraction identities.
-/

namespace ChemLean.ACHYB

open MeasureTheory Set
open scoped Interval

noncomputable section

/-- **Primary theorem — adiabatic-connection correlation-energy integral.**
For every density-fixed adiabatic-connection path with integrable `W_λ`,
the correlation energy equals
`∫₀¹ [⟨Ψ_λ|V_ee|Ψ_λ⟩ - ⟨Ψ_0|V_ee|Ψ_0⟩] dλ`. -/
theorem correlationEnergy_eq_integral_ee_sub_zeroCoupling
    (P : AdiabaticConnectionPath) :
    correlationEnergy P =
      ∫ lam in (0 : ℝ)..1, (couplingEE P lam - couplingEE P 0) := by
  rw [correlationEnergy_eq_integral_correlationIntegrand]
  rfl

/-- Equivalent form: `E_c = ∫₀¹ (W_λ - W_0) dλ`. -/
theorem correlationEnergy_eq_integral_W_sub_exactExchange
    (P : AdiabaticConnectionPath) :
    correlationEnergy P =
      ∫ lam in (0 : ℝ)..1, (W P lam - W P 0) := by
  rw [correlationEnergy_eq_integral_correlationIntegrand]
  apply intervalIntegral.integral_congr
  intro lam _hlam
  exact (W_sub_W_zero P lam).symm

/-- Assembled main result: the correlation integral, the exchange subtraction,
and the exchange-plus-correlation decomposition of `E_xc`. -/
theorem main (P : AdiabaticConnectionPath) :
    correlationEnergy P =
        ∫ lam in (0 : ℝ)..1, (couplingEE P lam - couplingEE P 0) ∧
      correlationEnergy P =
        ∫ lam in (0 : ℝ)..1, (W P lam - W P 0) ∧
      xcEnergy P = correlationEnergy P + exactExchange P := by
  refine ⟨correlationEnergy_eq_integral_ee_sub_zeroCoupling P,
    correlationEnergy_eq_integral_W_sub_exactExchange P, ?_⟩
  exact xcEnergy_eq_correlationEnergy_add_exactExchange P

end

end ChemLean.ACHYB

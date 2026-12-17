import Definitions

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

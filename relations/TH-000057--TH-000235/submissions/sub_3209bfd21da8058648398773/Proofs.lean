import Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Koopmans' theorem × conical-intersection seam accessibility: proofs

* `ChemRelation.energyConvention_bridge` — bridge premise B1: both interfaces
  record an energy-type quantity with the shared kernel record
  `ChemLean.Kernel.QuantityConvention` (unit convention only).
* `ChemRelation.not_gapEqualsIonizationEnergy` — bridge premise B2 is refuted:
  the left concrete two-orbital model gives frozen ionization energy `-5`
  (`Koopmans.demo_ionization`) while every right adiabatic gap is nonnegative
  (`Real.sqrt_nonneg`).
* `ChemRelation.boundary_sign_mismatch` — the sign mismatch in a concrete pair:
  the left frozen ionization energy is negative while the right gap is
  nonnegative, so the two quantities cannot be the same signed energy.
-/

namespace ChemRelation

/-- **Bridge premise B1 (proved, convention).**  Both sides use the shared kernel
`QuantityConvention` record with energy units for their energy-type quantities. -/
theorem energyConvention_bridge : bridgePremise_energyUnitConvention := by
  refine ⟨⟨Koopmans.demoW, ?_, ?_⟩, ?_, ?_⟩ <;> rfl

/-- **Bridge premise B2 (excluded).**  The candidate identification of the left
Koopmans frozen ionization energy with the right adiabatic gap is false: the
left demo model at `demoW`, `demoN`, `k = 1` gives `-5`, whereas the right gap
is a square root and hence nonnegative. -/
theorem not_gapEqualsIonizationEnergy : ¬ bridgePremise_gapEqualsIonizationEnergy := by
  intro h
  have h1 := h Koopmans.demoW Koopmans.demoN 1
    (fun _ : ℝ => (1 : ℝ)) (fun _ : ℝ => 1) (fun _ : ℝ => 0) 0
  have hleft : Koopmans.ionizationEnergyFrozen Koopmans.demoW Koopmans.demoN 1 = -5 := by
    unfold Koopmans.ionizationEnergyFrozen
    exact Koopmans.demo_ionization
  have hnonneg :
      0 ≤ CISEAM.gap (fun _ : ℝ => (1 : ℝ)) (fun _ : ℝ => 1) (fun _ : ℝ => 0) 0 := by
    unfold CISEAM.gap
    exact Real.sqrt_nonneg _
  rw [hleft] at h1
  linarith

/-- Boundary evidence: the left frozen ionization energy at the concrete demo
model is strictly negative, while the right adiabatic gap at the concrete
positive-gap witness point is nonnegative.  The two theories therefore do not
describe the same signed energy quantity. -/
theorem boundary_sign_mismatch :
    Koopmans.ionizationEnergyFrozen Koopmans.demoW Koopmans.demoN 1 < 0 ∧
      0 ≤ CISEAM.gap (fun _ : ℝ => (1 : ℝ)) (fun _ : ℝ => 1) (fun _ : ℝ => 0) 0 := by
  constructor
  · have hleft : Koopmans.ionizationEnergyFrozen Koopmans.demoW Koopmans.demoN 1 = -5 := by
      unfold Koopmans.ionizationEnergyFrozen
      exact Koopmans.demo_ionization
    rw [hleft]
    norm_num
  · unfold CISEAM.gap
    exact Real.sqrt_nonneg _

end ChemRelation

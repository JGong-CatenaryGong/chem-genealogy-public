import Definitions
import Proofs

/-!
# Koopmans' theorem × conical-intersection seam accessibility: statements

Main relation declaration `ChemRelation.Result` plus concrete non-vacuity
witnesses on both sides and the boundary evidence.

The verdict is `not_established` / `mathematicalCoincidence`: the two accepted
interfaces share no computed quantity.  The left theory is a finite-index
frozen-orbital Hartree–Fock algebraic identity for the ionization energy
`-ε_k`; the right theory is a topological dichotomy for the adiabatic gap
`ΔE(q) = √((a q - d q)² + 4 (b q)²)` of a two-level Hamiltonian on a compact
confined domain.  The only provable cross-interface claim is the energy-unit
convention alignment (B1); the value identification B2 is refuted; the
physical bridge connecting the integral data to a nuclear-coordinate-dependent
two-state Hamiltonian is not formalized on either side (`open`).
-/

namespace ChemRelation

/-- Left non-vacuity witness: on the concrete two-orbital model `demoW` with
`demoN = (1, 1)`, the neutral HF energy is `6` and the frozen-ion energy after
removing one electron from orbital `1` is `1`. -/
theorem left_witness :
    Koopmans.hfEnergy Koopmans.demoW Koopmans.demoN = 6 ∧
      Koopmans.hfEnergy Koopmans.demoW (Koopmans.removeOccupation Koopmans.demoN 1) = 1 :=
  Koopmans.demo_energy_values

/-- Right non-vacuity witness: the positive-gap witness admits the explicit
uniform lower bound `ε = 1` on `[0, 1]`, and the crossing witness has an
accessible zero-gap point in its compact domain `{0}`. -/
theorem right_witness :
    (∃ ε > 0, ∀ q ∈ CISEAM.witnessDomain,
      ε ≤ CISEAM.gap CISEAM.witnessA CISEAM.witnessB CISEAM.witnessD q) ∧
    (∃ q ∈ CISEAM.witnessCrossDomain,
      CISEAM.gap CISEAM.witnessCrossA CISEAM.witnessCrossB CISEAM.witnessCrossD q = 0) :=
  ⟨CISEAM.witness_explicit_epsilon, CISEAM.witness_zero_gap_accessible⟩

/-- **Main relation declaration (`ChemRelation.Result`).**

Bundles, with both interfaces referenced:
* the discharged energy-unit convention bridge `bridgePremise_energyUnitConvention`;
* the refutation of the candidate value identification `bridgePremise_gapEqualsIonizationEnergy`;
* the sign-mismatch boundary evidence `boundary_sign_mismatch`;
* concrete non-vacuity witnesses on the left (`Koopmans.demo_energy_values`) and
  on the right (`CISEAM.witness_explicit_epsilon`, `CISEAM.witness_zero_gap_accessible`);
* the fact that the right seam of the crossing witness is non-empty (`0 ∈ C`). -/
theorem Result :
    bridgePremise_energyUnitConvention ∧
    ¬ bridgePremise_gapEqualsIonizationEnergy ∧
    (Koopmans.ionizationEnergyFrozen Koopmans.demoW Koopmans.demoN 1 < 0 ∧
      0 ≤ CISEAM.gap (fun _ : ℝ => (1 : ℝ)) (fun _ : ℝ => 1) (fun _ : ℝ => 0) 0) ∧
    (Koopmans.hfEnergy Koopmans.demoW Koopmans.demoN = 6 ∧
      Koopmans.hfEnergy Koopmans.demoW (Koopmans.removeOccupation Koopmans.demoN 1) = 1) ∧
    ((∃ ε > 0, ∀ q ∈ CISEAM.witnessDomain,
        ε ≤ CISEAM.gap CISEAM.witnessA CISEAM.witnessB CISEAM.witnessD q) ∧
      (∃ q ∈ CISEAM.witnessCrossDomain,
        CISEAM.gap CISEAM.witnessCrossA CISEAM.witnessCrossB CISEAM.witnessCrossD q = 0)) ∧
    (0 : ℝ) ∈ CISEAM.seam CISEAM.witnessCrossA CISEAM.witnessCrossB CISEAM.witnessCrossD :=
  ⟨energyConvention_bridge, not_gapEqualsIonizationEnergy, boundary_sign_mismatch,
    left_witness, right_witness, CISEAM.witnessCross_mem_seam⟩

end ChemRelation

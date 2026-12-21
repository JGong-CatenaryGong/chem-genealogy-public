import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Koopmans' theorem × conical-intersection seam accessibility: bridge definitions

This module fixes the candidate space of the relation exploration between

* left theory `TH-000057` — Koopmans' theorem in the frozen-orbital
  Hartree–Fock model: the frozen ionization energy of spin-orbital `k` is
  `E⁺_frozen - E_HF = - ε_k` (`Koopmans.*`), with the exact error decomposition
  into orbital-relaxation and correlation corrections; and
* right theory `TH-000235` — conical-intersection seam accessibility on a
  compact confined domain in a topological nuclear-coordinate space `Q`: the
  two-level adiabatic gap `ΔE(q) = √((a q - d q)² + 4 (b q)²)` and the seam
  `C = {q | a q = d q ∧ b q = 0}` (`CISEAM.*`).

Only two candidate bridges between the two interfaces are definable inside the
declared candidate space:

* `ChemRelation.bridgePremise_energyUnitConvention` — an **energy-unit
  convention** bridge: both interfaces record their energy-type quantity with
  the shared kernel record `ChemLean.Kernel.QuantityConvention` (the left Fock
  orbital energy `ε_k` in Hartree or coherent SI energy; the right adiabatic
  gap `ΔE` in joules of coherent SI).  This only aligns the unit convention; it
  performs no numerical conversion and identifies no computed quantity.
* `ChemRelation.bridgePremise_gapEqualsIonizationEnergy` — the **candidate
  value identification** of the left frozen ionization energy with the right
  adiabatic gap for every model and point.  This candidate is refuted in
  `Proofs.lean` and is excluded from the relation.

The physical bridge that would connect the two theories (a map from the
frozen-orbital integral data `OrbitalIntegrals` to a nuclear-coordinate
dependent two-state Hamiltonian producing `a, b, d`) has no counterpart in
either interface and is recorded as an `open` bridge premise in `report.json`.
-/

namespace ChemRelation

/-- **Bridge premise B1 (energy-unit convention).**  The left Fock orbital
energy `ε_k` and the right adiabatic gap `ΔE` are both recorded with the shared
kernel record `ChemLean.Kernel.QuantityConvention` using energy units (Hartree
or coherent SI energy on the left, joule of coherent SI on the right).  This
is a unit-convention alignment only: no numerical conversion, no equality of
computed values. -/
def bridgePremise_energyUnitConvention : Prop :=
  (∃ w : Koopmans.OrbitalIntegrals (Fin 2),
      w.convention.symbol = "ε_k" ∧
        w.convention.unit = "Hartree (atomic units) or coherent SI energy") ∧
    CISEAM.adiabaticGapConvention.symbol = "ΔE" ∧
      CISEAM.adiabaticGapConvention.unit = "energy unit (Joule in coherent SI)"

/-- **Bridge premise B2 (candidate, excluded).**  The left Koopmans frozen
ionization energy `ionizationEnergyFrozen W n k` is the same real quantity as
the right adiabatic gap `gap a b d q`, for every left integral model and
occupation, and every right two-level model and point. -/
def bridgePremise_gapEqualsIonizationEnergy : Prop :=
  ∀ (W : Koopmans.OrbitalIntegrals (Fin 2)) (n : Fin 2 → ℝ) (k : Fin 2)
    (a b d : ℝ → ℝ) (q : ℝ),
      Koopmans.ionizationEnergyFrozen W n k = CISEAM.gap a b d q

end ChemRelation

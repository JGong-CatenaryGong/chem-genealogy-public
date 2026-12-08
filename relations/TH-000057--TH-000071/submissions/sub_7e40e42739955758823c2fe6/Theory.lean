/-
  ChemRelation — root module of the relation artifact.

  Relation: TH-000057 Koopmans' Theorem (Koopmans 定理)
        ↔  TH-000071 Electron Density and the Electrostatic (Feynman) Theorem
           (电子密度与静电(Feynman)定理).

  Relation kind: `conditionalComposition`.

  Status: `proved` (the density/energy composition is unconditional on the
  shared frozen-orbital single-determinant model; the force-gradient corollary
  carries the integrability hypotheses of the right endpoint's gradient).

  What is established / 建立的内容:
  * `ChemRelation.Result`: on every `FrozenSingleDeterminant`, the right
    endpoint's Slater density formula and `EDEN.electronDensity` normalisation
    hold; removing orbital `k` lowers the density by exactly `|φ_k|²` and the
    electron count by one; the left endpoint's frozen ionization energy is
    `-ε_k`.
  * `ChemRelation.Result_with_force`: the difference of the right endpoint's
    `electronicGradient` between the neutral and ion states is the gradient of
    the removed orbital density `|φ_k|²`.
  * `ChemRelation.witness`: non-empty concrete model on `ℝ³` built from two
    disjoint unit balls, with the left endpoint's `Koopmans.demoW`.
  * `ChemRelation.witness_energy`: explicit values `-5`, `6`, `1` for the
    frozen ionization, neutral HF and frozen ion energies.
  * `ChemRelation.witness_mass`: the neutral and ion densities integrate to
    `2` and `1`.

  What is NOT claimed / 未声称:
  * no equivalence between the Koopmans ionization-energy estimate and the
    Feynman force law as numerical predictions;
  * no claim that the two states individually satisfy the Feynman force
    balance; that remains conditional on the right endpoint's
    `density_force_balance` hypotheses;
  * no treatment of orbital relaxation or electron correlation beyond the
    left endpoint's own `KoopmansBenchmark` decomposition;
  * the model uses a spin-restricted, spin-summed representation, so it does
    not formalise a separate spin factor (recorded as a bridge premise).

  Module layout / 模块结构:
  * `Proofs.LeftInterface` — source-annotated interface copy of TH-000057 v3
    (sub_55ad259f78d8666f69d1a8c1, commit 289db08d5636b73bae3ec334a745eb06dd6fbfdd);
  * `Proofs.RightInterface` — source-annotated interface copy of TH-000071 v3
    (sub_54119ab407eec6c9e2c55080, commit 6b3a7712f05a40e26c1536672f2d45c6e67bf79d);
  * `Definitions` — shared `FrozenSingleDeterminant` model, occupation and
    determinant density definitions;
  * `Proofs` — Slater density, mass, ion-density difference, electronDensity
    normalisation and force-gradient lemmas;
  * `Statements` — `ResultStatement`, primary `Result`, `Result_with_force`,
    concrete `witness` and numerical checks.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Statements

namespace ChemRelation

end ChemRelation

/-! Axiom audit of the primary relation declaration and its supporting
theorems.  The expected output contains only `propext`, `Classical.choice`
and `Quot.sound` (or no axioms). -/
#print axioms ChemRelation.Result
#print axioms ChemRelation.Result_with_force
#print axioms ChemRelation.witness
#print axioms ChemRelation.witness_energy
#print axioms ChemRelation.witness_mass
#print axioms ChemRelation.FrozenSingleDeterminant.slaterDensity_eq_orbitalSum
#print axioms ChemRelation.FrozenSingleDeterminant.ionSlaterDensity_eq_neutral_sub_orbital
#print axioms ChemRelation.FrozenSingleDeterminant.integral_slaterDensity
#print axioms ChemRelation.FrozenSingleDeterminant.integral_ionSlaterDensity
#print axioms ChemRelation.FrozenSingleDeterminant.electronDensity_normalizedNeutral
#print axioms ChemRelation.FrozenSingleDeterminant.forceDifference_eq_removedOrbital

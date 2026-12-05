/-
  ChemRelation — entry module for the relation between TH-000101 and TH-000103.

  Import graph (acyclic):
    Proofs/LeftInterface.lean  (TH-000101, namespace `KKR`, source-annotated copy)
    Proofs/RightInterface.lean (TH-000103, namespace `SHG`, source-annotated copy)
      → Definitions.lean  (bridge premise B1, symbol mapping, witness susceptibilities)
      → Proofs.lean       (supporting lemmas)
      → Statements.lean   (primary declaration `ChemRelation.Result`)
      → Theory.lean       (this file)

  Endpoints:
  * left: TH-000101, version 3, accepted artifact submission
    `sub_750224b48ef20fea4fc9a82f`, repo commit
    `4f9b8efc5d5180b746ef1b6584218a6abee1a203`, namespace `KKR`;
    declarations used include `KKR.Susceptibility`, `KKR.Susceptibility.chi_ofReal`,
    `KKR.BareKramersKronig`, `KKR.CardEvenRelation`, `KKR.CardOddRelation`,
    `KKR.bareKramersKronig_iff_card_relations`, `KKR.PVEven`, `KKR.PVOdd`,
    `KKR.evenTruncation`, `KKR.oddTruncation`, `KKR.evenIntegrand`,
    `KKR.oddIntegrand`, `KKR.CausalAnalyticData`, `KKR.ConjugateSymmetry`,
    `KKR.EvenDispersion`, `KKR.OddAbsorption` and the left card's primary theorem
    `KKR.dispersion_determined_by_absorption`.
  * right: TH-000103, version 3, accepted artifact submission
    `sub_e1aa5cc317e3da144baede88`, repo commit
    `f649cbad5ba661e2afd3f9006e44dc297ce2f7bf`, namespace `SHG`;
    declarations used include `SHG.deltaK`, `SHG.shgIntensity`,
    `SHG.PhaseMismatchZero`, `SHG.PhaseMatchingStatement`, `SHG.ZeroLocusStatement`,
    `SHG.MismatchBoundStatement`, `SHG.DeltaKStatement`,
    `SHG.QuadraticGrowthStatement`, `SHG.NontrivialityStatement`,
    `SHG.shgIntensity_of_deltaK_zero`,
    `SHG.shgIntensity_zero_of_phaseMismatchZero`, `SHG.nontrivialityStatement` and
    the right card's primary theorem `SHG.shg_theorem`.

  Kernel compatibility: both accepted endpoints use kernel-1.0.0 and
  leanprover/lean4:v4.36.0 (mathlib v4.36.0); the left artifact imports
  `ChemLean.Kernel.Units`, the right artifact imports no kernel module.
  No cross-version module is mixed: both sides enter as source-annotated
  interface copies.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Statements

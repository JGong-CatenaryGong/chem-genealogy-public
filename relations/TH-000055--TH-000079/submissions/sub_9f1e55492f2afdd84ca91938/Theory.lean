/-
  ChemRelation — entry module for the relation between TH-000055 and TH-000079.

  Import graph (acyclic):
    Proofs/LeftInterface.lean  (TH-000055, namespace `HMO`, source-annotated copy)
    Proofs/RightInterface.lean (TH-000079, namespace `HMOSPEC`, source-annotated copy)
      → Definitions.lean  (bridge premises B1/B2/B3, symbol mapping, witness parameters)
      → Proofs.lean       (supporting lemmas and the discharges of the bridge premises)
      → Statements.lean   (primary declaration `ChemRelation.Result`, boundary lemmas,
                           concrete witnesses)
      → Theory.lean       (this file)

  Endpoints:
  * left: TH-000055, version 3, accepted artifact submission
    `sub_486271f762cdc88390575969`, repo commit
    `7135cc80a091fc342b40fbd9f2dde09cba2d2d07`, namespace `HMO`;
    declarations used include `HMO.HückelParameters`, `HMO.hückelMatrix`,
    `HMO.chain3Adjacency`, `HMO.chain3`, `HMO.ethylene`, `HMO.secularDet`,
    `HMO.SecularEquation`, `HMO.chain3_SecularEquation_iff`,
    `HMO.ethylene_SecularEquation_iff`, `HMO.chain3_ground_le_all_roots`,
    `HMO.Eplus`, `HMO.Ezero`, `HMO.Eminus`, `HMO.psiPlus`, `HMO.psiZero`,
    `HMO.psiMinus`, `HMO.moCoefficients`, `HMO.orbitalEnergies`,
    `HMO.occupationAllyl`, `HMO.totalPiEnergy`, `HMO.allyl_totalPiEnergy` and the left
    card's primary theorem `HMO.chain3_hückel_summary`.
  * right: TH-000079, version 3, accepted artifact submission
    `sub_02642a0abcf4355ddf745907`, repo commit
    `f32f0aac57bfad5934418383d0088258dd1048b5`, namespace `HMOSPEC`;
    declarations used include `HMOSPEC.chainAngle`, `HMOSPEC.chainEnergy`,
    `HMOSPEC.chainCoeff`, `HMOSPEC.chainH`, `HMOSPEC.chainOperator`,
    `HMOSPEC.chain_eigen`, `HMOSPEC.chain_hasEigenvector`,
    `HMOSPEC.chain_normalized`, `HMOSPEC.chain_spans`, `HMOSPEC.ringEnergy` and the
    right card's primary theorem `HMOSPEC.huckel_spectra`.

  Kernel compatibility: both accepted endpoints use kernel-1.0.0 and
  leanprover/lean4:v4.36.0 (mathlib v4.36.0); both artifacts import
  `ChemLean.Kernel.Spectral`. No cross-version module is mixed: both sides enter as
  source-annotated interface copies.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Statements

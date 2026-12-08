/-
  ChemRelation — root module of the relation artifact.

  Relation: TH-000050 Linear Variation Method (线性变分法 / Rayleigh–Ritz)
        ↔  TH-000055 Hückel Molecular-Orbital Theory (Hückel 分子轨道理论).

  Relation kind: `conditionalComposition`.

  Status: `proved` (main declaration `ChemRelation.Result`).  The composition
  is unconditional on the explicit bridge `canonicalBridge P`; the only
  parameter condition is the bonding sign convention `β<0`, which is also an
  explicit premise of the right endpoint's level-ordering results.

  What is established / 建立的内容:
  * `ChemRelation.Result`: on the three-dimensional π space with orthonormal
    LCAO basis (`S = 1`) and Hückel effective Hamiltonian `α 1 + β A_chain`,
    (a) the left secular-root predicate `IsSecularRoot` is equivalent to the
    right secular equation `SecularEquation`;
    (b) the three explicit Hückel LCAO vectors are left secular solutions and
    their Rayleigh quotients are exactly `Eplus`, `Ezero`, `Eminus`;
    (c) the allyl total π energy is the occupation-weighted sum of these
    Rayleigh quotients;
    (d) the left variational bound `secular_root_ge_exact_ground`, specialised
    through the explicit spectral resolution `chain3SpectralResolution`,
    re-derives the right minimal-root theorem `Eplus ≤ E`.
  * `ChemRelation.witness`: concrete parameters `α = 0`, `β = -1`.
  * `ChemRelation.witness_plus_energy` / `witness_minus_energy`: explicit
    numerical values `-√2` and `+√2` for the Rayleigh quotients of `psiPlus`
    and `psiMinus`.
  * `ChemRelation.bridge_zero_overlap_essential`: the bridge premise `S = 1`
    cannot be dropped; a one-dimensional non-orthonormal basis gives a left
    secular root that is not a zero-overlap secular root.

  What is NOT claimed / 未声称:
  * no claim that the Hückel effective Hamiltonian equals the true molecular
    electronic Hamiltonian; the variational bound is model-internal and does
    not bound the true molecular ground-state energy;
  * no treatment of non-zero overlap, complex Hermitian matrices,
    infinite-dimensional spectral theory, electron correlation, or
    multi-determinant states;
  * no claim about general conjugated hydrocarbons beyond the three-carbon
    chain and the ethylene reference formalised by the right endpoint;
  * no claim that the Hückel total π energy is a single Rayleigh quotient; it
    is the occupation-weighted sum of the orbital Rayleigh quotients.

  Module layout / 模块结构:
  * `Proofs.LeftInterface` — source-annotated interface copy of TH-000050 v3
    (sub_18d550c849eee54762ad8c8a, commit 298986d83ff88475ebfa9f898d5bc56a18bd12fd);
  * `Proofs.RightInterface` — source-annotated interface copy of TH-000055 v3
    (sub_486271f762cdc88390575969, commit 7135cc80a091fc342b40fbd9f2dde09cba2d2d07);
  * `Definitions` — `ritzBasis`, `ritzHamiltonian`, `RitzHückelBridge`,
    `canonicalBridge`;
  * `Proofs` — secular-matrix translation, explicit LCAO solutions and Rayleigh
    quotients, total π energy identity, explicit spectral resolution, the
    variational-bound transfer and the non-orthonormal exclusion example;
  * `Statements` — `ResultStatement`, primary `Result`, `witness`,
    numerical checks and `bridge_zero_overlap_essential`.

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
#print axioms ChemRelation.witness
#print axioms ChemRelation.witness_plus_energy
#print axioms ChemRelation.witness_minus_energy
#print axioms ChemRelation.bridge_zero_overlap_essential
#print axioms ChemRelation.beta_sign_essential
#print axioms ChemRelation.hückel_ground_le_of_ritz
#print axioms ChemRelation.chain3SpectralResolution
#print axioms ChemRelation.bridge_totalPiEnergy_eq
#print axioms ChemRelation.bridge_isSecularRoot_iff
#print axioms ChemRelation.bridge_variationalEnergy_psiPlus
#print axioms ChemRelation.delocalizationEnergy_eq_of_ritz
#print axioms ChemRelation.hückelEigenrows_complete

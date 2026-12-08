/-
  ChemRelation — relation between TH-000055 (Hückel Molecular-Orbital Theory, namespace `HMO`)
  and TH-000079 (Hückel Chain and Ring Spectra, namespace `HMOSPEC`).

  Definitions module: the bridge premises, the symbol mapping between the two cards, and the
  concrete witness parameters.

  Both sides enter through the source-annotated interface copies
  `Proofs/LeftInterface.lean` (TH-000055, submission `sub_486271f762cdc88390575969`) and
  `Proofs/RightInterface.lean` (TH-000079, submission `sub_02642a0abcf4355ddf745907`).
  Declaration names and signatures of both sides are used unchanged.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

set_option maxHeartbeats 0

noncomputable section

namespace ChemRelation

open Matrix

/-! ### Bridge premises -/

/-- **Bridge premise B1 (skeleton identification: the left card's three-carbon chain is the
right card's open chain with `N = 3`, not its ring).**

The left card TH-000055 says «e.g. for a three-carbon chain the determinant with entries
α−E and β gives ...» and realises that skeleton as `HMO.chain3Adjacency` on `Fin 3`.
The right card TH-000079 speaks of «an open chain of N atoms» and of «a ring of N atoms».
Neither card asserts that the left card's three-carbon chain is the right card's open chain
at `N = 3`. `bridgeOpenChainSkeleton P` is exactly that identification: the Hückel matrix
`HMO.chain3 P` of the left artifact acts on `Fin 3 → ℝ` in the same way as the right
artifact's nearest-neighbor open-chain action `HMOSPEC.chainH P.alpha P.beta`.

It is discharged in this artifact by `ChemRelation.chain3_mulVec_eq_chainH`, so it is not
left as an open hypothesis; it is nevertheless kept as an explicit definition and recorded
in `report.json.bridge_premises` and `report.json.premise_gaps`. -/
def bridgeOpenChainSkeleton (P : HMO.HückelParameters) : Prop :=
  ∀ v : Fin 3 → ℝ, HMO.chain3 P *ᵥ v = HMOSPEC.chainH P.alpha P.beta v

/-- **Bridge premise B2 (index alignment).**

The left artifact indexes the three sites and the three modes by `Fin 3`, i.e. `0, 1, 2`.
The right card indexes sites and open-chain modes by `1, …, N`; its Lean declarations
`HMOSPEC.chainAngle` and `HMOSPEC.chainCoeff` implement that one-based convention through
`(j.val : ℝ) + 1` and `(r.val : ℝ) + 1` on top of the zero-based `Fin N`.
`bridgeIndexAlignment` is the identification of the left index `i : Fin 3` with the right
index `i.val + 1`: the left artifact's coefficient matrix `HMO.moCoefficients` (whose row
`k` is the `k`-th normalized LCAO vector) is the right artifact's `HMOSPEC.chainCoeff` at
`N = 3`.

The alignment is not vacuous: the non-bonding mode `HMO.psiZero` is antisymmetric, so a
reversed site alignment would flip its sign and the identification would fail.
It is discharged by `ChemRelation.moCoefficients_eq_chainCoeff`. -/
def bridgeIndexAlignment : Prop :=
  HMO.moCoefficients = HMOSPEC.chainCoeff (N := 3)

/-- **Bridge premise B3 (shared parameters).**

The left artifact carries the Coulomb integral and the resonance integral in the structure
`HMO.HückelParameters`; the right card carries them as two reals `α` and `β` that are
common to all sites and all nearest-neighbor bonds, in one shared energy unit. The left
card fixes no numerical value and performs no unit conversion, and the right card states
that «these relations assume identical carbon sites and only nearest-neighbor resonance
integrals».
`bridgeSharedParameters P α β` is the identification of the right card's `α`, `β` with the
left artifact's `P.alpha`, `P.beta`. It is discharged by `ChemRelation.bridgeSharedParameters_self`,
and every statement of this artifact instantiates the right card's parameters with the left
artifact's fields, so that the identification is never hidden. -/
def bridgeSharedParameters (P : HMO.HückelParameters) (α β : ℝ) : Prop :=
  α = P.alpha ∧ β = P.beta

/-! ### Symbol mapping -/

/-- The left card's three-carbon-chain Hückel matrix, read as the right card's open-chain
operator at `N = 3`. -/
def leftChain3AsRightOperator (P : HMO.HückelParameters) : Module.End ℝ (Fin 3 → ℝ) :=
  HMOSPEC.chainOperator P.alpha P.beta 3

/-- The left card's three explicit LCAO vectors, read as the right card's first three
open-chain modes at `N = 3`. -/
def leftModesAsRightModes : Fin 3 → (Fin 3 → ℝ) :=
  fun k => HMOSPEC.chainCoeff (N := 3) k

/-- The left card's orbital energy ladder `HMO.orbitalEnergies`, read as the right card's
open-chain mode energies at `N = 3`. -/
def leftEnergiesAsRightEnergies (P : HMO.HückelParameters) : Fin 3 → ℝ :=
  HMOSPEC.chainEnergy P.alpha P.beta

/-- The right card's ring branch at `N = 3`, which has no counterpart in the left artifact.
Used only to mark the compatibility boundary. -/
def rightRing3Energy (P : HMO.HückelParameters) (k : ZMod 3) : ℝ :=
  HMOSPEC.ringEnergy P.alpha P.beta k

/-! ### Concrete witness parameters -/

/-- Witness parameters `α = 0`, `β = -1`: a dimensionless arithmetic witness with the
bonding sign convention `β < 0`, not a specific molecule. -/
def witnessParams : HMO.HückelParameters := { alpha := 0, beta := -1 }

end ChemRelation

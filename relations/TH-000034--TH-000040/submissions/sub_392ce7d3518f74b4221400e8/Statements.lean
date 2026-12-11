import Definitions

/-!
# Statements: the proved relation and its boundary

`ChemRelation.PositiveResult` bundles the conditional-composition content:

* a symmetric right model `M` with `k_r = k_p`;
* the bridge `L = k_r/2`;
* the right symmetry-factor theorem `β = 1/2`;
* the cross-theory activation-energy identity
  `rightActivationEnergy M = marcusBarrierAtZero L`;
* the left characterization applied at the bridged reorganization energy.

`ChemRelation.Boundary` records that the accepted asymmetric witness
(`k_r = 1`, `k_p = 4`, `β = 2/3`) lies outside the bridge: no reorganization
energy satisfies `SymmetricBridge`.  Therefore the relation is a *conditional
composition on the symmetric locus*, not a global equivalence.
-/

namespace ChemRelation

open SymmetryFactor

/-- Positive (composed) content of the relation. -/
def PositiveResult : Prop :=
  ∃ (M : SymmetryFactor.TwoParabolaModel) (L : ℝ),
    SymmetricBridge M L ∧
    M.symmetryFactor = 1 / 2 ∧
    rightActivationEnergy M = marcusBarrierAtZero L ∧
    (∀ (kB T A : ℝ), 0 < kB → 0 < T → 0 < A →
      (∀ x : ℝ, 0 < (MarcusET.rateLaw kB T A L).rate x) ∧
      MarcusET.inverted L (MarcusET.rateLaw kB T A L).rate)

/-- Boundary: the asymmetric witness is not bridged by any `L`. -/
def Boundary : Prop :=
  ¬ ∃ L : ℝ, SymmetricBridge asymmetricWitness L

/-- Main relation declaration. -/
def Result : Prop := PositiveResult ∧ Boundary

end ChemRelation

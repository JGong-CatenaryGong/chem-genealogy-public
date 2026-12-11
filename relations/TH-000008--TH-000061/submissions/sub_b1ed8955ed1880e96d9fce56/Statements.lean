import Definitions

/-!
# Statements: bridge underdetermination and the relation boundary

The main declaration `ChemRelation.Result` records what is actually proved in
the candidate space: the natural Slater–Condon ↔ Landau–Zener bridge fixes only
the coupling `V`, while the Landau–Zener prediction also depends on the sweep
slope `α` and on `ℏ`.  Two Landau–Zener models can therefore share the same
Slater–Condon coupling but have different survival probabilities.

This is a `premiseDependency` / `distinguishability` boundary: no equivalence or
implication between the two theories is established.  The zero-coupling boundary
is recorded separately; it is the only point where the candidate bridge gives a
prediction that is forced by both interfaces.
-/

namespace ChemRelation

/-- Main relation declaration.

The structure bundles:
* a concrete Slater–Condon two-determinant data set;
* two Landau–Zener models satisfying the candidate coupling bridge with that
  same data set;
* the fact that their survival probabilities differ;
* the negative statement that no function of the bridged coupling alone can
  determine the Landau–Zener survival probability. -/
structure Result where
  data : SCONDTwoLevel
  model₁ : LZ.LandauZenerModel
  model₂ : LZ.LandauZenerModel
  bridge₁ : Bridge model₁ data
  bridge₂ : Bridge model₂ data
  same_coupling : model₁.V = model₂.V
  distinguishable : model₁.diabaticSurvival ≠ model₂.diabaticSurvival
  no_function_of_coupling :
    ¬ ∃ F : ℝ → ℝ, ∀ (c : ℝ) (M : LZ.LandauZenerModel),
      M.V = c → M.diabaticSurvival = F c

/-- Boundary claim: at zero SCOND coupling the Landau–Zener zero-coupling
theorem forces `P_dia = 1` and `P_ad = 0`. -/
def ZeroCouplingBoundary : Prop :=
  ∀ (R : SCONDTwoLevel) (M : LZ.LandauZenerModel),
    Bridge M R → R.coupling = 0 →
      M.diabaticSurvival = 1 ∧ M.adiabaticSurvival = 0

/-- The main claim is the nonemptiness of the bundled `Result`. -/
def MainClaim : Prop := Nonempty Result

end ChemRelation

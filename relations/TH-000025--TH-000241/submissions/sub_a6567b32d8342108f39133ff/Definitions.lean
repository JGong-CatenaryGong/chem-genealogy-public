import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Einstein detailed balance × Herzberg–Teller dark-state activation: bridge definitions

This module fixes the candidate space of the relation exploration between

* left theory `TH-000025` — the Einstein A/B detailed-balance identity
  `g1 * B12 = g2 * B21` and the card's absorption coefficient
  `(g2 / g1) * B21` (`Einstein.*`), and
* right theory `TH-000241` — the first-order Herzberg–Teller radiative
  activation of a Condon-dark state, with ensemble mean rate
  `⟨k_r⟩ = C ‖b‖² σ²` for a zero-mean nuclear-coordinate environment
  (`HTVIB.*`).

Only two candidate bridges between the two interfaces are definable inside the
declared candidate space:

* `ChemRelation.bridgePremise_templateInstance` — the right theory's ensemble
  identity is an *instance* of the left theory's detailed-balance predicate
  under the explicit substitution
  `g1 := 1`, `g2 := C ‖b‖²`, `B12 := ⟨k_r⟩`, `B21 := σ²`.
  This is a purely algebraic template correspondence: the left-hand `g1`, `g2`
  are dimensionless level degeneracies and the right-hand `C ‖b‖²` is a rate
  prefactor, so **no physical quantity is identified**.
* `ChemRelation.bridgePremise_sharedPrefactor` — the candidate identification
  of the left degeneracy ratio `g2 / g1` with the right rate prefactor
  `C ‖b‖²` for every model and every positive degeneracy pair.  This candidate
  is refuted in `Proofs.lean` and is excluded from the relation.

`ChemRelation.zeroDerivativeModel` is a concrete right model with `b = 0`
(hence `C ‖b‖² = 0`) used for that refutation.
-/

namespace ChemRelation

open MeasureTheory

/-- Concrete right-theory model used to refute the candidate "shared
prefactor" bridge: `C = 1`, `μ₀ = 0`, `b = 0`, hence `C ‖b‖² = 0`. -/
def zeroDerivativeModel : HTVIB.Model ℝ where
  C := 1
  C_pos := by norm_num
  mu0 := 0
  b := 0

/-- **Bridge premise B1 (template instantiation).**  For every Condon-dark
right model `M` (`M.mu0 = 0`) and every zero-mean right environment `Γ`
(`Γ.mean = 0`), the right ensemble identity `⟨k_r⟩ = C ‖b‖² σ²` is exactly the
left detailed-balance predicate `g1 * B12 = g2 * B21` evaluated at
`g1 = 1`, `g2 = C ‖b‖²`, `B12 = ⟨k_r⟩`, `B21 = σ²`.

This is a formal re-lettering of a product identity; it identifies no
physical quantity. -/
def bridgePremise_templateInstance : Prop :=
  ∀ (M : HTVIB.Model ℝ) (Γ : HTVIB.Environment),
    M.mu0 = 0 → Γ.mean = 0 →
      Einstein.detailedBalance 1 (M.C * ‖M.b‖ ^ 2)
        (∫ q, M.radiativeRate q ∂Γ.μ) Γ.variance

/-- **Bridge premise B2 (candidate, excluded).**  The left degeneracy ratio
`g2 / g1` is the same real number as the right rate prefactor `C ‖b‖²`, for
every right model and every positive pair of degeneracies. -/
def bridgePremise_sharedPrefactor : Prop :=
  ∀ (M : HTVIB.Model ℝ) (g1 g2 : ℝ),
    0 < g1 → 0 < g2 → g2 / g1 = M.C * ‖M.b‖ ^ 2

end ChemRelation

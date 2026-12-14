import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# ChemRelation — Einstein detailed balance vs Fano lineshape

Both endpoint theories state a condition on a *product of two channel
weights*: Einstein's detailed balance `g₁ B₁₂ = g₂ B₂₁`, and the Fano
profile's extremal condition, which — as proved from `FANO.profile_eq_max_iff`
— is equivalent to the product balance `q · ε = 1`.

`balance a b c d` is the shared algebraic form. `bridgePremiseProductForm`
records the identification of the two conditions with this form; it is
discharged in `Proofs.lean` for both endpoints.
-/

namespace ChemRelation

/-- The shared two-channel product-balance identity `a * b = c * d`. -/
def balance (a b c d : ℝ) : Prop := a * b = c * d

/-- The Fano extremal condition in product form: `q * ε = 1`. -/
def fanoStationary (q ε : ℝ) : Prop := q * ε = 1

/-- Bridge premise: Einstein's detailed balance is the product balance of the
degeneracy/rate pairs. -/
def bridgePremiseProductForm : Prop :=
  ∀ g1 g2 B12 B21 : ℝ, Einstein.detailedBalance g1 g2 B12 B21 ↔ balance g1 B12 g2 B21

/-- The Einstein balance is invariant under simultaneous rescaling of the
degeneracy and rate pairs; the Fano balance is not. -/
def scalingContrast : Prop :=
  (∀ (lam g1 g2 B12 B21 : ℝ), lam ≠ 0 →
    (balance (lam * g1) (lam * B12) (lam * g2) (lam * B21) ↔ balance g1 B12 g2 B21)) ∧
  (fanoStationary 1 1 ∧ ¬ fanoStationary (2 * 1) (2 * 1))

end ChemRelation

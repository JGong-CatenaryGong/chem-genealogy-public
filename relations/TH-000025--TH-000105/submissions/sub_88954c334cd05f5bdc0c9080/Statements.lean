import Definitions

/-!
# ChemRelation — statements
-/

namespace ChemRelation

/-- The balance identity is equivalent to the ratio identity. -/
def balanceRatioStatement : Prop :=
  ∀ a b c d : ℝ, c ≠ 0 → b ≠ 0 → (balance a b c d ↔ a / c = d / b)

/-- Einstein's detailed balance is an instance of the product balance. -/
def einsteinEmbeddingStatement : Prop :=
  ∀ g1 g2 B12 B21 : ℝ, Einstein.detailedBalance g1 g2 B12 B21 ↔ balance g1 B12 g2 B21

/-- The Fano maximum condition is the product balance `q * ε = 1`. -/
def fanoEmbeddingStatement : Prop :=
  ∀ D q ε : ℝ, 0 < D → q ≠ 0 →
    (FANO.profile D q ε = D ^ 2 * (1 + q ^ 2) ↔ fanoStationary q ε)

/-- Einstein's condition survives simultaneous rescaling (it is homogeneous). -/
def einsteinScaleStatement : Prop :=
  ∀ (lam g1 g2 B12 B21 : ℝ), lam ≠ 0 →
    (balance (lam * g1) (lam * B12) (lam * g2) (lam * B21) ↔ balance g1 B12 g2 B21)

/-- Fano's condition does not survive simultaneous rescaling: an explicit
obstruction. -/
def fanoScaleObstructionStatement : Prop :=
  fanoStationary 1 1 ∧ ¬ fanoStationary (2 * 1) (2 * 1)

/-- Composite relation result. -/
def ResultStatement : Prop :=
  balanceRatioStatement ∧ einsteinEmbeddingStatement ∧ fanoEmbeddingStatement ∧
  einsteinScaleStatement ∧ fanoScaleObstructionStatement

/-- Non-empty concrete witness. -/
def witnessStatement : Prop :=
  Einstein.detailedBalance 2 1 1 2 ∧ fanoStationary 1 1 ∧
  FANO.profile 1 1 1 = 2 ∧ ¬ fanoStationary 4 4

end ChemRelation

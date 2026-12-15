/-
  ChemRelation — formal relation between TH-000039 (Stokes Shift) and
  TH-000105 (Fano Discrete–Continuum Interference Lineshape).

  Shared mathematical schema (mathematical coincidence):
    * Left: the absorption and emission energies, viewed as functions of the
      additive zero–zero offset `e00`, both translate by the same amount when
      `e00` is shifted; their signed difference is the Stokes shift `2λ`.
    * Right: the energy-axis zero and maximum locations of `FANO.lineShape`,
      viewed as functions of the resonance energy `E_r`, likewise translate by
      the same amount when `E_r` is shifted; their signed separation is
      `Γ/2 * (q + 1/q)`.

  The correspondence is purely formal: it identifies the common
  "offset-covariant two-point energy separation" schema, not the physical
  objects (vertical energy gaps versus a dimensionless continuum-normalized
  intensity lineshape).
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

noncomputable section

/-- Convention record for the structural comparison. -/
def relationConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "E_abs, E_em, ΔE_Stokes; E_zero, E_max"
  unit := "one coherent energy unit for energies (left λ, e₀₀ and E_abs/E_em; right E_r, Γ, E); reduced coordinate and Fano profile dimensionless"
  reference := "no numerical conversion; formal structural comparison only"

/-- Left distinguished energy pair as a function of the zero–zero offset `e00`:
    `(E_abs(e00), E_em(e00))`. -/
def leftPair (lam : ℝ) : ℝ → ℝ × ℝ :=
  fun e00 => (StokesShift.absorptionEnergy lam e00,
              StokesShift.emissionEnergy lam e00)

/-- Right maximum location on the physical energy axis as a function of the
    resonance energy `E_r` (for `q ≠ 0`). -/
def rightMaxEnergy (q Γ : ℝ) (E_r : ℝ) : ℝ := E_r + Γ / (2 * q)

/-- Right zero location on the physical energy axis as a function of the
    resonance energy `E_r`. -/
def rightZeroEnergy (q Γ : ℝ) (E_r : ℝ) : ℝ := E_r - q * Γ / 2

/-- Right distinguished energy pair as a function of the resonance energy
    `E_r`: `(E_max(E_r), E_zero(E_r))`. -/
def rightPair (q Γ : ℝ) : ℝ → ℝ × ℝ :=
  fun E_r => (rightMaxEnergy q Γ E_r, rightZeroEnergy q Γ E_r)

/-- Signed separation of an ordered real pair. -/
def pairSeparation (p : ℝ × ℝ) : ℝ := p.1 - p.2

/-- Offset covariance of an ordered real pair family: shifting the offset
    parameter `c` by `d` translates both components by exactly `d`. -/
def OffsetCovariant (P : ℝ → ℝ × ℝ) : Prop :=
  ∀ c d : ℝ, P (c + d) = ((P c).1 + d, (P c).2 + d)

/-- **Bridge premise.** The shared structural schema: both distinguished
    energy pairs are offset-covariant in their respective additive offset
    parameters; the left separation is the Stokes shift; the right pair
    consists of genuine `FANO.lineShape` zero and maximum locations; and the
    right separation is the zero-to-maximum energy separation
    `Γ/2 * (q + 1/q)`.

    This is not a physical identification of the two models. It is an explicit
    alignment hypothesis that is discharged from both accepted interfaces in
    `Proofs.lean` (`ChemRelation.bridgePremise_holds`). -/
def bridgePremise (lam D q Γ : ℝ) : Prop :=
  OffsetCovariant (leftPair lam) ∧
  OffsetCovariant (rightPair q Γ) ∧
  (∀ e00 : ℝ, pairSeparation (leftPair lam e00) = StokesShift.stokesShift lam e00) ∧
  (D ≠ 0 → q ≠ 0 → Γ ≠ 0 →
    (∀ E_r : ℝ, FANO.lineShape D q Γ E_r (rightZeroEnergy q Γ E_r) = 0) ∧
    (∀ E_r : ℝ, FANO.lineShape D q Γ E_r (rightMaxEnergy q Γ E_r) =
      D ^ 2 * (1 + q ^ 2)) ∧
    (∀ E_r : ℝ, pairSeparation (rightPair q Γ E_r) = Γ / 2 * (q + 1 / q)))

/-- Proposition-level statement of the relation: the bridge premise holds, both
    offset-covariant pairs have offset-independent separations, and those
    separations take the concrete values `2λ` (left Stokes shift) and
    `Γ/2 * (q + 1/q)` (right zero-to-maximum energy separation). -/
def ResultStatement (lam D q Γ : ℝ) : Prop :=
  bridgePremise lam D q Γ ∧
  (∀ c d : ℝ, pairSeparation (leftPair lam c) = pairSeparation (leftPair lam d)) ∧
  (∀ c d : ℝ, pairSeparation (rightPair q Γ c) = pairSeparation (rightPair q Γ d)) ∧
  (∀ e00 : ℝ, pairSeparation (leftPair lam e00) = 2 * lam) ∧
  (q ≠ 0 → ∀ E_r : ℝ, pairSeparation (rightPair q Γ E_r) = Γ / 2 * (q + 1 / q))

end

end ChemRelation

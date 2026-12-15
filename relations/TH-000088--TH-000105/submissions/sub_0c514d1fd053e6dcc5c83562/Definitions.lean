import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# Relation definitions: TRK sum rule vs Fano lineshape

Bridge premises and symbol mappings for the candidate-space analysis between
`TH-000088` (Thomas–Reiche–Kuhn oscillator-strength sum rule) and `TH-000105`
(Fano discrete–continuum interference lineshape).
-/

namespace ChemRelation

/-- Two-level witness energies: `E 0 = 0`, `E 1 = 1`. -/
def witnessE : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1

/-- Two-level witness position matrix: diagonal `0`, off-diagonal `2`. -/
def witnessX : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 2

/-- Plain record for a symbol mapping entry used in the relation report. -/
structure SymbolMap where
  leftSymbol : String
  rightSymbol : String
  mapping : String

/-- The only dischargeable symbol map: the Fano reduced-energy coordinate and the
TRK transition-frequency coordinate are both affine coordinates on the energy
axis; no value or theorem is transferred by this map. -/
def energyCoordinateSymbolMap : SymbolMap :=
  { leftSymbol := "TRK.oscillatorStrength / (E k - E n)/ℏ"
    rightSymbol := "FANO.profile / ε = 2(E - E_r)/Γ"
    mapping := "coordinate convention only: reducedEnergy (2*ℏ) E_n E = (E - E_n)/ℏ" }

/-- Bridge premise B1 (coordinate convention): the Fano reduced-energy coordinate
`ε = 2 (E - E_r) / Γ` with `Γ = 2 ℏ` and `E_r = E_n` equals the TRK transition
frequency coordinate `(E - E_n) / ℏ`. -/
def bridgePremise_energyCoordinate (hbar E_n E : ℝ) : Prop :=
  FANO.reducedEnergy (2 * hbar) E_n E = (E - E_n) / hbar

/-- Bridge premise B2 (candidate value identification, excluded): every TRK
oscillator strength of a two-level transition can be matched by some Fano
profile value. -/
def bridgePremise_valueIdentification : Prop :=
  ∀ (me hbarSq : ℝ) (E : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ) (k n : Fin 2),
    ∃ (D q ε : ℝ), TRK.oscillatorStrength me hbarSq E x k n = FANO.profile D q ε

/-- Bridge premise B3 (candidate saturation-value identification, excluded): a
finite-`ε` Fano profile with unit scale and zero asymmetry attains the TRK
saturation value `1`. -/
def bridgePremise_saturationValue : Prop :=
  ∃ ε : ℝ, FANO.profile 1 0 ε = 1

end ChemRelation

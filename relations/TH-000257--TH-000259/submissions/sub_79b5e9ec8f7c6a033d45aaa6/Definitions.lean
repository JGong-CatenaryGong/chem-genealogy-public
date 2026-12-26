import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# Relation bridge vocabulary — TH-000257 (RDM2) ↔ TH-000259 (PDEN2)

This module fixes the decoding dictionary between the two accepted interfaces.

* Right (TH-000259, `PDEN2`) represents an `N = n + 2` electron wavefunction on the
  ordered coordinate-tuple space `Fin (n + 2) → X` with the `N`-fold product measure
  `Measure.pi (fun _ : Fin (n + 2) => μ)`.
* Left (TH-000257, `RDM2`) represents the same wavefunction on the abstract product
  space `(X × X) × Y` with measure `(μ.prod μ).prod ν`, where the first factor carries
  the two distinguished coordinates `r₁, r₂` and `Y` carries the remaining `N - 2`
  electrons.

The decoding `decode n Ψ ((r₁, r₂), z) = Ψ (PDEN2.withPair r₁ r₂ z)` instantiates the
left interface at `Y := Fin n → X`, `ν := tailMeasure μ n` (the `n`-fold product of
`μ`) and `N := n + 2`.  On this decoded model class both artifacts describe the same
2-RDM kernel, the same electron pair density and the same trace-normalization result.

The bridge premises recorded in `report.json` correspond as follows:

* `BR-DECODE`: `decode`, `tailMeasure` (a symbol/measure dictionary, a convention).
* `BR-SHARED-MODEL`: `SharedModel`, the bundled class of right-hand hypotheses
  (measurable, normalized, antisymmetric) on which the comparison is made.
* `BR-NORM-EQ`: `ChemRelation.isNormalized_decode_iff` (proved in `Statements.lean`).
* `BR-ANTI-FRAG`: `ChemRelation.decode_pairExchangeAntisymmetric` (proved).
* `BR-UNITS`: the shared atomic-unit reading (both interfaces record bohr/hartree
  as a `ChemLean.Kernel.QuantityConvention` and assign no numerical values).
-/

namespace ChemRelation

open MeasureTheory

noncomputable section

/-- **BR-DECODE (wavefunction dictionary).**  Decode a right-hand `N = n + 2`
electron wavefunction `Ψ : (Fin (n + 2) → X) → ℂ` into a left-hand product-space
wavefunction on `(X × X) × (Fin n → X)`: the two distinguished coordinates come
first via `PDEN2.withPair` and the remaining `n` coordinates are kept as a tuple. -/
def decode {X : Type*} (n : ℕ) (Ψ : (Fin (n + 2) → X) → ℂ) :
    (X × X) × (Fin n → X) → ℂ :=
  fun p => Ψ (PDEN2.withPair p.1.1 p.1.2 p.2)

/-- **BR-DECODE (measure dictionary).**  The left remaining-coordinate measure `ν`
decoded from the right one-particle measure `μ`: the `n`-fold product measure on
`Fin n → X`, i.e. `Measure.pi (fun _ : Fin n => μ)`. -/
def tailMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ) :
    Measure (Fin n → X) :=
  Measure.pi fun _ : Fin n => μ

/-- **BR-SHARED-MODEL.**  The bundled shared model class of the relation: a
right-hand `N = n + 2` electron wavefunction that is measurable, normalized and
antisymmetric, over a measurable space `X` with a σ-finite one-particle measure
`μ`.  These are exactly the hypotheses of the right-hand main theorem
`PDEN2.pairDensity_integral_eq`; the antisymmetry component is not used by the
trace-normalization theorem but is needed for the Pauli-hole transfer. -/
structure SharedModel (X : Type*) [MeasurableSpace X] where
  μ : Measure X
  sigmaFinite : SigmaFinite μ
  n : ℕ
  Ψ : (Fin (n + 2) → X) → ℂ
  measurable : Measurable Ψ
  normalized : PDEN2.IsNormalized μ Ψ
  antisymmetric : PDEN2.IsAntisymmetric Ψ

/-- The atomic-unit convention shared by both artifacts: both record lengths in
bohr and energies in hartree and neither assigns numerical lengths or energies.
This is a reading convention, not a numerical bridge. -/
def atomicUnitsCompatible : Prop :=
  (RDM2.atomicUnitsConvention.unit = "bohr (length), hartree (energy)") ∧
    (PDEN2.atomicUnits.unit = "bohr⁻⁶ (spin-suppressed pair density)") ∧
    (RDM2.atomicUnitsConvention.reference = "spin-suppressed electronic wavefunction; ħ = m_e = e = 4πε₀ = 1")

end

end ChemRelation
import Proofs.Basic
import Proofs.Real

/-!
# Bundled single-determinant 2-RDM results

`rdm2_main_complex` bundles the complex-orbital statements and
`rdm2_main_real` bundles the real-orbital statements.  `Statements.lean` wraps
these lemmas as the card-level main theorems.
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace RDM2

/-- Bundled complex-orbital statement for a single Slater determinant: the
antisymmetrized-product factorization, exchange antisymmetry, Hermiticity, the
off-diagonal sum form after `i = j` cancellation, the vanishing second-order
cumulant, and nonnegativity of the diagonal pair density. -/
theorem rdm2_main_complex {X : Type*} [MeasurableSpace X] {μ : Measure X} {N : ℕ}
    (O : OccupiedSpinOrbitals μ N) (r1 r2 r1' r2' : X) :
    gamma2 O.orbital r1 r2 r1' r2' =
        gamma1 O.orbital r1' r1 * gamma1 O.orbital r2' r2 -
          gamma1 O.orbital r1' r2 * gamma1 O.orbital r2' r1 ∧
      gamma2 O.orbital r1 r2 r1' r2' = - gamma2 O.orbital r2 r1 r1' r2' ∧
      gamma2 O.orbital r1 r2 r1' r2' =
        conj (gamma2 O.orbital r1' r2' r1 r2) ∧
      (gamma2 O.orbital r1 r2 r1' r2' =
        ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ≠ i),
          gamma2Term O.orbital r1 r2 r1' r2' i j) ∧
      twoCumulant O.orbital r1 r2 r1' r2' = 0 ∧
      0 ≤ pairDensity O.orbital r1 r2 := by
  refine ⟨gamma2_eq_factor O.orbital r1 r2 r1' r2',
    gamma2_antisymm O.orbital r1 r2 r1' r2',
    gamma2_hermitian O.orbital r1 r2 r1' r2',
    gamma2_eq_offdiag_sum O.orbital r1 r2 r1' r2',
    twoCumulant_eq_zero O.orbital r1 r2 r1' r2',
    pairDensity_nonneg O.orbital r1 r2⟩

/-- Bundled real-orbital statement for a single Slater determinant: the
antisymmetrized-product factorization, exchange antisymmetry, Hermiticity, the
diagonal pair density, consistency with the complex formula under
`complexOfReal`, and nonnegativity of the pair density. -/
theorem rdm2_main_real {X : Type*} [MeasurableSpace X] {μ : Measure X} {N : ℕ}
    (O : RealOccupiedSpinOrbitals μ N) (r1 r2 r1' r2' : X) :
    realGamma2 O.orbital r1 r2 r1' r2' =
        realGamma1 O.orbital r1' r1 * realGamma1 O.orbital r2' r2 -
          realGamma1 O.orbital r1' r2 * realGamma1 O.orbital r2' r1 ∧
      realGamma2 O.orbital r1 r2 r1' r2' = - realGamma2 O.orbital r2 r1 r1' r2' ∧
      realGamma2 O.orbital r1 r2 r1' r2' = realGamma2 O.orbital r1' r2' r1 r2 ∧
      realGamma2 O.orbital r1 r2 r1 r2 = realPairDensity O.orbital r1 r2 ∧
      (gamma2 (complexOfReal O.orbital) r1 r2 r1' r2' =
        (realGamma2 O.orbital r1 r2 r1' r2' : ℂ)) ∧
      0 ≤ realPairDensity O.orbital r1 r2 := by
  refine ⟨realGamma2_eq_factor O.orbital r1 r2 r1' r2',
    realGamma2_antisymm O.orbital r1 r2 r1' r2',
    realGamma2_hermitian O.orbital r1 r2 r1' r2',
    realGamma2_diagonal O.orbital r1 r2,
    gamma2_complexOfReal O.orbital r1 r2 r1' r2',
    realPairDensity_nonneg O.orbital r1 r2⟩

end RDM2

import Proofs

/-!
# Card-level statements for TH-000264

`secondOrderReducedDensityMatrix_main` is the complex-orbital main theorem and
`secondOrderReducedDensityMatrix_real_main` is the real-orbital main theorem.
Both are stated for a finite family of orthonormal occupied spin orbitals of a
single Slater determinant.

`secondOrderReducedDensityMatrix_main` 是复轨道主定理，
`secondOrderReducedDensityMatrix_real_main` 是实轨道主定理。二者均针对单 Slater
行列式的有限正交归一占据自旋轨道族。
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace RDM2

/-- Card-level main theorem for complex spin orbitals: the single-determinant
2-RDM is the antisymmetrized product of the 1-RDM (equivalently, its
second-order cumulant vanishes), is exchange-antisymmetric and Hermitian, has
vanishing diagonal `i = j` terms, and has a nonnegative diagonal pair density. -/
theorem secondOrderReducedDensityMatrix_main {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {N : ℕ} (O : OccupiedSpinOrbitals μ N) (r1 r2 r1' r2' : X) :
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
      0 ≤ pairDensity O.orbital r1 r2 :=
  rdm2_main_complex O r1 r2 r1' r2'

/-- Card-level main theorem for real spin orbitals: the real 2-RDM is the
antisymmetrized product of the real 1-RDM, is exchange-antisymmetric and
symmetric under swapping the argument pairs, has diagonal pair density
`ρ(r1)ρ(r2) - γ1(r1,r2)²`, is the real restriction of the complex formula, and
has a nonnegative diagonal pair density. -/
theorem secondOrderReducedDensityMatrix_real_main {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {N : ℕ} (O : RealOccupiedSpinOrbitals μ N) (r1 r2 r1' r2' : X) :
    realGamma2 O.orbital r1 r2 r1' r2' =
        realGamma1 O.orbital r1' r1 * realGamma1 O.orbital r2' r2 -
          realGamma1 O.orbital r1' r2 * realGamma1 O.orbital r2' r1 ∧
      realGamma2 O.orbital r1 r2 r1' r2' = - realGamma2 O.orbital r2 r1 r1' r2' ∧
      realGamma2 O.orbital r1 r2 r1' r2' = realGamma2 O.orbital r1' r2' r1 r2 ∧
      realGamma2 O.orbital r1 r2 r1 r2 = realPairDensity O.orbital r1 r2 ∧
      (gamma2 (complexOfReal O.orbital) r1 r2 r1' r2' =
        (realGamma2 O.orbital r1 r2 r1' r2' : ℂ)) ∧
      0 ≤ realPairDensity O.orbital r1 r2 :=
  rdm2_main_real O r1 r2 r1' r2'

end RDM2

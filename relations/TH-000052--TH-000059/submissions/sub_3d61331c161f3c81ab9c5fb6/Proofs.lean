/-
  Relation artifact — proved bridge lemmas.

  Main technical content:

  * `integral_lcao_overlap`: the right theory's declared integral of
    `φ*_i φ_j` equals the Gram matrix `c_i† S c_j` of the LCAO coefficients.
  * `orthonormal_iff_integral_delta`: hence bridge B1 (`c_i† S c_j = δ_ij`)
    and the left-shaped premise B2 (`∫ φ*_i φ_j = δ_ij`) are equivalent.
  * `orthonormal_implies_normalized`: B1 implies the right theory's premise
    `CSDM.OrbitalsNormalized` (premise transport G1 → A5).
  * `densityFunction_eq_closedShell_sum`: the right theory's density function
    with `P = 2∑_i c*_{μ i} c_{ν i}` equals `2∑_i |φ_i|²`, i.e. the
    closed-shell one-body density expression of the doubly occupied LCAO
    orbitals.
  * `integral_density_eq_two_mul_occ`: composing B1 with the right theory's
    main theorem `CSDM.closed_shell_trace_identity`.
-/
import Definitions
import Mathlib.Algebra.Star.BigOperators

namespace ChemRelation

open scoped BigOperators

/-- Pointwise expansion of `star (φ_i r)`. -/
lemma star_lcaoOrbital {R : Type} {n m : ℕ} (χ : Fin n → R → ℂ)
    (C : Fin n → Fin m → ℂ) (i : Fin m) (r : R) :
    star (lcaoOrbital χ C i r) = ∑ μ : Fin n, star (C μ i) * star (χ μ r) := by
  rw [lcaoOrbital, star_sum]
  apply Finset.sum_congr rfl
  intro μ _
  rw [star_mul, mul_comm]

/-- **Bridge lemma.**  The right theory's declared integral of `φ*_i φ_j` is
the LCAO Gram matrix `c_i† S c_j`.  Only the right theory's own convention
fields (`overlap_pairing`, linearity of the `LinearMap` `integral`) are used;
the LCAO expansion B3 is definitional. -/
lemma integral_lcao_overlap {R : Type} {n m : ℕ} (χ : Fin n → R → ℂ)
    (C : Fin n → Fin m → ℂ) (S : Fin n → Fin n → ℂ)
    (hconv : CSDM.DensityConventions χ S) (i j : Fin m) :
    hconv.integral (fun r => star (lcaoOrbital χ C i r) * lcaoOrbital χ C j r) =
      orbitalGram C S i j := by
  classical
  have hfun : (fun r => star (lcaoOrbital χ C i r) * lcaoOrbital χ C j r) =
      ∑ μ : Fin n, ∑ ν : Fin n,
        (star (C μ i) * C ν j) • (fun s => star (χ μ s) * χ ν s) := by
    funext r
    rw [star_lcaoOrbital]
    have hφj : lcaoOrbital χ C j r = ∑ ν : Fin n, C ν j * χ ν r := rfl
    rw [hφj, Finset.sum_mul_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro μ _
    apply Finset.sum_congr rfl
    intro ν _
    ring
  rw [hfun, map_sum]
  simp only [orbitalGram]
  apply Finset.sum_congr rfl
  intro μ _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro ν _
  rw [map_smul, hconv.overlap_pairing]
  simp only [smul_eq_mul]
  ring

/-- **Bridge lemma.**  The left-shaped orthonormality premise B2 (`∫ φ*_i φ_j
= δ_ij`, using the right theory's integral) is equivalent to the Gram form B1
(`c_i† S c_j = δ_ij`). -/
theorem orthonormal_iff_integral_delta {R : Type} {n m : ℕ}
    (χ : Fin n → R → ℂ) (C : Fin n → Fin m → ℂ) (S : Fin n → Fin n → ℂ)
    (hconv : CSDM.DensityConventions χ S) :
    OrbitalsOrthonormal C S ↔ IntegralOverlapDelta χ C S hconv := by
  constructor
  · intro h i j
    rw [integral_lcao_overlap χ C S hconv i j]
    exact h i j
  · intro h i j
    rw [← integral_lcao_overlap χ C S hconv i j]
    exact h i j

/-- **Premise transport (left gap G1 → right premise A5).**  Orthonormality of
the occupied LCAO orbitals implies the right theory's normalisation premise
`CSDM.OrbitalsNormalized`. -/
theorem orthonormal_implies_normalized {n m : ℕ} (C : Fin n → Fin m → ℂ)
    (S : Fin n → Fin n → ℂ) (h : OrbitalsOrthonormal C S) :
    CSDM.OrbitalsNormalized C S := by
  intro i
  have hii := h i i
  simpa [orbitalGram, CSDM.OrbitalsNormalized] using hii

/-- **Bridge lemma.**  The right theory's density function built from
`P = 2∑_i c*_{μ i} c_{ν i}` equals `2∑_i |φ_i|²`: the closed-shell one-body
density expression for the doubly occupied LCAO orbitals. -/
theorem densityFunction_eq_closedShell_sum {R : Type} {n m : ℕ}
    (χ : Fin n → R → ℂ) (C : Fin n → Fin m → ℂ) (r : R) :
    CSDM.densityFunction χ (CSDM.densityMatrix C) r =
      2 * ∑ i : Fin m, star (lcaoOrbital χ C i r) * lcaoOrbital χ C i r := by
  classical
  -- Unfold the right theory's density function into the shape matched by its
  -- own reordering lemma `CSDM.sum_densityMatrix_mul`.
  have hL : CSDM.densityFunction χ (CSDM.densityMatrix C) r =
      ∑ μ : Fin n, ∑ ν : Fin n,
        CSDM.densityMatrix C μ ν * (star (χ μ r) * χ ν r) := by
    simp only [CSDM.densityFunction]
    apply Finset.sum_congr rfl
    intro μ _
    apply Finset.sum_congr rfl
    intro ν _
    ring
  -- The right theory's reordering lemma, instantiated on the rank-one test
  -- matrix `A μ ν = χ*_μ(r) χ_ν(r)`.
  have hmain := CSDM.sum_densityMatrix_mul C (fun μ ν => star (χ μ r) * χ ν r)
  -- Per-orbital collapse to the closed-shell diagonal `|φ_i|²`.
  have hA : ∀ i : Fin m,
      (∑ μ : Fin n, ∑ ν : Fin n,
          star (C μ i) * (star (χ μ r) * χ ν r) * C ν i) =
        star (lcaoOrbital χ C i r) * lcaoOrbital χ C i r := by
    intro i
    have hprod :
        (∑ μ : Fin n, star (C μ i) * star (χ μ r)) *
            (∑ ν : Fin n, C ν i * χ ν r) =
          ∑ μ : Fin n, ∑ ν : Fin n,
            star (C μ i) * (star (χ μ r) * χ ν r) * C ν i := by
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro μ _
      apply Finset.sum_congr rfl
      intro ν _
      ring
    rw [star_lcaoOrbital, lcaoOrbital]
    exact hprod.symm
  rw [hL, hmain]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact hA i

/-- **Composition with the right theory's main theorem.**  Under bridge B1 and
the right theory's conventions, the integrated closed-shell density equals the
card's trace and equals `2m`, i.e. the electron count `N = 2m`. -/
theorem integral_density_eq_two_mul_occ {R : Type} {n m : ℕ}
    (χ : Fin n → R → ℂ) (C : Fin n → Fin m → ℂ) (S : Fin n → Fin n → ℂ)
    (hconv : CSDM.DensityConventions χ S) (h : OrbitalsOrthonormal C S) :
    hconv.integral (CSDM.densityFunction χ (CSDM.densityMatrix C)) =
        (∑ μ : Fin n, ∑ ν : Fin n, CSDM.densityMatrix C μ ν * S ν μ) ∧
      (∑ μ : Fin n, ∑ ν : Fin n, CSDM.densityMatrix C μ ν * S ν μ) = (2 * m : ℂ) :=
  CSDM.closed_shell_trace_identity χ C S hconv
    (orthonormal_implies_normalized C S h)

end ChemRelation

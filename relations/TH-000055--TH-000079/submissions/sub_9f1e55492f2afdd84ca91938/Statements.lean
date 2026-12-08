/-
  ChemRelation — statements.

  Primary declaration: `ChemRelation.Result`.

  Relation under study: TH-000055 (Hückel Molecular-Orbital Theory, namespace `HMO`) versus
  TH-000079 (Hückel Chain and Ring Spectra, namespace `HMOSPEC`).

  The relation is a **result equivalence**: the left card characterises the π orbital
  energies of the three-carbon chain as the roots of the secular determinant
  `det(H_ij - E δ_ij) = 0` and supplies three explicit normalized LCAO vectors, while the
  right card supplies the closed-form open-chain spectrum
  `E_j = α + 2β cos[jπ/(N+1)]` with `c_rj = √(2/(N+1)) sin[rjπ/(N+1)]` for arbitrary `N`.
  For the same quantity — the π orbital energies and LCAO coefficients of the three-carbon
  chain — both sides give the same result, and the left card's instance is exactly the
  right card's `N = 3` specialization (and its ethylene reference is the `N = 2` one).
-/
import Proofs

set_option maxHeartbeats 0

noncomputable section

namespace ChemRelation

open Matrix

/-! ### Primary declaration -/

/-- **Primary declaration of the relation.**

`ChemRelation.Result` states, in one conjunction, that for arbitrary Hückel parameters `P`:

1. **(R1) result equivalence on the three-carbon-chain π spectrum.** An energy `E` is a root
   of the left card's secular determinant `HMO.SecularEquation (HMO.chain3 P)` if and only if
   it is one of the values of the right card's open-chain energy formula
   `HMOSPEC.chainEnergy P.alpha P.beta` at `N = 3`.
2. **(R2) the energy ladders agree mode by mode.** The left card's `HMO.orbitalEnergies P` is
   literally the right card's mode-energy function at `N = 3`.
3. **(R3) the LCAO coefficients agree mode by mode** (discharge of bridge premise B2).
4. **(R4) the two operator descriptions coincide** (discharge of bridge premise B1): the left
   card's Hückel matrix and the right card's nearest-neighbor open-chain action are the same
   linear map on `Fin 3 → ℝ`.
5. **(R5) the same result equivalence at `N = 2`**, the left card's ethylene reference.
6. **(R6)** the right card's general eigenvector theorem holds for the left card's matrix and
   vectors.
7. **(R7)** the right card's general completeness theorem holds for the left card's three
   explicit vectors.
8. **(R8)** the left card's allyl total π energy is reproduced by the right card's formula.
9. **(R9)** under the bonding sign convention `β < 0`, the left card's minimal-root theorem is
   the minimality of the right card's first open-chain mode.

No hypothesis beyond `P : HMO.HückelParameters` is needed; the sign convention appears only
inside clause R9, where the left card itself requires it. -/
theorem Result (P : HMO.HückelParameters) :
    (∀ E, HMO.SecularEquation (HMO.chain3 P) E ↔
        ∃ j : Fin 3, HMOSPEC.chainEnergy P.alpha P.beta j = E) ∧
    HMO.orbitalEnergies P = HMOSPEC.chainEnergy P.alpha P.beta ∧
    HMO.moCoefficients = HMOSPEC.chainCoeff (N := 3) ∧
    (∀ v : Fin 3 → ℝ, HMO.chain3 P *ᵥ v = HMOSPEC.chainH P.alpha P.beta v) ∧
    (∀ E, HMO.SecularEquation (HMO.ethylene P) E ↔
        ∃ j : Fin 2, HMOSPEC.chainEnergy P.alpha P.beta j = E) ∧
    (∀ k : Fin 3, HMO.chain3 P *ᵥ HMO.moCoefficients k =
        HMOSPEC.chainEnergy P.alpha P.beta k • HMO.moCoefficients k) ∧
    Submodule.span ℝ (Set.range (fun k : Fin 3 => HMO.moCoefficients k)) = ⊤ ∧
    HMO.totalPiEnergy (HMOSPEC.chainEnergy P.alpha P.beta) HMO.occupationAllyl
      = 3 * P.alpha + 2 * Real.sqrt 2 * P.beta ∧
    (P.beta < 0 → ∀ E, HMO.SecularEquation (HMO.chain3 P) E →
        HMOSPEC.chainEnergy P.alpha P.beta (N := 3) 0 ≤ E) :=
  ⟨secular_root_iff_chainEnergy P, orbitalEnergies_eq_chainEnergy P,
   moCoefficients_eq_chainCoeff, chain3_mulVec_eq_chainH P,
   ethylene_root_iff_chainEnergy P, left_chain3_mulVec_eigenvectors P,
   left_vectors_span, allyl_totalPiEnergy_via_chainEnergy P, by
    intro hβ E hE
    have h := HMO.chain3_ground_le_all_roots P hβ E hE
    rw [chainEnergy_fin3_0]
    simpa [HMO.Eplus] using h⟩
/-! ### Compatibility boundary: the correspondence is sign-sensitive only for the ordering
statements -/

/-- **Exclusion point for the sign convention.** The left card's theorem that `E₊` is the
minimal root of the secular equation needs `β < 0`. For `β > 0` the same root `E₊` is the
*maximal* one, so the hypothesis of `HMO.chain3_ground_le_all_roots` cannot be dropped. The
result equivalence R1-R8 itself is unaffected: it holds for every real `β`. -/
theorem boundary_beta_pos_maximal_root (P : HMO.HückelParameters) (hβ : 0 < P.beta) (E : ℝ)
    (hE : HMO.SecularEquation (HMO.chain3 P) E) : E ≤ HMO.Eplus P := by
  rw [HMO.chain3_SecularEquation_iff] at hE
  have h2 : 0 < Real.sqrt 2 * P.beta := mul_pos (Real.sqrt_pos.2 (by norm_num)) hβ
  rcases hE with hE | hE | hE <;> subst hE
  · exact le_rfl
  · simp only [HMO.Eplus]; linarith
  · simp only [HMO.Eplus]; linarith

/-! ### Compatibility boundary: the right card's ring branch is not covered -/

/-- The right card's ring mode `k = 0` at `N = 3` has energy `α + 2β`, which is **not** a root
of the left card's three-carbon-chain secular equation whenever `β ≠ 0`. The correspondence
proved above is therefore a correspondence with the right card's *open-chain* branch only;
the left artifact formalizes no ring skeleton. -/
theorem boundary_ring_energy_not_chain_root (P : HMO.HückelParameters) (hβ : P.beta ≠ 0) :
    ¬ HMO.SecularEquation (HMO.chain3 P) (P.alpha + 2 * P.beta) := by
  rw [HMO.chain3_SecularEquation_iff]
  have h1 : 0 < 2 - Real.sqrt 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    nlinarith
  have h2 : 0 < 2 + Real.sqrt 2 := by
    linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]
  rintro (h | h | h)
  · have hx : P.beta * (2 - Real.sqrt 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hx with hb | hc
    · exact hβ hb
    · linarith
  · have hx : P.beta * 2 = 0 := by linear_combination h
    rcases mul_eq_zero.mp hx with hb | hc
    · exact hβ hb
    · norm_num at hc
  · have hx : P.beta * (2 + Real.sqrt 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hx with hb | hc
    · exact hβ hb
    · linarith

/-- The same exclusion, phrased with the right card's own ring energy function. -/
theorem boundary_ring_mode_not_chain_root (P : HMO.HückelParameters) (hβ : P.beta ≠ 0) :
    ¬ HMO.SecularEquation (HMO.chain3 P) (rightRing3Energy P 0) := by
  rw [ring3_zero_energy]
  exact boundary_ring_energy_not_chain_root P hβ

/-! ### Concrete non-empty witnesses -/

/-- The witness parameters satisfy the bonding sign convention. -/
theorem witnessParams_beta_neg : witnessParams.beta < 0 := by norm_num [witnessParams]

/-- The right card's open-chain formula at `N = 3` for the witness parameters `α = 0`,
`β = -1` gives `-√2`, `0` and `√2`, which are exactly the roots of the left card's secular
equation. -/
theorem witness_chain_spectrum :
    HMOSPEC.chainEnergy witnessParams.alpha witnessParams.beta (N := 3) 0 = -(Real.sqrt 2) ∧
    HMOSPEC.chainEnergy witnessParams.alpha witnessParams.beta (N := 3) 1 = 0 ∧
    HMOSPEC.chainEnergy witnessParams.alpha witnessParams.beta (N := 3) 2 = Real.sqrt 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [chainEnergy_fin3_0]; simp [witnessParams]
  · rw [chainEnergy_fin3_1]; simp [witnessParams]
  · rw [chainEnergy_fin3_2]; simp [witnessParams]

/-- For the witness parameters a root and a non-root coexist, so the root characterization is
not the trivial statement that every real number is a root. -/
theorem witness_root_and_nonroot :
    HMO.SecularEquation (HMO.chain3 witnessParams) (Real.sqrt 2) ∧
    ¬ HMO.SecularEquation (HMO.chain3 witnessParams) 1 := by
  refine ⟨?_, ?_⟩
  · rw [HMO.chain3_SecularEquation_iff]
    right; right
    simp [witnessParams]
  · rw [HMO.chain3_SecularEquation_iff]
    rintro (h | h | h) <;> simp [witnessParams] at h <;>
      linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2), Real.one_lt_sqrt_two]

/-- The relation of `ChemRelation.Result`, instantiated at the witness parameters. -/
theorem witness_relation_instance :
    ∀ E, HMO.SecularEquation (HMO.chain3 witnessParams) E ↔
      ∃ j : Fin 3, HMOSPEC.chainEnergy witnessParams.alpha witnessParams.beta j = E :=
  secular_root_iff_chainEnergy witnessParams

/-- The ring exclusion, instantiated at the witness parameters: the right card's lowest ring
mode at `N = 3` has energy `-2`, which is not a root of the left card's chain secular
equation. -/
theorem witness_ring_excluded :
    rightRing3Energy witnessParams 0 = -2 ∧
    ¬ HMO.SecularEquation (HMO.chain3 witnessParams) (-2) := by
  refine ⟨?_, ?_⟩
  · rw [ring3_zero_energy]; simp [witnessParams]
  · simpa [witnessParams] using
      boundary_ring_energy_not_chain_root witnessParams (by norm_num [witnessParams])

end ChemRelation

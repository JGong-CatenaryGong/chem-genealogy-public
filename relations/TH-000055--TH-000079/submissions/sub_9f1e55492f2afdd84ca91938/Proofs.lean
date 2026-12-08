/-
  ChemRelation — supporting lemmas for the relation between TH-000055 (`HMO`) and
  TH-000079 (`HMOSPEC`).

  Every proof below is complete: no proof placeholder, no custom foundational declaration
  and no compiler-trusting evaluation is used; only the standard Lean axioms occur.
-/
import Definitions

set_option maxHeartbeats 0

noncomputable section

namespace ChemRelation

open Matrix

/-! ### 1. The right card's open-chain mode angles and energies at `N = 3` and `N = 2` -/

lemma chainAngle_fin3_0 : HMOSPEC.chainAngle (N := 3) 0 = Real.pi / 4 := by
  unfold HMOSPEC.chainAngle; norm_num

lemma chainAngle_fin3_1 : HMOSPEC.chainAngle (N := 3) 1 = Real.pi / 2 := by
  unfold HMOSPEC.chainAngle; norm_num; ring

lemma chainAngle_fin3_2 : HMOSPEC.chainAngle (N := 3) 2 = 3 * Real.pi / 4 := by
  unfold HMOSPEC.chainAngle; norm_num

/-- The right card's open-chain energy of the lowest mode at `N = 3` is the left card's
`E₊ = α + √2 β`. -/
lemma chainEnergy_fin3_0 (α β : ℝ) :
    HMOSPEC.chainEnergy α β (N := 3) 0 = α + Real.sqrt 2 * β := by
  unfold HMOSPEC.chainEnergy
  rw [chainAngle_fin3_0, Real.cos_pi_div_four]; ring

/-- The right card's open-chain energy of the middle mode at `N = 3` is the left card's
`E₀ = α`. -/
lemma chainEnergy_fin3_1 (α β : ℝ) :
    HMOSPEC.chainEnergy α β (N := 3) 1 = α := by
  unfold HMOSPEC.chainEnergy
  rw [chainAngle_fin3_1, Real.cos_pi_div_two]; ring

/-- The right card's open-chain energy of the highest mode at `N = 3` is the left card's
`E₋ = α - √2 β`. -/
lemma chainEnergy_fin3_2 (α β : ℝ) :
    HMOSPEC.chainEnergy α β (N := 3) 2 = α - Real.sqrt 2 * β := by
  unfold HMOSPEC.chainEnergy
  rw [chainAngle_fin3_2, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_four]; ring

lemma chainAngle_fin2_0 : HMOSPEC.chainAngle (N := 2) 0 = Real.pi / 3 := by
  unfold HMOSPEC.chainAngle; norm_num

lemma chainAngle_fin2_1 : HMOSPEC.chainAngle (N := 2) 1 = 2 * Real.pi / 3 := by
  unfold HMOSPEC.chainAngle; norm_num

/-- At `N = 2` the right card's open-chain energies are the left card's ethylene energies
`α + β` and `α - β`. -/
lemma chainEnergy_fin2_0 (α β : ℝ) : HMOSPEC.chainEnergy α β (N := 2) 0 = α + β := by
  unfold HMOSPEC.chainEnergy
  rw [chainAngle_fin2_0, Real.cos_pi_div_three]; ring

lemma chainEnergy_fin2_1 (α β : ℝ) : HMOSPEC.chainEnergy α β (N := 2) 1 = α - β := by
  unfold HMOSPEC.chainEnergy
  rw [chainAngle_fin2_1, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]; ring

/-! ### 2. Trigonometric values and normalization helpers -/

lemma sin_three_pi_div_four : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_four]

lemma sin_three_pi_div_two : Real.sin (3 * Real.pi / 2) = -1 := by
  rw [show 3 * Real.pi / 2 = 2 * Real.pi - Real.pi / 2 by ring, Real.sin_two_pi_sub,
    Real.sin_pi_div_two]

lemma sin_nine_pi_div_four : Real.sin (9 * Real.pi / 4) = Real.sqrt 2 / 2 := by
  rw [show 9 * Real.pi / 4 = Real.pi / 4 + 2 * Real.pi by ring, Real.sin_add_two_pi,
    Real.sin_pi_div_four]

lemma inv_sqrt2_mul_sqrt2_div2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2 / 2) = 1 / 2 := by
  field_simp

lemma inv_sqrt2_mul_neg_one : (Real.sqrt 2)⁻¹ * (-1) = -(Real.sqrt 2)⁻¹ := by ring

/-- The right card's open-chain coefficient at `N = 3`, with the normalization constant and
the angle written out. -/
lemma chainCoeff_fin3_eq (k i : Fin 3) :
    HMOSPEC.chainCoeff (N := 3) k i =
      (1 / Real.sqrt 2) *
        Real.sin (((i.val : ℝ) + 1) * ((k.val : ℝ) + 1) * Real.pi / 4) := by
  unfold HMOSPEC.chainCoeff HMOSPEC.chainAngle
  push_cast
  have h4 : (3 : ℝ) + 1 = 4 := by norm_num
  have hs : Real.sqrt (2 / 4) = 1 / Real.sqrt 2 := by
    rw [show (2 : ℝ) / 4 = (2 : ℝ)⁻¹ by norm_num, Real.sqrt_inv, one_div]
  rw [h4, hs]
  congr 1
  ring
/-! ### 3. Bridge premise B2: the left card's LCAO vectors are the right card's open-chain
modes at `N = 3` -/

/-- The left card's `ψ₊` is the right card's open-chain mode `j = 1` at `N = 3`. -/
theorem psiPlus_eq_chainCoeff : HMO.psiPlus = HMOSPEC.chainCoeff (N := 3) 0 := by
  funext i
  rw [chainCoeff_fin3_eq]
  fin_cases i
  · simp [HMO.psiPlus, Real.sin_pi_div_four, inv_sqrt2_mul_sqrt2_div2]
  · simp [HMO.psiPlus]; norm_num
    rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  · simp [HMO.psiPlus]; norm_num
    rw [show 3 * Real.pi / 4 = 3 * Real.pi / 4 by ring, sin_three_pi_div_four,
      inv_sqrt2_mul_sqrt2_div2]

/-- The left card's `ψ₀` is the right card's open-chain mode `j = 2` at `N = 3`. -/
theorem psiZero_eq_chainCoeff : HMO.psiZero = HMOSPEC.chainCoeff (N := 3) 1 := by
  funext i
  rw [chainCoeff_fin3_eq]
  fin_cases i
  · simp [HMO.psiZero]; norm_num
    rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  · simp [HMO.psiZero]; norm_num
  · simp [HMO.psiZero]; norm_num
    rw [show 6 * Real.pi / 4 = 3 * Real.pi / 2 by ring, sin_three_pi_div_two]
    exact inv_sqrt2_mul_neg_one.symm

/-- The left card's `ψ₋` is the right card's open-chain mode `j = 3` at `N = 3`. -/
theorem psiMinus_eq_chainCoeff : HMO.psiMinus = HMOSPEC.chainCoeff (N := 3) 2 := by
  funext i
  rw [chainCoeff_fin3_eq]
  fin_cases i
  · simp [HMO.psiMinus]; norm_num
    rw [show 3 * Real.pi / 4 = 3 * Real.pi / 4 by ring, sin_three_pi_div_four,
      inv_sqrt2_mul_sqrt2_div2]
  · simp [HMO.psiMinus]; norm_num
    rw [show 6 * Real.pi / 4 = 3 * Real.pi / 2 by ring, sin_three_pi_div_two]
    exact inv_sqrt2_mul_neg_one.symm
  · simp [HMO.psiMinus]; norm_num
    rw [show 9 * Real.pi / 4 = 9 * Real.pi / 4 by ring, sin_nine_pi_div_four,
      inv_sqrt2_mul_sqrt2_div2]

/-- **Discharge of bridge premise B2.** The left card's MO coefficient matrix is the right
card's open-chain coefficient family at `N = 3`. -/
theorem moCoefficients_eq_chainCoeff : bridgeIndexAlignment := by
  funext k i
  fin_cases k
  · simp only [HMO.moCoefficients, Fin.isValue]
    exact congrFun psiPlus_eq_chainCoeff i
  · simp only [HMO.moCoefficients, Fin.isValue]
    exact congrFun psiZero_eq_chainCoeff i
  · simp only [HMO.moCoefficients, Fin.isValue]
    exact congrFun psiMinus_eq_chainCoeff i

/-! ### 4. The energy ladders agree mode by mode -/

/-- The left card's orbital energy ladder `HMO.orbitalEnergies` is the right card's
open-chain mode energy function at `N = 3`. -/
theorem orbitalEnergies_eq_chainEnergy (P : HMO.HückelParameters) :
    HMO.orbitalEnergies P = leftEnergiesAsRightEnergies P := by
  funext i
  fin_cases i
  · simp [HMO.orbitalEnergies, leftEnergiesAsRightEnergies]
    rw [chainEnergy_fin3_0, HMO.Eplus]
  · simp [HMO.orbitalEnergies, leftEnergiesAsRightEnergies]
    rw [chainEnergy_fin3_1, HMO.Ezero]
  · simp [HMO.orbitalEnergies, leftEnergiesAsRightEnergies]
    rw [chainEnergy_fin3_2, HMO.Eminus]

/-! ### 5. Bridge premise B1: the two operator descriptions coincide -/

/-- **Discharge of bridge premise B1.** The left card's Hückel matrix `HMO.chain3 P` and the
right card's nearest-neighbor open-chain action `HMOSPEC.chainH` are the same linear map on
the three-site space `Fin 3 → ℝ`. -/
theorem chain3_mulVec_eq_chainH (P : HMO.HückelParameters) : bridgeOpenChainSkeleton P := by
  intro v
  funext r
  fin_cases r <;>
    simp [HMOSPEC.chainH, HMO.chain3, HMO.hückelMatrix, HMO.chain3Adjacency,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- **Discharge of bridge premise B3.** The right card's parameters are instantiated with the
left artifact's Coulomb and resonance integrals. -/
theorem bridgeSharedParameters_self (P : HMO.HückelParameters) :
    bridgeSharedParameters P P.alpha P.beta := ⟨rfl, rfl⟩
/-! ### 6. Result equivalence on the secular spectrum -/

/-- The roots of the left card's secular determinant for the three-carbon chain are exactly
the values taken by the right card's open-chain energy formula at `N = 3`. -/
theorem secular_root_iff_chainEnergy (P : HMO.HückelParameters) (E : ℝ) :
    HMO.SecularEquation (HMO.chain3 P) E ↔
      ∃ j : Fin 3, HMOSPEC.chainEnergy P.alpha P.beta j = E := by
  rw [HMO.chain3_SecularEquation_iff]
  constructor
  · rintro (h | h | h)
    · exact ⟨0, by rw [chainEnergy_fin3_0, h]⟩
    · exact ⟨1, by rw [chainEnergy_fin3_1, h]⟩
    · exact ⟨2, by rw [chainEnergy_fin3_2, h]⟩
  · rintro ⟨j, hj⟩
    fin_cases j
    · change HMOSPEC.chainEnergy P.alpha P.beta 0 = E at hj
      rw [chainEnergy_fin3_0] at hj; left; exact hj.symm
    · change HMOSPEC.chainEnergy P.alpha P.beta 1 = E at hj
      rw [chainEnergy_fin3_1] at hj; right; left; exact hj.symm
    · change HMOSPEC.chainEnergy P.alpha P.beta 2 = E at hj
      rw [chainEnergy_fin3_2] at hj; right; right; exact hj.symm

/-- The same result equivalence at `N = 2`: the roots of the left card's ethylene secular
determinant are exactly the right card's open-chain energies at `N = 2`. -/
theorem ethylene_root_iff_chainEnergy (P : HMO.HückelParameters) (E : ℝ) :
    HMO.SecularEquation (HMO.ethylene P) E ↔
      ∃ j : Fin 2, HMOSPEC.chainEnergy P.alpha P.beta j = E := by
  rw [HMO.ethylene_SecularEquation_iff]
  constructor
  · rintro (h | h)
    · exact ⟨0, by rw [chainEnergy_fin2_0, h]⟩
    · exact ⟨1, by rw [chainEnergy_fin2_1, h]⟩
  · rintro ⟨j, hj⟩
    fin_cases j
    · change HMOSPEC.chainEnergy P.alpha P.beta 0 = E at hj
      rw [chainEnergy_fin2_0] at hj; left; exact hj.symm
    · change HMOSPEC.chainEnergy P.alpha P.beta 1 = E at hj
      rw [chainEnergy_fin2_1] at hj; right; exact hj.symm

/-! ### 7. Cross-theory transfers: the right card's general theorems applied to the left
card's three explicit vectors -/

/-- The right card's general eigenvector theorem, transferred to the left card's Hückel
matrix: each of the left card's three LCAO vectors is an eigenvector of `HMO.chain3 P` with
the right card's mode energy. -/
theorem left_chain3_mulVec_eigenvectors (P : HMO.HückelParameters) (k : Fin 3) :
    HMO.chain3 P *ᵥ HMO.moCoefficients k =
      HMOSPEC.chainEnergy P.alpha P.beta k • HMO.moCoefficients k := by
  rw [chain3_mulVec_eq_chainH P (HMO.moCoefficients k)]
  funext r
  rw [moCoefficients_eq_chainCoeff]
  exact HMOSPEC.chain_eigen P.alpha P.beta k r

/-- The right card's general normalization theorem, transferred to the left card's vectors. -/
theorem left_vectors_normalized (k : Fin 3) :
    ∑ r, HMO.moCoefficients k r ^ 2 = 1 := by
  rw [moCoefficients_eq_chainCoeff]
  exact HMOSPEC.chain_normalized k

/-- The right card's general completeness theorem, transferred to the left card's three
explicit LCAO vectors: they span the three-site space. -/
theorem left_vectors_span :
    Submodule.span ℝ (Set.range (fun k : Fin 3 => HMO.moCoefficients k)) = ⊤ := by
  have h : (fun k : Fin 3 => HMO.moCoefficients k) = HMOSPEC.chainCoeff (N := 3) := by
    funext k
    exact congrFun moCoefficients_eq_chainCoeff k
  rw [h]
  exact HMOSPEC.chain_spans 3

/-- The right card's main theorem `HMOSPEC.huckel_spectra` instantiated at `n = 2`, that is
at the three-site open chain `N = n + 1 = 3`. The statement is kept in the right card's own
parametrization `Fin (n + 1)`. -/
theorem huckel_spectra_chain3 (P : HMO.HückelParameters) :
    ∀ k : Fin (2 + 1), (HMOSPEC.chainOperator P.alpha P.beta (2 + 1)).HasEigenvector
      (HMOSPEC.chainEnergy P.alpha P.beta k) (HMOSPEC.chainCoeff k) ∧
      ∑ r, (HMOSPEC.chainCoeff k r) ^ 2 = 1 :=
  (HMOSPEC.huckel_spectra 2 0 P.alpha P.beta).1

/-- The right card's general eigenvector theorem, read on the left card's coefficient matrix:
each row of `HMO.moCoefficients` is an eigenvector of the right card's open-chain operator
at `N = 3`. -/
theorem left_chain3_hasEigenvectors (P : HMO.HückelParameters) :
    ∀ k : Fin 3, (HMOSPEC.chainOperator P.alpha P.beta 3).HasEigenvector
      (HMOSPEC.chainEnergy P.alpha P.beta k) (HMO.moCoefficients k) := by
  intro k
  rw [moCoefficients_eq_chainCoeff]
  exact HMOSPEC.chain_hasEigenvector P.alpha P.beta k

/-- The left card's allyl total π energy, recomputed from the right card's mode energies. -/
theorem allyl_totalPiEnergy_via_chainEnergy (P : HMO.HückelParameters) :
    HMO.totalPiEnergy (leftEnergiesAsRightEnergies P) HMO.occupationAllyl
      = 3 * P.alpha + 2 * Real.sqrt 2 * P.beta := by
  rw [← orbitalEnergies_eq_chainEnergy P]
  exact HMO.allyl_totalPiEnergy P

/-! ### 8. The right card's ring branch at `N = 3` -/

/-- The lowest ring mode of the right card at `N = 3` has energy `α + 2β`. -/
theorem ring3_zero_energy (P : HMO.HückelParameters) :
    rightRing3Energy P 0 = P.alpha + 2 * P.beta := by
  simp [rightRing3Energy, HMOSPEC.ringEnergy]

end ChemRelation

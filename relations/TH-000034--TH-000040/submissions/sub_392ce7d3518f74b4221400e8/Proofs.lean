import Statements

/-!
# Proofs: conditional composition on the symmetric two-parabola locus

All cross-theory steps are conditional on the explicit bridge
`ChemRelation.SymmetricBridge`.  The arithmetic core is that on the symmetric
locus the right crossing energy `E_r(q‡) = k/8` equals the left Marcus barrier at
zero driving force with reorganization energy `λ = k/2`.

The concrete witnesses use the accepted right models `symmetricModel`
(`k_r = k_p = 1`) and `asymmetricModel` (`k_r = 1`, `k_p = 4`), so the result is
non-vacuous and the boundary is genuinely attained.
-/

namespace ChemRelation

open SymmetryFactor
open SymmetryFactor.TwoParabolaModel

/-! ## Elementary barrier algebra -/

/-- The left Marcus barrier at zero driving force equals `L/4`. -/
theorem marcusBarrierAtZero_eq {L : ℝ} (hL : L ≠ 0) :
    marcusBarrierAtZero L = L / 4 := by
  unfold marcusBarrierAtZero zeroDrivingForce MarcusET.barrier
  field_simp
  ring

/-- On the symmetric locus the right activation energy is `k_r/8`. -/
theorem rightActivationEnergy_symmetric (M : TwoParabolaModel)
    (h : M.k_r = M.k_p) :
    rightActivationEnergy M = M.k_r / 8 := by
  unfold rightActivationEnergy
  rw [SymmetryFactor.TwoParabolaModel.tsCoordinate_eq_half_of_eq M h]
  unfold SymmetryFactor.TwoParabolaModel.reactantEnergy
  ring

/-- The right activation energy is the common crossing energy of the two
parabolas; this invokes the accepted right theorem
`reactantEnergy_tsCoordinate_eq_productEnergy`. -/
theorem rightActivationEnergy_eq_crossing (M : TwoParabolaModel) :
    rightActivationEnergy M = M.productEnergy M.tsCoordinate := by
  unfold rightActivationEnergy
  rw [SymmetryFactor.TwoParabolaModel.reactantEnergy_tsCoordinate_eq_productEnergy]

/-- **Cross-theory activation-energy identity.**  On the symmetric locus, with
the bridged reorganization energy `L = k_r/2`, the right crossing energy equals
the left Marcus barrier at zero driving force. -/
theorem activationEnergy_agreement (M : TwoParabolaModel)
    (h : M.k_r = M.k_p) :
    rightActivationEnergy M = marcusBarrierAtZero (M.k_r / 2) := by
  rw [rightActivationEnergy_symmetric M h]
  have hk : M.k_r / 2 ≠ 0 := by
    have hpos : 0 < M.k_r / 2 := div_pos M.k_r_pos (by norm_num)
    exact ne_of_gt hpos
  rw [marcusBarrierAtZero_eq hk]
  ring

/-! ## Composing with the right symmetry-factor theorem -/

/-- Right theorem instantiated on the symmetric locus: `β = 1/2`. -/
theorem symmetryFactor_half (M : TwoParabolaModel) (h : M.k_r = M.k_p) :
    M.symmetryFactor = 1 / 2 :=
  SymmetryFactor.TwoParabolaModel.symmetryFactor_eq_half_of_forceConstants_eq M h

/-- Left characterization applied at the bridged reorganization energy. -/
theorem left_applies (M : TwoParabolaModel) (_h : M.k_r = M.k_p) :
    ∀ (kB T A : ℝ), 0 < kB → 0 < T → 0 < A →
      (∀ x : ℝ, 0 < (MarcusET.rateLaw kB T A (M.k_r / 2)).rate x) ∧
      MarcusET.inverted (M.k_r / 2) (MarcusET.rateLaw kB T A (M.k_r / 2)).rate := by
  intro kB T A hB hT hA
  have hL : 0 < M.k_r / 2 := div_pos M.k_r_pos (by norm_num)
  exact (MarcusET.characterization (kB := kB) (T := T) (A := A)
    (L := M.k_r / 2) hB hT).mpr ⟨hA, hL⟩

/-! ## Boundary: the asymmetric witness is outside the bridge -/

theorem asymmetricWitness_forceConstants_ne :
    asymmetricWitness.k_r ≠ asymmetricWitness.k_p := by
  unfold asymmetricWitness SymmetryFactor.TwoParabolaModel.asymmetricModel
  norm_num

/-- No reorganization energy bridges the asymmetric witness: the symmetric-locus
premise `k_r = k_p` fails. -/
theorem asymmetric_not_bridged :
    ¬ ∃ L : ℝ, SymmetricBridge asymmetricWitness L := by
  rintro ⟨L, h, -⟩
  exact asymmetricWitness_forceConstants_ne h

/-! ## Concrete witnesses -/

/-- The positive content is realised by the accepted symmetric model with
`k_r = k_p = 1` and `L = 1/2`. -/
theorem positiveResult : PositiveResult := by
  refine ⟨SymmetryFactor.TwoParabolaModel.symmetricModel, 1 / 2,
    ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · exact symmetryFactor_half SymmetryFactor.TwoParabolaModel.symmetricModel rfl
  · have h := activationEnergy_agreement
      SymmetryFactor.TwoParabolaModel.symmetricModel rfl
    simpa [SymmetryFactor.TwoParabolaModel.symmetricModel] using h
  · intro kB T A hB hT hA
    have h := left_applies SymmetryFactor.TwoParabolaModel.symmetricModel rfl
      kB T A hB hT hA
    simpa [SymmetryFactor.TwoParabolaModel.symmetricModel] using h

/-- Numerical check of the witness: both activation energies are `1/8` and the
symmetry factor is `1/2`. -/
theorem symmetric_witness_values :
    rightActivationEnergy SymmetryFactor.TwoParabolaModel.symmetricModel = 1 / 8 ∧
    marcusBarrierAtZero (1 / 2) = 1 / 8 ∧
    SymmetryFactor.TwoParabolaModel.symmetricModel.symmetryFactor = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rightActivationEnergy_symmetric SymmetryFactor.TwoParabolaModel.symmetricModel rfl]
    norm_num [SymmetryFactor.TwoParabolaModel.symmetricModel]
  · rw [marcusBarrierAtZero_eq (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    norm_num
  · exact symmetryFactor_half SymmetryFactor.TwoParabolaModel.symmetricModel rfl

/-- The main relation declaration. -/
theorem result_holds : Result := ⟨positiveResult, asymmetric_not_bridged⟩

/-- **Primary declaration.** -/
theorem mainClaim : Result := result_holds

end ChemRelation

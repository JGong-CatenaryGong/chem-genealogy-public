import Statements

open scoped BigOperators

namespace VPT2

noncomputable section

/-- In the one-mode test model, the diagonal anharmonicity constant is `a/16`. -/
theorem oneModeModel_chiDiag (a : ℝ) :
    chiDiag (oneModeModel a) 0 = a / 16 := by
  unfold chiDiag oneModeModel
  simp
  ring

/-- The anharmonic part of the zero-point energy in the one-mode test model is
`a/64`. -/
theorem oneModeModel_anharmonicZeroPoint (a : ℝ) :
    anharmonicZeroPoint (oneModeModel a) = a / 64 := by
  unfold anharmonicZeroPoint
  rw [show orderedPairs 1 = (Finset.univ : Finset (Fin 1 × Fin 1)) by
    ext p
    simp [orderedPairs]]
  rw [Fintype.sum_subsingleton _ (0, 0)]
  unfold chi chiDiag oneModeModel
  simp
  ring

/-- The one-mode test model is regular for every real quartic constant. -/
theorem oneModeModel_regular (a : ℝ) : Regular (oneModeModel a) := by
  unfold Regular oneModeModel
  simp
  norm_num

/-- The one-mode test model has a purely harmonic zero-point energy plus the
anharmonic shift `a/64`. -/
theorem oneModeModel_zeroPointEnergy (a : ℝ) :
    zeroPointEnergy (oneModeModel a) = 1 / 2 + a / 64 := by
  rw [zeroPointEnergy_eq_formula (oneModeModel a) (oneModeModel_regular a)]
  have h1 : (∑ r : Fin 1, (oneModeModel a).omega r / 2) = 1 / 2 := by
    simp [oneModeModel]
  have h2 : (∑ p ∈ orderedPairs 1, chi (oneModeModel a) p.1 p.2 / 4) = a / 64 := by
    rw [show orderedPairs 1 = (Finset.univ : Finset (Fin 1 × Fin 1)) by
      ext p
      simp [orderedPairs]]
    rw [Fintype.sum_subsingleton _ (0, 0)]
    unfold chi chiDiag oneModeModel
    norm_num
    ring
  rw [h1, h2]
  simp [oneModeModel]

/-- A concrete regular VPT2 model whose anharmonic zero-point correction is
`-1` (in cm⁻¹), showing that the correction is not necessarily positive. -/
theorem oneModeModel_anharmonic_negative :
    anharmonicZeroPoint (oneModeModel (-64)) = -1 := by
  rw [oneModeModel_anharmonicZeroPoint]
  norm_num

/-- A concrete regular VPT2 model whose anharmonic zero-point correction is
`+1` (in cm⁻¹), showing that both signs occur. -/
theorem oneModeModel_anharmonic_positive :
    anharmonicZeroPoint (oneModeModel 64) = 1 := by
  rw [oneModeModel_anharmonicZeroPoint]
  norm_num

/-- The two-mode Fermi-resonant model is not regular because `ω_1 = 2ω_0`. -/
theorem resonantModel_not_regular : ¬ Regular resonantModel := by
  apply not_regular_of_fermi_sign (r := 0) (s := 1)
  norm_num [resonantModel]

end

end VPT2

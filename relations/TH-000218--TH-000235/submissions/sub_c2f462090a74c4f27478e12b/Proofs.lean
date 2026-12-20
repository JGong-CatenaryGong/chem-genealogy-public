import Statements

/-!
# ChemRelation — proofs

The bridge proofs rewrite the diagonal CISEAM gap and seam, import the left
endpoint's global continuity theorem under `IntervalAdmissible`, and apply the
right endpoint's compact-domain seam-accessibility results.
-/

noncomputable section

namespace ChemRelation

open ChemLean.KSIPT
open ChemLean.KSIPT.ExactKSModel
open CISEAM

/-- The diagonal gap is the absolute value of the KS energy curve. -/
theorem ksGapAbs : ksGapAbsStatement := by
  intro S x
  rw [ksGap, CISEAM.gap]
  simp [ksEnergy, zeroCoeff, Real.sqrt_sq_eq_abs]

/-- The diagonal seam is the zero set of the KS energy curve. -/
theorem ksSeamZeroSet : ksSeamZeroSetStatement := by
  intro S
  ext x
  simp [ksSeam, ksEnergy, zeroCoeff, CISEAM.seam]

/-- Global KS energy continuity turns the right compact seam theorem into a
uniform-gap/zero-accessibility dichotomy for compact `D ⊆ ℝ`. -/
theorem ksCompactDichotomy : ksCompactDichotomyStatement := by
  intro S h_all D hD
  have hcont : Continuous (ksEnergy S) :=
    ChemLean.KSIPT.ExactKSModel.continuous_energy S h_all
  have hzero : Continuous zeroCoeff := continuous_const
  have h := CISEAM.seam_accessibility_dichotomy (ksEnergy S) zeroCoeff zeroCoeff
    hcont hzero hzero hD
  simpa [ksGap] using h

/-- Seam exclusion prevents any confined continuous path from reaching it. -/
theorem ksPathExclusion : ksPathExclusionStatement := by
  intro S D hdisj γ
  simpa [ksSeam] using CISEAM.no_path_reaches_seam (ksEnergy S) zeroCoeff zeroCoeff
    (by simpa [ksSeam] using hdisj) γ

/-- Nonempty seam intersection gives an accessible zero-gap point. -/
theorem ksZeroAccessible : ksZeroAccessibleStatement := by
  intro S D h
  simpa [ksSeam, ksGap] using CISEAM.exists_zero_gap_of_inter_nonempty
    (ksEnergy S) zeroCoeff zeroCoeff (by simpa [ksSeam] using h)

/-- Composite relation result. -/
theorem Result : ResultStatement :=
  ⟨ksGapAbs, ksSeamZeroSet, ksCompactDichotomy, ksPathExclusion, ksZeroAccessible⟩

/-- Concrete witness with the left `linearModel` energy `E(x) = -x`. -/
theorem witness : witnessStatement := by
  have h0 : ksGap ChemLean.KSIPT.ExactKSModel.linearModel 0 = 0 := by
    rw [ksGapAbs]
    norm_num [ChemLean.KSIPT.ExactKSModel.linearModel]
  have h1 : ksGap ChemLean.KSIPT.ExactKSModel.linearModel 1 = 1 := by
    rw [ksGapAbs]
    norm_num [ChemLean.KSIPT.ExactKSModel.linearModel]
  have hpos : ∀ x ∈ Set.Icc (1 : ℝ) 2,
      1 ≤ ksGap ChemLean.KSIPT.ExactKSModel.linearModel x := by
    intro x hx
    rw [ksGapAbs]
    simp only [ChemLean.KSIPT.ExactKSModel.linearModel]
    have hx0 : 0 ≤ x := by linarith [hx.1]
    rw [abs_neg, abs_of_nonneg hx0]
    linarith [hx.1]
  have hno : ∀ x ∈ Set.Icc (1 : ℝ) 2,
      x ∉ ksSeam ChemLean.KSIPT.ExactKSModel.linearModel := by
    intro x hx
    rw [ksSeamZeroSet]
    simp only [Set.mem_ofPred_eq, ChemLean.KSIPT.ExactKSModel.linearModel]
    linarith [hx.1]
  exact ⟨h0, h1, hpos, hno⟩

end ChemRelation

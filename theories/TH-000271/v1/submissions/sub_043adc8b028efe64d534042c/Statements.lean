import Proofs

open scoped Matrix

/-!
# Card-level statement for TH-000271

`hreciprocity` is the card's conclusion of microscopic reversibility together
with equilibrium-fluctuation regression.  `hsecondLaw` ranges over every real
force vector, which is the domain needed for the usual global matrix
positive-semidefiniteness conclusion.  Neither hypothesis is used to prove the
other.

`hreciprocity` 是卡片中微观可逆性与平衡涨落回归共同给出的结论。`hsecondLaw`
对所有实力向量取全称，这是得到通常全局矩阵半正定结论所需的定义域。两个前提彼此独立，
证明不会用一个推出另一个。
-/

namespace ONREC

/-- Onsager reciprocal symmetry and the independent dissipation restriction. -/
theorem onsagerReciprocalSymmetryAndEntropyProduction_main {ι : Type*} [Fintype ι]
    (L : Matrix ι ι ℝ) (hreciprocity : L.IsSymm)
    (hsecondLaw : ∀ X, 0 ≤ entropyProduction L X) :
    L.IsSymm ∧ (symmetricPart L).PosSemidef :=
  ⟨hreciprocity, symmetricPart_posSemidef_of_entropyProduction_nonneg L hsecondLaw⟩

/-- Non-vacuity of the main theorem with nonzero off-diagonal coupling and nonzero `σ`. -/
theorem onsager_main_witness :
    witnessMatrix.IsSymm ∧ (symmetricPart witnessMatrix).PosSemidef ∧
      entropyProduction witnessMatrix ![1, 0] = 2 := by
  obtain ⟨hsym, hpsd⟩ := onsagerReciprocalSymmetryAndEntropyProduction_main
    witnessMatrix witnessMatrix_isSymm witnessMatrix_entropyProduction_nonneg
  exact ⟨hsym, hpsd, witnessMatrix_entropyProduction_at_one_zero⟩

end ONREC

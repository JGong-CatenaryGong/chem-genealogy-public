/-
  Interface copy of the accepted right formalization (verbatim declarations and proofs).

  theory_no: TH-000271
  version: 1
  submission_id: sub_043adc8b028efe64d534042c

  Only local `import` lines between this artifact's own modules are removed and
  external imports are hoisted below; each source file's body is placed in its own
  anonymous `section ... end` so file-local `variable`, `open`, and `set_option`
  scopes are preserved exactly. Declaration names and signatures are unchanged.
-/
import ChemLean.Kernel.Units
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- ---- Source file: Definitions.lean ---- -/
section
noncomputable section

open scoped Matrix

/-!
# Definitions for Onsager reciprocal symmetry, TH-000271

The real entries below are numerical representatives in coherent SI units.  The
kernel dimension records keep the entropy-production unit and the componentwise
flux--force pairing explicit without pretending that a bare real matrix carries
physical dimensions by itself.

以下实矩阵元是协调 SI 单位下的数值表示。kernel 的量纲记录显式保留熵产生单位以及逐分量的
通量--力配对，而不把裸实矩阵误认为自身带有物理量纲。
-/

namespace ONREC

open ChemLean.Kernel

/-- A finite real vector of thermodynamic forces. -/
abbrev ForceVector (ι : Type*) := ι → ℝ

/-- A finite real vector of conjugate thermodynamic fluxes. -/
abbrev FluxVector (ι : Type*) := ι → ℝ

/-- Linear response `J = L X`, with no affine offset. -/
def phenomenologicalFlux {ι : Type*} [Fintype ι]
    (L : Matrix ι ι ℝ) (X : ForceVector ι) : FluxVector ι :=
  L *ᵥ X

/-- Bilinear irreversible entropy production `σ = ∑ i, J i * X i`. -/
def entropyProduction {ι : Type*} [Fintype ι]
    (L : Matrix ι ι ℝ) (X : ForceVector ι) : ℝ :=
  ∑ i, phenomenologicalFlux L X i * X i

/-- The real matrix quadratic form `Xᵀ L X`. -/
def quadraticForm {ι : Type*} [Fintype ι]
    (L : Matrix ι ι ℝ) (X : ForceVector ι) : ℝ :=
  X ⬝ᵥ L *ᵥ X

/-- The symmetric part `(L + Lᵀ) / 2`. -/
def symmetricPart {ι : Type*} (L : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (L + L.transpose)

/-- SI dimension `J K⁻¹ s⁻¹` of an entropy-production rate. -/
def entropyProductionDimension : Dimension :=
  Dimension.entropy - Dimension.time

/-- Coherent-SI unit for entropy production, with conversion factor one. -/
def entropyProductionUnit : SIUnit entropyProductionDimension where
  symbol := "J K^-1 s^-1"
  toSI := 1
  toSI_pos := by norm_num

/-- Human-readable unit and reference convention reused from the shared kernel. -/
def entropyProductionConvention : QuantityConvention where
  symbol := "sigma"
  unit := "J K^-1 s^-1"
  reference := "whole system near equilibrium; conjugate real force-flux pairing"

/-- Component dimensions compatible with `Jᵢ = ∑ⱼ Lᵢⱼ Xⱼ` and `σ = ∑ᵢ JᵢXᵢ`. -/
structure DimensionalPairing (ι : Type*) where
  forceDimension : ι → Dimension
  fluxDimension : ι → Dimension
  coefficientDimension : ι → ι → Dimension
  fluxForce : ∀ i j, coefficientDimension i j + forceDimension j = fluxDimension i
  entropyPair : ∀ i, fluxDimension i + forceDimension i = entropyProductionDimension

/-- A non-vacuous dimension witness with dimensionless forces. -/
def dimensionlessForcePairing (ι : Type*) : DimensionalPairing ι where
  forceDimension := fun _ => 0
  fluxDimension := fun _ => entropyProductionDimension
  coefficientDimension := fun _ _ => entropyProductionDimension
  fluxForce := fun _ _ => Dimension.add_zero _
  entropyPair := fun _ => Dimension.add_zero _

end ONREC
end


/- ---- Source file: Proofs/Algebra.lean ---- -/
section
/-!
# Algebraic proofs for Onsager reciprocity and dissipation
-/

namespace ONREC

open ChemLean.Kernel

/-- The two card-level expressions for entropy production agree. -/
theorem entropyProduction_eq_quadraticForm {ι : Type*} [Fintype ι]
    (L : Matrix ι ι ℝ) (X : ForceVector ι) :
    entropyProduction L X = quadraticForm L X := by
  simp [entropyProduction, quadraticForm, phenomenologicalFlux, Matrix.mulVec,
    dotProduct, mul_comm]

/-- Transposing a real matrix does not change its diagonal quadratic form. -/
theorem quadraticForm_transpose {ι : Type*} [Fintype ι]
    (L : Matrix ι ι ℝ) (X : ForceVector ι) :
    quadraticForm L.transpose X = quadraticForm L X := by
  exact Matrix.dotProduct_transpose_mulVec L X X

/-- The symmetric part is symmetric, independently of reciprocity. -/
theorem symmetricPart_isSymm {ι : Type*} (L : Matrix ι ι ℝ) :
    (symmetricPart L).IsSymm := by
  exact (Matrix.isSymm_add_transpose_self L).smul _

/-- Over the reals, the symmetric part is Hermitian. -/
theorem symmetricPart_isHermitian {ι : Type*} (L : Matrix ι ι ℝ) :
    (symmetricPart L).IsHermitian := by
  exact Matrix.isHermitian_iff_isSymm.mpr (symmetricPart_isSymm L)

/-- Only the symmetric part contributes to a real quadratic form. -/
theorem quadraticForm_symmetricPart {ι : Type*} [Fintype ι]
    (L : Matrix ι ι ℝ) (X : ForceVector ι) :
    quadraticForm (symmetricPart L) X = quadraticForm L X := by
  simp only [quadraticForm, symmetricPart, Matrix.smul_mulVec, Matrix.add_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [Matrix.dotProduct_transpose_mulVec]
  ring

/-- The second law on all real force vectors implies positive semidefiniteness
of the symmetric part.  No symmetry hypothesis on `L` is used. -/
theorem symmetricPart_posSemidef_of_entropyProduction_nonneg {ι : Type*} [Fintype ι]
    (L : Matrix ι ι ℝ) (hσ : ∀ X, 0 ≤ entropyProduction L X) :
    (symmetricPart L).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (symmetricPart_isHermitian L)
  intro X
  have h := hσ X
  rw [entropyProduction_eq_quadraticForm, ← quadraticForm_symmetricPart] at h
  rw [star_trivial]
  exact h

/-- Positive semidefiniteness of the symmetric part gives nonnegative entropy production. -/
theorem entropyProduction_nonneg_of_symmetricPart_posSemidef {ι : Type*} [Fintype ι]
    {L : Matrix ι ι ℝ} (hL : (symmetricPart L).PosSemidef) (X : ForceVector ι) :
    0 ≤ entropyProduction L X := by
  rw [entropyProduction_eq_quadraticForm, ← quadraticForm_symmetricPart]
  have h := hL.dotProduct_mulVec_nonneg X
  rw [star_trivial] at h
  exact h

/-- Dissipation is exactly positive semidefiniteness of the symmetric part. -/
theorem entropyProduction_nonneg_iff_symmetricPart_posSemidef {ι : Type*} [Fintype ι]
    (L : Matrix ι ι ℝ) :
    (∀ X, 0 ≤ entropyProduction L X) ↔ (symmetricPart L).PosSemidef :=
  ⟨symmetricPart_posSemidef_of_entropyProduction_nonneg L,
    fun h X => entropyProduction_nonneg_of_symmetricPart_posSemidef h X⟩

/-- Every paired coefficient-times-two-forces term has entropy-production dimension. -/
theorem DimensionalPairing.coefficient_paired_dimension {ι : Type*}
    (D : DimensionalPairing ι) (i j : ι) :
    D.coefficientDimension i j + D.forceDimension j + D.forceDimension i =
      entropyProductionDimension := by
  rw [D.fluxForce, D.entropyPair]

/-- Machine-checked expansion of `J K⁻¹ s⁻¹` into SI base exponents. -/
theorem entropyProductionDimension_eq :
    entropyProductionDimension = { L := 2, M := 1, T := -3, Θ := -1 } := by
  ext <;> rfl

end ONREC
end


/- ---- Source file: Proofs/Witness.lean ---- -/
section
open scoped Matrix

/-!
# Concrete non-vacuity and independence witnesses
-/

namespace ONREC

/-- A reciprocal matrix with nonzero off-diagonal coupling and positive entropy production. -/
def witnessMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

/-- A nonreciprocal matrix whose quadratic form is nevertheless nonnegative. -/
def positiveNonsymmetricMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 1]

theorem witnessMatrix_isSymm : witnessMatrix.IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem witnessMatrix_entropyProduction_nonneg (X : Fin 2 → ℝ) :
    0 ≤ entropyProduction witnessMatrix X := by
  simp [entropyProduction, phenomenologicalFlux, witnessMatrix, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]
  nlinarith [sq_nonneg (X 0), sq_nonneg (X 1), sq_nonneg (X 0 + X 1)]

theorem positiveNonsymmetricMatrix_entropyProduction_nonneg (X : Fin 2 → ℝ) :
    0 ≤ entropyProduction positiveNonsymmetricMatrix X := by
  simp [entropyProduction, phenomenologicalFlux, positiveNonsymmetricMatrix,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  nlinarith [sq_nonneg (X 0 + X 1)]

theorem positiveNonsymmetricMatrix_not_isSymm : ¬ positiveNonsymmetricMatrix.IsSymm := by
  intro h
  have hij := h.apply 0 1
  norm_num [positiveNonsymmetricMatrix] at hij

/-- The concrete counterexample also has a positive-semidefinite symmetric part. -/
theorem positiveNonsymmetricMatrix_symmetricPart_posSemidef :
    (symmetricPart positiveNonsymmetricMatrix).PosSemidef :=
  symmetricPart_posSemidef_of_entropyProduction_nonneg _
    positiveNonsymmetricMatrix_entropyProduction_nonneg

/-- Positivity and positive semidefiniteness do not imply reciprocal symmetry. -/
theorem positivity_alone_does_not_prove_reciprocity :
    (∀ X, 0 ≤ entropyProduction positiveNonsymmetricMatrix X) ∧
      (symmetricPart positiveNonsymmetricMatrix).PosSemidef ∧
      ¬ positiveNonsymmetricMatrix.IsSymm :=
  ⟨positiveNonsymmetricMatrix_entropyProduction_nonneg,
    positiveNonsymmetricMatrix_symmetricPart_posSemidef,
    positiveNonsymmetricMatrix_not_isSymm⟩

/-- A nonzero entropy-production evaluation for the reciprocal witness. -/
theorem witnessMatrix_entropyProduction_at_one_zero :
    entropyProduction witnessMatrix ![1, 0] = 2 := by
  norm_num [entropyProduction, phenomenologicalFlux, witnessMatrix, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]

end ONREC
end


/- ---- Source file: Statements.lean ---- -/
section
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
end

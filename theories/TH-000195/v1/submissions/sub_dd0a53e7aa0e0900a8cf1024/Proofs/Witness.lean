import Statements

/-!
# Concrete two-level witnesses and nontriviality checks (TH-000195)

The pure witness is `|0⟩⟨0|` on `ℂ²`.  The mixed witness is the maximally mixed
state `I/2`, whose purity is `1/2 < 1` and whose von Neumann entropy attains
the upper bound `k_B log 2` with `k_B = 1`.  These witnesses show that the
statements are not vacuous: both the zero-entropy pure case and the strict
mixed case, as well as the unique entropy maximizer, are realized.
-/

open scoped Matrix ComplexOrder
open ChemLean.Kernel

namespace DMVN

noncomputable section

/-- Boltzmann constant and other physical constants normalized to one for the
    concrete entropy witness. -/
def witnessConstants : PhysicalConstants where
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num

/-- The computational basis vector `|0⟩` in `ℂ²`. -/
def pureVec : CVector 2 := fun i => if i = (0 : Fin 2) then (1 : ℂ) else 0

lemma pureVec_normalized : IsNormalized pureVec := by
  unfold IsNormalized inner pureVec
  simp

/-- The pure density operator `|0⟩⟨0|` on `ℂ²`. -/
def witnessPure : DensityOperator 2 :=
  mkPureDensity pureVec pureVec_normalized

/-- The maximally mixed density operator `I/2` on `ℂ²`. -/
def witnessMixed : DensityOperator 2 where
  matrix := ((1 : ℂ) / 2) • (1 : CMatrix 2)
  isHermitian := (Matrix.PosSemidef.smul Matrix.PosSemidef.one (by
    rw [Complex.nonneg_iff]
    norm_num)).isHermitian
  posSemidef := Matrix.PosSemidef.smul Matrix.PosSemidef.one (by
    rw [Complex.nonneg_iff]
    norm_num)
  trace_eq_one := by
    rw [Matrix.trace_smul, Matrix.trace_one]
    norm_num

lemma witnessPure_isPure : IsPure witnessPure := by
  rw [isPure_iff_exists_normalized_pureState]
  exact ⟨pureVec, pureVec_normalized, rfl⟩

lemma witnessPure_purity_eq_one : purity witnessPure = 1 :=
  (purity_eq_one_iff_isPure witnessPure).mpr witnessPure_isPure

lemma witnessPure_entropy_eq_zero :
    vonNeumannEntropy witnessConstants witnessPure = 0 :=
  (entropy_eq_zero_iff_pure witnessConstants witnessPure).mpr witnessPure_isPure

lemma purity_witnessMixed : purity witnessMixed = (1 : ℝ) / 2 := by
  unfold purity witnessMixed
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    Matrix.trace_smul, Matrix.trace_one]
  norm_num

lemma witnessMixed_purity_lt_one : purity witnessMixed < 1 := by
  rw [purity_witnessMixed]
  norm_num

lemma witnessMixed_isMixed : IsMixed witnessMixed :=
  (isMixed_iff_purity_lt_one witnessMixed).mpr witnessMixed_purity_lt_one

lemma witnessMixed_not_pure : ¬ IsPure witnessMixed := witnessMixed_isMixed

lemma witnessMixed_entropy_max :
    vonNeumannEntropy witnessConstants witnessMixed =
      witnessConstants.kB * Real.log (2 : ℝ) := by
  apply (entropy_eq_max_iff (by norm_num : 0 < 2) witnessConstants witnessMixed).mpr
  show ((1 : ℂ) / 2) • (1 : CMatrix 2) =
    ((((2 : ℝ)⁻¹ : ℝ) : ℂ)) • (1 : CMatrix 2)
  congr 1
  norm_num

lemma witnessMixed_entropy_pos :
    0 < vonNeumannEntropy witnessConstants witnessMixed := by
  rw [witnessMixed_entropy_max]
  simp [witnessConstants]
  exact Real.log_pos (by norm_num : (1 : ℝ) < 2)

/-- The zero Hamiltonian, used to check that the evolution interface is
    inhabited and that zero-time evolution is the identity conjugation. -/
def zeroHamiltonian : Hamiltonian 2 where
  matrix := 0
  isHermitian := Matrix.isHermitian_zero

lemma witness_evolution_zero_time (hbar : ℝ) :
    (evolutionDensity zeroHamiltonian hbar 0 witnessPure).matrix = witnessPure.matrix := by
  simp [evolutionDensity, unitaryConjugate, evolutionOperator, evolutionGenerator,
    NormedSpace.exp_zero]

/-- The concrete spectral witness packages the two-level eigenvalues of the
    maximally mixed state as `1/2, 1/2`, thereby exercising the spectral and
    entropy interfaces on a nontrivial mixed state. -/
lemma witnessMixed_eigenvalues :
    eigenvalues witnessMixed = fun _ : Fin 2 => (1 : ℝ) / 2 := by
  funext i
  have hmat : witnessMixed.matrix =
      ((((2 : ℝ)⁻¹ : ℝ)) : ℂ) • (1 : CMatrix 2) := by
    show ((1 : ℂ) / 2) • (1 : CMatrix 2) =
      ((((2 : ℝ)⁻¹ : ℝ)) : ℂ) • (1 : CMatrix 2)
    congr 1
    norm_num
  rw [eigenvalues_eq_inv_of_matrix_eq_inv_smul_one witnessMixed hmat i]
  norm_num

lemma witness_spectral_sum :
    ∑ i : Fin 2, eigenvalues witnessMixed i = 1 :=
  sum_eigenvalues_eq_one witnessMixed

end

end DMVN

import Proofs.Main
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FinCases

/-!
# Concrete non-vacuity witnesses

On two coordinate points with counting measure, the two indicator orbitals are
orthonormal.  Their single-determinant 2-RDM has the nonzero value
`γ2(0,1;0,1) = 1` and the exchange-related value `γ2(1,0;0,1) = -1`, with
diagonal pair density `1`.  The real version is the same computation.  These
are algebraic witnesses for the interface and the main identities, not
numerical results for a molecular system.

在两点计数测度上，两个指示函数轨道正交归一。其单行列式 2-RDM 具有非零值
`γ2(0,1;0,1)=1`，交换相关的值 `γ2(1,0;0,1)=-1`，对角电子对密度为 `1`。
实版本是同一计算。这些是接口与主恒等式的代数见证，不是具体分子体系的数值结果。
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace RDM2

/-- Two complex indicator orbitals on `Fin 2`. -/
def witnessOrbital : Fin 2 → Fin 2 → ℂ :=
  fun i x => if i = x then 1 else 0

/-- The complex two-orbital configuration with counting measure. -/
def witnessOrbitals : OccupiedSpinOrbitals (Measure.count : Measure (Fin 2)) 2 where
  orbital := witnessOrbital
  orthonormal := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [complexOverlap, witnessOrbital]

/-- Two real indicator orbitals on `Fin 2`. -/
def realWitnessOrbital : Fin 2 → Fin 2 → ℝ :=
  fun i x => if i = x then 1 else 0

/-- The real two-orbital configuration with counting measure. -/
def realWitnessOrbitals : RealOccupiedSpinOrbitals (Measure.count : Measure (Fin 2)) 2 where
  orbital := realWitnessOrbital
  orthonormal := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [realOverlap, realWitnessOrbital]

/-- Nonzero complex 2-RDM and pair density for the two-orbital witness. -/
theorem witness_gamma2_nonzero :
    gamma2 witnessOrbital 0 1 0 1 = 1 ∧
      gamma2 witnessOrbital 1 0 0 1 = -1 ∧
      pairDensity witnessOrbital 0 1 = 1 := by
  simp [gamma2, pairDensity, density, gamma1, witnessOrbital, Fin.sum_univ_two]

/-- Nonzero real 2-RDM and pair density for the two-orbital witness. -/
theorem witness_realGamma2_nonzero :
    realGamma2 realWitnessOrbital 0 1 0 1 = 1 ∧
      realGamma2 realWitnessOrbital 1 0 0 1 = -1 ∧
      realPairDensity realWitnessOrbital 0 1 = 1 := by
  simp [realGamma2, realPairDensity, realDensity, realGamma1, realWitnessOrbital]

end RDM2

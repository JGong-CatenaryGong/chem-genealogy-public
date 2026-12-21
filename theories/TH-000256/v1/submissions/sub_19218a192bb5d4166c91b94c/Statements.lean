import Proofs

/-!
# Card-level statement for TH-000256

The primary theorem packages the diagonal electron density, its nonnegativity and
electron-number normalization, the nonorthogonal dual/inverse-overlap contraction
identity, and the orthonormal specialization.  The separate theorem
`canonicalDual_biorthogonal` records the additional integrability and invertibility
conditions needed to verify the dual-basis defining relation.

主定理汇总对角电子密度、非负性与电子数归一化、非正交对偶基/逆重叠矩阵收缩恒等式，
以及正交归一化简。`canonicalDual_biorthogonal` 单独显式记录验证对偶基定义关系所需的
可积性与重叠矩阵可逆性条件。
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate Matrix

namespace RDM1

/-- Primary Theory Card result for the first-order reduced density matrix. -/
theorem firstOrderReducedDensityMatrix_main {R : Type*} [MeasurableSpace R]
    {μ : Measure R} {n : ℕ} (W : ElectronWavefunction μ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℂ} (hS : Sᴴ = S) (D : Matrix ι ι ℂ) (χ : ι → R → ℂ)
    (r r' : R) :
    gamma1 μ n W.amplitude r r = (electronDensity μ n W.amplitude r : ℂ) ∧
      0 ≤ electronDensity μ n W.amplitude r ∧
      (∫ x, electronDensity μ n W.amplitude x ∂μ) = (n + 1 : ℕ) ∧
      dualContraction D (canonicalDual S χ) r r' = inverseContraction S D χ r r' ∧
      inverseContraction (1 : Matrix ι ι ℂ) D χ r r' = primalContraction D χ r r' ∧
      dualContraction D (canonicalDual (1 : Matrix ι ι ℂ) χ) r r' =
        primalContraction D χ r r' :=
  rdm1_main W hS D χ r r'

end RDM1

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ZimmBragg

/-- The two-state Zimm–Bragg transfer matrix in the stated basis.
题述状态基下的二态 Zimm–Bragg 转移矩阵。 -/
def transferMatrix (σ s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1; σ * s, s]

/-- The discriminant of the transfer-matrix characteristic polynomial.
转移矩阵特征多项式的判别式。 -/
def discriminant (σ s : ℝ) : ℝ :=
  (1 - s) ^ 2 + 4 * σ * s

/-- The larger quadratic root $\lambda_+$.
较大的二次根 $\lambda_+$。 -/
noncomputable def lambdaPlus (σ s : ℝ) : ℝ :=
  (1 + s + Real.sqrt (discriminant σ s)) / 2

/-- The smaller quadratic root $\lambda_-$.
较小的二次根 $\lambda_-$。 -/
noncomputable def lambdaMinus (σ s : ℝ) : ℝ :=
  (1 + s - Real.sqrt (discriminant σ s)) / 2

/-- A nonzero right-eigenvector candidate associated with a characteristic root $x$.
与特征根 $x$ 相配的非零右本征矢候选。 -/
def eigenvector (x : ℝ) : Fin 2 → ℝ :=
  ![1, x - 1]

/-- The scalar characteristic equation displayed on the Theory Card.
理论卡给出的标量特征方程。 -/
def characteristicEquation (σ s x : ℝ) : Prop :=
  x ^ 2 - (1 + s) * x + s * (1 - σ) = 0

/-- The exact two-root finite-chain form with boundary-dependent coefficients.
具有边界依赖系数的精确双根有限链形式。 -/
noncomputable def spectralPartitionFunction (σ s Cplus Cminus : ℝ) (N : ℕ) : ℝ :=
  Cplus * lambdaPlus σ s ^ N + Cminus * lambdaMinus σ s ^ N

/-- Free energy per residue; the value at $N=0$ is immaterial to the limit.
每残基自由能；$N=0$ 处的定义值不影响极限。 -/
noncomputable def freeEnergyPerResidue (kB temperature : ℝ) (Z : ℕ → ℝ) (N : ℕ) : ℝ :=
  -(kB * temperature) * (Real.log (Z N) / (N : ℝ))

end ZimmBragg

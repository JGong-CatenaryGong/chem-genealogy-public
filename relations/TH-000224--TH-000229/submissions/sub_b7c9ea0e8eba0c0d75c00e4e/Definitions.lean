/-
  Bridge definitions for the relation between TH-000224 (SGM:
  Excited-State SCF Stationarity and Squared-Gradient Minimization) and
  TH-000229 (NO: Natural Orbitals and Optimal Rank-k Truncation).

  The candidate space fixes a left-hand finite-dimensional smooth
  orbital-rotation model `M : SGM.RotationModel K` at a point `κ : SGM.Rot K`
  and a right-hand finite-dimensional real Schmidt principal expansion
  `c : Fin n → ℝ` (with its coefficient operator `NO.diagOp c`, ordered
  weights and truncation data).  The only mathematical object shared by the
  two accepted interfaces is the squared Frobenius / Hilbert–Schmidt norm:
  on the left `SGM.gradSq M κ = ∑ᵢ (M.G κ i)²`, on the right
  `NO.hsSq T = ∑ᵢ ‖T (bᵢ)‖²` and `NO.hsSq (NO.diagOp c) = ∑ᵢ cᵢ²`.

  The bridge below is mathematical only.  It identifies the left gradient
  vector `M.G κ` numerically with the diagonal coefficient vector of a right
  coefficient operator `NO.diagOp (M.G κ)`.  It is not a physical or
  quantum-chemical map between orbital-rotation coordinates and a
  two-electron wavefunction; no unit conversion is performed.

  本文件定义 TH-000224（SGM）与 TH-000229（NO）关系的桥。候选空间固定左侧
  有限维光滑轨道转动模型 `M : SGM.RotationModel K` 与点 `κ`，以及右侧有限维
  实 Schmidt 主展开 `c : Fin n → ℝ`。双方已接受接口共有的唯一数学对象是平方
  Frobenius / Hilbert–Schmidt 范数：左侧 `SGM.gradSq M κ = ∑ᵢ (G κ i)²`，
  右侧 `NO.hsSq (NO.diagOp c) = ∑ᵢ cᵢ²`。这里的桥只是数学识别：把左侧梯度向量
  `M.G κ` 在数值上当作右侧对角系数向量；它不是轨道转动坐标与双电子波函数之间
  的物理映射，也不做单位换算。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

noncomputable section

open Classical

namespace ChemRelation

/-- **BP1 (mathematical squared-norm bridge).**  The left squared-gradient
    objective at `(M, κ)` equals the right squared Hilbert–Schmidt norm of the
    diagonal coefficient operator built from the gradient vector `M.G κ`.

    数学平方范数桥（BP1）：左侧 `(M, κ)` 处的平方梯度目标等于由梯度向量
    `M.G κ` 构造的对角系数算子的右侧平方 Hilbert–Schmidt 范数。 -/
def squaredNormBridge {K : ℕ} (M : SGM.RotationModel K) (κ : SGM.Rot K) : Prop :=
  SGM.gradSq M κ = NO.hsSq (NO.diagOp (M.G κ))

/-- **BP2 (zero-set bridge).**  A left SCF stationary point is exactly a point
    whose gradient vector yields the zero diagonal coefficient operator on the
    right.  This is a zero-set correspondence, not an identification with
    natural-orbital optimality.

    零点集桥（BP2）：左侧 SCF 驻点恰好是使梯度向量产生右侧零对角系数算子的
    点；这是零点集对应，不是与自然轨道最优性的识别。 -/
def zeroSetBridge {K : ℕ} (M : SGM.RotationModel K) (κ : SGM.Rot K) : Prop :=
  SGM.IsSCF M κ ↔ NO.diagOp (M.G κ) = 0

/-- **BP3 (shared quadratic energy).**  The right squared Hilbert–Schmidt norm
    of an arbitrary diagonal coefficient operator is the left quadratic energy
    `SGM.quadE (fun _ => 2) c`.

    共享二次能量（BP3）：任意对角系数算子的右侧平方 Hilbert–Schmidt 范数就是
    左侧二次能量 `SGM.quadE (fun _ => 2) c`。 -/
def quadraticEnergyBridge {K : ℕ} (c : SGM.Rot K) : Prop :=
  NO.hsSq (NO.diagOp c) = SGM.quadE (fun _ : Fin K => (2 : ℝ)) c

/-- The symbol map used by the relation: a left gradient vector is sent to the
    right diagonal coefficient operator with the same coordinate vector.

    关系使用的符号映射：左侧梯度向量被送到具有相同坐标向量的右侧对角系数
    算子。 -/
def gradToDiag {K : ℕ} (M : SGM.RotationModel K) (κ : SGM.Rot K) : NO.CoeffOp K :=
  NO.diagOp (M.G κ)

/-- The canonical `0/1` selector matching the first `k` principal-expansion
    coefficients: the coordinate vector of the unnormalised rank-`k`
    truncation inside the left quadratic model.

    与主展开前 `k` 个系数匹配的规范 `0/1` 选择向量：在左侧二次模型中表示
    未归一化秩-`k` 截断的坐标向量。 -/
def truncSelector (K k : ℕ) : SGM.Rot K :=
  fun i => if (i : ℕ) < k then (1 : ℝ) else 0

/-- **BP4 (numerical-unit convention).**  The equality of `SGM.gradSq` and
    `NO.hsSq` is an equality of Lean real numbers.  The left convention records
    energies in joules and gradients in `J/rad` (hence `J` formally in
    `(J/rad)²`), while the right convention records a dimensionless squared
    norm.  No unit conversion is performed and no physical quantity is
    identified.

    数值-单位约定（BP4）：`SGM.gradSq` 与 `NO.hsSq` 的相等是 Lean 实数的相等。
    左侧按焦耳记录能量、按 `J/rad` 记录梯度（故形式量纲为 `(J/rad)²`），右侧
    平方范数无量纲。不做单位换算，也不识别任何物理量。 -/
def unitBridgeConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "J(κ), G(κ), c, hsSq"
  unit := "left: J in (J/rad)^2, G in J/rad, rotation angles dimensionless; right: hsSq and c dimensionless; the bridge compares real numbers only"
  reference := "SGM.energyConvention (E in J) and NO.normConvention (‖Ψ‖² dimensionless); no shared physical state is assumed"

end ChemRelation

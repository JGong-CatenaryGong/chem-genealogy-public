/-
  Potential-energy-surface stationary-point classification (TH-000075).

  The Theory Card classifies stationary points of a potential-energy surface
  `U` by the eigenvalues of its Hessian `H_ij = ∂²U/∂q_i∂q_j`, taken in
  nonredundant internal coordinates with the translational and rotational zero
  modes removed.  This file fixes the model used by the artifact: the quadratic
  (normal-mode) potential-energy surface around a stationary geometry `q₀`,
  written as

    `U(q) = U₀ + ½ ∑_i λ_i (q_i - q₀_i)²`,

  where `λ : Fin n → ℝ` collects the Hessian eigenvalues in an orthonormal
  normal-mode basis (so the Hessian is diagonal, `H_ij = λ_i δ_ij`) and `n` is
  the number of nonredundant internal degrees of freedom.  First and second
  derivatives, the gradient, the Hessian matrix, neighbourhoods, the local
  minimum / first-order saddle predicates and the harmonic-frequency interface
  are all defined here; the theorems live in `Statements.lean`.

  势能面驻点分类（TH-000075）。

  理论卡用 Hessian `H_ij = ∂²U/∂q_i∂q_j` 的本征值对势能面 `U` 的驻点分类，
  Hessian 取在去除平动与转动零模后的非冗余内坐标中。本文件固定工件所用的
  模型：驻点几何 `q₀` 附近的二次（简正模）势能面

    `U(q) = U₀ + ½ ∑_i λ_i (q_i - q₀_i)²`，

  其中 `λ : Fin n → ℝ` 是正交简正模基下的 Hessian 本征值（Hessian 因此是对角
  的 `H_ij = λ_i δ_ij`），`n` 为非冗余内自由度数。一阶/二阶导数、梯度、
  Hessian 矩阵、邻域、局部极小点/一阶鞍点谓词与谐振频率接口都在此定义；
  定理见 `Statements.lean`。

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import ChemLean.Kernel.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace PESStat

noncomputable section

open Finset

/-- A quadratic potential-energy-surface model at a stationary nuclear
geometry, in the normal-mode (eigen-) representation of the Hessian.

* `level` is the energy at the stationary geometry, `U(q₀)`;
* `geometry` is the stationary nuclear geometry `q₀`, expressed in
  nonredundant internal coordinates (overall translations and rotations have
  been projected out);
* `curvature` is the Hessian eigenvalue list `λ_i`, i.e. the diagonal of the
  Hessian in an orthonormal normal-mode basis, in energy per squared internal
  coordinate.

驻点核几何处的二次势能面模型，采用 Hessian 的简正模（本征）表示。

* `level` 是驻点几何处的能量 `U(q₀)`；
* `geometry` 是驻点核几何 `q₀`，用非冗余内坐标表示（整体平动与转动已被投影掉）；
* `curvature` 是 Hessian 本征值列表 `λ_i`，即正交简正模基下 Hessian 的对角元，
  单位为能量每（内坐标）²。 -/
structure StationaryModel (n : ℕ) where
  level : ℝ
  geometry : Fin n → ℝ
  curvature : Fin n → ℝ

namespace StationaryModel

variable {n : ℕ}

/-- The quadratic potential-energy surface `U(q) = U₀ + ½ ∑_i λ_i (q_i - q₀_i)²`.

二次势能面 `U(q) = U₀ + ½ ∑_i λ_i (q_i - q₀_i)²`。 -/
def potential (M : StationaryModel n) (q : Fin n → ℝ) : ℝ :=
  M.level + (1 / 2) * ∑ i, M.curvature i * (q i - M.geometry i) ^ 2

/-- Coordinate gradient `∂U/∂q_i = λ_i (q_i - q₀_i)` of the quadratic surface.

二次势能面的坐标梯度 `∂U/∂q_i = λ_i (q_i - q₀_i)`。 -/
def gradient (M : StationaryModel n) (q : Fin n → ℝ) (i : Fin n) : ℝ :=
  M.curvature i * (q i - M.geometry i)

/-- The Hessian matrix `H_ij = ∂²U/∂q_i∂q_j`, diagonal in the normal-mode
basis: `H_ij = λ_i` for `i = j` and `0` otherwise.

Hessian 矩阵 `H_ij = ∂²U/∂q_i∂q_j`，在简正模基下为对角阵：`i = j` 时
`H_ij = λ_i`，否则为 `0`。 -/
def hessian (M : StationaryModel n) (i j : Fin n) : ℝ :=
  if i = j then M.curvature i else 0

/-- Directional curvature (Hessian quadratic form) `∑_i λ_i v_i²` of the
displacement `v` in normal-mode coordinates.

位移 `v` 在简正模坐标下的方向曲率（Hessian 二次型）`∑_i λ_i v_i²`。 -/
def directionalCurvature (M : StationaryModel n) (v : Fin n → ℝ) : ℝ :=
  ∑ i, M.curvature i * v i ^ 2

/-- Unit displacement along the single normal mode `i`: `t` on coordinate `i`
and `0` on every other coordinate.

沿单个简正模 `i` 的单位位移：坐标 `i` 取 `t`，其余坐标为 `0`。 -/
def modeDisplacement (i : Fin n) (t : ℝ) : Fin n → ℝ :=
  fun j => if j = i then t else 0

/-- Coordinate-box neighbourhood of the stationary geometry: all internal
coordinates deviate by less than `ε`.  Boxes form a neighbourhood basis of the
finite-dimensional internal-coordinate space, so this is the standard local
notion of extremum used throughout.

驻点几何的坐标盒邻域：所有内坐标偏差的绝对值都小于 `ε`。坐标盒是有限维内坐标
空间邻域基，因此这就是标准的局部极值含义。 -/
def InBox (ε : ℝ) (v : Fin n → ℝ) : Prop :=
  ∀ i, |v i| < ε

/-- `q` is a stationary point of the model: the gradient vanishes at `q`.

`q` 是模型的驻点：梯度在 `q` 处为零。 -/
def IsStationaryAt (M : StationaryModel n) (q : Fin n → ℝ) : Prop :=
  ∀ i, M.gradient q i = 0

/-- The stationary geometry is a local minimum: in some neighbourhood, every
nonzero displacement raises the energy.

驻点几何是局部极小点：在某邻域内，任何非零位移都使能量升高。 -/
def IsLocalMinimum (M : StationaryModel n) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ v : Fin n → ℝ, v ≠ 0 → InBox ε v →
    M.level < M.potential (M.geometry + v)

/-- The stationary geometry is a local maximum: in some neighbourhood, every
nonzero displacement lowers the energy.

驻点几何是局部极大点：在某邻域内，任何非零位移都使能量降低。 -/
def IsLocalMaximum (M : StationaryModel n) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ v : Fin n → ℝ, v ≠ 0 → InBox ε v →
    M.potential (M.geometry + v) < M.level

/-- The Hessian is positive definite: every eigenvalue is strictly positive.

Hessian 正定：所有本征值严格为正。 -/
def IsPositiveDefinite (M : StationaryModel n) : Prop :=
  ∀ i, 0 < M.curvature i

/-- The Hessian is nonsingular: no eigenvalue vanishes.

Hessian 非奇异：没有本征值为零。 -/
def IsNonsingular (M : StationaryModel n) : Prop :=
  ∀ i, M.curvature i ≠ 0

/-- Number of negative Hessian eigenvalues (the Morse index of the stationary
point).

负 Hessian 本征值的个数（驻点的 Morse 指数）。 -/
def negativeModeCount (M : StationaryModel n) : ℕ :=
  (univ.filter (fun i => M.curvature i < 0)).card

/-- The card's transition-state criterion: the Hessian is nonsingular and has
exactly one negative eigenvalue, all remaining eigenvalues being positive.

理论卡的过渡态判据：Hessian 非奇异且恰有一个负本征值，其余本征值均为正。 -/
def HasTransitionStateSpectrum (M : StationaryModel n) : Prop :=
  M.IsNonsingular ∧ M.negativeModeCount = 1

/-- `q₀` is transversally stable along the hyperplane orthogonal to the unstable
mode `i`: every nonzero displacement with vanishing `i`-th coordinate raises
the energy.

`q₀` 在垂直于不稳定模 `i` 的超平面上横截稳定：任何第 `i` 坐标为 `0` 的非零
位移都使能量升高。 -/
def IsTransversallyStable (M : StationaryModel n) (i : Fin n) : Prop :=
  ∀ v : Fin n → ℝ, v ≠ 0 → v i = 0 → M.level < M.potential (M.geometry + v)

/-- The stationary geometry is a first-order saddle point: there is a unique
unstable normal mode `i`, along which the energy decreases in both directions,
while the energy increases in every direction of the transverse hyperplane.

驻点几何是一阶鞍点：存在唯一的不稳定简正模 `i`，沿它两个方向的能量都下降，
而在横截超平面的任何方向能量都上升。 -/
def IsFirstOrderSaddle (M : StationaryModel n) : Prop :=
  ∃ i : Fin n,
    (∀ t : ℝ, t ≠ 0 → M.potential (M.geometry + modeDisplacement i t) < M.level) ∧
    M.IsTransversallyStable i

end StationaryModel

/-- A real harmonic frequency `ω` exists for curvature `c` when `ω² = c`; this is
the frequency-analysis route from a Hessian eigenvalue to a vibrational
frequency (in mass-weighted normal coordinates).

曲率 `c` 存在实谐振频率 `ω` 是指 `ω² = c`；这是从 Hessian 本征值到振动频率的
频率分析通道（质量加权简正坐标下）。 -/
def HasRealHarmonicFrequency (c : ℝ) : Prop :=
  ∃ ω : ℝ, ω ^ 2 = c

/-- A curvature is an "imaginary frequency" when it is negative: no real `ω`
solves `ω² = c`, so the mode is reported with an imaginary harmonic frequency.

曲率为负时称为"虚频率"：没有实数 `ω` 满足 `ω² = c`，因此该模以虚谐振频率报告。 -/
def IsImaginaryFrequency (c : ℝ) : Prop :=
  c < 0

/-- Harmonic frequencies are reported in the shared kernel frequency unit
(`Hz`, dimension `frequency`).

谐振频率使用共享 kernel 的频率单位（`Hz`，量纲 `frequency`）报告。 -/
def frequencyUnit : ChemLean.Kernel.SIUnit ChemLean.Kernel.Dimension.frequency :=
  ChemLean.Kernel.SIUnit.hertz

end

end PESStat

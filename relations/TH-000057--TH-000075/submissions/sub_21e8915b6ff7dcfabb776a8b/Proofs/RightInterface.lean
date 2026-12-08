/-
  Interface copy — RIGHT endpoint / 右侧接口副本  (single-file consolidation)

  theory_no : TH-000075 (version 3)
  submission_id : sub_6c2d3cf97c81ca9a1a007757
  origin files : Definitions.lean, Proofs/Basic.lean, Proofs/Curvature.lean,
                 Proofs/Spectrum.lean, Proofs/Examples.lean, Statements.lean

  Declarations are reproduced verbatim from the accepted artifact; the six origin
  modules are concatenated into this single file (imports hoisted to the top, each
  `namespace ... end` block kept intact) so that every accepted declaration is
  declared exactly once, here, and in no other file of this package.
  声明名、签名与证明体均按被接受工件原文保留，未作任何改动；六个原模块按
  Definitions → Proofs/Basic → Proofs/Curvature → Proofs/Spectrum → Proofs/Examples
  → Statements 的顺序拼接为一个文件，import 行上移到文件头，各
  `namespace ... end` 块原样保留。
-/
import ChemLean.Kernel.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-
  Interface copy — RIGHT endpoint / 右侧接口副本

  theory_no : TH-000075 (version 3)
  submission_id : sub_6c2d3cf97c81ca9a1a007757
  origin file : Definitions.lean
  Declarations are reproduced verbatim from the accepted artifact / 声明名与签名保持原样，未作改动。
-/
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

/-
  Interface copy — RIGHT endpoint / 右侧接口副本

  theory_no : TH-000075 (version 3)
  submission_id : sub_6c2d3cf97c81ca9a1a007757
  origin file : Proofs/Basic.lean
  Declarations are reproduced verbatim from the accepted artifact / 声明名与签名保持原样，未作改动。
-/
/-
  TH-000075 — basic algebra of the quadratic potential-energy surface.

  Algebraic core of the model: the value of the quadratic surface at an
  arbitrary geometry, its Hessian quadratic form, its directional curvature
  along single normal modes, and the derivative of the energy along a straight
  line through the stationary geometry.

  TH-000075 —— 二次势能面的基本代数。

  模型的代数核心：二次势能面在任意几何处的取值、其 Hessian 二次型、沿单个简正模
  的方向曲率，以及沿穿过驻点几何的直线方向能量的导数。
-/

namespace PESStat

open Finset

namespace StationaryModel

variable {n : ℕ}

/-- The potential at the stationary geometry equals the model level `U₀`.

驻点几何处的势能等于模型的能级 `U₀`。 -/
theorem potential_geometry (M : StationaryModel n) : M.potential M.geometry = M.level := by
  simp [potential]

/-- Displacement form of the quadratic surface: at `q₀ + v` the energy is
`U₀ + ½ vᵀHv`, i.e. the level plus half the Hessian quadratic form of `v`; there
is no linear term, as expected at a stationary point.

二次势能面的位移形式：在 `q₀ + v` 处能量为 `U₀ + ½ vᵀHv`，即能级加上 `v` 的
Hessian 二次型的一半；驻点处没有线性项。 -/
theorem potential_add (M : StationaryModel n) (v : Fin n → ℝ) :
    M.potential (M.geometry + v) = M.level + (1 / 2) * M.directionalCurvature v := by
  simp only [potential, directionalCurvature, Pi.add_apply]
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ univ) => by rw [add_sub_cancel_left])]

/-- The directional curvature is the Hessian quadratic form: with
`H_ij = λ_i δ_ij`, `∑_i ∑_j v_i H_ij v_j = ∑_i λ_i v_i²`.

方向曲率就是 Hessian 二次型：`H_ij = λ_i δ_ij` 时
`∑_i ∑_j v_i H_ij v_j = ∑_i λ_i v_i²`。 -/
theorem directionalCurvature_eq_hessian (M : StationaryModel n) (v : Fin n → ℝ) :
    M.directionalCurvature v = ∑ i, ∑ j, M.hessian i j * v i * v j := by
  unfold directionalCurvature hessian
  refine Finset.sum_congr rfl (fun i (_ : i ∈ univ) => ?_)
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]
    ring
  · intro j _ hji
    rw [ite_eq_right (Ne.symm hji)]
    ring
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Directional curvature along a single normal mode: a displacement `t` along
mode `i` has curvature `λ_i t²`.

沿单个简正模的方向曲率：沿模 `i` 位移 `t` 的曲率为 `λ_i t²`。 -/
theorem directionalCurvature_modeDisplacement (M : StationaryModel n) (i : Fin n) (t : ℝ) :
    M.directionalCurvature (modeDisplacement i t) = M.curvature i * t ^ 2 := by
  unfold directionalCurvature modeDisplacement
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- A positive definite Hessian makes the quadratic form strictly positive on
every nonzero displacement.

正定 Hessian 使二次型在每个非零位移上严格为正。 -/
theorem directionalCurvature_pos_of_positiveDefinite (M : StationaryModel n)
    (h : M.IsPositiveDefinite) {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < M.directionalCurvature v := by
  have hex : ∃ i, v i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv (funext fun i => hcon i)
  obtain ⟨i, hi⟩ := hex
  have hsingle : 0 < M.curvature i * v i ^ 2 :=
    mul_pos (h i) (sq_pos_of_ne_zero hi)
  have hnonneg : ∀ j, 0 ≤ M.curvature j * v j ^ 2 :=
    fun j => mul_nonneg (le_of_lt (h j)) (sq_nonneg _)
  have hle : M.curvature i * v i ^ 2 ≤ ∑ j, M.curvature j * v j ^ 2 :=
    Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
  unfold directionalCurvature
  linarith

/-- At the stationary geometry the gradient vanishes: `∇U(q₀) = 0`.

在驻点几何处梯度为零：`∇U(q₀) = 0`。 -/
theorem isStationaryAt_geometry (M : StationaryModel n) : M.IsStationaryAt M.geometry := by
  intro i
  simp [gradient]

/-- Stationarity in the quadratic model: the gradient vanishes at `q` exactly
when `q_i = q₀_i` for every non-flat mode, i.e. flat (zero-curvature) modes make
the stationary set non-isolated.

二次模型中的驻点条件：梯度在 `q` 处消失当且仅当每个非平坦模都满足
`q_i = q₀_i`；也就是说零曲率模使驻点集不再是孤立点。 -/
theorem isStationaryAt_iff (M : StationaryModel n) (q : Fin n → ℝ) :
    M.IsStationaryAt q ↔ ∀ i, M.curvature i = 0 ∨ q i = M.geometry i := by
  constructor
  · intro h i
    have := h i
    simp only [gradient] at this
    rcases mul_eq_zero.mp this with hc | hq
    · exact Or.inl hc
    · exact Or.inr (sub_eq_zero.mp hq)
  · intro h i
    simp only [gradient]
    rcases h i with hc | hq
    · rw [hc, zero_mul]
    · rw [hq, sub_self, mul_zero]

/-- Derivative of the energy along a straight line through the stationary
geometry: moving a distance `t` in direction `v` gives slope `t · vᵀHv`, the
Hessian quadratic form of the direction times `t` (vanishing slope at `t = 0`).

沿穿过驻点几何的直线方向的能量导数：沿方向 `v` 移动距离 `t` 时斜率为
`t · vᵀHv`，即方向 Hessian 二次型乘以 `t`（在 `t = 0` 处斜率为零）。 -/
theorem hasDerivAt_linePotential (M : StationaryModel n) (v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => M.potential (M.geometry + fun j => s * v j))
      (t * M.directionalCurvature v) t := by
  have hfun : (fun s : ℝ => M.potential (M.geometry + fun j => s * v j))
      = fun s => M.level + (1 / 2 * M.directionalCurvature v) * s ^ 2 := by
    funext s
    simp only [potential, directionalCurvature, Pi.add_apply]
    have h1 : ∀ i, M.geometry i + s * v i - M.geometry i = s * v i := fun i => by ring
    simp only [h1]
    have h2 : (∑ i, M.curvature i * (s * v i) ^ 2)
        = (∑ i, M.curvature i * v i ^ 2) * s ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [h2]
    ring
  rw [hfun]
  have hd : HasDerivAt (fun s : ℝ => M.level + (1 / 2 * M.directionalCurvature v) * s ^ 2)
      ((1 / 2 * M.directionalCurvature v) * (2 * t ^ (2 - 1))) t :=
    ((hasDerivAt_pow 2 t).const_mul (1 / 2 * M.directionalCurvature v)).const_add M.level
  refine hd.congr_deriv ?_
  ring

/-- Slope of the energy along the same line as a function of the step `t`: the
derivative at the stationary point is the directional curvature, so the second
derivative of the energy along `v` at `q₀` equals `vᵀHv`.

同一直线上能量斜率作为步长 `t` 的函数：在驻点处的导数为方向曲率，因此 `q₀` 处沿
`v` 的能量二阶导数等于 `vᵀHv`。 -/
theorem secondDerivative_linePotential (M : StationaryModel n) (v : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => t * M.directionalCurvature v) (M.directionalCurvature v) 0 := by
  have hd : HasDerivAt (fun t : ℝ => t * M.directionalCurvature v)
      (1 * M.directionalCurvature v) 0 :=
    (hasDerivAt_id (0 : ℝ)).mul_const (M.directionalCurvature v)
  simpa using hd

/-- Second derivative along a single normal mode at the stationary point: it
equals the Hessian eigenvalue `λ_i`, i.e. the curvature of mode `i`.

驻点处沿单个简正模的二阶导数等于 Hessian 本征值 `λ_i`，即模 `i` 的曲率。 -/
theorem secondDerivative_mode (M : StationaryModel n) (i : Fin n) :
    HasDerivAt (fun t : ℝ => t * M.directionalCurvature (modeDisplacement i 1))
      (M.curvature i) 0 := by
  have h := secondDerivative_linePotential M (modeDisplacement i 1)
  have h2 : M.directionalCurvature (modeDisplacement i 1) = M.curvature i := by
    rw [directionalCurvature_modeDisplacement]
    ring
  simpa only [h2] using h

end StationaryModel

end PESStat

/-
  Interface copy — RIGHT endpoint / 右侧接口副本

  theory_no : TH-000075 (version 3)
  submission_id : sub_6c2d3cf97c81ca9a1a007757
  origin file : Proofs/Curvature.lean
  Declarations are reproduced verbatim from the accepted artifact / 声明名与签名保持原样，未作改动。
-/
/-
  TH-000075 — classification of stationary points by Hessian eigenvalues.

  This file contains the classification theorems: a positive definite Hessian
  gives a local minimum, an index-one Hessian gives a first-order saddle point
  (a descent direction along the unique unstable mode and transverse
  stability), negative modes exclude a local minimum, and the two card classes
  are mutually exclusive.  Flat or multiply negative spectra fall outside the
  classification.

  TH-000075 —— 由 Hessian 本征值对驻点的分类。

  本文件包含分类定理：正定 Hessian 给出局部极小点；指数为 1 的 Hessian 给出一阶
  鞍点（沿唯一不稳定模的下降方向与横截稳定性）；负模排除局部极小点；卡片的两类
  互斥。零模或多个负模的谱落在该分类之外。
-/

namespace PESStat

open Finset

namespace StationaryModel

variable {n : ℕ}

/-- A strictly positive curvature list makes the model positive definite.

严格正的本征值列表使模型正定。 -/
theorem isPositiveDefinite_iff (M : StationaryModel n) :
    M.IsPositiveDefinite ↔ ∀ i, 0 < M.curvature i := Iff.rfl

/-- A positive definite Hessian yields a local minimum: every nonzero
displacement raises the energy, so `ε = 1` already witnesses the neighbourhood.

正定 Hessian 给出局部极小点：每个非零位移都使能量升高，`ε = 1` 即可作为邻域见证。 -/
theorem isLocalMinimum_of_positiveDefinite (M : StationaryModel n)
    (h : M.IsPositiveDefinite) : M.IsLocalMinimum := by
  refine ⟨1, one_pos, ?_⟩
  intro v hv _
  have hc := directionalCurvature_pos_of_positiveDefinite M h hv
  rw [potential_add]
  have hprod : 0 < (1 / 2 : ℝ) * M.directionalCurvature v := mul_pos (by norm_num) hc
  linarith

/-- A negative curvature list yields a local maximum: every nonzero
displacement lowers the energy.

负的本征值列表给出局部极大点：每个非零位移都使能量降低。 -/
theorem directionalCurvature_neg_of_negativeDefinite (M : StationaryModel n)
    (h : ∀ i, M.curvature i < 0) {v : Fin n → ℝ} (hv : v ≠ 0) :
    M.directionalCurvature v < 0 := by
  have hex : ∃ i, v i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv (funext fun i => hcon i)
  obtain ⟨i, hi⟩ := hex
  have hsingle : 0 < (-(M.curvature i)) * v i ^ 2 :=
    mul_pos (by linarith [h i]) (sq_pos_of_ne_zero hi)
  have hnonneg : ∀ j, 0 ≤ (-(M.curvature j)) * v j ^ 2 :=
    fun j => mul_nonneg (by linarith [h j]) (sq_nonneg _)
  have hle : (-(M.curvature i)) * v i ^ 2 ≤ ∑ j, (-(M.curvature j)) * v j ^ 2 :=
    Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
  have hsum : (∑ j, (-(M.curvature j)) * v j ^ 2) = -M.directionalCurvature v := by
    unfold directionalCurvature
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  linarith

/-- A Hessian with all eigenvalues negative gives a local maximum.

全部本征值为负的 Hessian 给出局部极大点。 -/
theorem isLocalMaximum_of_negativeDefinite (M : StationaryModel n)
    (h : ∀ i, M.curvature i < 0) : M.IsLocalMaximum := by
  refine ⟨1, one_pos, ?_⟩
  intro v hv _
  have hc := directionalCurvature_neg_of_negativeDefinite M h hv
  rw [potential_add]
  have hprod : (1 / 2 : ℝ) * M.directionalCurvature v < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) hc
  linarith

/-- A stationary point with a negative Hessian eigenvalue is not a local
minimum: an arbitrarily small step along the unstable mode lowers the energy.

存在负 Hessian 本征值的驻点不是局部极小点：沿不稳定模的任意小步长都使能量下降。 -/
theorem not_isLocalMinimum_of_negativeMode (M : StationaryModel n)
    (h : ∃ i, M.curvature i < 0) : ¬ M.IsLocalMinimum := by
  rintro ⟨ε, hε, hmin⟩
  obtain ⟨i, hi⟩ := h
  have hhalf : 0 < ε / 2 := by linarith
  have habs : |ε / 2| < ε := by
    rw [abs_of_pos hhalf]
    linarith
  have ht : ε / 2 ≠ 0 := ne_of_gt hhalf
  have hbox : InBox ε (modeDisplacement i (ε / 2)) := by
    intro j
    by_cases hj : j = i
    · subst hj
      simpa [modeDisplacement] using habs
    · simpa [modeDisplacement, hj] using hε
  have hvne : modeDisplacement i (ε / 2) ≠ 0 := by
    intro hzero
    have hcoord := congrFun hzero i
    simp [modeDisplacement] at hcoord
    linarith
  have hlt := hmin _ hvne hbox
  rw [potential_add, directionalCurvature_modeDisplacement] at hlt
  have hneg : (1 / 2 : ℝ) * (M.curvature i * (ε / 2) ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_neg_of_pos hi (sq_pos_of_ne_zero ht))
  linarith

/-- A positive number of negative modes produces an explicit negative
eigenvalue.

负模个数为正时可取到一个显式的负本征值。 -/
theorem exists_negativeMode_of_count_pos (M : StationaryModel n)
    (h : 0 < M.negativeModeCount) : ∃ i, M.curvature i < 0 := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp h
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- A positive number of negative modes excludes a local minimum.

负模个数为正排除局部极小点。 -/
theorem not_isLocalMinimum_of_negativeModeCount_pos (M : StationaryModel n)
    (h : 0 < M.negativeModeCount) : ¬ M.IsLocalMinimum :=
  not_isLocalMinimum_of_negativeMode M (exists_negativeMode_of_count_pos M h)

/-- A first-order saddle point is not a local minimum: the unique unstable mode
provides arbitrarily small descending directions.

一阶鞍点不是局部极小点：唯一的不稳定模提供任意小的下降方向。 -/
theorem not_isLocalMinimum_of_firstOrderSaddle (M : StationaryModel n)
    (h : M.IsFirstOrderSaddle) : ¬ M.IsLocalMinimum := by
  obtain ⟨i, hdesc, -⟩ := h
  rintro ⟨ε, hε, hmin⟩
  have hhalf : 0 < ε / 2 := by linarith
  have habs : |ε / 2| < ε := by
    rw [abs_of_pos hhalf]
    linarith
  have ht : ε / 2 ≠ 0 := ne_of_gt hhalf
  have hbox : InBox ε (modeDisplacement i (ε / 2)) := by
    intro j
    by_cases hj : j = i
    · subst hj
      simpa [modeDisplacement] using habs
    · simpa [modeDisplacement, hj] using hε
  have hvne : modeDisplacement i (ε / 2) ≠ 0 := by
    intro hzero
    have hcoord := congrFun hzero i
    simp [modeDisplacement] at hcoord
    linarith
  have hup := hmin _ hvne hbox
  have hdown := hdesc (ε / 2) ht
  linarith

/-- A positive definite Hessian has no negative modes.

正定 Hessian 没有负模。 -/
theorem negativeModeCount_eq_zero_of_positiveDefinite (M : StationaryModel n)
    (h : M.IsPositiveDefinite) : M.negativeModeCount = 0 := by
  have hempty : (univ.filter (fun i => M.curvature i < 0)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _ hi
    linarith [h i]
  simp [negativeModeCount, hempty]

/-- A positive definite Hessian does not have the transition-state spectrum, so
the two card classes are disjoint.

正定 Hessian 不具有过渡态谱，因此卡片的两类互斥。 -/
theorem not_hasTransitionStateSpectrum_of_positiveDefinite (M : StationaryModel n)
    (h : M.IsPositiveDefinite) : ¬ M.HasTransitionStateSpectrum := by
  rintro ⟨-, hcard⟩
  have h0 := negativeModeCount_eq_zero_of_positiveDefinite M h
  omega

/-- Two or more negative modes do not give the transition-state spectrum.

两个及以上负模不构成过渡态谱。 -/
theorem not_hasTransitionStateSpectrum_of_two_le (M : StationaryModel n)
    (h : 2 ≤ M.negativeModeCount) : ¬ M.HasTransitionStateSpectrum := by
  rintro ⟨-, hcard⟩
  omega

/-- If the Hessian is nonsingular and has exactly one negative eigenvalue, that
mode is unique and every other eigenvalue is strictly positive.

若 Hessian 非奇异且恰有一个负本征值，则该模唯一，其余本征值均严格为正。 -/
theorem exists_unique_negativeMode (M : StationaryModel n)
    (hns : M.IsNonsingular) (hcard : M.negativeModeCount = 1) :
    ∃ i₀, M.curvature i₀ < 0 ∧ ∀ j, j ≠ i₀ → 0 < M.curvature j := by
  have hpos : 0 < M.negativeModeCount := by omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
  have hi₀neg : M.curvature i₀ < 0 := (Finset.mem_filter.mp hi₀).2
  refine ⟨i₀, hi₀neg, ?_⟩
  intro j hj
  have hjnlt : ¬ M.curvature j < 0 := by
    intro hjneg
    have hsub : ({i₀, j} : Finset (Fin n)) ⊆ univ.filter (fun i => M.curvature i < 0) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀neg⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjneg⟩
    have h2 : ({i₀, j} : Finset (Fin n)).card = 2 := Finset.card_pair (Ne.symm hj)
    have hle := Finset.card_le_card hsub
    have hcard' : (univ.filter (fun i => M.curvature i < 0)).card = 1 := hcard
    rw [h2, hcard'] at hle
    omega
  rcases lt_trichotomy (M.curvature j) 0 with hlt | heq | hgt
  · exact absurd hlt hjnlt
  · exact absurd heq (hns j)
  · exact hgt

/-- An index-one nonsingular Hessian gives a first-order saddle point: the
unique negative mode is a descent direction in both senses, and the energy
strictly increases in the transverse hyperplane.

非奇异且指数为 1 的 Hessian 给出一阶鞍点：唯一的负模在两个方向上都是下降方向，
而横截超平面上的能量严格升高。 -/
theorem isFirstOrderSaddle_of_transitionStateSpectrum (M : StationaryModel n)
    (hns : M.IsNonsingular) (hcard : M.negativeModeCount = 1) :
    M.IsFirstOrderSaddle := by
  obtain ⟨i₀, hi₀neg, hpos⟩ := exists_unique_negativeMode M hns hcard
  refine ⟨i₀, ?_, ?_⟩
  · intro t ht
    rw [potential_add, directionalCurvature_modeDisplacement]
    have hterm : M.curvature i₀ * t ^ 2 < 0 :=
      mul_neg_of_neg_of_pos hi₀neg (sq_pos_of_ne_zero ht)
    have hprod : (1 / 2 : ℝ) * (M.curvature i₀ * t ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) hterm
    linarith
  · intro v hv hv0
    rw [potential_add]
    have hsum : M.directionalCurvature v = ∑ j ∈ (univ.erase i₀), M.curvature j * v j ^ 2 := by
      unfold directionalCurvature
      rw [← Finset.sum_erase_add (s := (univ : Finset (Fin n)))
        (f := fun j => M.curvature j * v j ^ 2) (Finset.mem_univ i₀)]
      simp [hv0]
    have hnonneg : ∀ j ∈ (univ.erase i₀ : Finset (Fin n)),
        0 ≤ M.curvature j * v j ^ 2 := by
      intro j hj
      exact mul_nonneg (le_of_lt (hpos j (Finset.ne_of_mem_erase hj))) (sq_nonneg _)
    have hex : ∃ j ∈ (univ.erase i₀ : Finset (Fin n)), v j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hv
      funext j
      by_cases hj : j = i₀
      · subst hj
        exact hv0
      · exact hcon j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    obtain ⟨j₀, hj₀mem, hvj₀⟩ := hex
    have hsingle : 0 < M.curvature j₀ * v j₀ ^ 2 :=
      mul_pos (hpos j₀ (Finset.ne_of_mem_erase hj₀mem)) (sq_pos_of_ne_zero hvj₀)
    have hle := Finset.single_le_sum hnonneg hj₀mem
    have hpossum : 0 < ∑ j ∈ (univ.erase i₀),
        M.curvature j * v j ^ 2 := by
      linarith
    rw [hsum]
    have hprod : 0 < (1 / 2 : ℝ) *
        ∑ j ∈ (univ.erase i₀), M.curvature j * v j ^ 2 :=
      mul_pos (by norm_num) hpossum
    linarith

/-- Zero or two-or-more negative eigenvalues require a separate classification:
such a spectrum is neither positive definite nor the transition-state spectrum.

零模或两个及以上负本征值需要另行分类：这样的谱既不是正定谱，也不是过渡态谱。 -/
theorem not_classified_of_flatOrMulti (M : StationaryModel n)
    (h : (M.negativeModeCount = 0 ∧ ¬ M.IsPositiveDefinite) ∨ 2 ≤ M.negativeModeCount) :
    ¬ (M.IsPositiveDefinite ∨ M.HasTransitionStateSpectrum) := by
  rintro (hpd | hts)
  · rcases h with ⟨-, hnpd⟩ | h2
    · exact hnpd hpd
    · have h0 := negativeModeCount_eq_zero_of_positiveDefinite M hpd
      omega
  · rcases h with ⟨h0, -⟩ | h2
    · obtain ⟨-, hcard⟩ := hts
      omega
    · exact not_hasTransitionStateSpectrum_of_two_le M h2 hts

/-- **Stationary-point classification (umbrella).**  At the stationary geometry
`∇U(q₀) = 0`; a positive definite Hessian makes `q₀` a local minimum; a
nonsingular index-one Hessian makes `q₀` a first-order saddle point; a negative
mode excludes a local minimum; and the two card classes are disjoint.

**驻点分类（总述定理）。** 在驻点几何处 `∇U(q₀) = 0`；正定 Hessian 使 `q₀`
成为局部极小点；非奇异且指数为 1 的 Hessian 使 `q₀` 成为一阶鞍点；存在负模排除
局部极小点；卡片的两类互斥。 -/
theorem stationaryPointClassification (M : StationaryModel n) :
    M.IsStationaryAt M.geometry ∧
      (M.IsPositiveDefinite → M.IsLocalMinimum) ∧
      (M.HasTransitionStateSpectrum → M.IsFirstOrderSaddle) ∧
      (0 < M.negativeModeCount → ¬ M.IsLocalMinimum) ∧
      (M.IsPositiveDefinite → ¬ M.HasTransitionStateSpectrum) :=
  ⟨isStationaryAt_geometry M,
    fun h => isLocalMinimum_of_positiveDefinite M h,
    fun h => isFirstOrderSaddle_of_transitionStateSpectrum M h.1 h.2,
    fun h => not_isLocalMinimum_of_negativeModeCount_pos M h,
    fun h => not_hasTransitionStateSpectrum_of_positiveDefinite M h⟩

end StationaryModel

end PESStat

/-
  Interface copy — RIGHT endpoint / 右侧接口副本

  theory_no : TH-000075 (version 3)
  submission_id : sub_6c2d3cf97c81ca9a1a007757
  origin file : Proofs/Spectrum.lean
  Declarations are reproduced verbatim from the accepted artifact / 声明名与签名保持原样，未作改动。
-/
/-
  TH-000075 — from Hessian eigenvalues to harmonic frequencies.

  Frequency-analysis side of the card: a real harmonic frequency exists exactly
  for non-negative curvatures; a negative eigenvalue has no real frequency and is
  reported as an imaginary frequency; a transition-state spectrum therefore has
  exactly one imaginary frequency and real frequencies for all remaining modes.
  Frequencies are reported in the shared kernel unit `SIUnit.hertz`.

  TH-000075 —— 从 Hessian 本征值到谐振频率。

  卡片的频率分析一侧：实谐振频率恰好对应非负曲率；负本征值没有实频率，以虚频率
  报告；因此过渡态谱恰有一个虚频率，其余模的频率为实。频率使用共享 kernel 单位
  `SIUnit.hertz` 报告。
-/

namespace PESStat

namespace StationaryModel

variable {n : ℕ}

/-- A real harmonic frequency exists exactly for non-negative curvature:
`ω² = c` is solvable in `ℝ` iff `c ≥ 0`.

实谐振频率恰好对应非负曲率：`ω² = c` 在 `ℝ` 中有解当且仅当 `c ≥ 0`。 -/
theorem hasRealHarmonicFrequency_iff_nonneg (c : ℝ) :
    HasRealHarmonicFrequency c ↔ 0 ≤ c := by
  constructor
  · rintro ⟨ω, rfl⟩
    exact sq_nonneg ω
  · intro hc
    exact ⟨Real.sqrt c, Real.sq_sqrt hc⟩

/-- A negative curvature is an imaginary frequency and admits no real harmonic
frequency.

负曲率是虚频率，且不存在实谐振频率。 -/
theorem negativeCurvature_imaginaryFrequency (M : StationaryModel n) (i : Fin n)
    (h : M.curvature i < 0) :
    IsImaginaryFrequency (M.curvature i) ∧ ¬ HasRealHarmonicFrequency (M.curvature i) := by
  refine ⟨h, ?_⟩
  rw [hasRealHarmonicFrequency_iff_nonneg]
  linarith

/-- A positive curvature has a real harmonic frequency.

正曲率存在实谐振频率。 -/
theorem positiveCurvature_realFrequency (M : StationaryModel n) (i : Fin n)
    (h : 0 < M.curvature i) : HasRealHarmonicFrequency (M.curvature i) := by
  rw [hasRealHarmonicFrequency_iff_nonneg]
  linarith

/-- A transition-state spectrum has exactly one imaginary frequency (the unique
negative mode) and real frequencies for every other mode.

过渡态谱恰有一个虚频率（唯一的负模），其余模的频率均为实。 -/
theorem transitionState_spectrum_frequencies (M : StationaryModel n)
    (h : M.HasTransitionStateSpectrum) :
    ∃ i₀ : Fin n,
      IsImaginaryFrequency (M.curvature i₀) ∧
      ¬ HasRealHarmonicFrequency (M.curvature i₀) ∧
      ∀ j : Fin n, j ≠ i₀ →
        0 < M.curvature j ∧ HasRealHarmonicFrequency (M.curvature j) := by
  obtain ⟨i₀, hi₀neg, hpos⟩ := exists_unique_negativeMode M h.1 h.2
  refine ⟨i₀, (negativeCurvature_imaginaryFrequency M i₀ hi₀neg).1,
    (negativeCurvature_imaginaryFrequency M i₀ hi₀neg).2, ?_⟩
  intro j hj
  exact ⟨hpos j hj, positiveCurvature_realFrequency M j (hpos j hj)⟩

/-- The frequency interface converts a numerical value in `Hz` into the shared
coherent-SI `Quantity` of dimension `frequency` and back without loss.

频率接口把以 `Hz` 表示的数值与共享的一致 SI 量（量纲 `frequency`）互相转换且无损。 -/
theorem frequencyUnit_valueIn_ofValue (ν : ℝ) :
    frequencyUnit.valueIn (frequencyUnit.ofValue ν) = ν :=
  ChemLean.Kernel.SIUnit.valueIn_ofValue frequencyUnit ν

end StationaryModel

end PESStat

/-
  Interface copy — RIGHT endpoint / 右侧接口副本

  theory_no : TH-000075 (version 3)
  submission_id : sub_6c2d3cf97c81ca9a1a007757
  origin file : Proofs/Examples.lean
  Declarations are reproduced verbatim from the accepted artifact / 声明名与签名保持原样，未作改动。
-/
/-
  TH-000075 — concrete witnesses for the classification.

  Four two-mode quadratic surfaces at the origin: a minimum `(1, 2)`, a
  first-order saddle `(1, -1)`, a maximum `(-1, -2)`, and a flat surface
  `(0, 1)`.  They witness that the classification is non-vacuous and that
  stationarity alone decides nothing: the same stationary geometry with the same
  vanishing gradient can be a local minimum, a transition state, or neither.

  TH-000075 —— 分类的具体见证。

  原点处的四个二模二次势能面：极小点 `(1, 2)`、一阶鞍点 `(1, -1)`、极大点
  `(-1, -2)` 与平坦面 `(0, 1)`。它们见证分类非空，且仅有驻点条件不能判定任何
  东西：同一驻点几何、同样为零的梯度，可以是局部极小点、过渡态，或两者都不是。
-/

namespace PESStat

namespace StationaryModel

/-- Two-mode minimum witness: curvatures `(1, 2)` at the origin.

二模极小点见证：原点处曲率为 `(1, 2)`。 -/
def minimumExample : StationaryModel 2 where
  level := 0
  geometry := fun _ => 0
  curvature := ![1, 2]

/-- Two-mode first-order saddle witness: curvatures `(1, -1)` at the origin.

二模一阶鞍点见证：原点处曲率为 `(1, -1)`。 -/
def saddleExample : StationaryModel 2 where
  level := 0
  geometry := fun _ => 0
  curvature := ![1, -1]

/-- Two-mode maximum witness: curvatures `(-1, -2)` at the origin.

二模极大点见证：原点处曲率为 `(-1, -2)`。 -/
def maximumExample : StationaryModel 2 where
  level := 0
  geometry := fun _ => 0
  curvature := ![-1, -2]

/-- Two-mode flat witness: curvatures `(0, 1)` at the origin, with a zero mode
along the first coordinate.

二模平坦见证：原点处曲率为 `(0, 1)`，沿第一个坐标存在零模。 -/
def flatExample : StationaryModel 2 where
  level := 0
  geometry := fun _ => 0
  curvature := ![0, 1]

theorem minimumExample_positiveDefinite : minimumExample.IsPositiveDefinite := by
  intro i
  fin_cases i <;> norm_num [minimumExample]

theorem minimumExample_isLocalMinimum : minimumExample.IsLocalMinimum :=
  isLocalMinimum_of_positiveDefinite minimumExample minimumExample_positiveDefinite

theorem saddleExample_transitionStateSpectrum : saddleExample.HasTransitionStateSpectrum := by
  constructor
  · intro i
    fin_cases i <;> norm_num [saddleExample]
  · have hmem : ∀ i : Fin 2,
        (i ∈ Finset.univ.filter (fun j : Fin 2 => saddleExample.curvature j < 0)) ↔ i = 1 := by
      intro i
      fin_cases i
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        norm_num [saddleExample]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        norm_num [saddleExample]
    have h : (Finset.univ.filter (fun i : Fin 2 => saddleExample.curvature i < 0)) = {1} := by
      ext i
      rw [hmem i]
      simp
    simp [negativeModeCount, h]

theorem saddleExample_isFirstOrderSaddle : saddleExample.IsFirstOrderSaddle :=
  isFirstOrderSaddle_of_transitionStateSpectrum saddleExample
    saddleExample_transitionStateSpectrum.1 saddleExample_transitionStateSpectrum.2

theorem saddleExample_not_isLocalMinimum : ¬ saddleExample.IsLocalMinimum :=
  not_isLocalMinimum_of_negativeMode saddleExample ⟨1, by norm_num [saddleExample]⟩

theorem saddleExample_hasImaginaryFrequency :
    ∃ i : Fin 2,
      IsImaginaryFrequency (saddleExample.curvature i) ∧
      ¬ HasRealHarmonicFrequency (saddleExample.curvature i) :=
  ⟨1, negativeCurvature_imaginaryFrequency saddleExample 1 (by norm_num [saddleExample])⟩

theorem maximumExample_negativeDefinite : ∀ i : Fin 2, maximumExample.curvature i < 0 := by
  intro i
  fin_cases i <;> norm_num [maximumExample]

theorem maximumExample_isLocalMaximum : maximumExample.IsLocalMaximum :=
  isLocalMaximum_of_negativeDefinite maximumExample maximumExample_negativeDefinite

theorem maximumExample_not_isLocalMinimum : ¬ maximumExample.IsLocalMinimum :=
  not_isLocalMinimum_of_negativeMode maximumExample ⟨0, by norm_num [maximumExample]⟩

theorem maximumExample_not_firstOrderSaddle : ¬ maximumExample.IsFirstOrderSaddle := by
  rintro ⟨i, -, htrans⟩
  have hex : ∃ j : Fin 2, j ≠ i := by
    fin_cases i
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  obtain ⟨j, hj⟩ := hex
  have hvne : modeDisplacement j 1 ≠ 0 := by
    intro hzero
    have hcoord := congrFun hzero j
    simp [modeDisplacement] at hcoord
  have hzeroi : modeDisplacement j 1 i = 0 := by
    simp [modeDisplacement, Ne.symm hj]
  have hup := htrans _ hvne hzeroi
  rw [potential_add, directionalCurvature_modeDisplacement] at hup
  have hneg : maximumExample.curvature j < 0 := maximumExample_negativeDefinite j
  have hprod : (1 / 2 : ℝ) * (maximumExample.curvature j * 1 ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) (by simpa using hneg)
  linarith

theorem flatExample_not_positiveDefinite : ¬ flatExample.IsPositiveDefinite := by
  intro h
  have h0 := h 0
  norm_num [flatExample] at h0

theorem flatExample_negativeModeCount_zero : flatExample.negativeModeCount = 0 := by
  have hmem : ∀ i : Fin 2,
      ¬ (i ∈ Finset.univ.filter (fun j : Fin 2 => flatExample.curvature j < 0)) := by
    intro i
    fin_cases i
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      norm_num [flatExample]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      norm_num [flatExample]
  have h : (Finset.univ.filter (fun i : Fin 2 => flatExample.curvature i < 0)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _
    simpa [Finset.mem_filter] using hmem i
  simp [negativeModeCount, h]

theorem flatExample_not_classified :
    ¬ (flatExample.IsPositiveDefinite ∨ flatExample.HasTransitionStateSpectrum) :=
  not_classified_of_flatOrMulti flatExample
    (Or.inl ⟨flatExample_negativeModeCount_zero, flatExample_not_positiveDefinite⟩)

/-- **Stationarity alone is insufficient.**  The minimum witness and the maximum
witness share the same stationary geometry `q₀ = 0` with vanishing gradient, yet
one is a local minimum and the other is neither a local minimum nor a
first-order saddle point, so the stationarity condition `∇U(q₀) = 0` alone
establishes neither a minimum nor a transition state.

**仅有驻点条件不足。** 极小点见证与极大点见证共享同一驻点几何 `q₀ = 0` 与为零的
梯度，但一个为局部极小点，另一个既不是局部极小点也不是一阶鞍点；因此仅有驻点条件
`∇U(q₀) = 0` 既不能判定极小点，也不能判定过渡态。 -/
theorem stationarity_alone_insufficient :
    minimumExample.IsStationaryAt minimumExample.geometry ∧
      maximumExample.IsStationaryAt maximumExample.geometry ∧
      minimumExample.IsLocalMinimum ∧
      ¬ maximumExample.IsLocalMinimum ∧
      ¬ maximumExample.IsFirstOrderSaddle :=
  ⟨isStationaryAt_geometry minimumExample, isStationaryAt_geometry maximumExample,
    minimumExample_isLocalMinimum, maximumExample_not_isLocalMinimum,
    maximumExample_not_firstOrderSaddle⟩

end StationaryModel

end PESStat

/-
  Interface copy — RIGHT endpoint / 右侧接口副本

  theory_no : TH-000075 (version 3)
  submission_id : sub_6c2d3cf97c81ca9a1a007757
  origin file : Statements.lean
  Declarations are reproduced verbatim from the accepted artifact / 声明名与签名保持原样，未作改动。
-/
/-
  TH-000075 — Potential-energy-surface stationary-point classification (PESSTAT)
  Statements module: the results claimed by the Theory Card.
  陈述模块：理论卡所声明的结果。

  Theory Card (statement_en): At a stationary nuclear geometry `q₀`,
  `∇U(q₀) = 0`.  Let `H_ij = ∂²U/∂q_i∂q_j` be the Hessian in nonredundant
  internal coordinates with translational and rotational zero modes removed.  If
  `H` is positive definite, `q₀` is a local minimum.  If `H` is nonsingular and
  has exactly one negative eigenvalue with all remaining eigenvalues positive,
  `q₀` is a first-order saddle point and corresponds to a conventional
  transition-state geometry.  Negative eigenvalues produce imaginary harmonic
  frequencies; zero or additional negative modes require a different
  classification, so stationarity alone does not establish either a minimum or a
  transition state.

  Theory Card (statement_zh): 在驻点核几何 `q₀` 处, `∇U(q₀)=0`。设
  `H_ij = ∂²U/∂q_i∂q_j` 为非冗余内坐标中的 Hessian, 并已去除平动与转动零模。
  若 `H` 正定, 则 `q₀` 为局部极小点。若 `H` 非奇异且恰有一个负本征值、其余
  本征值均为正, 则 `q₀` 为一阶鞍点, 对应常规过渡态几何。负本征值产生虚谐振
  频率; 存在零模或更多负模时需另行分类, 因此仅有驻点条件不足以判定极小点或
  过渡态。

  Results / 结果:
  * `stationaryPointClassification` — the primary card statement: stationarity,
    the positive-definite ⇒ minimum and index-one ⇒ first-order saddle clauses,
    the exclusion of minima by negative modes, and disjointness of the classes;
  * `positiveDefinite_isLocalMinimum`, `transitionStateSpectrum_isFirstOrderSaddle`,
    `negativeMode_excludesLocalMinimum`, `positiveDefinite_not_transitionState` —
    the individual card clauses;
  * `negativeCurvature_imaginaryFrequency`, `transitionState_spectrum_frequencies`
    — the frequency-analysis clause (negative modes are imaginary frequencies);
  * `flatOrMulti_not_classified` — zero or additional negative modes fall outside
    the two card classes;
  * `stationarityAloneInsufficient` — stationarity alone decides nothing.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

set_option linter.unusedVariables false

namespace PESStat

variable {n : ℕ}

/-- **Card statement (primary).** At the stationary geometry `∇U(q₀) = 0`; a
positive definite Hessian (in nonredundant internal coordinates, rigid-body zero
modes removed) makes `q₀` a local minimum; a nonsingular Hessian with exactly
one negative eigenvalue and all remaining eigenvalues positive makes `q₀` a
first-order saddle point; a strictly negative eigenvalue count excludes a local
minimum; and the two classes are mutually exclusive.

**卡片主陈述。** 在驻点几何处 `∇U(q₀) = 0`；在去除刚体零模的非冗余内坐标中，
正定 Hessian 使 `q₀` 为局部极小点；非奇异且恰有一个负本征值、其余本征值均为正
的 Hessian 使 `q₀` 为一阶鞍点；负本征值个数为正排除局部极小点；两类互斥。 -/
theorem stationaryPointClassification (S : StationaryModel n) :
    S.IsStationaryAt S.geometry ∧
      (S.IsPositiveDefinite → S.IsLocalMinimum) ∧
      (S.HasTransitionStateSpectrum → S.IsFirstOrderSaddle) ∧
      (0 < S.negativeModeCount → ¬ S.IsLocalMinimum) ∧
      (S.IsPositiveDefinite → ¬ S.HasTransitionStateSpectrum) :=
  StationaryModel.stationaryPointClassification S

/-- A positive definite Hessian yields a local minimum of the potential-energy
surface (card clause 1).

正定 Hessian 使势能面出现局部极小点（卡片第 1 条）。 -/
theorem positiveDefinite_isLocalMinimum (S : StationaryModel n)
    (h : S.IsPositiveDefinite) : S.IsLocalMinimum :=
  StationaryModel.isLocalMinimum_of_positiveDefinite S h

/-- A nonsingular Hessian with exactly one negative eigenvalue and all remaining
eigenvalues positive yields a first-order saddle point, i.e. a conventional
transition-state geometry (card clause 2).

非奇异、恰有一个负本征值且其余本征值均为正的 Hessian 给出一阶鞍点，即常规过渡态
几何（卡片第 2 条）。 -/
theorem transitionStateSpectrum_isFirstOrderSaddle (S : StationaryModel n)
    (h : S.HasTransitionStateSpectrum) : S.IsFirstOrderSaddle :=
  StationaryModel.isFirstOrderSaddle_of_transitionStateSpectrum S h.1 h.2

/-- A first-order saddle point is not a local minimum: the unique unstable mode
provides descending directions arbitrarily close to `q₀`.

一阶鞍点不是局部极小点：唯一的不稳定模在 `q₀` 附近任意近处提供下降方向。 -/
theorem firstOrderSaddle_not_isLocalMinimum (S : StationaryModel n)
    (h : S.IsFirstOrderSaddle) : ¬ S.IsLocalMinimum :=
  StationaryModel.not_isLocalMinimum_of_firstOrderSaddle S h

/-- A nonzero number of negative Hessian eigenvalues excludes a local minimum
(card: negative eigenvalues cannot give an equilibrium minimum).

负 Hessian 本征值个数为正排除局部极小点（卡片：负本征值不能给出平衡极小点）。 -/
theorem negativeMode_excludesLocalMinimum (S : StationaryModel n)
    (h : 0 < S.negativeModeCount) : ¬ S.IsLocalMinimum :=
  StationaryModel.not_isLocalMinimum_of_negativeModeCount_pos S h

/-- A positive definite Hessian never has the transition-state spectrum: minima
and conventional transition states are disjoint classes of stationary points.

正定 Hessian 永不具有过渡态谱：极小点与常规过渡态是互斥的驻点类别。 -/
theorem positiveDefinite_not_transitionState (S : StationaryModel n)
    (h : S.IsPositiveDefinite) : ¬ S.HasTransitionStateSpectrum :=
  StationaryModel.not_hasTransitionStateSpectrum_of_positiveDefinite S h

/-- Negative eigenvalues produce imaginary harmonic frequencies: no real `ω`
solves `ω² = λ_i < 0` (card clause 3, first half).

负本征值产生虚谐振频率：没有实数 `ω` 满足 `ω² = λ_i < 0`（卡片第 3 条前半）。 -/
theorem negativeCurvature_imaginaryFrequency (S : StationaryModel n) (i : Fin n)
    (h : S.curvature i < 0) :
    IsImaginaryFrequency (S.curvature i) ∧
      ¬ HasRealHarmonicFrequency (S.curvature i) :=
  StationaryModel.negativeCurvature_imaginaryFrequency S i h

/-- A transition-state spectrum has exactly one imaginary frequency (the unique
negative mode) and real frequencies on every remaining mode.

过渡态谱恰有一个虚频率（唯一负模），其余模的频率均为实。 -/
theorem transitionState_spectrum_frequencies (S : StationaryModel n)
    (h : S.HasTransitionStateSpectrum) :
    ∃ i₀ : Fin n,
      IsImaginaryFrequency (S.curvature i₀) ∧
        ¬ HasRealHarmonicFrequency (S.curvature i₀) ∧
        ∀ j : Fin n, j ≠ i₀ →
          0 < S.curvature j ∧ HasRealHarmonicFrequency (S.curvature j) :=
  StationaryModel.transitionState_spectrum_frequencies S h

/-- Zero or two-or-more negative modes require a different classification: such
a spectrum is neither the minimum class nor the transition-state class (card
clause 3, second half).

零模或两个及以上负模需要另行分类：这样的谱既不属于极小点类，也不属于过渡态类
（卡片第 3 条后半）。 -/
theorem flatOrMulti_not_classified (S : StationaryModel n)
    (h : (S.negativeModeCount = 0 ∧ ¬ S.IsPositiveDefinite) ∨ 2 ≤ S.negativeModeCount) :
    ¬ (S.IsPositiveDefinite ∨ S.HasTransitionStateSpectrum) :=
  StationaryModel.not_classified_of_flatOrMulti S h

/-- **Stationarity alone is insufficient.**  Two quadratic surfaces with the
same stationary geometry and vanishing gradient — one with curvatures `(1, 2)`
and one with `(-1, -2)` — show that `∇U(q₀) = 0` alone establishes neither a
minimum nor a transition state (card's closing sentence).

**仅有驻点条件不足。** 两个具有相同驻点几何与零梯度的二次势能面——曲率 `(1, 2)`
与曲率 `(-1, -2)`——表明 `∇U(q₀) = 0` 本身既不能判定极小点，也不能判定过渡态
（卡片的结论句）。 -/
theorem stationarityAloneInsufficient :
    StationaryModel.minimumExample.IsStationaryAt StationaryModel.minimumExample.geometry ∧
      StationaryModel.maximumExample.IsStationaryAt StationaryModel.maximumExample.geometry ∧
      StationaryModel.minimumExample.IsLocalMinimum ∧
      ¬ StationaryModel.maximumExample.IsLocalMinimum ∧
      ¬ StationaryModel.maximumExample.IsFirstOrderSaddle :=
  StationaryModel.stationarity_alone_insufficient

/-- The Hessian eigenvalue of a normal mode is the second derivative of the
potential energy along that mode at the stationary geometry (frequency-analysis
link between geometry optimization and Hessian eigenvalues).

简正模的 Hessian 本征值等于驻点几何处沿该模的势能二阶导数（几何优化与 Hessian
本征值之间的频率分析联系）。 -/
theorem hessianEigenvalue_isSecondDerivative (S : StationaryModel n) (i : Fin n) :
    HasDerivAt (fun t : ℝ => t * S.directionalCurvature (StationaryModel.modeDisplacement i 1))
      (S.curvature i) 0 :=
  StationaryModel.secondDerivative_mode S i

end PESStat

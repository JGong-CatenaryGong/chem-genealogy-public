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
import Definitions
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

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

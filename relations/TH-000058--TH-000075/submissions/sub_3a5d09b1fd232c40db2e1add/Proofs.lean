/-
  Relation artifact — TH-000058 (BASIS) × TH-000075 (PESStat).

  Proofs module: the technical lemmas behind the main declaration.

  关系工件 —— TH-000058（BASIS）× TH-000075（PESStat）。
  证明模块：主声明背后的技术引理。

  Toolchain: leanprover/lean4:v4.36.0 (Mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions

namespace ChemRelation

/--
【中文】`Fin 1` 只有一个元素：`i = 0`。

[English] `Fin 1` has a single element: `i = 0`.
-/
theorem fin1_eq_zero (i : Fin 1) : i = 0 := by
  fin_cases i
  rfl

/--
【中文】右侧单模二次势能面在唯一简正模上位移 `t` 处的取值：
`U(q₀ + t e₀) = U₀ + ½ λ₀ t²`（右侧 `PESStat.StationaryModel.potential_add` 与
`directionalCurvature_modeDisplacement`）。

[English] The value of the right one-mode quadratic surface at displacement `t` along its
unique normal mode: `U(q₀ + t e₀) = U₀ + ½ λ₀ t²` (right-hand
`PESStat.StationaryModel.potential_add` and `directionalCurvature_modeDisplacement`).
-/
theorem potential_displacement (M : PESStat.StationaryModel 1) (t : ℝ) :
    M.potential (M.geometry + PESStat.StationaryModel.modeDisplacement (0 : Fin 1) t)
      = M.level + (1 / 2) * (M.curvature 0 * t ^ 2) := by
  rw [PESStat.StationaryModel.potential_add,
    PESStat.StationaryModel.directionalCurvature_modeDisplacement]

/--
【中文】解码定理（无任何桥前提）：任何单模二次模型都解码为左侧的 Gaussian 原初
`BASIS.gauss1D (λ₀/2)`，即 `exp(-(U(q₀+t e₀) - U₀)) = exp(-(λ₀/2) t²)`。这是右侧二次型与
左侧 Gaussian 之间的精确对应。

[English] The decoding theorem (no bridge premise needed): every one-mode quadratic model
decodes to the left Gaussian primitive `BASIS.gauss1D (λ₀/2)`, i.e.
`exp(-(U(q₀+t e₀) - U₀)) = exp(-(λ₀/2) t²)`. This is the exact correspondence between the
right-hand quadratic form and the left-hand Gaussian.
-/
theorem decode_eq_gauss1D (M : PESStat.StationaryModel 1) (t : ℝ) :
    decode M t = BASIS.gauss1D (M.curvature 0 / 2) t := by
  unfold decode BASIS.gauss1D
  rw [potential_displacement]
  congr 1
  ring

/--
【中文】桥前提把解码函数识别为左侧以 `A` 为中心、指数为 `α` 的 Gaussian 原初：
`decodeAt M x = BASIS.gauss1D α (x - A)`。

[English] The bridge premise identifies the decoded function with the left Gaussian primitive
of exponent `α` centred at `A`: `decodeAt M x = BASIS.gauss1D α (x - A)`.
-/
theorem decodeAt_eq_gauss1D_of_bridge {α A : ℝ} {M : PESStat.StationaryModel 1}
    (hB : bridgePremise α A M) (x : ℝ) :
    decodeAt M x = BASIS.gauss1D α (x - A) := by
  unfold decodeAt
  rw [decode_eq_gauss1D, hB.1, hB.2]
  have h : curvatureOfExponent α / 2 = α := by
    unfold curvatureOfExponent
    ring
  rw [h]

/--
【中文】左侧指数正性经桥前提合成右侧正定性：`0 < α` 蕴含 `M.IsPositiveDefinite`
（单模情形下 `M.curvature 0 = 2α > 0`）。

[English] The left exponent positivity composes with the bridge premise into right-hand
positive definiteness: `0 < α` implies `M.IsPositiveDefinite` (in the one-mode case
`M.curvature 0 = 2α > 0`).
-/
theorem bridge_positiveDefinite {α A : ℝ} {M : PESStat.StationaryModel 1}
    (hα : 0 < α) (hB : bridgePremise α A M) : M.IsPositiveDefinite := by
  intro i
  rw [fin1_eq_zero i, hB.1]
  unfold curvatureOfExponent
  linarith

/--
【中文】右侧正定性给出局部极小点（右侧 `PESStat.positiveDefinite_isLocalMinimum`）。

[English] Right-hand positive definiteness yields a local minimum (right-hand
`PESStat.positiveDefinite_isLocalMinimum`).
-/
theorem bridge_isLocalMinimum {α A : ℝ} {M : PESStat.StationaryModel 1}
    (hα : 0 < α) (hB : bridgePremise α A M) : M.IsLocalMinimum :=
  PESStat.positiveDefinite_isLocalMinimum M (bridge_positiveDefinite hα hB)

/--
【中文】右侧正曲率给出实谐振频率（右侧 `PESStat.StationaryModel.positiveCurvature_realFrequency`）。

[English] A right-hand positive curvature yields a real harmonic frequency (right-hand
`PESStat.StationaryModel.positiveCurvature_realFrequency`).
-/
theorem bridge_hasRealHarmonicFrequency {α A : ℝ} {M : PESStat.StationaryModel 1}
    (hα : 0 < α) (hB : bridgePremise α A M) :
    PESStat.HasRealHarmonicFrequency (M.curvature 0) :=
  PESStat.StationaryModel.positiveCurvature_realFrequency M 0
    (bridge_positiveDefinite hα hB 0)

/--
【中文】解码函数与自身的重叠积分严格为正：把 `decodeAt` 改写为左侧 Gaussian 原初后应用
左侧主定理 `BASIS.gto_overlap_integral_closed_form`（`α = β`、`A = B`），闭式
`√(π/(2α))·exp(0)` 严格为正。这是左侧“Gaussian 便于解析求值”在桥接模型上的实例。

[English] The overlap integral of the decoded function with itself is strictly positive:
after rewriting `decodeAt` as the left Gaussian primitive, the left main theorem
`BASIS.gto_overlap_integral_closed_form` (`α = β`, `A = B`) gives the closed form
`√(π/(2α))·exp(0)`, which is strictly positive. This is the instance of the left statement
"Gaussians permit analytical evaluation" on the bridged model.
-/
theorem decodeAt_self_overlap_pos {α A : ℝ} {M : PESStat.StationaryModel 1}
    (hα : 0 < α) (hB : bridgePremise α A M) :
    0 < ∫ x : ℝ, decodeAt M x * decodeAt M x := by
  have hfun : (fun x : ℝ => decodeAt M x * decodeAt M x) =
      fun x => BASIS.gauss1D α (x - A) * BASIS.gauss1D α (x - A) := by
    funext x
    rw [decodeAt_eq_gauss1D_of_bridge hB]
  rw [hfun, BASIS.gto_overlap_integral_closed_form α α A A hα hα]
  exact mul_pos (Real.sqrt_pos.mpr (div_pos Real.pi_pos (by linarith))) (Real.exp_pos _)

/--
【中文】任何单模二次模型的解码函数在其中心（驻点几何）处的导数为 0：这正是右侧的驻点
条件 `∇U(q₀) = 0` 在左侧 Gaussian 上的体现（左侧 `BASIS.deriv_gtoRadial_zero`）。

[English] The decoded function of any one-mode quadratic model has derivative 0 at its centre
(the stationary geometry): this is exactly the right-hand stationarity condition `∇U(q₀) = 0`
transported to the left Gaussian (left-hand `BASIS.deriv_gtoRadial_zero`).
-/
theorem decode_deriv_zero (M : PESStat.StationaryModel 1) :
    deriv (decode M) 0 = 0 := by
  have hfun : decode M = BASIS.gtoRadial (M.curvature 0 / 2) := by
    funext t
    rw [decode_eq_gauss1D]
    rfl
  rw [hfun]
  exact BASIS.deriv_gtoRadial_zero (M.curvature 0 / 2)

/--
【中文】桥前提可满足：`gaussianModel α A` 满足 `bridgePremise α A`。这是主定理非空性的
具体见证来源。

[English] The bridge premise is satisfiable: `gaussianModel α A` satisfies
`bridgePremise α A`. This is the source of the concrete non-vacuity witness of the main theorem.
-/
theorem gaussianModel_bridge (α A : ℝ) : bridgePremise α A (gaussianModel α A) :=
  ⟨rfl, rfl⟩

end ChemRelation

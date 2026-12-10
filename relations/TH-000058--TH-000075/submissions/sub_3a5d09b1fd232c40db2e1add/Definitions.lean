/-
  Relation artifact — TH-000058 (BASIS) × TH-000075 (PESStat).

  Definitions module: bridge premises and the symbol map between the two endpoints.

  关系工件 —— TH-000058（BASIS）× TH-000075（PESStat）。
  定义模块：桥前提与两侧的符号映射。

  【中文】候选空间取“单模”（`n = 1`）的右侧二次势能面模型与左侧一维 Gaussian 原初
  `BASIS.gauss1D α (x - A) = exp(-α (x - A)²)` 之间的对应。桥由两部分组成：
  * 符号映射 `curvatureOfExponent`：左侧 Gaussian 指数 `α` 对应右侧单模曲率 `λ = 2α`；
    左侧 Gaussian 的中心 `A` 对应右侧驻点几何 `q₀`；
  * 解码映射 `decode`：把右侧的二次势能面沿其唯一简正模解码成 `exp(-(U(q₀+t e₀) - U₀))`。
  `bridgePremise` 是显式的桥前提（定理 `ChemRelation.Result` 的显式假设 `hB`），
  `gaussianModel` 给出满足该前提的具体模型，因此桥前提非空。

  [English] The candidate space is the correspondence between the one-mode (`n = 1`)
  quadratic potential-energy-surface model of the right endpoint and the one-dimensional
  Gaussian primitive `BASIS.gauss1D α (x - A) = exp(-α (x - A)²)` of the left endpoint.
  The bridge has two parts:
  * the symbol map `curvatureOfExponent`: the left Gaussian exponent `α` corresponds to the
    right single-mode curvature `λ = 2α`; the Gaussian centre `A` corresponds to the right
    stationary geometry `q₀`;
  * the decoding map `decode`: the quadratic surface of the right endpoint is decoded along
    its unique normal mode as `exp(-(U(q₀+t e₀) - U₀))`.
  `bridgePremise` is the explicit bridge premise (the explicit hypothesis `hB` of the theorem
  `ChemRelation.Result`), and `gaussianModel` is a concrete model satisfying it, so the bridge
  premise is non-empty.

  Toolchain: leanprover/lean4:v4.36.0 (Mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

/--
【中文】符号映射（左侧 → 右侧）：Gaussian 指数 `α` 对应单模二次模型的曲率 `λ = 2α`。
`α` 的正性等价于 `λ` 的正性，这正是右侧分类所依赖的唯一谱数据。

[English] Symbol map (left → right): the Gaussian exponent `α` corresponds to the curvature
`λ = 2α` of the one-mode quadratic model. Positivity of `α` is equivalent to positivity of
`λ`, which is the only spectral datum the right-hand classification depends on.
-/
noncomputable def curvatureOfExponent (α : ℝ) : ℝ := 2 * α

/--
【中文】桥接模型：把左侧的一维 Gaussian 原初 `exp(-α (x - A)²)` 对应到右侧的单模二次
势能面模型（能级取 0，驻点几何取 `A`，唯一简正模的曲率取 `2α`）。

[English] The bridged model: the one-dimensional Gaussian primitive `exp(-α (x - A)²)` of the
left endpoint is mapped to the one-mode quadratic potential-energy-surface model of the right
endpoint (level 0, stationary geometry `A`, curvature `2α` on the unique normal mode).
-/
noncomputable def gaussianModel (α A : ℝ) : PESStat.StationaryModel 1 where
  level := 0
  geometry := fun _ => A
  curvature := fun _ => curvatureOfExponent α

/--
【中文】解码映射：把右侧单模二次势能面沿其唯一简正模位移 `t` 处的势能差解码为
`exp(-(U(q₀ + t e₀) - U₀))`。`ChemRelation.decode_eq_gauss1D` 证明该解码恰为左侧的
Gaussian 原初 `BASIS.gauss1D (λ/2)`。

[English] The decoding map: the potential difference of the right one-mode quadratic surface
at displacement `t` along its unique normal mode is decoded as `exp(-(U(q₀ + t e₀) - U₀))`.
`ChemRelation.decode_eq_gauss1D` proves that this decoding is exactly the left Gaussian
primitive `BASIS.gauss1D (λ/2)`.
-/
noncomputable def decode (M : PESStat.StationaryModel 1) (t : ℝ) : ℝ :=
  Real.exp (-(M.potential (M.geometry + PESStat.StationaryModel.modeDisplacement (0 : Fin 1) t)
    - M.level))

/--
【中文】绝对坐标 `x` 下的解码函数：`decodeAt M x = decode M (x - q₀)`，即以驻点几何为
原点的解码值平移到坐标 `x`。

[English] The decoded function in the absolute coordinate `x`: `decodeAt M x = decode M (x - q₀)`,
i.e. the decoded value with the stationary geometry taken as the origin.
-/
noncomputable def decodeAt (M : PESStat.StationaryModel 1) (x : ℝ) : ℝ :=
  decode M (x - M.geometry 0)

/--
【中文】桥前提（显式假设）：单模模型 `M` 的唯一简正模曲率等于 `2α`，驻点几何等于 `A`。
这是 `ChemRelation.Result` 的显式假设 `hB`；`ChemRelation.gaussianModel_bridge` 证明它可满足
（`gaussianModel α A` 即为见证），因此主定理不是空前提的假证明。

[English] The bridge premise (explicit hypothesis): the unique normal-mode curvature of the
one-mode model `M` equals `2α` and its stationary geometry equals `A`. This is the explicit
hypothesis `hB` of `ChemRelation.Result`; `ChemRelation.gaussianModel_bridge` proves that it is
satisfiable (witnessed by `gaussianModel α A`), so the main theorem is not a vacuous proof.
-/
def bridgePremise (α A : ℝ) (M : PESStat.StationaryModel 1) : Prop :=
  M.curvature 0 = curvatureOfExponent α ∧ M.geometry 0 = A

end ChemRelation

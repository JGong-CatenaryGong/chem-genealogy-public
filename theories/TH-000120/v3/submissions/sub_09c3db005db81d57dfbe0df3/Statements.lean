/-
  Theory TH-000120 — RAOULT
  Statements.lean — 卡片陈述的公开定理接口 / public theorem interface for the card

  【中文】本模块是面向关系分析与人阅读的陈述层，逐条对应 Theory Card：
  1. 理想溶液化学势律 `μ_i = μ_i^* + R T ln x_i`（`IdealSolution.mu_eq`，定义接口）；
  2. 理想蒸气 + 化学平衡 ⇒ Raoult 定律 `p_i = x_i p_i^*`（主定理 `raoultLaw`）；
  3. 理想混合：`Δ_mix H = 0`、`Δ_mix S = -R ∑ n_i ln x_i ≥ 0`、
     `Δ_mix G = R T ∑ n_i ln x_i ≤ 0`，且 `Δ_mix G = Δ_mix H - T Δ_mix S`
     （主定理 `Mixture.mixingLaws`）；
  4. 非退化组成（至少两个正物质的量）下 `Δ_mix S > 0`、`Δ_mix G < 0`
     （主定理 `Mixture.mixingLaws_strict`）；
  5. 化学势的对数依赖在全范围内由严格单调性与 `x → 0⁺` 时趋于 `-∞` 的极限刻画
     （`idealChemicalPotential_strictMonoOn`、`idealChemicalPotential_tendsto_atBot`）。

  [English] This module is the statement layer for relation analysis and human readers,
  mirroring the Theory Card clause by clause:
  1. the ideal-solution chemical-potential law `μ_i = μ_i^* + R T ln x_i`
     (`IdealSolution.mu_eq`, definitional interface);
  2. ideal vapor + chemical equilibrium ⇒ Raoult's law `p_i = x_i p_i^*`
     (primary theorem `raoultLaw`);
  3. ideal mixing: `Δ_mix H = 0`, `Δ_mix S = -R ∑ n_i ln x_i ≥ 0`,
     `Δ_mix G = R T ∑ n_i ln x_i ≤ 0`, and `Δ_mix G = Δ_mix H - T Δ_mix S`
     (main theorem `Mixture.mixingLaws`);
  4. for nondegenerate compositions (at least two positive amounts), `Δ_mix S > 0` and
     `Δ_mix G < 0` (main theorem `Mixture.mixingLaws_strict`);
  5. the logarithmic composition dependence over the full range is captured by strict
     monotonicity and the `x → 0⁺` limit `-∞` (`idealChemicalPotential_strictMonoOn`,
     `idealChemicalPotential_tendsto_atBot`).
-/
import Proofs

namespace Raoult

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- 【中文】**主定理（Raoult 定律）**：设 `S` 为固定 `T`、`p` 的理想溶液，
`V` 为同一 `T` 下的理想蒸气。若纯组元化学势匹配 `ν_i^* = μ_i^*`、化学平衡 `μ_i = ν_i`
且 `x_i > 0`，则 `p_i = x_i p_i^*`。

[English] **Primary theorem (Raoult's law)**: let `S` be an ideal solution at fixed `T`, `p`
and `V` an ideal vapor at the same `T`. If the pure-component chemical potentials match,
`ν_i^* = μ_i^*`, chemical equilibrium holds, `μ_i = ν_i`, and `x_i > 0`, then
`p_i = x_i p_i^*`. -/
theorem raoultLaw (S : IdealSolution ι) (V : IdealVapor ι)
    (hR : V.R = S.R) (hT : V.T = S.T)
    (hPure : ∀ i, V.nuStar i = S.muStar i)
    (hEq : ∀ i, S.mu i = V.nu i)
    (hx : ∀ i, 0 < S.x i) (i : ι) :
    V.partialPressure i = S.x i * V.vaporPressure i := by
  -- Rewrite the solution law in the vapor's `R`, `T`.
  have hEq' : ∀ j, S.muStar j + V.R * V.T * Real.log (S.x j) = V.nu j := by
    intro j
    rw [← hEq j, IdealSolution.mu_eq, hR, hT]
  exact raoultLaw_explicit (x := S.x) (muStar := S.muStar) (nu := V.nu) (nuStar := V.nuStar)
    (p := V.partialPressure) (pStar := V.vaporPressure) (R := V.R) (T := V.T)
    V.R_pos V.T_pos hx V.partialPressure_pos V.vaporPressure_pos V.nu_eq hPure hEq' i

namespace Mixture

/-- 【中文】**主定理（理想混合热力学）**：`Δ_mix H = 0`、
`Δ_mix S = -R ∑ n_i ln x_i ≥ 0`、`Δ_mix G = R T ∑ n_i ln x_i ≤ 0`，且
`Δ_mix G = Δ_mix H - T Δ_mix S`。

[English] **Main theorem (ideal mixing thermodynamics)**: `Δ_mix H = 0`,
`Δ_mix S = -R ∑ n_i ln x_i ≥ 0`, `Δ_mix G = R T ∑ n_i ln x_i ≤ 0`, and
`Δ_mix G = Δ_mix H - T Δ_mix S`. -/
theorem mixingLaws (M : Mixture ι) :
    M.mixingEnthalpy = 0 ∧
    M.mixingEntropy = -M.R * ∑ i, M.n i * Real.log (M.moleFraction i) ∧
    M.mixingGibbs = M.R * M.T * ∑ i, M.n i * Real.log (M.moleFraction i) ∧
    M.mixingGibbs = M.mixingEnthalpy - M.T * M.mixingEntropy ∧
    0 ≤ M.mixingEntropy ∧ M.mixingGibbs ≤ 0 :=
  ⟨M.mixingEnthalpy_eq_zero, M.mixingEntropy_eq, M.mixingGibbs_eq,
   M.mixingGibbs_eq_enthalpy_sub_T_entropy, M.mixingEntropy_nonneg, M.mixingGibbs_nonpos⟩

/-- 【中文】**主定理（非退化混合的严格性）**：至少两个组元有非零物质的量时，
`Δ_mix S > 0` 且 `Δ_mix G < 0`。

[English] **Main theorem (strictness for nondegenerate mixing)**: when at least two
components have positive amounts, `Δ_mix S > 0` and `Δ_mix G < 0`. -/
theorem mixingLaws_strict (M : Mixture ι)
    (h2 : ∃ i j, i ≠ j ∧ 0 < M.n i ∧ 0 < M.n j) :
    0 < M.mixingEntropy ∧ M.mixingGibbs < 0 :=
  ⟨M.mixingEntropy_pos_of_two h2, M.mixingGibbs_neg_of_two h2⟩

end Mixture

end Raoult

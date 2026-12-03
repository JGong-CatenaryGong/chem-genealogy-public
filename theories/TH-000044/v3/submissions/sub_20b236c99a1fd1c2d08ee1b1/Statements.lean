import Proofs

/-!
# 陈述层：卡片陈述的 Lean 定理 / Statement layer: the card statements as Lean theorems

【中文】本模块给出面向关系分析的公开接口。`langmuir_isotherm` 是主定理，逐条对应卡片陈述：
1. 由 `K = k_a / k_d > 0`、`P ≥ 0` 与动态平衡 `k_a·P·(1 - θ) = k_d·θ` 推出 `θ = θ(P)`；
2. `0 ≤ θ(P) < 1`（`P ≥ 0`）；
3. `θ` 在 `P ≥ 0` 上严格递增；
4. `θ(P)/P → K`（`P → 0⁺`）；
5. `lim_{P→∞} θ(P) = 1`；
6. `P > 0` 时 `P/θ = 1/K + P`。

`langmuir_isotherm_of_preEquilibrium` 把主定理实例化到 kernel 的
`ChemLean.Kernel.PreEquilibriumApprox`（其 `K_eq = kForward / kReverse` 即卡片中的 `K = k_a / k_d`，
`K_eq_pos` 即 `K > 0`）。

[English] This module is the public interface for relation analysis. `langmuir_isotherm` is the
primary theorem; its components mirror the card statement one by one:
1. `K = k_a / k_d > 0`, `P ≥ 0` and the kinetic balance `k_a·P·(1 - θ) = k_d·θ` yield `θ = θ(P)`;
2. `0 ≤ θ(P) < 1` (`P ≥ 0`);
3. `θ` is strictly increasing on `P ≥ 0`;
4. `θ(P)/P → K` as `P → 0⁺`;
5. `lim_{P→∞} θ(P) = 1`;
6. `P/θ = 1/K + P` for `P > 0`.

`langmuir_isotherm_of_preEquilibrium` instantiates the primary theorem on the kernel structure
`ChemLean.Kernel.PreEquilibriumApprox`, whose `K_eq = kForward / kReverse` is the card's
`K = k_a / k_d` and whose field `K_eq_pos` is `K > 0`.
-/

namespace Langmuir

open Filter

/--
【中文】卡片的"由此有……"部分：对每个 `K > 0`，`θ` 满足界 `0 ≤ θ(P) < 1`（`P ≥ 0`）、在
`[0, ∞)` 上严格递增、低压极限 `θ(P)/P → K`（`P → 0⁺`）、饱和极限 `lim_{P→∞} θ(P) = 1`，
以及 `P > 0` 时的线性化关系 `P/θ = 1/K + P`。

[English] The "Then …" part of the card: for every `K > 0`, `θ` satisfies the bounds
`0 ≤ θ(P) < 1` (`P ≥ 0`), is strictly increasing on `[0, ∞)`, has the low-pressure limit
`θ(P)/P → K` (`P → 0⁺`), the saturation limit `lim_{P→∞} θ(P) = 1`, and the linearized relation
`P/θ = 1/K + P` for `P > 0`.
-/
theorem langmuir_consequences {K : ℝ} (hK : 0 < K) :
    (∀ P : ℝ, 0 ≤ P → 0 ≤ theta K P ∧ theta K P < 1) ∧
    StrictMonoOn (theta K) (Set.Ici 0) ∧
    Tendsto (fun P => theta K P / P) (nhdsWithin 0 (Set.Ioi 0)) (nhds K) ∧
    Tendsto (theta K) atTop (nhds 1) ∧
    (∀ P : ℝ, 0 < P → P / theta K P = 1 / K + P) :=
  ⟨fun P hP => ⟨theta_nonneg (P := P) hK hP, theta_lt_one (P := P) hK hP⟩,
   theta_strictMonoOn hK,
   tendsto_theta_div_P_nhdsWithin hK,
   tendsto_theta_atTop hK,
   fun P hP => theta_linearization (P := P) hK hP⟩

/--
【中文】**主定理（Langmuir 吸附等温式）。** 设吸附/脱附速率常数为 `k_a`、`k_d`，平衡常数
`K = k_a / k_d > 0`，压力 `P ≥ 0`。在等价独立位点、无横向相互作用的单分子层吸附模型中，
吸附速率与脱附速率相等：`k_a·P·(1 - θ) = k_d·θ`。由此推出 `θ(P) = K·P / (1 + K·P)`；
进而 `0 ≤ θ(P) < 1`，`θ` 在 `P ≥ 0` 上严格递增，`θ(P)/P → K`（`P → 0⁺`），
`lim_{P→∞} θ(P) = 1`，且 `P > 0` 时 `P/θ = 1/K + P`。

[English] **Primary theorem (Langmuir adsorption isotherm).** Let `k_a`, `k_d` be the adsorption and
desorption rate constants, `K = k_a / k_d > 0` the equilibrium constant and `P ≥ 0` the pressure.
Under monolayer adsorption on equivalent independent sites without lateral interactions the
adsorption rate equals the desorption rate, `k_a·P·(1 - θ) = k_d·θ`. This yields
`θ(P) = K·P / (1 + K·P)`; consequently `0 ≤ θ(P) < 1`, `θ` is strictly increasing on `P ≥ 0`,
`θ(P)/P → K` as `P → 0⁺`, `lim_{P→∞} θ(P) = 1`, and `P/θ = 1/K + P` for `P > 0`.
-/
theorem langmuir_isotherm (ka kd K : ℝ) (hK : 0 < K) (hKdef : K = ka / kd) :
    (∀ P θ : ℝ, 0 ≤ P → ka * P * (1 - θ) = kd * θ → θ = theta K P) ∧
    (∀ P : ℝ, 0 ≤ P → 0 ≤ theta K P ∧ theta K P < 1) ∧
    StrictMonoOn (theta K) (Set.Ici 0) ∧
    Tendsto (fun P => theta K P / P) (nhdsWithin 0 (Set.Ioi 0)) (nhds K) ∧
    Tendsto (theta K) atTop (nhds 1) ∧
    (∀ P : ℝ, 0 < P → P / theta K P = 1 / K + P) :=
  ⟨fun P θ hP hbal => theta_eq_of_balance (P := P) (θ := θ) hK hKdef hP hbal,
   langmuir_consequences hK⟩

/--
【中文】kernel 实例化：对 kernel 的 `PreEquilibriumApprox`（`kForward = k_a`、`kReverse = k_d`，
均为正），`M.K_eq = M.kForward / M.kReverse` 恰为卡片中的 `K = k_a / k_d`，且 `0 < M.K_eq`。

[English] Kernel instantiation: for a kernel `PreEquilibriumApprox` (`kForward = k_a`,
`kReverse = k_d`, both positive), `M.K_eq = M.kForward / M.kReverse` is exactly the card's
`K = k_a / k_d`, and `0 < M.K_eq`.
-/
theorem langmuir_isotherm_of_preEquilibrium (M : ChemLean.Kernel.PreEquilibriumApprox) :
    (∀ P θ : ℝ, 0 ≤ P → M.kForward * P * (1 - θ) = M.kReverse * θ → θ = theta M.K_eq P) ∧
    (∀ P : ℝ, 0 ≤ P → 0 ≤ theta M.K_eq P ∧ theta M.K_eq P < 1) ∧
    StrictMonoOn (theta M.K_eq) (Set.Ici 0) ∧
    Tendsto (fun P => theta M.K_eq P / P) (nhdsWithin 0 (Set.Ioi 0)) (nhds M.K_eq) ∧
    Tendsto (theta M.K_eq) atTop (nhds 1) ∧
    (∀ P : ℝ, 0 < P → P / theta M.K_eq P = 1 / M.K_eq + P) :=
  langmuir_isotherm M.kForward M.kReverse M.K_eq M.K_eq_pos rfl

/--
【中文】非平凡性见证：主定理在具体模型 `k_a = k_d = 1`（从而 `K = 1`）上可直接实例化。

[English] Non-triviality witness: the primary theorem instantiates on the concrete model
`k_a = k_d = 1` (hence `K = 1`).
-/
theorem langmuir_isotherm_unit_constants :
    (∀ P θ : ℝ, 0 ≤ P → (1 : ℝ) * P * (1 - θ) = 1 * θ → θ = theta 1 P) ∧
    (∀ P : ℝ, 0 ≤ P → 0 ≤ theta 1 P ∧ theta 1 P < 1) ∧
    StrictMonoOn (theta 1) (Set.Ici 0) ∧
    Tendsto (fun P => theta 1 P / P) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
    Tendsto (theta 1) atTop (nhds 1) ∧
    (∀ P : ℝ, 0 < P → P / theta 1 P = 1 / (1 : ℝ) + P) :=
  langmuir_isotherm 1 1 1 one_pos (by norm_num)

end Langmuir

/-
  Theory TH-000125 — Nernst Heat Theorem and the Third Law
  Public statements.

  The model is the one fixed in `Definitions.lean`: a condensed phase is a
  finite microstate spectrum with an attained ground energy, occupations are the
  normalized Boltzmann weights at inverse temperature `β = 1/(k_B T)`, and the
  entropy is `S = -k_B ∑_i p_i ln p_i`.  The public results are:

  * `THIRD.third_limit_entropy` (primary): for any phase with ground-state
    degeneracy `g₀`, `S(T) → k_B ln g₀` as `T → 0⁺`;
  * `THIRD.third_perfect_crystal_zero_entropy`: if `g₀ = 1`, then
    `S(T) → 0` as `T → 0⁺`, the perfect-crystal absolute-entropy statement;
  * `THIRD.third_nernst_delta_entropy`: for an isothermal transformation between
    two perfect crystals with nondegenerate ground states, `ΔS_T → 0` as
    `T → 0⁺`, the Nernst heat theorem;
  * `THIRD.third_residual_entropy_pos` and
    `THIRD.third_residual_entropy_ne_zero`: if `g₀ ≥ 2`, the limiting entropy
    `k_B ln g₀` is strictly positive and non-zero, so the perfect-crystal
    zero-entropy statement fails for such a system;
  * `THIRD.third_entropy_nonneg`: the entropy is non-negative at every positive
    temperature;
  * `THIRD.witness_gapped_nonattainment`: in the gapped perfect-crystal witness
    the entropy is strictly positive at every `T > 0`, so the zero limiting
    value is not attained at finite temperature.

  Together these give the card's limits, its perfect-crystal specialisation, its
  residual-entropy branch, and the observation that the law is about limits:
  it does not by itself provide a finite-time cooling protocol to `T = 0`.

  理论卡 TH-000125 —— Nernst 热定理与热力学第三定律，公开陈述。

  模型由 `Definitions.lean` 固定：凝聚相是具有被取到基态能量的有限微观态谱，
  占据数为逆温度 `β = 1/(k_B T)` 下归一化的 Boltzmann 权重，熵为
  `S = -k_B ∑_i p_i ln p_i`。公开结果为：

  * `THIRD.third_limit_entropy`（主结果）：对基态简并度 `g₀` 的任意相，
    `T → 0⁺` 时 `S(T) → k_B ln g₀`；
  * `THIRD.third_perfect_crystal_zero_entropy`：若 `g₀ = 1`，则 `T → 0⁺` 时
    `S(T) → 0`，即完美晶体绝对熵表述；
  * `THIRD.third_nernst_delta_entropy`：两个基态非简并完美晶体之间的等温转变满足
    `T → 0⁺` 时 `ΔS_T → 0`，即 Nernst 热定理；
  * `THIRD.third_residual_entropy_pos` 与 `THIRD.third_residual_entropy_ne_zero`：
    若 `g₀ ≥ 2`，极限熵 `k_B ln g₀` 严格为正且非零，故完美晶体零熵表述对此类体系
    不成立；
  * `THIRD.third_entropy_nonneg`：任意正温度下熵非负；
  * `THIRD.witness_gapped_nonattainment`：在有能隙完美晶体见证中，任意 `T > 0`
    时熵严格为正，故零极限值在有限温度下取不到。

  这些结果共同给出理论卡的极限、其完美晶体特例、其剩余熵分支，以及"该定律讨论
  极限"这一观察：它本身不提供达到 `T = 0` 的有限时间降温方案。
-/
import Proofs

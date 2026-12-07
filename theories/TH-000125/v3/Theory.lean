/-
  Theory TH-000125 — Nernst Heat Theorem and the Third Law
  Root module.

  The card states that the third law constrains the low-temperature limit of
  entropy changes in condensed systems: for an isothermal transformation between
  condensed phases in internal equilibrium, `ΔS_T → 0` as `T → 0` under the
  perfect-crystal equilibrium assumptions; for a perfect crystal with a
  nondegenerate ground state the stronger absolute-entropy statement is
  `S(T) → 0`; and if the accessible ground-state manifold has degeneracy `g₀`
  that remains in equilibrium, the limiting statistical entropy is
  `S(0) = k_B ln g₀`.  Glasses and frozen-in disorder need not satisfy the
  perfect-crystal zero-entropy statement, and the law concerns limits and
  equilibrium state spaces rather than a finite-time cooling protocol reaching
  `T = 0`.

  The artifact gives these statements the following precise form.  A condensed
  phase is a finite microstate spectrum `E : ι → ℝ` with an attained minimal
  energy `E₀`.  At inverse temperature `β = 1/(k_B T)` the occupations are
  `p_i = exp(-β E_i) / Z(β)` with `Z(β) = ∑_i exp(-β E_i)`, and the entropy is
  the Gibbs form `S = -k_B ∑_i p_i ln p_i`.  The primary theorem
  `THIRD.third_limit_entropy` proves `S(T) → k_B ln g₀` as `T → 0⁺`, where `g₀`
  is the number of ground microstates.  The perfect-crystal statement
  (`g₀ = 1`, hence `S(T) → 0`) and the Nernst statement (`ΔS_T → 0` for two
  perfect crystals) follow, and `g₀ ≥ 2` yields a strictly positive, non-zero
  limiting residual entropy.  A gapped perfect-crystal witness shows the zero
  value is not attained at any positive temperature.

  The Boltzmann weights, partition function, and occupation probabilities are
  the kernel's `ChemLean.Kernel.DiscreteEnsemble` data with unit degeneracies,
  and energies and entropies are tagged with `Dimension.energy` and
  `Dimension.entropy`.  The canonical-equilibrium model itself, the persistence
  of equilibrium up to `T = 0`, the exclusion of frozen-in disorder, and the
  dynamical unattainability of `T = 0` are premises rather than derived claims;
  they are recorded in `report.json`.

  理论卡 TH-000125 —— Nernst 热定理与热力学第三定律，根模块。

  理论卡指出：热力学第三定律约束凝聚体系熵变的低温极限。在完美晶体平衡假设下，
  处于内部平衡的凝聚相之间发生等温转变时，`T → 0` 则 `ΔS_T → 0`；对基态非简并的
  完美晶体，更强的绝对熵表述为 `S(T) → 0`；若可及基态流形具有仍在平衡中保持的
  简并度 `g₀`，则极限统计熵为 `S(0) = k_B ln g₀`。玻璃与冻结无序体系不必满足完美
  晶体零熵表述；该定律讨论极限和平衡状态空间，而不是在有限时间内达到 `T = 0` 的
  降温方案。

  本工件把这些陈述落实为如下精确形式。凝聚相是具有被取到最小能量 `E₀` 的有限微观态
  谱 `E : ι → ℝ`。在逆温度 `β = 1/(k_B T)` 下占据数为
  `p_i = exp(-β E_i) / Z(β)`（`Z(β) = ∑_i exp(-β E_i)`），熵取 Gibbs 形式
  `S = -k_B ∑_i p_i ln p_i`。主定理 `THIRD.third_limit_entropy` 证明 `T → 0⁺` 时
  `S(T) → k_B ln g₀`，其中 `g₀` 为基态微观态数目。完美晶体表述（`g₀ = 1`，故
  `S(T) → 0`）与 Nernst 陈述（两个完美晶体的 `ΔS_T → 0`）由之推出；`g₀ ≥ 2` 给出
  严格为正、非零的极限剩余熵。有能隙完美晶体见证表明零值在任何正温度下都取不到。

  Boltzmann 权重、配分函数与占据概率是 kernel 的
  `ChemLean.Kernel.DiscreteEnsemble` 在单位简并度下的数据，能量与熵分别用
  `Dimension.energy` 与 `Dimension.entropy` 标注。正则平衡模型本身、平衡直到
  `T = 0` 的保持、冻结无序的排除，以及 `T = 0` 的动力学不可达到性都是前提而非
  推出的结论；它们记录在 `report.json` 中。
-/
import Definitions
import Proofs
import Statements

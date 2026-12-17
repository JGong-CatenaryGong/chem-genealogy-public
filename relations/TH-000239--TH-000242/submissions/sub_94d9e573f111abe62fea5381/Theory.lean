/-
  Entry module for the relation between TH-000239 (EXCIMERKIN: Dynamic
  Excimer Formation and Delayed Long-Wavelength Emission) and TH-000242
  (ESIPT: Excited-State Intramolecular Proton Transfer Population and
  Isotope-Dependent Yield).

  The relation is `modelEquivalence` on the shared irreversible two-state
  first-order population network

    X' = -(a + b) X,   Y' = b X - c Y,   X(0) = N0,   Y(0) = 0,

  with left names `(X, Y, a, b, c) = (N_M, N_D, kM, kfM, kD)` and right names
  `(X, Y, a, b, c) = (N, T, k_N, k_PT, k_T)`, under the explicit bridge
  premise `ChemRelation.bridgePremise p kM kfM kD` (`kM = p.k_N`,
  `kfM = p.k_PT`, `kD = p.k_T`).

  Summary of proved content (`ChemRelation.Result`):

  * `ChemRelation.gamma_eq` and
    `ChemRelation.formationYield_eq_branchYield`: `Γ` and the branch yield
    `kfM / (kM + kfM)` agree on both sides;
  * `ChemRelation.monomerPopulation_eq_normalPop` and
    `ChemRelation.excimerPopulationNondeg_eq_tautomerPop`: the closed-form
    trajectories coincide pointwise for every `t`;
  * `ChemRelation.isExcimerSolution_iff_rightSolution`: the two ODE solution
    predicates are equivalent;
  * `ChemRelation.right_solution_unique` and
    `ChemRelation.right_solution_exists`: the right ODE system inherits
    uniqueness and existence of the explicit solution pair from the left
    theorems;
  * `ChemRelation.delayed_onset_transfer` and
    `ChemRelation.formation_then_decay_transfer`: delayed onset with positive
    slope and formation-then-decay transfer between the interfaces;
  * `ChemRelation.unique_maximum_transfer`: the left unique-peak-time theorem
    transfers to the right tautomer trajectory;
  * `ChemRelation.integrated_flux_transfer`,
    `ChemRelation.photon_count_transfer` and
    `ChemRelation.isotope_formationYield`: the right integrated branch yield,
    emitted-photon count and isotope comparison transfer to the left model;
  * `ChemRelation.degenerate_branch_form`: the left degenerate `Γ = k_D`
    formula in the right parameter language (outside the right
    formalization's nondegenerate domain `Γ ≠ k_T`).

  Non-empty concrete witness: `ChemRelation.Witness.witness_Result`
  (`p = ESIPT.witnessParams`, `kM = kfM = kD = 1`, `N0 = 1`), with numerical
  checks in `ChemRelation.Witness.witness_values` and
  `ChemRelation.Witness.witness_unique_maximum`.

  Boundary/exclusion lemmas: `ChemRelation.Witness.boundary_mapping_fails`
  exhibits concrete distinguishability when the bridge fails (at `t = 1`,
  left `exp(-3)` versus right `exp(-2)`), and
  `ChemRelation.Witness.boundary_degenerate_not_covered` shows the left
  degenerate branch lies outside the right nondegenerate domain.

  入口模块：TH-000239（EXCIMERKIN）与 TH-000242（ESIPT）的关系为共享不可逆
  两态一级布居网络上的 `modelEquivalence`（模型内等价），显式桥前提为速率对齐
  `ChemRelation.bridgePremise p kM kfM kD`（`kM = p.k_N`、`kfM = p.k_PT`、
  `kD = p.k_T`）。主要结果包括：`Γ` 与分支产率对齐；闭式轨迹逐点一致；ODE
  谓词等价；右系统继承解唯一性与存在性；延迟形成与“先形成后衰减”互相迁移；
  左唯一极大值定理迁移到右互变异构形轨迹；右积分产率、发射光子数与同位素比较
  迁移到左激基缔合物模型；以及左简并分支 `Γ = k_D` 在右参数语言中的形式。
  非空见证由 `ChemRelation.Witness.witness_Result` 给出；桥失效可区分性由
  `ChemRelation.Witness.boundary_mapping_fails` 给出，简并分支超出右工件适用域
  由 `ChemRelation.Witness.boundary_degenerate_not_covered` 给出。
-/
import Statements

/-
  Entry module for the relation between TH-000234 (RIMCONF: Restriction of
  Intramolecular Motion by Accessible-Configuration Confinement) and
  TH-000236 (NCVR: Non-CI Vibronic Relaxation and Franck–Condon-Weighted
  Nonradiative Rates).

  The result is a **conditional composition** proved in `Statements.lean` as
  `ChemRelation.Result`.  The candidate space contains:

  * a left-hand RIMCONF hard-confinement model `M` (`Dagg ⊆ Dsol`,
    `F(q) ≥ F_R` on `Dsol`, shared `A, k_B, T > 0`);
  * two right-hand NCVR golden-rule environments `Eagg`, `Esol` with shared
    `γ > 0`, `V ≠ 0`, and a shared radiative rate `k_r > 0`;
  * the explicit rate-identification bridge
    `B : ChemRelation.RateBridge M Eagg Esol A kB T` (BP1), which identifies
    the two nonradiative rate constants of the selected funnel;
  * the strict-confinement premise `ChemRelation.StrictRateOrder` (BP2).

  The main declaration yields the left-hand rate inequality
  `k(Dagg) ≤ k(Dsol)`, its right-hand rate counterpart, the non-strict
  quantum-yield comparison `Φ_sol ≤ Φ_agg`, and — conditionally on BP2 — the
  strict chain `W_agg < W_sol`, `k_nr,agg < k_nr,sol`, `Φ_sol < Φ_agg`.
  The strict premise is not derivable from the left-hand accepted hypotheses,
  as shown by the no-confinement witness (`ChemRelation.Witness.witnessNoStrict_not_strict`).
  Helpers are in `Proofs.lean`; the accepted interface copies are in
  `Proofs/LeftInterface.lean` and `Proofs/RightInterface.lean`; concrete
  witnesses are in `ChemRelation.Witness`.

  本文件是 TH-000234（RIMCONF）与 TH-000236（NCVR）关系的入口模块。主结果
  为由 `ChemRelation.Result` 证明的**条件组合**：候选空间包含左侧硬约束
  模型 `M`、右侧两个黄金规则环境（共享 `γ>0`、`V≠0` 与辐射速率 `k_r>0`）、
  显式速率识别桥 `ChemRelation.RateBridge`（BP1）以及严格约束前提
  `ChemRelation.StrictRateOrder`（BP2）。主声明给出左侧速率不等式、右侧
  速率对应、非严格产率比较 `Φ_sol ≤ Φ_agg`，并在 BP2 下给出严格链
  `W_agg < W_sol`、`k_nr,agg < k_nr,sol`、`Φ_sol < Φ_agg`。无严格性见证说明
  BP2 不能由左侧已接受假设推出。辅助引理在 `Proofs.lean`；双方接口副本在
  `Proofs/LeftInterface.lean` 与 `Proofs/RightInterface.lean`；具体见证在
  `ChemRelation.Witness`。
-/
import Proofs
import Statements

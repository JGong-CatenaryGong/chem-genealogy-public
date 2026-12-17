/-
  Entry module for the relation between TH-000241 (Herzberg–Teller Non-Condon
  Radiative Activation of a Dark State) and TH-000232 (Photon-Counting Quantum
  Yield of a Single Prompt Emitting State).

  [English] The relation is a conditional composition rather than an
  equivalence of the two theories.  The left theory supplies the environment-
  mean radiative rate `⟨kᵣ⟩ = C ‖b‖² σ²` of a Condon-dark first-order model
  (`ChemRelation.ensembleRate_eq_variance`); the right theory supplies the
  single-state photon-counting yield `Φ = k_r / (k_r + k_{nr})` and the rate
  reconstructions.  Under the explicit effective-homogeneous-rate bridge
  `k_r = ⟨kᵣ⟩` (`ChemRelation.EffectiveRateBridge`) and an added homogeneous
  nonradiative rate `k_{nr} ≥ 0`, the main declaration `ChemRelation.Result`
  proves `Φ = C ‖b‖² σ² / (C ‖b‖² σ² + k_{nr})`, positivity of the bridged
  rate, the photon count, lifetime and rate identities.  The boundary lemmas
  `ChemRelation.zeroVariance_boundary`, `ChemRelation.diracEnv_boundary`,
  `ChemRelation.zeroNonradiative_boundary` and
  `ChemRelation.yield_collapse_at_zero_knr` record where the composition fails
  or becomes uninformative.  The concrete witness is
  `ChemRelation.Witness.witness_Result`.

  [中文] 本关系是条件组合，不是两条理论的双向等价。左工件提供 Condon 暗态一阶
  模型的环境平均辐射速率 `⟨kᵣ⟩ = C ‖b‖² σ²`
  （`ChemRelation.ensembleRate_eq_variance`）；右工件提供单态计数量子产率
  `Φ = k_r / (k_r + k_{nr})` 与速率反演。在显式有效齐次速率桥
  `k_r = ⟨kᵣ⟩`（`ChemRelation.EffectiveRateBridge`）与新增齐次非辐射速率
  `k_{nr} ≥ 0` 下，主声明 `ChemRelation.Result` 证明
  `Φ = C ‖b‖² σ² / (C ‖b‖² σ² + k_{nr})`、桥接速率的正性、光子计数、寿命与
  速率恒等式。边界引理 `ChemRelation.zeroVariance_boundary`、
  `ChemRelation.diracEnv_boundary`、`ChemRelation.zeroNonradiative_boundary`
  与 `ChemRelation.yield_collapse_at_zero_knr` 记录复合失效或信息不足的边界。
  具体见证为 `ChemRelation.Witness.witness_Result`。
-/
import Statements

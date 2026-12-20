/-
  ChemRelation — Theory.lean (entry file)

  【中文】关系包入口：
    左端点  TH-000232 v1  PHOTONQY  （单一瞬时发光态的光子计数量子产率，
                                     sub_f0e9b14af6e063dd9a1c63b4）
    右端点  TH-000242 v1  ESIPT     （激发态分子内质子转移布居与同位素依赖产率，
                                     sub_7f1ea52d1cae4f3544ee03c4）
    关系类型  conditionalComposition（条件组合）
    主声明  `ChemRelation.Result`（Statements.lean）

  内容概要：联合候选空间 `ChemRelation.JointDatum` 由 ESIPT 二态网络参数
  `p : ESIPT.Params`、初始正常形布居 `N0 > 0`、互变异构形辐射速率
  `0 ≤ kTr ≤ p.k_T` 以及从右侧接口继承的非退化条件 `Γ p ≠ p.k_T` 组成。
  在该空间上定义两段符号映射：
    (1) 正常形（转移）阶段：左端 `kr := k_PT`, `knr := k_N`，
        使 `kr + knr = Γ p`；左端单态定律实例化后给出 `population = normalPop`、
        `Φ = Y_T = k_PT/Γ`、`N_γ = N0 Y_T = ∫ k_PT N(t) dt`。
    (2) 互变异构形（发射）阶段：左端 `kr := k_{T,r}`, `knr := k_T - k_{T,r}`
        （需 `0 < k_{T,r}` 且 `k_{T,r} ≤ k_T`）；左端定律给出辐射分数
        `Φ = k_{T,r}/k_T`。
  组合两段得到右侧主公式 `N_{γ,T} = (k_{T,r}/k_T) N0 Y_T = N0·Φ_互变异构·Φ_正常`，
  并等价于 `∫ k_{T,r} T(t) dt`（右侧 `ESIPT.photonCount_integral`）。进一步，
  整个两步级联服从左端单态恒等式：有效总速率 `k_T Γ/k_PT`、有效非辐射速率
  `k_T Γ/k_PT - k_{T,r}`、有效寿命 `τ_eff = Y_T/k_T`，且
  `Φ_eff = N_{γ,T}/N0 = k_{T,r} τ_eff`、`k_{T,r} = Φ_eff/τ_eff`、
  `k_{nr,eff} = (1-Φ_eff)/τ_eff`。本结果不声称任何轨迹层面的模型等价：
  `ChemRelation.boundary_exclusion_point` 证明 `T(0)=0` 使 `tautomerPop`
  不可能是任何左端单态布居轨迹，并记录共振退化 `Γ = k_T` 下右侧闭式的边界。

  【English】Relation package entry:
    LEFT   TH-000232 v1  PHOTONQY  (Photon-Counting Quantum Yield of a Single
                                    Prompt Emitting State,
                                    sub_f0e9b14af6e063dd9a1c63b4)
    RIGHT  TH-000242 v1  ESIPT     (Excited-State Intramolecular Proton
                                    Transfer Population and Isotope-Dependent
                                    Yield, sub_7f1ea52d1cae4f3544ee03c4)
    relation_kind  conditionalComposition
    primary declaration  `ChemRelation.Result` (Statements.lean)

  Summary: the joint candidate space `ChemRelation.JointDatum` consists of an
  ESIPT rate record `p : ESIPT.Params`, an initial normal population `N0 > 0`,
  a tautomer radiative rate `0 ≤ kTr ≤ p.k_T`, and the non-degeneracy
  `Γ p ≠ p.k_T` inherited from the right interface.  Two symbol mappings into
  the left single-state interface are defined:
    (1) normal (transfer) stage: `kr := k_PT`, `knr := k_N`, so `kr + knr = Γ p`;
        the left law yields `population = normalPop`, `Φ = Y_T = k_PT/Γ`,
        `N_γ = N0 Y_T = ∫ k_PT N(t) dt`;
    (2) tautomer (emission) stage: `kr := k_{T,r}`, `knr := k_T - k_{T,r}`
        (for `0 < k_{T,r} ≤ k_T`); the left law yields the radiative fraction
        `Φ = k_{T,r}/k_T`.
  Composing the two gives the right main formula
  `N_{γ,T} = (k_{T,r}/k_T) N0 Y_T = N0 · Φ_tautomer · Φ_normal`, equal to
  `∫ k_{T,r} T(t) dt` by `ESIPT.photonCount_integral`.  Moreover the whole
  cascade obeys the left single-state identities with effective total rate
  `k_T Γ / k_PT`, effective nonradiative rate `k_T Γ / k_PT - k_{T,r}`,
  effective lifetime `τ_eff = Y_T / k_T`, and
  `Φ_eff = N_{γ,T}/N0 = k_{T,r} τ_eff`, `k_{T,r} = Φ_eff/τ_eff`,
  `k_{nr,eff} = (1-Φ_eff)/τ_eff`.  No trajectory-level model equivalence is
  claimed: `ChemRelation.boundary_exclusion_point` proves that `T(0)=0` rules
  out identifying `tautomerPop` with any left single-state population, and
  records the resonant `Γ = k_T` boundary of the right closed form.
-/
import Statements

#print axioms ChemRelation.Result
#print axioms ChemRelation.boundary_exclusion_point
#print axioms ChemRelation.witness_concrete
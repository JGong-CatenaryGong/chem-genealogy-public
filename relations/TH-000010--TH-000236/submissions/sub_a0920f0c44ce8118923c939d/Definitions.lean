import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# 关系定义：符号映射与桥前提 / Relation definitions: symbol mapping and bridge premise

【中文】本模块只定义关系分析使用的桥谓词与符号映射，不重新定义任一端理论中的对象。
* `ChemRelation.RateIdentification` 是桥前提 BR2 的形式化：在给定物态上，左端的非辐射速率
  `RACI.SharedParams.rate M B` 与右端黄金规则速率 `NCVR.nonradiativeRate γ V W` 取同一实数值；
* `ChemRelation.TwoStateIdentification` 把同一桥前提应用于溶液相与聚集相；
* `ChemRelation.SharedRadiativeRate` 记录两侧量子产额中共用的同一个辐射速率约定（BR3）。

[English] This module only defines the bridge predicate and the symbol mapping used by the relation
analysis; it does not redefine any object of either endpoint theory.
* `ChemRelation.RateIdentification` formalizes bridge premise BR2: on a given state, the left
  nonradiative rate `RACI.SharedParams.rate M B` and the right golden-rule rate
  `NCVR.nonradiativeRate γ V W` take the same real value;
* `ChemRelation.TwoStateIdentification` applies the same bridge premise to the solution and aggregate
  states;
* `ChemRelation.SharedRadiativeRate` records the convention that both quantum-yield roles use one common
  radiative rate (BR3).
-/

namespace ChemRelation

/-- 桥前提 BR2（单态）：左端非辐射速率与右端黄金规则速率相等。
    
    Bridge premise BR2 (one state): the left nonradiative rate equals the right golden-rule rate. -/
def RateIdentification (M : RACI.SharedParams) (B γ V W : ℝ) : Prop :=
  M.rate B = NCVR.nonradiativeRate γ V W

/-- 桥前提 BR2（双态）：溶液相与聚集相分别满足单态识别，且共享同一组 `γ`、`V`。
    
    Bridge premise BR2 (two states): the solution and aggregate states each satisfy the one-state
    identification with the same `γ` and `V`. -/
def TwoStateIdentification (M : RACI.SharedParams) (Bsol Bagg γ V Wsol Wagg : ℝ) : Prop :=
  RateIdentification M Bsol γ V Wsol ∧ RateIdentification M Bagg γ V Wagg

/-- 桥约定 BR3：两侧量子产额使用的辐射速率是同一个实数 `k_r`。
    
    Bridge convention BR3: the radiative rate entering the quantum yield on both sides is one common
    real number `k_r`. -/
def SharedRadiativeRate (M : RACI.SharedParams) : ℝ := M.kr

end ChemRelation

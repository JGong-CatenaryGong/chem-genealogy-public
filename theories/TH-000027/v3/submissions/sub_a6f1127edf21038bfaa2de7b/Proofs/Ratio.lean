/-
  Theory TH-000027 — FluorPhos
  Proofs/Ratio.lean — 卡片主结论：磷光产率与荧光产率之比。

  【中文】本模块证明卡片的三条核心陈述：
  1. $\Phi_F=k_F/(k_F+k_{ISC}+k_{IC})$（`fluorescenceYield_eq`，按定义成立）；
  2. $\Phi_P=(k_{ISC}/(k_F+k_{ISC}+k_{IC}))(k_P/(k_P+k_{NR}))$
     （`phosphorescenceYield_eq`，按定义成立）；
  3. 在非负速率、正的总衰变速率与 $k_F>0$ 下，
     $\Phi_P/\Phi_F=(k_{ISC}/k_F)(k_P/(k_P+k_{NR}))$
     （主定理 `phosphorescenceYield_div_fluorescenceYield`，需要实域除法消去 S₁ 总速率）。
  显式变量版本 `phosphorescence_div_fluorescence` 不经过结构，直接以卡片假设陈述同一结论，
  便于关系分析实例化。
  [English] This module proves the card's three core statements:
  1. $\Phi_F=k_F/(k_F+k_{ISC}+k_{IC})$ (`fluorescenceYield_eq`, definitional);
  2. $\Phi_P=(k_{ISC}/(k_F+k_{ISC}+k_{IC}))(k_P/(k_P+k_{NR}))$
     (`phosphorescenceYield_eq`, definitional);
  3. under nonnegative rates, positive total decay rates, and $k_F>0$,
     $\Phi_P/\Phi_F=(k_{ISC}/k_F)(k_P/(k_P+k_{NR}))$
     (the main theorem `phosphorescenceYield_div_fluorescenceYield`, which cancels the S₁
     total rate by real-field division).
  The explicit-variable version `phosphorescence_div_fluorescence` states the same conclusion
  directly in terms of the card's hypotheses, without the structure, for relation-analysis
  instantiation.
-/
import Definitions
import Proofs.Branching
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace FluorPhos

/-- 显式变量形式的主结论：在卡片假设下，
    $$\frac{\Phi_P}{\Phi_F}
      =\frac{k_{ISC}}{k_F}\frac{k_P}{k_P+k_{NR}}.$$
    其中 $\Phi_P=(k_{ISC}/(k_F+k_{ISC}+k_{IC}))(k_P/(k_P+k_{NR}))$、
    $\Phi_F=k_F/(k_F+k_{ISC}+k_{IC})$。
    Explicit-variable form of the main conclusion: under the card's hypotheses,
    $$\frac{\Phi_P}{\Phi_F}
      =\frac{k_{ISC}}{k_F}\frac{k_P}{k_P+k_{NR}},$$
    where $\Phi_P=(k_{ISC}/(k_F+k_{ISC}+k_{IC}))(k_P/(k_P+k_{NR}))$ and
    $\Phi_F=k_F/(k_F+k_{ISC}+k_{IC})$. -/
theorem phosphorescence_div_fluorescence (kF kISC kIC kP kNR : ℝ)
    (_hkF : 0 ≤ kF) (_hkISC : 0 ≤ kISC) (_hkIC : 0 ≤ kIC)
    (_hkP : 0 ≤ kP) (_hkNR : 0 ≤ kNR)
    (hF : 0 < kF) (hS1 : 0 < kF + kISC + kIC) (hT1 : 0 < kP + kNR) :
    ((kISC / (kF + kISC + kIC)) * (kP / (kP + kNR)))
        / (kF / (kF + kISC + kIC))
      = (kISC / kF) * (kP / (kP + kNR)) := by
  have hS1' : kF + kISC + kIC ≠ 0 := ne_of_gt hS1
  have hF' : kF ≠ 0 := ne_of_gt hF
  have hT1' : kP + kNR ≠ 0 := ne_of_gt hT1
  field_simp

namespace LevelScheme

/-- 卡片陈述 1：$\Phi_F=k_F/(k_F+k_{ISC}+k_{IC})$（按 `fluorescenceYield` 的定义）。
    Card statement 1: $\Phi_F=k_F/(k_F+k_{ISC}+k_{IC})$ (by definition of
    `fluorescenceYield`). -/
theorem fluorescenceYield_eq (L : LevelScheme) :
    L.fluorescenceYield = L.kF / (L.kF + L.kISC + L.kIC) := rfl

/-- 卡片陈述 2：$\Phi_P=(k_{ISC}/(k_F+k_{ISC}+k_{IC}))(k_P/(k_P+k_{NR}))$
    （按 `phosphorescenceYield` 的定义）。
    Card statement 2: $\Phi_P=(k_{ISC}/(k_F+k_{ISC}+k_{IC}))(k_P/(k_P+k_{NR}))$
    (by definition of `phosphorescenceYield`). -/
theorem phosphorescenceYield_eq (L : LevelScheme) :
    L.phosphorescenceYield
      = (L.kISC / (L.kF + L.kISC + L.kIC)) * (L.kP / (L.kP + L.kNR)) := rfl

/-- 主定理（卡片陈述 3）：$\Phi_P/\Phi_F=(k_{ISC}/k_F)(k_P/(k_P+k_{NR}))$。
    Main theorem (card statement 3):
    $\Phi_P/\Phi_F=(k_{ISC}/k_F)(k_P/(k_P+k_{NR}))$. -/
theorem phosphorescenceYield_div_fluorescenceYield (L : LevelScheme) :
    L.phosphorescenceYield / L.fluorescenceYield
      = (L.kISC / L.kF) * (L.kP / (L.kP + L.kNR)) := by
  have hS1 : L.kF + L.kISC + L.kIC ≠ 0 := ne_of_gt L.s1Total_pos
  have hF : L.kF ≠ 0 := ne_of_gt L.kF_pos
  have hT1 : L.kP + L.kNR ≠ 0 := ne_of_gt L.t1Total_pos
  unfold phosphorescenceYield fluorescenceYield intersystemCrossingYield
    tripletPhosphorescenceBranching branchingRatio s1Total t1Total
  field_simp

/-- 用 `yieldRatio` 表述的同一主结论：`L.yieldRatio = ...`。
    The same main conclusion phrased with `yieldRatio`: `L.yieldRatio = ...`. -/
theorem yieldRatio_eq (L : LevelScheme) :
    L.yieldRatio = (L.kISC / L.kF) * (L.kP / (L.kP + L.kNR)) := by
  unfold yieldRatio
  exact L.phosphorescenceYield_div_fluorescenceYield

end LevelScheme

end FluorPhos

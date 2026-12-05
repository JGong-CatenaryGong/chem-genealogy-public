/-
  Theory TH-000027 — FluorPhos
  Statements.lean — 理论卡陈述的公开定理接口 / Public theorem interface for the card.

  【中文】本模块面向关系分析与人阅读，逐条对应 Theory Card 的陈述：
  1. 荧光产率 $\Phi_F=k_F/(k_F+k_{ISC}+k_{IC})$
     （`FluorPhos.fluorescenceYield_formula`）；
  2. 磷光产率 $\Phi_P=(k_{ISC}/(k_F+k_{ISC}+k_{IC}))(k_P/(k_P+k_{NR}))$
     （`FluorPhos.phosphorescenceYield_formula`）；
  3. 主结论 $\Phi_P/\Phi_F=(k_{ISC}/k_F)(k_P/(k_P+k_{NR}))$
     （`FluorPhos.LevelScheme.phosphorescenceYield_div_fluorescenceYield`，
     公开包装 `FluorPhos.phosphorescenceRatio_formula`，显式变量版本
     `FluorPhos.phosphorescence_div_fluorescence`）；
  4. 由“分支比”语义得到的两条归一化：S₁ 三分支之和为 1、T₁ 两分支之和为 1；
  5. 产率的符号：$\Phi_F>0$、$\Phi_P\ge 0$。
  所有结论都只在卡片声明的两态能级方案与假设下成立；卡片明确声明该计算不预测各速率常数本身。
  [English] This module is the statement layer for relation analysis and human readers,
  mirroring the Theory Card clause by clause:
  1. fluorescence yield $\Phi_F=k_F/(k_F+k_{ISC}+k_{IC})$
     (`FluorPhos.fluorescenceYield_formula`);
  2. phosphorescence yield
     $\Phi_P=(k_{ISC}/(k_F+k_{ISC}+k_{IC}))(k_P/(k_P+k_{NR}))$
     (`FluorPhos.phosphorescenceYield_formula`);
  3. the main conclusion $\Phi_P/\Phi_F=(k_{ISC}/k_F)(k_P/(k_P+k_{NR}))$
     (`FluorPhos.LevelScheme.phosphorescenceYield_div_fluorescenceYield`, public wrapper
     `FluorPhos.phosphorescenceRatio_formula`, explicit-variable version
     `FluorPhos.phosphorescence_div_fluorescence`);
  4. the two normalizations implied by the meaning of "branching ratio": the three S₁
     branching fractions sum to one and the two T₁ branching fractions sum to one;
  5. the signs of the yields: $\Phi_F>0$ and $\Phi_P\ge 0$.
  All conclusions hold only under the card's two-state level scheme and assumptions; the card
  explicitly states that the calculation does not predict the individual rate constants.
-/
import Proofs

namespace FluorPhos

/-- 公开陈述 1：$\Phi_F=k_F/(k_F+k_{ISC}+k_{IC})$。
    Public statement 1: $\Phi_F=k_F/(k_F+k_{ISC}+k_{IC})$. -/
theorem fluorescenceYield_formula (L : LevelScheme) :
    L.fluorescenceYield = L.kF / (L.kF + L.kISC + L.kIC) :=
  L.fluorescenceYield_eq

/-- 公开陈述 2：$\Phi_P=(k_{ISC}/(k_F+k_{ISC}+k_{IC}))(k_P/(k_P+k_{NR}))$。
    Public statement 2:
    $\Phi_P=(k_{ISC}/(k_F+k_{ISC}+k_{IC}))(k_P/(k_P+k_{NR}))$. -/
theorem phosphorescenceYield_formula (L : LevelScheme) :
    L.phosphorescenceYield
      = (L.kISC / (L.kF + L.kISC + L.kIC)) * (L.kP / (L.kP + L.kNR)) :=
  L.phosphorescenceYield_eq

/-- 公开陈述 3（主结论）：$\Phi_P/\Phi_F=(k_{ISC}/k_F)(k_P/(k_P+k_{NR}))$。
    Public statement 3 (main conclusion):
    $\Phi_P/\Phi_F=(k_{ISC}/k_F)(k_P/(k_P+k_{NR}))$. -/
theorem phosphorescenceRatio_formula (L : LevelScheme) :
    L.phosphorescenceYield / L.fluorescenceYield
      = (L.kISC / L.kF) * (L.kP / (L.kP + L.kNR)) :=
  L.phosphorescenceYield_div_fluorescenceYield

/-- 公开陈述 4a：S₁ 三分支比之和为 1。
    Public statement 4a: the three S₁ branching fractions sum to one. -/
theorem singletBranching_normalization (L : LevelScheme) :
    L.fluorescenceYield + L.intersystemCrossingYield + L.internalConversionYield = 1 :=
  L.singletBranching_sum

/-- 公开陈述 4b：T₁ 两分支比之和为 1。
    Public statement 4b: the two T₁ branching fractions sum to one. -/
theorem tripletBranching_normalization (L : LevelScheme) :
    L.tripletPhosphorescenceBranching + L.tripletNonradiativeYield = 1 :=
  L.tripletBranching_sum

/-- 公开陈述 5a：荧光产率为正。
    Public statement 5a: the fluorescence yield is positive. -/
theorem fluorescenceYield_positive (L : LevelScheme) : 0 < L.fluorescenceYield :=
  L.fluorescenceYield_pos

/-- 公开陈述 5b：磷光产率非负。
    Public statement 5b: the phosphorescence yield is nonnegative. -/
theorem phosphorescenceYield_nonnegative (L : LevelScheme) : 0 ≤ L.phosphorescenceYield :=
  L.phosphorescenceYield_nonneg

end FluorPhos

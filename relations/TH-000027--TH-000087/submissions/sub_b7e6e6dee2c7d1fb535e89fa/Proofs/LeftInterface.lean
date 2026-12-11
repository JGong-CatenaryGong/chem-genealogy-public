/-
  Relation interface copy — LEFT endpoint.
  theory_no : TH-000027
  version   : 3
  submission: sub_a6f1127edf21038bfaa2de7b
  repo      : theories/TH-000027/v3/submissions/sub_a6f1127edf21038bfaa2de7b
  sources   : Definitions.lean, Proofs/Branching.lean, Proofs/Ratio.lean, Statements.lean
  statement_hash : eb44462016093471037591b514fa5971a769ccb409c91efde280fcc9d3d7db63

  This file is a verbatim copy of the declared interface of TH-000027
  (Fluorescence–Phosphorescence / 荧光与磷光), restricted to the declarations that the
  relation analysis actually consumes.  Every declaration name and every signature is
  kept exactly as in the accepted submission; the only edits are the module header and
  the removal of unused imports (no `import Mathlib`).

  本文件是 TH-000027 已接受接口的逐字副本，仅保留关系分析实际用到的声明；
  声明名与签名与已接受提交完全一致，只改动了模块头并删除了未使用的 import
  （未使用 `import Mathlib` 全量导入）。
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace FluorPhos

/-- 分支比：速率常数为 `k` 的通道在总衰变速率 `K` 中所占的分支分数 $k/K$。
    Branching ratio: the branching fraction $k/K$ of a channel with rate constant `k`
    out of a total decay rate `K`. -/
noncomputable def branchingRatio (k K : ℝ) : ℝ := k / K

/-- 理论卡声明的两态（S₁/T₁）光物理能级方案（TH-000027, Definitions.lean）。
    The two-state (S₁/T₁) photophysical level scheme declared by the Theory Card
    (TH-000027, Definitions.lean). -/
structure LevelScheme where
  /-- 荧光速率常数 $k_F$。/ Fluorescence rate constant $k_F$. -/
  kF : ℝ
  /-- 系间窜越速率常数 $k_{ISC}$。/ Intersystem-crossing rate constant $k_{ISC}$. -/
  kISC : ℝ
  /-- 内转换速率常数 $k_{IC}$。/ Internal-conversion rate constant $k_{IC}$. -/
  kIC : ℝ
  /-- 磷光速率常数 $k_P$。/ Phosphorescence rate constant $k_P$. -/
  kP : ℝ
  /-- 三重态非辐射衰变速率常数 $k_{NR}$。/ Triplet nonradiative decay rate constant $k_{NR}$. -/
  kNR : ℝ
  /-- $k_F\ge 0$。/ $k_F \ge 0$. -/
  kF_nonneg : 0 ≤ kF
  /-- $k_{ISC}\ge 0$。/ $k_{ISC} \ge 0$. -/
  kISC_nonneg : 0 ≤ kISC
  /-- $k_{IC}\ge 0$。/ $k_{IC} \ge 0$. -/
  kIC_nonneg : 0 ≤ kIC
  /-- $k_P\ge 0$。/ $k_P \ge 0$. -/
  kP_nonneg : 0 ≤ kP
  /-- $k_{NR}\ge 0$。/ $k_{NR} \ge 0$. -/
  kNR_nonneg : 0 ≤ kNR
  /-- $k_F>0$。/ $k_F > 0$. -/
  kF_pos : 0 < kF
  /-- S₁ 总衰变速率严格为正：$k_F+k_{ISC}+k_{IC}>0$。
      The S₁ total decay rate is strictly positive: $k_F+k_{ISC}+k_{IC}>0$. -/
  s1Total_pos : 0 < kF + kISC + kIC
  /-- T₁ 总衰变速率严格为正：$k_P+k_{NR}>0$。
      The T₁ total decay rate is strictly positive: $k_P+k_{NR}>0$. -/
  t1Total_pos : 0 < kP + kNR

namespace LevelScheme

/-- S₁ 总衰变速率 $k_F+k_{ISC}+k_{IC}$。
    Total S₁ decay rate $k_F+k_{ISC}+k_{IC}$. -/
def s1Total (L : LevelScheme) : ℝ := L.kF + L.kISC + L.kIC

/-- T₁ 总衰变速率 $k_P+k_{NR}$。
    Total T₁ decay rate $k_P+k_{NR}$. -/
def t1Total (L : LevelScheme) : ℝ := L.kP + L.kNR

/-- 荧光产率 $\Phi_F=k_F/(k_F+k_{ISC}+k_{IC})$。
    Fluorescence yield $\Phi_F=k_F/(k_F+k_{ISC}+k_{IC})$. -/
noncomputable def fluorescenceYield (L : LevelScheme) : ℝ :=
  branchingRatio L.kF L.s1Total

/-- 系间窜越（三重态生成）产率 $k_{ISC}/(k_F+k_{ISC}+k_{IC})$。
    Intersystem-crossing (triplet-formation) yield $k_{ISC}/(k_F+k_{ISC}+k_{IC})$. -/
noncomputable def intersystemCrossingYield (L : LevelScheme) : ℝ :=
  branchingRatio L.kISC L.s1Total

/-- 内转换产率 $k_{IC}/(k_F+k_{ISC}+k_{IC})$。
    Internal-conversion yield $k_{IC}/(k_F+k_{ISC}+k_{IC})$. -/
noncomputable def internalConversionYield (L : LevelScheme) : ℝ :=
  branchingRatio L.kIC L.s1Total

/-- T₁ 内部磷光分支比 $k_P/(k_P+k_{NR})$。
    Intra-T₁ phosphorescence branching fraction $k_P/(k_P+k_{NR})$. -/
noncomputable def tripletPhosphorescenceBranching (L : LevelScheme) : ℝ :=
  branchingRatio L.kP L.t1Total

/-- T₁ 内部非辐射分支比 $k_{NR}/(k_P+k_{NR})$。
    Intra-T₁ nonradiative branching fraction $k_{NR}/(k_P+k_{NR})$. -/
noncomputable def tripletNonradiativeYield (L : LevelScheme) : ℝ :=
  branchingRatio L.kNR L.t1Total

/-- 磷光产率
    $\Phi_P=(k_{ISC}/(k_F+k_{ISC}+k_{IC}))(k_P/(k_P+k_{NR}))$。
    Phosphorescence yield
    $\Phi_P=(k_{ISC}/(k_F+k_{ISC}+k_{IC}))(k_P/(k_P+k_{NR}))$. -/
noncomputable def phosphorescenceYield (L : LevelScheme) : ℝ :=
  L.intersystemCrossingYield * L.tripletPhosphorescenceBranching

/-- 磷光产率与荧光产率之比 $\Phi_P/\Phi_F$。
    Ratio of phosphorescence to fluorescence yield, $\Phi_P/\Phi_F$. -/
noncomputable def yieldRatio (L : LevelScheme) : ℝ :=
  L.phosphorescenceYield / L.fluorescenceYield

/-- S₁ 总衰变速率严格为正（展开 `s1Total` 后的形式）。
    The S₁ total decay rate is strictly positive (after unfolding `s1Total`). -/
theorem s1Total_positive (L : LevelScheme) : 0 < L.s1Total := by
  simpa [s1Total] using L.s1Total_pos

/-- T₁ 总衰变速率严格为正（展开 `t1Total` 后的形式）。
    The T₁ total decay rate is strictly positive (after unfolding `t1Total`). -/
theorem t1Total_positive (L : LevelScheme) : 0 < L.t1Total := by
  simpa [t1Total] using L.t1Total_pos

/-- 荧光产率为正：$\Phi_F>0$。
    The fluorescence yield is positive: $\Phi_F>0$. -/
theorem fluorescenceYield_pos (L : LevelScheme) : 0 < L.fluorescenceYield := by
  unfold fluorescenceYield branchingRatio
  exact div_pos L.kF_pos L.s1Total_positive

/-- 磷光产率非负：$\Phi_P\ge 0$。
    The phosphorescence yield is nonnegative: $\Phi_P\ge 0$. -/
theorem phosphorescenceYield_nonneg (L : LevelScheme) : 0 ≤ L.phosphorescenceYield := by
  unfold phosphorescenceYield intersystemCrossingYield
    tripletPhosphorescenceBranching branchingRatio
  exact mul_nonneg (div_nonneg L.kISC_nonneg (le_of_lt L.s1Total_positive))
    (div_nonneg L.kP_nonneg (le_of_lt L.t1Total_positive))

/-- S₁ 分支比归一化：$\Phi_F+\Phi_{ISC}+\Phi_{IC}=1$。
    S₁ branching normalization: $\Phi_F+\Phi_{ISC}+\Phi_{IC}=1$. -/
theorem singletBranching_sum (L : LevelScheme) :
    L.fluorescenceYield + L.intersystemCrossingYield + L.internalConversionYield = 1 := by
  have hS1 : L.kF + L.kISC + L.kIC ≠ 0 := ne_of_gt L.s1Total_pos
  unfold fluorescenceYield intersystemCrossingYield internalConversionYield
    branchingRatio s1Total
  field_simp

/-- T₁ 分支比归一化：$k_P/(k_P+k_{NR})+k_{NR}/(k_P+k_{NR})=1$。
    T₁ branching normalization: $k_P/(k_P+k_{NR})+k_{NR}/(k_P+k_{NR})=1$. -/
theorem tripletBranching_sum (L : LevelScheme) :
    L.tripletPhosphorescenceBranching + L.tripletNonradiativeYield = 1 := by
  have hT1 : L.kP + L.kNR ≠ 0 := ne_of_gt L.t1Total_pos
  unfold tripletPhosphorescenceBranching tripletNonradiativeYield branchingRatio t1Total
  field_simp

/-- T₁ 内部磷光分支比不超过 1。
    The intra-T₁ phosphorescence branching fraction is at most one. -/
theorem tripletPhosphorescenceBranching_le_one (L : LevelScheme) :
    L.tripletPhosphorescenceBranching ≤ 1 := by
  unfold tripletPhosphorescenceBranching branchingRatio
  rw [div_le_one L.t1Total_positive]
  rw [show L.t1Total = L.kP + L.kNR from rfl]
  linarith [L.kNR_nonneg]

/-- 磷光产率不超过系间窜越产率：$\Phi_P\le\Phi_{ISC}$。
    The phosphorescence yield is at most the intersystem-crossing yield:
    $\Phi_P\le\Phi_{ISC}$. -/
theorem phosphorescenceYield_le_intersystemCrossingYield (L : LevelScheme) :
    L.phosphorescenceYield ≤ L.intersystemCrossingYield := by
  unfold phosphorescenceYield
  exact mul_le_of_le_one_right
    (div_nonneg L.kISC_nonneg (le_of_lt L.s1Total_positive))
    L.tripletPhosphorescenceBranching_le_one

/-- 产率之比非负：$\Phi_P/\Phi_F\ge 0$。
    The yield ratio is nonnegative: $\Phi_P/\Phi_F\ge 0$. -/
theorem yieldRatio_nonneg (L : LevelScheme) : 0 ≤ L.yieldRatio := by
  unfold yieldRatio
  exact div_nonneg L.phosphorescenceYield_nonneg (le_of_lt L.fluorescenceYield_pos)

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

/-- 显式变量形式的主结论：在卡片假设下，
    $$\frac{\Phi_P}{\Phi_F}
      =\frac{k_{ISC}}{k_F}\frac{k_P}{k_P+k_{NR}}.$$
    Explicit-variable form of the main conclusion: under the card's hypotheses,
    $$\frac{\Phi_P}{\Phi_F}
      =\frac{k_{ISC}}{k_F}\frac{k_P}{k_P+k_{NR}}.$$ -/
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

end FluorPhos

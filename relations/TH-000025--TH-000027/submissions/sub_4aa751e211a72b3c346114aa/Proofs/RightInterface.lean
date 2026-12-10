/-
  Relation artifact — right interface copy.
  Source: theory_no TH-000027 (Fluorescence-Phosphorescence), version 3,
  submission_id sub_a6f1127edf21038bfaa2de7b.
  Declarations are copied verbatim from the accepted formalization
  (Definitions.lean + Proofs/Branching.lean + Proofs/Ratio.lean + Proofs/Checks.lean
  + Statements.lean); only the import block has been hoisted to the top of this
  file, as required by the fixed relation layout.  Namespace: `FluorPhos`.

  关系工件 —— 右接口副本。
  来源：theory_no TH-000027（荧光与磷光），version 3，
  submission_id sub_a6f1127edf21038bfaa2de7b。
  声明逐字复制自已接受的形式化（Definitions.lean + Proofs/Branching.lean +
  Proofs/Ratio.lean + Proofs/Checks.lean + Statements.lean）；仅按要求把 import 块
  提升到文件顶部。命名空间：`FluorPhos`。
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-
  Theory TH-000027 — FluorPhos（荧光与磷光 / Fluorescence-Phosphorescence）
  Definitions.lean — 理论卡中的能级方案、速率常数与分支比定义。
  Definitions of the level scheme, rate constants, and branching ratios in the Theory Card.

  【中文】理论卡声明的能级方案为：单重态 S₁ 通过荧光（速率 $k_F$）、系间窜越（$k_{ISC}$）与
  内转换（$k_{IC}$）衰变；三重态 T₁ 通过磷光（$k_P$）与三重态非辐射衰变（$k_{NR}$）衰变。
  相应分支比定义为通道速率除以该态的总衰变速率，即 `branchingRatio k K = k / K`。
  荧光产率 $\Phi_F$ 是 S₁ 的荧光分支比；磷光产率 $\Phi_P$ 是“S₁→T₁ 系间窜越分支比”与
  “T₁ 内磷光分支比”的乘积，这正是卡片给出的
  $\Phi_P=(k_{ISC}/(k_F+k_{ISC}+k_{IC}))(k_P/(k_P+k_{NR}))$。

  【English】The level scheme declared by the card is: the singlet S₁ decays by fluorescence
  (rate $k_F$), intersystem crossing ($k_{ISC}$), and internal conversion ($k_{IC}$); the
  triplet T₁ decays by phosphorescence ($k_P$) and triplet nonradiative decay ($k_{NR}$).
  A branching ratio is defined as the channel rate divided by the total decay rate of that
  state, `branchingRatio k K = k / K`. The fluorescence yield $\Phi_F$ is the fluorescence
  branching ratio of S₁; the phosphorescence yield $\Phi_P$ is the product of the S₁→T₁
  intersystem-crossing branching ratio and the intra-T₁ phosphorescence branching ratio,
  which is exactly the card formula
  $\Phi_P=(k_{ISC}/(k_F+k_{ISC}+k_{IC}))(k_P/(k_P+k_{NR}))$.
-/

namespace FluorPhos

/-- 分支比：速率常数为 `k` 的通道在总衰变速率 `K` 中所占的分支分数 $k/K$。
    Branching ratio: the branching fraction $k/K$ of a channel with rate constant `k`
    out of a total decay rate `K`. -/
noncomputable def branchingRatio (k K : ℝ) : ℝ := k / K

/-- 理论卡声明的两态（S₁/T₁）光物理能级方案。
    五个速率常数均为非负实数；`kF` 严格为正，使荧光分支比有定义；两个总衰变速率
    `kF + kISC + kIC` 与 `kP + kNR` 严格为正。`kIC` 表示 S₁ 的全部非辐射（内转换）衰变，
    `kNR` 表示 T₁ 的全部非辐射衰变；该方案不含 T₁→S₁ 反向系间窜越、双分子猝灭或延迟荧光。
    The two-state (S₁/T₁) photophysical level scheme declared by the Theory Card.
    The five rate constants are nonnegative reals; `kF` is strictly positive so that the
    fluorescence branching ratio is defined; the two total decay rates
    `kF + kISC + kIC` and `kP + kNR` are strictly positive. `kIC` represents all
    nonradiative (internal-conversion) decay of S₁ and `kNR` all nonradiative decay of T₁;
    the scheme contains no T₁→S₁ back intersystem crossing, no bimolecular quenching, and
    no delayed fluorescence. -/
structure LevelScheme where
  /-- 荧光速率常数 $k_F$。/ Fluorescence rate constant $k_F$. -/
  kF : ℝ
  /-- 系间窜越速率常数 $k_{ISC}$。/ Intersystem-crossing rate constant $k_{ISC}$. -/
  kISC : ℝ
  /-- 内转换速率常数 $k_{IC}$。/ Internal-conversion rate constant $k_{IC}$. -/
  kIC : ℝ
  /-- 磷光速率常数 $k_P$。/ Phosphorescence rate constant $k_P$. -/
  kP : ℝ
  /-- 三重态非辐射衰变速率常数 $k_{NR}$。/ Triplet nonradiative rate constant $k_{NR}$. -/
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

end LevelScheme

end FluorPhos

/-! ------------------------------------------------------------------ -/

/-
  Theory TH-000027 — FluorPhos
  Proofs/Branching.lean — 分支比的基本性质：非负性、归一化（分支比之和为 1）与上界。

  【中文】本模块证明：S₁ 的三个分支比（荧光、系间窜越、内转换）之和为 1；
  T₁ 的两个分支比（磷光、非辐射）之和为 1；各分支比非负且不超过 1；
  因此磷光产率不超过系间窜越产率，且产率之比非负。所有结论仅使用卡片声明的
  非负速率常数与正的总衰变速率，以及实数域运算。
  [English] This module proves: the three S₁ branching ratios (fluorescence, intersystem
  crossing, internal conversion) sum to one; the two T₁ branching ratios (phosphorescence,
  nonradiative) sum to one; every branching ratio is nonnegative and at most one; hence the
  phosphorescence yield is at most the intersystem-crossing yield and the yield ratio is
  nonnegative. All results use only the card's nonnegative rate constants and positive total
  decay rates, plus real-field arithmetic.
-/

namespace FluorPhos
namespace LevelScheme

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

/-- 系间窜越产率非负。
    The intersystem-crossing yield is nonnegative. -/
theorem intersystemCrossingYield_nonneg (L : LevelScheme) :
    0 ≤ L.intersystemCrossingYield := by
  unfold intersystemCrossingYield branchingRatio
  exact div_nonneg L.kISC_nonneg (le_of_lt L.s1Total_positive)

/-- 内转换产率非负。
    The internal-conversion yield is nonnegative. -/
theorem internalConversionYield_nonneg (L : LevelScheme) :
    0 ≤ L.internalConversionYield := by
  unfold internalConversionYield branchingRatio
  exact div_nonneg L.kIC_nonneg (le_of_lt L.s1Total_positive)

/-- T₁ 内部磷光分支比非负。
    The intra-T₁ phosphorescence branching fraction is nonnegative. -/
theorem tripletPhosphorescenceBranching_nonneg (L : LevelScheme) :
    0 ≤ L.tripletPhosphorescenceBranching := by
  unfold tripletPhosphorescenceBranching branchingRatio
  exact div_nonneg L.kP_nonneg (le_of_lt L.t1Total_positive)

/-- T₁ 内部非辐射分支比非负。
    The intra-T₁ nonradiative branching fraction is nonnegative. -/
theorem tripletNonradiativeYield_nonneg (L : LevelScheme) :
    0 ≤ L.tripletNonradiativeYield := by
  unfold tripletNonradiativeYield branchingRatio
  exact div_nonneg L.kNR_nonneg (le_of_lt L.t1Total_positive)

/-- 磷光产率非负：$\Phi_P\ge 0$。
    The phosphorescence yield is nonnegative: $\Phi_P\ge 0$. -/
theorem phosphorescenceYield_nonneg (L : LevelScheme) : 0 ≤ L.phosphorescenceYield := by
  unfold phosphorescenceYield
  exact mul_nonneg L.intersystemCrossingYield_nonneg
    L.tripletPhosphorescenceBranching_nonneg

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

/-- 荧光产率不超过 1：$\Phi_F\le 1$。
    The fluorescence yield is at most one: $\Phi_F\le 1$. -/
theorem fluorescenceYield_le_one (L : LevelScheme) : L.fluorescenceYield ≤ 1 := by
  unfold fluorescenceYield branchingRatio
  rw [div_le_one L.s1Total_positive]
  rw [show L.s1Total = L.kF + L.kISC + L.kIC from rfl]
  linarith [L.kISC_nonneg, L.kIC_nonneg]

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
  simpa using mul_le_of_le_one_right L.intersystemCrossingYield_nonneg
    L.tripletPhosphorescenceBranching_le_one

/-- 产率之比非负：$\Phi_P/\Phi_F\ge 0$。
    The yield ratio is nonnegative: $\Phi_P/\Phi_F\ge 0$. -/
theorem yieldRatio_nonneg (L : LevelScheme) : 0 ≤ L.yieldRatio := by
  unfold yieldRatio
  exact div_nonneg L.phosphorescenceYield_nonneg (le_of_lt L.fluorescenceYield_pos)

end LevelScheme
end FluorPhos

/-! ------------------------------------------------------------------ -/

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

/-! ------------------------------------------------------------------ -/

/-
  Theory TH-000027 — FluorPhos
  Proofs/Checks.lean — 非空性与非平凡性检查。

  【中文】本模块给出两个满足 `LevelScheme` 全部字段的具体能级方案，并数值计算其产率与比值：
  * `modelA`：$k_F=2$、$k_{ISC}=1$、$k_{IC}=1$、$k_P=3$、$k_{NR}=1$，
    得 $\Phi_F=1/2$、$\Phi_P=3/16$、$\Phi_P/\Phi_F=3/8$；
  * `modelB`：$k_F=1$、$k_{ISC}=3$、$k_{IC}=2$、$k_P=2$、$k_{NR}=5$，
    得 $\Phi_F=1/6$、$\Phi_P=1/7$、$\Phi_P/\Phi_F=6/7$。
  两个模型中 `phosphorescenceYield_div_fluorescenceYield` 都给出与直接数值计算一致的结果；
  比值随参数改变（$3/8\ne 6/7$），说明主定理不是空陈述，也不是纯定义展开。
  [English] This module provides two concrete level schemes satisfying every field of
  `LevelScheme` and numerically evaluates their yields and ratio:
  * `modelA`: $k_F=2$, $k_{ISC}=1$, $k_{IC}=1$, $k_P=3$, $k_{NR}=1$, giving
    $\Phi_F=1/2$, $\Phi_P=3/16$, $\Phi_P/\Phi_F=3/8$;
  * `modelB`: $k_F=1$, $k_{ISC}=3$, $k_{IC}=2$, $k_P=2$, $k_{NR}=5$, giving
    $\Phi_F=1/6$, $\Phi_P=1/7$, $\Phi_P/\Phi_F=6/7$.
  In both models `phosphorescenceYield_div_fluorescenceYield` agrees with direct numerical
  evaluation, and the ratio changes with the parameters ($3/8\ne 6/7$), so the main theorem
  is neither vacuous nor a pure definitional unfolding.
-/

namespace FluorPhos
namespace Examples

/-- 具体能级方案 A：$k_F=2$、$k_{ISC}=1$、$k_{IC}=1$、$k_P=3$、$k_{NR}=1$。
    Concrete level scheme A: $k_F=2$, $k_{ISC}=1$, $k_{IC}=1$, $k_P=3$, $k_{NR}=1$. -/
noncomputable def modelA : LevelScheme where
  kF := 2
  kISC := 1
  kIC := 1
  kP := 3
  kNR := 1
  kF_nonneg := by norm_num
  kISC_nonneg := by norm_num
  kIC_nonneg := by norm_num
  kP_nonneg := by norm_num
  kNR_nonneg := by norm_num
  kF_pos := by norm_num
  s1Total_pos := by norm_num
  t1Total_pos := by norm_num

/-- 具体能级方案 B：$k_F=1$、$k_{ISC}=3$、$k_{IC}=2$、$k_P=2$、$k_{NR}=5$。
    Concrete level scheme B: $k_F=1$, $k_{ISC}=3$, $k_{IC}=2$, $k_P=2$, $k_{NR}=5$. -/
noncomputable def modelB : LevelScheme where
  kF := 1
  kISC := 3
  kIC := 2
  kP := 2
  kNR := 5
  kF_nonneg := by norm_num
  kISC_nonneg := by norm_num
  kIC_nonneg := by norm_num
  kP_nonneg := by norm_num
  kNR_nonneg := by norm_num
  kF_pos := by norm_num
  s1Total_pos := by norm_num
  t1Total_pos := by norm_num

/-- 模型 A 的产率：$\Phi_F=1/2$，$\Phi_P=3/16$。
    Yields of model A: $\Phi_F=1/2$, $\Phi_P=3/16$. -/
theorem modelA_yields :
    modelA.fluorescenceYield = 1 / 2 ∧ modelA.phosphorescenceYield = 3 / 16 := by
  constructor <;>
    simp only [LevelScheme.fluorescenceYield, LevelScheme.phosphorescenceYield,
      LevelScheme.intersystemCrossingYield, LevelScheme.tripletPhosphorescenceBranching,
      LevelScheme.s1Total, LevelScheme.t1Total, branchingRatio, modelA] <;>
    norm_num

/-- 模型 A 的比值：$\Phi_P/\Phi_F=3/8$。
    Ratio of model A: $\Phi_P/\Phi_F=3/8$. -/
theorem modelA_ratio :
    modelA.phosphorescenceYield / modelA.fluorescenceYield = 3 / 8 := by
  simp only [LevelScheme.phosphorescenceYield, LevelScheme.fluorescenceYield,
    LevelScheme.intersystemCrossingYield, LevelScheme.tripletPhosphorescenceBranching,
    LevelScheme.s1Total, LevelScheme.t1Total, branchingRatio, modelA]
  norm_num

/-- 模型 B 的产率：$\Phi_F=1/6$，$\Phi_P=1/7$。
    Yields of model B: $\Phi_F=1/6$, $\Phi_P=1/7$. -/
theorem modelB_yields :
    modelB.fluorescenceYield = 1 / 6 ∧ modelB.phosphorescenceYield = 1 / 7 := by
  constructor <;>
    simp only [LevelScheme.fluorescenceYield, LevelScheme.phosphorescenceYield,
      LevelScheme.intersystemCrossingYield, LevelScheme.tripletPhosphorescenceBranching,
      LevelScheme.s1Total, LevelScheme.t1Total, branchingRatio, modelB] <;>
    norm_num

/-- 模型 B 的比值：$\Phi_P/\Phi_F=6/7$。
    Ratio of model B: $\Phi_P/\Phi_F=6/7$. -/
theorem modelB_ratio :
    modelB.phosphorescenceYield / modelB.fluorescenceYield = 6 / 7 := by
  simp only [LevelScheme.phosphorescenceYield, LevelScheme.fluorescenceYield,
    LevelScheme.intersystemCrossingYield, LevelScheme.tripletPhosphorescenceBranching,
    LevelScheme.s1Total, LevelScheme.t1Total, branchingRatio, modelB]
  norm_num

/-- 主定理在模型 A 上的实例化：`modelA.yieldRatio = 3/8`。
    Instance of the main theorem on model A: `modelA.yieldRatio = 3/8`. -/
theorem modelA_yieldRatio_via_main : modelA.yieldRatio = 3 / 8 := by
  rw [LevelScheme.yieldRatio_eq]
  simp only [modelA]
  norm_num

/-- 两个模型给出不同的比值，说明比值确实依赖速率常数。
    The two models give different ratios, showing that the ratio depends on the rate
    constants. -/
theorem modelA_ratio_ne_modelB_ratio :
    modelA.phosphorescenceYield / modelA.fluorescenceYield
      ≠ modelB.phosphorescenceYield / modelB.fluorescenceYield := by
  rw [modelA_ratio, modelB_ratio]
  norm_num

end Examples
end FluorPhos

/-! ------------------------------------------------------------------ -/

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

/-! ------------------------------------------------------------------ -/


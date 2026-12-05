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
import Mathlib.Basic.Real.Basic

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

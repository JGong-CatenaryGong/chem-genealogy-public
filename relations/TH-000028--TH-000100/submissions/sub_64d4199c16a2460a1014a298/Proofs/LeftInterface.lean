/-
  Accepted interface copy (declaration names and signatures verbatim).
  theory_no: TH-000028
  version: 3
  submission_id: sub_0c2125bf0220d6f5fb2da864
  repo_commit: 76d01e531af5395091496a61f1704fc43f28c4d8
  Source modules merged: Definitions.lean, Proofs.lean, Statements.lean, Theory.lean
-/
import ChemLean.Kernel.Dimensions
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/- ===== from Definitions.lean ===== -/
/-
  Theory TH-000028 — Förster Resonance Energy Transfer (FRET)
  Definitions module.

  The card states that, for a Förster model with positive Förster radius `R₀`,
  the energy-transfer efficiency is
  `E(R) = 1 / (1 + (R / R₀)^6)`, hence `E(R₀) = 1/2` and `R₀` is the 50 %
  transfer distance.  The card further says that weak dipole–dipole coupling,
  the spectral overlap integral, and the orientation factor are absorbed into
  `R₀`, and that coherent or multichromophore effects are excluded.

  Distances are tagged with the kernel's SI length dimension using
  `ChemLean.Kernel.Quantity ChemLean.Kernel.Dimension.length`; efficiencies are
  dimensionless quantities.  The real-valued function `transferEfficiency`
  carries the card's formula, and the tagged wrappers only record dimensions.

  理论卡 TH-000028 —— Förster 共振能量转移（FRET），定义模块。

  理论卡声明：对具有正 Förster 半径 `R₀` 的 Förster 模型，能量转移效率为
  `E(R) = 1 / (1 + (R / R₀)^6)`，因此 `E(R₀) = 1/2`，`R₀` 就是 50% 转移距离。
  理论卡还说明弱偶极—偶极耦合、光谱重叠积分和取向因子已吸收进 `R₀`，
  且不包含相干或多发色团效应。

  距离用 kernel 的 SI 长度量纲标注，即
  `ChemLean.Kernel.Quantity ChemLean.Kernel.Dimension.length`；效率是无量纲量。
  实值函数 `transferEfficiency` 承载理论卡公式，带量纲的包装只记录量纲。
-/

noncomputable section

namespace Forster

open ChemLean.Kernel

/-- Real-valued Förster transfer efficiency
`E(R) = 1 / (1 + (R / R₀)^6)`, exactly the card's efficiency formula.

实值 Förster 转移效率 `E(R) = 1 / (1 + (R / R₀)^6)`，与理论卡的效率公式一致。 -/
def transferEfficiency (R R0 : ℝ) : ℝ :=
  1 / (1 + (R / R0) ^ 6)

/-- Dimensionless transfer efficiency as a function of length-tagged distances.

以长度量纲标注的距离为自变量的无量纲转移效率。 -/
def efficiency (R R0 : Quantity Dimension.length) : Quantity Dimension.dimensionless :=
  ⟨transferEfficiency R.val R0.val⟩

/-- A Förster model is specified by a positive Förster radius `R₀`; the spectral
overlap integral and orientation factor are already absorbed into it, as the
card states.

Förster 模型由正的 Förster 半径 `R₀` 指定；按理论卡，光谱重叠积分和取向因子
已经吸收进 `R₀`。 -/
structure ForsterModel where
  /-- Förster radius, tagged as a length. / Förster 半径，带长度量纲。 -/
  R0 : Quantity Dimension.length
  /-- Positivity of the Förster radius. / Förster 半径的正性。 -/
  R0_pos : 0 < R0.val

/-- Efficiency of a Förster model at a length-tagged donor–acceptor distance.

Förster 模型在带长度量纲的供体—受体距离处的效率。 -/
def modelEfficiency (m : ForsterModel) (R : Quantity Dimension.length) :
    Quantity Dimension.dimensionless :=
  efficiency R m.R0

/-- Ratio form of the efficiency, with dimensionless ratio `q = R / R₀`.

效率的比值形式，其中 `q = R / R₀` 是无量纲比值。 -/
def ratioEfficiency (q : ℝ) : ℝ :=
  1 / (1 + q ^ 6)

/-- Förster transfer rate in the weak-coupling rate model:
`k_T(R) = k_D (R₀ / R)^6`, where `k_D` is the donor decay rate.

弱耦合速率模型中的 Förster 转移速率：
`k_T(R) = k_D (R₀ / R)^6`，其中 `k_D` 是供体衰变速率。 -/
def transferRate (kD R R0 : ℝ) : ℝ :=
  kD * (R0 / R) ^ 6

/-- Efficiency expressed through transfer and donor decay rates:
`E = k_T / (k_T + k_D)`.

用转移速率与供体衰变速率表示的效率：`E = k_T / (k_T + k_D)`。 -/
def rateEfficiency (kD kT : ℝ) : ℝ :=
  kT / (kT + kD)

/-- The unit Förster model with `R₀ = 1` in coherent SI length units.  It is
used only to exhibit concrete, non-vacuous evaluations of the card's formula.

单位 Förster 模型，取连贯 SI 长度单位下的 `R₀ = 1`；只用于给出理论卡公式的
具体非空数值检验。 -/
def unitModel : ForsterModel where
  R0 := ⟨1⟩
  R0_pos := by norm_num

end Forster

/- ===== from Proofs.lean ===== -/
/-
  Theory TH-000028 — Förster Resonance Energy Transfer (FRET)
  Proof module.

  This module proves the real-algebra and order lemmas behind the card:
  positivity and boundedness of the efficiency, the sixth-power ratio law, the
  exact value `E(R₀) = 1/2`, uniqueness of the 50 % distance on the physical
  domain `R ≥ 0`, strict decrease with distance, and the equivalence between the
  card's efficiency formula and the weak-coupling rate ratio `k_T / (k_T + k_D)`.

  理论卡 TH-000028 —— Förster 共振能量转移（FRET），证明模块。

  本模块证明理论卡背后的实代数与序关系引理：效率的正性与有界性、六次幂比值
  规律、`E(R₀) = 1/2`、物理定义域 `R ≥ 0` 上 50% 距离的唯一性、效率随距离
  严格下降，以及理论卡效率公式与弱耦合速率比 `k_T / (k_T + k_D)` 的等价性。
-/

noncomputable section

namespace Forster

open ChemLean.Kernel

/-! ## The dimensionless ratio form

The card's efficiency depends on `R` only through the dimensionless ratio
`q = R / R₀`.  These lemmas establish the order properties of `q ↦ 1/(1+q^6)`.

理论卡的效率只通过无量纲比值 `q = R / R₀` 依赖 `R`。以下引理建立
`q ↦ 1/(1+q^6)` 的序性质。 -/

/-- `ratioEfficiency` is definitionally `1/(1+q^6)`.

`ratioEfficiency` 按定义为 `1/(1+q^6)`。 -/
lemma ratioEfficiency_eq (q : ℝ) : ratioEfficiency q = 1 / (1 + q ^ 6) := rfl

/-- The card formula is the ratio form with `q = R / R₀`.

理论卡公式就是取 `q = R / R₀` 的比值形式。 -/
lemma transferEfficiency_eq_ratio (R R0 : ℝ) :
    transferEfficiency R R0 = ratioEfficiency (R / R0) := rfl

/-- The denominator `1 + q^6` is positive for every real `q`.

对任意实数 `q`，分母 `1 + q^6` 为正。 -/
lemma ratioEfficiency_denom_pos (q : ℝ) : 0 < 1 + q ^ 6 := by
  have hq : 0 ≤ q ^ 6 := by positivity
  linarith

/-- The efficiency is strictly positive for every real ratio.

对任意实数比值，效率严格为正。 -/
lemma ratioEfficiency_pos (q : ℝ) : 0 < ratioEfficiency q := by
  rw [ratioEfficiency_eq, one_div_pos]
  exact ratioEfficiency_denom_pos q

/-- The efficiency never exceeds one.

效率不超过 1。 -/
lemma ratioEfficiency_le_one (q : ℝ) : ratioEfficiency q ≤ 1 := by
  rw [ratioEfficiency_eq, div_le_one (ratioEfficiency_denom_pos q)]
  have hq : 0 ≤ q ^ 6 := by positivity
  linarith

/-- At unit ratio the efficiency is exactly `1/2`; this is the algebraic
content of `E(R₀) = 1/2`.

在单位比值处效率恰为 `1/2`；这就是 `E(R₀) = 1/2` 的代数内容。 -/
lemma ratioEfficiency_at_one : ratioEfficiency 1 = 1 / 2 := by
  norm_num [ratioEfficiency]

/-- On non-negative ratios the efficiency is strictly decreasing.

在非负比值上，效率严格递减。 -/
lemma ratioEfficiency_strictAnti {q1 q2 : ℝ} (hq1 : 0 ≤ q1) (h12 : q1 < q2) :
    ratioEfficiency q2 < ratioEfficiency q1 := by
  rw [ratioEfficiency_eq, ratioEfficiency_eq]
  have hpow : q1 ^ 6 < q2 ^ 6 :=
    pow_lt_pow_left₀ h12 hq1 (by norm_num : (6 : ℕ) ≠ 0)
  have hden1 : 0 < 1 + q1 ^ 6 := ratioEfficiency_denom_pos q1
  have hden2 : 0 < 1 + q2 ^ 6 := ratioEfficiency_denom_pos q2
  exact one_div_lt_one_div_of_lt hden1 (by linarith)

/-- On non-negative ratios, efficiency `1/2` occurs exactly at `q = 1`.

在非负比值上，效率为 `1/2` 当且仅当 `q = 1`。 -/
lemma ratioEfficiency_eq_half_iff {q : ℝ} (hq : 0 ≤ q) :
    ratioEfficiency q = 1 / 2 ↔ q = 1 := by
  constructor
  · intro h
    rcases lt_trichotomy q 1 with hlt | heq | hgt
    · have hanti := ratioEfficiency_strictAnti hq hlt
      rw [ratioEfficiency_at_one] at hanti
      linarith
    · exact heq
    · have hanti := ratioEfficiency_strictAnti (by norm_num : (0 : ℝ) ≤ 1) hgt
      rw [ratioEfficiency_at_one] at hanti
      linarith
  · intro hq1
    subst q
    exact ratioEfficiency_at_one

/-! ## The card's distance form

These lemmas transfer the ratio results to the physical distance `R` and the
positive Förster radius `R₀`.

这些引理把比值结果转回到物理距离 `R` 与正 Förster 半径 `R₀`。 -/

/-- `E(R₀) = 1/2` for nonzero `R₀`.

对非零 `R₀`，`E(R₀) = 1/2`。 -/
lemma transferEfficiency_at_R0 {R0 : ℝ} (hR0 : R0 ≠ 0) :
    transferEfficiency R0 R0 = 1 / 2 := by
  rw [transferEfficiency_eq_ratio]
  have hratio : R0 / R0 = (1 : ℝ) := div_self hR0
  rw [hratio, ratioEfficiency_at_one]

/-- For non-negative distance and positive Förster radius, the efficiency is
`1/2` exactly at `R = R₀`.

对非负距离和正 Förster 半径，效率在且仅在 `R = R₀` 时等于 `1/2`。 -/
lemma transferEfficiency_eq_half_iff {R R0 : ℝ} (hR : 0 ≤ R) (hR0 : 0 < R0) :
    transferEfficiency R R0 = 1 / 2 ↔ R = R0 := by
  rw [transferEfficiency_eq_ratio]
  have hq : 0 ≤ R / R0 := div_nonneg hR hR0.le
  rw [ratioEfficiency_eq_half_iff hq]
  rw [div_eq_iff hR0.ne', one_mul]

/-- On non-negative distances, the efficiency is strictly decreasing.

在非负距离上，效率严格递减。 -/
lemma transferEfficiency_strictAnti {R1 R2 R0 : ℝ} (hR1 : 0 ≤ R1)
    (h12 : R1 < R2) (hR0 : 0 < R0) :
    transferEfficiency R2 R0 < transferEfficiency R1 R0 := by
  rw [transferEfficiency_eq_ratio, transferEfficiency_eq_ratio]
  have hq1 : 0 ≤ R1 / R0 := div_nonneg hR1 hR0.le
  have hq12 : R1 / R0 < R2 / R0 := div_lt_div_of_pos_right h12 hR0
  exact ratioEfficiency_strictAnti hq1 hq12

/-- The efficiency is strictly positive at every distance, for positive `R₀`.

对正 `R₀`，任意距离处的效率都严格为正。 -/
lemma transferEfficiency_pos (R R0 : ℝ) :
    0 < transferEfficiency R R0 := by
  rw [transferEfficiency_eq_ratio]
  exact ratioEfficiency_pos (R / R0)

/-- The efficiency is at most one at every distance, for positive `R₀`.

对正 `R₀`，任意距离处的效率都不超过 1。 -/
lemma transferEfficiency_le_one (R R0 : ℝ) :
    transferEfficiency R R0 ≤ 1 := by
  rw [transferEfficiency_eq_ratio]
  exact ratioEfficiency_le_one (R / R0)

/-! ## The tagged Förster-model interface

These projections connect the card formula to the dimension-tagged kernel
interface.

这些投影把理论卡公式连接到带量纲的 kernel 接口。 -/

/-- Unpacking lemma for the positivity field of `ForsterModel`.

`ForsterModel` 正性字段的解包引理。 -/
lemma forsterModel_R0_pos (m : ForsterModel) : 0 < m.R0.val := m.R0_pos

/-- The tagged model efficiency projects to the card's real formula.

带量纲的模型效率投影为理论卡的实值公式。 -/
lemma modelEfficiency_val (m : ForsterModel) (R : Quantity Dimension.length) :
    (modelEfficiency m R).val = transferEfficiency R.val m.R0.val := rfl

/-- The Förster radius itself realizes efficiency `1/2`.

Förster 半径本身实现效率 `1/2`。 -/
lemma modelEfficiency_at_R0 (m : ForsterModel) :
    (modelEfficiency m m.R0).val = 1 / 2 := by
  rw [modelEfficiency_val]
  exact transferEfficiency_at_R0 m.R0_pos.ne'

/-- On non-negative distances, the tagged model has efficiency `1/2` exactly at
its Förster radius.

在非负距离上，带量纲模型在且仅在其 Förster 半径处效率为 `1/2`。 -/
lemma modelEfficiency_eq_half_iff (m : ForsterModel) (R : Quantity Dimension.length)
    (hR : 0 ≤ R.val) :
    (modelEfficiency m R).val = 1 / 2 ↔ R = m.R0 := by
  rw [modelEfficiency_val]
  rw [transferEfficiency_eq_half_iff hR m.R0_pos]
  exact ⟨fun h => Quantity.ext h, fun h => by rw [h]⟩

/-- The tagged model efficiency is positive at every non-negative distance.

带量纲模型效率在任意非负距离处为正。 -/
lemma modelEfficiency_pos (m : ForsterModel) (R : Quantity Dimension.length) :
    0 < (modelEfficiency m R).val := by
  rw [modelEfficiency_val]
  exact transferEfficiency_pos R.val m.R0.val

/-- The tagged model efficiency is at most one at every distance.

带量纲模型效率在任意距离处不超过 1。 -/
lemma modelEfficiency_le_one (m : ForsterModel) (R : Quantity Dimension.length) :
    (modelEfficiency m R).val ≤ 1 := by
  rw [modelEfficiency_val]
  exact transferEfficiency_le_one R.val m.R0.val

/-- The tagged model efficiency is strictly decreasing on the physical domain.

带量纲模型效率在物理定义域上严格递减。 -/
lemma modelEfficiency_strictAnti (m : ForsterModel) {R1 R2 : Quantity Dimension.length}
    (hR1 : 0 ≤ R1.val) (h12 : R1.val < R2.val) :
    (modelEfficiency m R2).val < (modelEfficiency m R1).val := by
  rw [modelEfficiency_val, modelEfficiency_val]
  exact transferEfficiency_strictAnti hR1 h12 m.R0_pos

/-! ## The weak-coupling rate reading

The card describes `R₀` as the distance at which transfer and donor decay are
equally probable.  This reading is formalized through the standard rate ratio
`k_T(R) = k_D (R₀/R)^6`.  The next lemmas show that the resulting rate
efficiency is exactly the card's efficiency formula and that at `R = R₀` the
two rates coincide.

理论卡把 `R₀` 描述为转移概率与供体衰变概率相等的距离。本形式化通过标准速率比
`k_T(R) = k_D (R₀/R)^6` 表达这一读法。以下引理证明由此得到的速率效率恰为
理论卡效率公式，并且在 `R = R₀` 时两个速率相等。 -/

/-- At the Förster radius the transfer rate equals the donor decay rate.

在 Förster 半径处，转移速率等于供体衰变速率。 -/
lemma transferRate_at_R0 {kD R0 : ℝ} (hR0 : R0 ≠ 0) :
    transferRate kD R0 R0 = kD := by
  simp [transferRate, div_self hR0]

/-- Equal transfer and donor decay rates give efficiency `1/2`.

转移速率与供体衰变速率相等时，效率为 `1/2`。 -/
lemma rateEfficiency_self {kD : ℝ} (hkD : 0 < kD) :
    rateEfficiency kD kD = 1 / 2 := by
  rw [rateEfficiency]
  field_simp [hkD.ne']
  ring

/-- For positive distance and positive Förster radius, the rate efficiency
`k_T/(k_T+k_D)` with `k_T = k_D (R₀/R)^6` is exactly the card efficiency
`1/(1+(R/R₀)^6)`.

对正距离和正 Förster 半径，取 `k_T = k_D (R₀/R)^6` 的速率效率
`k_T/(k_T+k_D)` 恰等于理论卡效率 `1/(1+(R/R₀)^6)`。 -/
lemma rateEfficiency_forsterRate {kD R R0 : ℝ} (hkD : 0 < kD)
    (hR : 0 < R) (hR0 : 0 < R0) :
    rateEfficiency kD (transferRate kD R R0) = transferEfficiency R R0 := by
  have hRne : R ≠ 0 := hR.ne'
  have hR0ne : R0 ≠ 0 := hR0.ne'
  have hxpos : 0 < (R0 / R) ^ 6 := pow_pos (div_pos hR0 hR) 6
  have hxne : (R0 / R) ^ 6 ≠ 0 := hxpos.ne'
  have hprod : (R0 / R) ^ 6 * (R / R0) ^ 6 = 1 := by
    rw [← mul_pow]
    field_simp [hRne, hR0ne]
  have hratio : (R / R0) ^ 6 = 1 / (R0 / R) ^ 6 := by
    field_simp [hxne]
  rw [rateEfficiency, transferRate, transferEfficiency, hratio]
  field_simp [hkD.ne', hxne]

end Forster

/- ===== from Statements.lean ===== -/
/-
  Theory TH-000028 — Förster Resonance Energy Transfer (FRET)
  Public statements.

  The primary theorem `Forster.forster_criterion` collects the card's claims:
  the efficiency is `E(R) = 1/(1+(R/R₀)^6)`, it equals `1/2` at `R = R₀`, and
  on the physical domain `R ≥ 0` the Förster radius is the unique 50 % transfer
  distance.  Companion results expose the monotonicity and bounds of the
  efficiency and the weak-coupling rate reading `E = k_T/(k_T+k_D)`.

  理论卡 TH-000028 —— Förster 共振能量转移（FRET），公开陈述。

  主定理 `Forster.forster_criterion` 汇总理论卡结论：效率为
  `E(R) = 1/(1+(R/R₀)^6)`，在 `R = R₀` 时等于 `1/2`，并且在物理定义域
  `R ≥ 0` 上 Förster 半径是唯一的 50% 转移距离。配套结果给出效率的单调性、
  有界性以及弱耦合速率读法 `E = k_T/(k_T+k_D)`。
-/

noncomputable section

namespace Forster

open ChemLean.Kernel

/-- Card-level Förster criterion.

For a Förster model with positive Förster radius `R₀`:
* `E(R₀) = 1/2`;
* for every physical distance `R ≥ 0`, `E(R) = 1/2` if and only if `R = R₀`;
* on `R ≥ 0`, the efficiency is strictly positive and at most one;
* on `R ≥ 0`, the efficiency is strictly decreasing in `R`.

理论卡层面的 Förster 判据。

对具有正 Förster 半径 `R₀` 的 Förster 模型：
* `E(R₀) = 1/2`；
* 对每个物理距离 `R ≥ 0`，`E(R) = 1/2` 当且仅当 `R = R₀`；
* 在 `R ≥ 0` 上，效率严格为正且不超过 1；
* 在 `R ≥ 0` 上，效率随 `R` 严格递减。 -/
theorem forster_criterion (m : ForsterModel) :
    (modelEfficiency m m.R0).val = 1 / 2 ∧
    (∀ R : Quantity Dimension.length, 0 ≤ R.val →
      ((modelEfficiency m R).val = 1 / 2 ↔ R = m.R0)) ∧
    (∀ R : Quantity Dimension.length, 0 ≤ R.val →
      0 < (modelEfficiency m R).val ∧ (modelEfficiency m R).val ≤ 1) ∧
    (∀ R1 R2 : Quantity Dimension.length, 0 ≤ R1.val → R1.val < R2.val →
      (modelEfficiency m R2).val < (modelEfficiency m R1).val) := by
  refine ⟨modelEfficiency_at_R0 m, ?_, ?_, ?_⟩
  · intro R hR
    exact modelEfficiency_eq_half_iff m R hR
  · intro R _hR
    exact ⟨modelEfficiency_pos m R, modelEfficiency_le_one m R⟩
  · intro R1 R2 hR1 h12
    exact modelEfficiency_strictAnti m hR1 h12

/-- `R₀` is the 50 % transfer distance: the efficiency equals `1/2` exactly at
the Förster radius on the physical domain.

`R₀` 是 50% 转移距离：在物理定义域上，效率恰在 Förster 半径处等于 `1/2`。 -/
theorem forster_radius_is_half_transfer_distance (m : ForsterModel) :
    (modelEfficiency m m.R0).val = 1 / 2 ∧
    (∀ R : Quantity Dimension.length, 0 ≤ R.val →
      ((modelEfficiency m R).val = 1 / 2 ↔ R = m.R0)) :=
  ⟨modelEfficiency_at_R0 m, fun R hR => modelEfficiency_eq_half_iff m R hR⟩

/-- The card's sixth-power efficiency law in distance form.

理论卡中距离形式的六次幂效率规律。 -/
theorem forster_efficiency_sixth_power_law (R R0 : ℝ) :
    transferEfficiency R R0 = 1 / (1 + (R / R0) ^ 6) := rfl

/-- On the physical domain the efficiency is strictly decreasing with distance,
so a larger donor–acceptor separation always gives less transfer.

在物理定义域上效率随距离严格递减，因此更大的供体—受体间距总是给出更少的转移。 -/
theorem forster_efficiency_strictly_decreasing (m : ForsterModel) :
    ∀ R1 R2 : Quantity Dimension.length, 0 ≤ R1.val → R1.val < R2.val →
      (modelEfficiency m R2).val < (modelEfficiency m R1).val := by
  intro R1 R2 hR1 h12
  exact modelEfficiency_strictAnti m hR1 h12

/-- The efficiency lies in `(0,1]` on the physical domain.

在物理定义域上效率位于 `(0,1]`。 -/
theorem forster_efficiency_bounds (m : ForsterModel) :
    ∀ R : Quantity Dimension.length, 0 ≤ R.val →
      0 < (modelEfficiency m R).val ∧ (modelEfficiency m R).val ≤ 1 := by
  intro R _hR
  exact ⟨modelEfficiency_pos m R, modelEfficiency_le_one m R⟩

/-- Weak-coupling rate criterion: at `R = R₀` the transfer rate equals the donor
decay rate, and the resulting efficiency is `1/2`.

弱耦合速率判据：在 `R = R₀` 处转移速率等于供体衰变速率，由此得到的效率为
`1/2`。 -/
theorem forster_rate_criterion {kD R0 : ℝ} (hkD : 0 < kD) (hR0 : 0 < R0) :
    transferRate kD R0 R0 = kD ∧
    rateEfficiency kD (transferRate kD R0 R0) = 1 / 2 := by
  constructor
  · exact transferRate_at_R0 hR0.ne'
  · rw [transferRate_at_R0 hR0.ne']
    exact rateEfficiency_self hkD

/-- The weak-coupling rate efficiency agrees with the card's efficiency formula
at every positive distance.

弱耦合速率效率在任意正距离处与理论卡效率公式一致。 -/
theorem forster_rate_agreement {kD R R0 : ℝ} (hkD : 0 < kD)
    (hR : 0 < R) (hR0 : 0 < R0) :
    rateEfficiency kD (transferRate kD R R0) = transferEfficiency R R0 :=
  rateEfficiency_forsterRate hkD hR hR0

/-! ## Concrete non-vacuity checks

The following evaluations use concrete numbers.  They are genuine computations
with `norm_num`, not definitional unfoldings of the main theorem.

以下具体非空性检验使用具体数值，并调用 `norm_num` 进行真实计算，而不是对主定理
作定义展开。 -/

/-- Unit parameters give exactly the card's half-efficiency value.

单位参数恰好给出理论卡的半效率值。 -/
theorem witness_unit_half : transferEfficiency 1 1 = 1 / 2 := by
  norm_num [transferEfficiency]

/-- At twice the Förster radius the efficiency is `1/65`, strictly below `1/2`.

在 Förster 半径的两倍处效率为 `1/65`，严格小于 `1/2`。 -/
theorem witness_twice_radius : transferEfficiency 2 1 = 1 / 65 := by
  norm_num [transferEfficiency]

/-- The efficiency is not constant: the value at `2R₀` is strictly smaller than
the value at `R₀`.

效率不是常数：`2R₀` 处的值严格小于 `R₀` 处的值。 -/
theorem witness_strict_decrease : transferEfficiency 2 1 < transferEfficiency 1 1 := by
  rw [witness_twice_radius, witness_unit_half]
  norm_num

/-- At zero separation the efficiency is one, so the efficiency really varies.

零间距处效率为 1，因此效率确实随距离变化。 -/
theorem witness_zero_separation : transferEfficiency 0 1 = 1 := by
  norm_num [transferEfficiency]

/-- Negative distances also satisfy the sixth-power equation, which is why the
uniqueness statement is explicitly restricted to `R ≥ 0`.

负距离也满足六次幂方程，这正是唯一性陈述显式限制在 `R ≥ 0` 上的原因。 -/
theorem witness_negative_distance : transferEfficiency (-1) 1 = 1 / 2 := by
  norm_num [transferEfficiency]

/-- The unit Förster model attains the half-efficiency value at its own radius.

单位 Förster 模型在其自身半径处取到半效率值。 -/
theorem witness_model_half :
    (modelEfficiency unitModel unitModel.R0).val = 1 / 2 :=
  modelEfficiency_at_R0 unitModel

end Forster

/- ===== from Theory.lean ===== -/
/-
  Theory TH-000028 — Förster Resonance Energy Transfer (FRET)
  Root module.

  The artifact formalizes the card's Förster efficiency law
  `E(R) = 1/(1+(R/R₀)^6)` for a positive Förster radius `R₀`, the exact value
  `E(R₀) = 1/2`, and the statement that `R₀` is the unique 50 % transfer
  distance on the physical domain `R ≥ 0`.  It also records the strict decrease
  of the efficiency with distance, its `(0,1]` bounds, and the weak-coupling
  rate reading `E = k_T/(k_T+k_D)` with `k_T = k_D (R₀/R)^6`.

  The weak dipole–dipole coupling, the spectral overlap integral, and the
  orientation factor are absorbed into `R₀`, exactly as the card states;
  coherent and multichromophore effects are outside the scope of this model.
  Kernel-1.0.0 is used for the SI length/dimensionless tags through
  `ChemLean.Kernel.Dimensions`; no FRET-specific kernel interface exists, so
  the FRET functions are local provisional definitions.

  理论卡 TH-000028 —— Förster 共振能量转移（FRET），根模块。

  本工件形式化理论卡的 Förster 效率规律
  `E(R) = 1/(1+(R/R₀)^6)`（正 Förster 半径 `R₀`）、精确值 `E(R₀) = 1/2`，
  以及“`R₀` 是物理定义域 `R ≥ 0` 上唯一 50% 转移距离”的陈述；同时记录效率
  随距离严格下降、取值位于 `(0,1]`，以及弱耦合速率读法
  `E = k_T/(k_T+k_D)`，其中 `k_T = k_D (R₀/R)^6`。

  弱偶极—偶极耦合、光谱重叠积分和取向因子按理论卡吸收进 `R₀`；相干与
  多发色团效应不在本模型范围内。kernel-1.0.0 通过
  `ChemLean.Kernel.Dimensions` 提供 SI 长度/无量纲标签；kernel 没有 FRET
  专用接口，因此 FRET 函数是本地临时定义。
-/

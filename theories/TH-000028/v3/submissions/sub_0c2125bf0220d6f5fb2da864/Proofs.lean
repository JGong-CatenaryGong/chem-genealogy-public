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
import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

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

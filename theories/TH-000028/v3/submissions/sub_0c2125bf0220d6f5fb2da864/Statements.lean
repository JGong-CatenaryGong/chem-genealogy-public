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
import Proofs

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

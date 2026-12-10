/-
  Theory TH-000087 — Franck–Condon factors and the Huang–Rhys Poisson distribution
  Statements module (the card's assertions).

  This module states the four identities of the theory card for the
  Franck–Condon intensities `P_v = e^{-S} S^v / v!` of a displaced,
  equal-frequency harmonic model:

  * `FCPOIS.fcIntensity_tsum_sum` — the exact sum rule `∑_v P_v = 1`;
  * `FCPOIS.fcIntensity_generating` — the generating function
    `∑_v P_v z^v = e^{S(z-1)}`;
  * `FCPOIS.fcIntensity_tsum_mean` — the mean `∑_v v P_v = S`;
  * `FCPOIS.fcIntensity_tsum_variance` — the variance `∑_v (v-S)² P_v = S`.

  It also records the probability interpretation (`0 ≤ P_v ≤ 1` for `0 ≤ S`), the
  consequence `FCPOIS.fcIntensity_variance_eq_mean` that the variance equals the
  mean (Fano factor one, the Poisson signature), the instantiation of every
  identity on the bundled model `FCPOIS.DisplacedEqualFrequencyModel`, and
  concrete non-triviality witnesses.

  理论卡 TH-000087 —— Franck–Condon 因子与 Huang–Rhys Poisson 分布，陈述模块。
  本模块对等频、纯位移谐振模型的 Franck–Condon 强度 `P_v = e^{-S} S^v / v!`
  陈述卡片的四个恒等式：精确求和定则 `∑_v P_v = 1`、生成函数
  `∑_v P_v z^v = e^{S(z-1)}`、均值 `∑_v v P_v = S` 与方差
  `∑_v (v-S)² P_v = S`；并给出概率解释（`0 ≤ S` 时 `0 ≤ P_v ≤ 1`）、
  “方差等于均值”（Fano 因子为一，Poisson 特征）这一推论、在打包模型
  `FCPOIS.DisplacedEqualFrequencyModel` 上对各恒等式的实例化，以及具体的
  非平凡性见证。
-/
import Proofs

namespace FCPOIS

open scoped BigOperators

noncomputable section

/-! ### The four identities of the card -/

/-- **The exact sum rule.**  The Franck–Condon intensities form a normalized
    distribution: `∑_{v=0}^∞ P_v = 1`.
    **精确求和定则。** Franck–Condon 强度构成归一化分布：`∑_{v=0}^∞ P_v = 1`。 -/
theorem fcIntensity_tsum_sum (S : ℝ) : ∑' v : ℕ, fcIntensity S v = 1 :=
  (hasSum_fcIntensity S).tsum_eq

/-- **The generating function.**  `∑_v P_v z^v = e^{S(z-1)}` for every real `z`.
    **生成函数。** 对任意实数 `z` 有 `∑_v P_v z^v = e^{S(z-1)}`。 -/
theorem fcIntensity_generating (S z : ℝ) :
    ∑' v : ℕ, fcIntensity S v * z ^ v = Real.exp (S * (z - 1)) :=
  (hasSum_fcIntensity_mul_pow S z).tsum_eq

/-- **The mean.**  The mean vibrational excitation equals the Huang–Rhys factor:
    `∑_v v P_v = S`.
    **均值。** 平均振动激发数等于 Huang–Rhys 因子：`∑_v v P_v = S`。 -/
theorem fcIntensity_tsum_mean (S : ℝ) :
    ∑' v : ℕ, (v : ℝ) * fcIntensity S v = S :=
  (hasSum_fcIntensity_mean S).tsum_eq

/-- **The second moment.**  `∑_v v² P_v = S² + S`.
    **二阶矩。** `∑_v v² P_v = S² + S`。 -/
theorem fcIntensity_tsum_secondMoment (S : ℝ) :
    ∑' v : ℕ, (v : ℝ) ^ 2 * fcIntensity S v = S ^ 2 + S :=
  (hasSum_fcIntensity_secondMoment S).tsum_eq

/-- **The variance.**  `∑_v (v - S)² P_v = S`: the variance equals the
    Huang–Rhys factor.
    **方差。** `∑_v (v - S)² P_v = S`：方差等于 Huang–Rhys 因子。 -/
theorem fcIntensity_tsum_variance (S : ℝ) :
    ∑' v : ℕ, ((v : ℝ) - S) ^ 2 * fcIntensity S v = S :=
  (hasSum_fcIntensity_variance S).tsum_eq

/-- **Poisson signature: variance equals mean.**  Combining the mean and variance
    identities gives `∑_v (v-S)² P_v = ∑_v v P_v = S`; for `S > 0` the Fano
    factor `variance / mean` is one.
    **Poisson 特征：方差等于均值。** 合并均值与方差恒等式得
    `∑_v (v-S)² P_v = ∑_v v P_v = S`；当 `S > 0` 时 Fano 因子
    `方差 / 均值` 等于一。 -/
theorem fcIntensity_variance_eq_mean (S : ℝ) :
    ∑' v : ℕ, ((v : ℝ) - S) ^ 2 * fcIntensity S v =
      ∑' v : ℕ, (v : ℝ) * fcIntensity S v := by
  rw [fcIntensity_tsum_variance, fcIntensity_tsum_mean]

/-- The sum rule is the value of the generating function at `z = 1`, so the two
    card assertions are consistent with one another.
    求和定则是生成函数在 `z = 1` 处的取值，因此卡片的两条断言彼此一致。 -/
theorem fcIntensity_sum_of_generating (S : ℝ) :
    ∑' v : ℕ, fcIntensity S v = 1 := by
  have h := fcIntensity_generating S 1
  simpa using h

/-! ### Probability interpretation -/

/-- For nonnegative `S` every Franck–Condon intensity is nonnegative.
    当 `S ≥ 0` 时每个 Franck–Condon 强度非负。 -/
theorem fcIntensity_nonneg (S : ℝ) (hS : 0 ≤ S) (v : ℕ) : 0 ≤ fcIntensity S v := by
  have h1 : 0 < Real.exp (-S) := Real.exp_pos _
  have h2 : 0 ≤ S ^ v := pow_nonneg hS v
  have h3 : 0 < (v.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos v
  unfold fcIntensity
  positivity

/-- For positive `S` every Franck–Condon intensity is strictly positive: no
    final vibrational level is dark in the Poisson envelope.
    当 `S > 0` 时每个 Franck–Condon 强度严格为正：Poisson 包络中不存在完全
    暗的末振动能级。 -/
theorem fcIntensity_pos (S : ℝ) (hS : 0 < S) (v : ℕ) : 0 < fcIntensity S v := by
  have h1 : 0 < Real.exp (-S) := Real.exp_pos _
  have h2 : 0 < S ^ v := pow_pos hS v
  have h3 : 0 < (v.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos v
  unfold fcIntensity
  positivity

/-- For nonnegative `S` every Franck–Condon intensity is at most one, as befits
    the squared overlap of two normalized vibrational states.
    当 `S ≥ 0` 时每个 Franck–Condon 强度不超过一，符合两个归一化振动态
    重叠模方应有的取值范围。 -/
theorem fcIntensity_le_one (S : ℝ) (hS : 0 ≤ S) (v : ℕ) : fcIntensity S v ≤ 1 := by
  have hsum : Summable (fcIntensity S) := (hasSum_fcIntensity S).summable
  have hnonneg : ∀ i, 0 ≤ fcIntensity S i := fun i => fcIntensity_nonneg S hS i
  have h := hsum.sum_le_tsum ({v} : Finset ℕ) (fun i _ => hnonneg i)
  rwa [Finset.sum_singleton, fcIntensity_tsum_sum] at h

/-- For nonnegative `S` the intensities of the single level `v` lie in the unit
    interval `[0, 1]`.
    当 `S ≥ 0` 时单个能级 `v` 的强度落在单位区间 `[0, 1]` 内。 -/
theorem fcIntensity_mem_unitInterval (S : ℝ) (hS : 0 ≤ S) (v : ℕ) :
    0 ≤ fcIntensity S v ∧ fcIntensity S v ≤ 1 :=
  ⟨fcIntensity_nonneg S hS v, fcIntensity_le_one S hS v⟩

/-! ### Instantiation on the displaced equal-frequency model -/

namespace DisplacedEqualFrequencyModel

variable (M : DisplacedEqualFrequencyModel)

/-- The card's sum rule for the model's intensities.
    模型强度的卡片求和定则。 -/
theorem tsum_intensity (v : ℕ) : M.intensity v = fcIntensity M.S v := rfl

/-- The card's sum rule for the model: `∑_v P_v = 1`.
    模型的卡片求和定则：`∑_v P_v = 1`。 -/
theorem tsum_sum : ∑' v : ℕ, M.intensity v = 1 :=
  fcIntensity_tsum_sum M.S

/-- The card's generating function for the model.
    模型的卡片生成函数。 -/
theorem tsum_generating (z : ℝ) :
    ∑' v : ℕ, M.intensity v * z ^ v = Real.exp (M.S * (z - 1)) :=
  fcIntensity_generating M.S z

/-- The card's mean identity for the model: `∑_v v P_v = S`.
    模型的卡片均值恒等式：`∑_v v P_v = S`。 -/
theorem tsum_mean : ∑' v : ℕ, (v : ℝ) * M.intensity v = M.S :=
  fcIntensity_tsum_mean M.S

/-- The card's variance identity for the model: `∑_v (v-S)² P_v = S`.
    模型的卡片方差恒等式：`∑_v (v-S)² P_v = S`。 -/
theorem tsum_variance :
    ∑' v : ℕ, ((v : ℝ) - M.S) ^ 2 * M.intensity v = M.S :=
  fcIntensity_tsum_variance M.S

/-- The mean vibrational excitation expressed through the geometry of the model:
    `∑_v v P_v = m ω (Δq)²/(2ħ)`.
    用模型几何表达的平均振动激发数：`∑_v v P_v = m ω (Δq)²/(2ħ)`。 -/
theorem tsum_mean_eq_geometry :
    ∑' v : ℕ, (v : ℝ) * M.intensity v = huangRhysFromGeometry M.m M.ω M.Δq M.hbar := by
  rw [tsum_mean, S_eq_geometry]

/-- The card's two displayed formulas for the Huang–Rhys factor agree:
    `λ/(ħω) = m ω (Δq)²/(2ħ)` when `λ = m ω² (Δq)²/2`.
    卡片对 Huang–Rhys 因子的两种显示在 `λ = m ω² (Δq)²/2` 时一致：
    `λ/(ħω) = m ω (Δq)²/(2ħ)`。 -/
theorem huangRhys_displays_agree :
    huangRhysFromReorganization M.reorganizationEnergy (M.hbar * M.ω) = M.S := by
  rw [huangRhysFromReorganization, ← S_eq_lambda_div]

/-- The mean vibrational excitation expressed through the reorganization
    energy: `∑_v v P_v = λ/(ħω)`, the other display of the Huang–Rhys factor in
    the card.
    用重组能表达的平均振动激发数：`∑_v v P_v = λ/(ħω)`，即卡片中 Huang–Rhys
    因子的另一种显示。 -/
theorem tsum_mean_eq_reorganization :
    ∑' v : ℕ, (v : ℝ) * M.intensity v =
      huangRhysFromReorganization M.reorganizationEnergy (M.hbar * M.ω) := by
  rw [tsum_mean, ← huangRhys_displays_agree]

/-- With no displacement (`Δq = 0`) the Huang–Rhys factor vanishes.
    无位移（`Δq = 0`）时 Huang–Rhys 因子为零。 -/
theorem S_eq_zero_of_no_displacement (h : M.Δq = 0) : M.S = 0 :=
  (S_eq_zero_iff M).mpr h

end DisplacedEqualFrequencyModel

/-! ### Non-triviality witnesses -/

/-- At zero displacement the intensities collapse to the delta distribution at
    `v = 0`: `P_0 = 1` and `P_{v+1} = 0`.  The sum rule then holds trivially, so
    the general statements must also be checked away from `S = 0`.
    零位移时强度退化为 `v = 0` 处的 δ 分布：`P_0 = 1` 且 `P_{v+1} = 0`。
    此时求和定则平凡成立，因此一般结论必须在 `S ≠ 0` 处另行检查。 -/
theorem nt_delta_at_zero : fcIntensity 0 0 = 1 ∧ ∀ v : ℕ, fcIntensity 0 (v + 1) = 0 := by
  constructor
  · unfold fcIntensity
    simp
  · intro v
    unfold fcIntensity
    simp

/-- At `S = 2` the first three intensities take the concrete values
    `P_0 = e^{-2}`, `P_1 = 2 e^{-2}`, `P_2 = 2 e^{-2}`, so the distribution is
    genuinely spread over several vibrational levels.
    在 `S = 2` 时前三个强度取具体值 `P_0 = e^{-2}`、`P_1 = 2 e^{-2}`、
    `P_2 = 2 e^{-2}`，分布确实展布在多个振动能级上。 -/
theorem nt_values_at_two :
    fcIntensity 2 0 = Real.exp (-2) ∧
      fcIntensity 2 1 = 2 * Real.exp (-2) ∧
      fcIntensity 2 2 = 2 * Real.exp (-2) := by
  have h0 : fcIntensity 2 0 = Real.exp (-2) := by unfold fcIntensity; norm_num
  have h1 : fcIntensity 2 1 = 2 * Real.exp (-2) := by unfold fcIntensity; norm_num; ring
  have h2 : fcIntensity 2 2 = 2 * Real.exp (-2) := by unfold fcIntensity; norm_num; ring
  exact ⟨h0, h1, h2⟩

/-- At `S = 1` the mean and the variance are both one, the concrete Poisson
    signature of the card.
    在 `S = 1` 时均值与方差都等于一，这正是卡片所述 Poisson 特征的具体实例。 -/
theorem nt_unit_mean_variance :
    (∑' v : ℕ, (v : ℝ) * fcIntensity 1 v = 1) ∧
      (∑' v : ℕ, ((v : ℝ) - 1) ^ 2 * fcIntensity 1 v = 1) :=
  ⟨fcIntensity_tsum_mean 1, fcIntensity_tsum_variance 1⟩

/-- The probability at `S = 2` and `v = 0` is strictly between zero and one, so
    the probability interpretation is not vacuous.
    在 `S = 2`、`v = 0` 时概率严格介于零与一之间，概率解释并非空洞。 -/
theorem nt_probability_strict : 0 < fcIntensity 2 0 ∧ fcIntensity 2 0 < 1 := by
  constructor
  · exact fcIntensity_pos 2 (by norm_num) 0
  · have h : fcIntensity 2 0 = Real.exp (-2) := nt_values_at_two.1
    rw [h]
    calc Real.exp (-2) < Real.exp 0 := by rw [Real.exp_lt_exp]; norm_num
      _ = 1 := Real.exp_zero

end

end FCPOIS

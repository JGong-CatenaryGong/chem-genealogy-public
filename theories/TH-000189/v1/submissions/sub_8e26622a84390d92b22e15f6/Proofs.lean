/-
ChemLean theory TH-000189 — Schulz–Zimm chain-length distribution and dispersity.

Proofs of the specifications stated in `Statements.lean`.

The single analytic input is Mathlib's Gamma integral
`Real.integral_rpow_mul_exp_neg_mul_Ioi`:
`∫_0^∞ t ^ (a-1) exp (-(r t)) dt = (1/r)^a Γ(a)` for `0 < a`, `0 < r`.
Everything else is `rpow` bookkeeping and field algebra.
-/
import Statements

namespace ChemLean.SZD

open MeasureTheory Filter

/-! ## Positivity and elementary identities -/

/-- 数量分数密度在 `x > 0` 处为正。
    The number-fraction density is positive on `x > 0`. -/
theorem numberDensity_pos {k x : ℝ} (hk : 0 < k) (hx : 0 < x) : 0 < numberDensity k x := by
  have h1 : 0 < k ^ k := Real.rpow_pos_of_pos hk k
  have h2 : 0 < x ^ (k - 1) := Real.rpow_pos_of_pos hx (k - 1)
  have h3 : 0 < Real.exp (-(k * x)) := Real.exp_pos _
  have h4 : 0 < Real.Gamma k := Real.Gamma_pos_of_pos hk
  unfold numberDensity
  exact mul_pos (mul_pos (div_pos h1 h4) h2) h3

/-- 质量分数密度就是数量分数密度乘以 `x`。
    The mass-fraction density is the number-fraction density multiplied by `x`. -/
theorem massDensity_eq_mul (k x : ℝ) : massDensity k x = x * numberDensity k x := rfl

/-! ## Auxiliary `rpow` algebra -/

/-- `k^k * (1/k)^(k+r) = k^{-r}`，即 Gamma 积分的换元留下的标度因子。
    The scaling factor left behind by the substitution in the Gamma integral. -/
theorem rpow_mul_inv_rpow {k r : ℝ} (hk : 0 < k) :
    k ^ k * (1 / k) ^ (k + r) = k ^ (-r) := by
  rw [one_div, Real.inv_rpow hk.le, ← div_eq_mul_inv, ← Real.rpow_sub hk]
  congr 1
  ring

/-! ## The moment formula -/

/-- 矩公式：对 `r > -k`，`E[X^r] = Γ(k+r) / (k^r Γ(k))`。
    Moment formula: for `r > -k`, `E[X^r] = Γ(k+r) / (k^r Γ(k))`. -/
theorem moment_formula {k r : ℝ} (hk : 0 < k) (hr : -k < r) :
    moment k r = Real.Gamma (k + r) / (k ^ r * Real.Gamma k) := by
  have hkr : 0 < k + r := by linarith
  have hstep : ∀ x ∈ Set.Ioi (0 : ℝ), x ^ r * numberDensity k x =
      (k ^ k / Real.Gamma k) * (x ^ (k + r - 1) * Real.exp (-(k * x))) := by
    intro x hx
    have hx0 : 0 < x := hx
    have hsplit : x ^ (k + r - 1) = x ^ r * x ^ (k - 1) := by
      rw [show k + r - 1 = r + (k - 1) by ring, Real.rpow_add hx0]
    rw [hsplit]
    unfold numberDensity
    ring
  have hG : Real.Gamma k ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
  have hkr0 : k ^ r ≠ 0 := (Real.rpow_pos_of_pos hk r).ne'
  calc moment k r
      = ∫ x in Set.Ioi (0 : ℝ),
          (k ^ k / Real.Gamma k) * (x ^ (k + r - 1) * Real.exp (-(k * x))) :=
        setIntegral_congr_fun measurableSet_Ioi hstep
    _ = (k ^ k / Real.Gamma k) *
          ∫ x in Set.Ioi (0 : ℝ), x ^ (k + r - 1) * Real.exp (-(k * x)) := by
        rw [integral_const_mul]
    _ = (k ^ k / Real.Gamma k) * ((1 / k) ^ (k + r) * Real.Gamma (k + r)) := by
        rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (a := k + r) (r := k) hkr hk]
    _ = Real.Gamma (k + r) / (k ^ r * Real.Gamma k) := by
        have hcomm : (k ^ k / Real.Gamma k) * ((1 / k) ^ (k + r) * Real.Gamma (k + r))
            = (k ^ k * (1 / k) ^ (k + r)) * Real.Gamma (k + r) / Real.Gamma k := by
          ring
        rw [hcomm, rpow_mul_inv_rpow hk, Real.rpow_neg hk.le]
        field_simp

/-! ## Derived moment identities -/

/-- 归一化：`∫_0^∞ f_k = 1`（即 `E[X^0] = 1`）。
    Normalization: `∫_0^∞ f_k = 1`, i.e. `E[X^0] = 1`. -/
theorem numberDensity_integral_eq_one {k : ℝ} (hk : 0 < k) :
    ∫ x in Set.Ioi (0 : ℝ), numberDensity k x = 1 := by
  have hzero : moment k 0 = ∫ x in Set.Ioi (0 : ℝ), numberDensity k x := by
    unfold moment
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro x _
    simp [Real.rpow_zero]
  rw [← hzero, moment_formula hk (by linarith : -k < (0 : ℝ)), add_zero, Real.rpow_zero,
    one_mul, div_self (Real.Gamma_pos_of_pos hk).ne']

/-- `E[X] = 1`。
    The number-average relative chain length is one, `E[X] = 1`. -/
theorem moment_one {k : ℝ} (hk : 0 < k) : moment k 1 = 1 := by
  rw [moment_formula hk (by linarith : -k < (1 : ℝ)), Real.rpow_one,
    Real.Gamma_add_one hk.ne']
  field_simp

/-- 两次递推 `Γ(k+2) = (k+1) k Γ(k)`。
    Two Gamma recurrence steps: `Γ(k+2) = (k+1) k Γ(k)`. -/
theorem Gamma_add_two {k : ℝ} (hk : 0 < k) :
    Real.Gamma (k + 2) = (k + 1) * k * Real.Gamma k := by
  have hk1 : k + 1 ≠ 0 := by linarith
  have h1 : Real.Gamma (k + 2) = (k + 1) * Real.Gamma (k + 1) := by
    rw [show k + 2 = (k + 1) + 1 by ring]
    exact Real.Gamma_add_one hk1
  rw [h1, Real.Gamma_add_one hk.ne']
  ring

/-- `E[X²] = (k+1)/k`。
    The second moment is `E[X²] = (k+1)/k`. -/
theorem moment_two {k : ℝ} (hk : 0 < k) : moment k 2 = (k + 1) / k := by
  rw [moment_formula hk (by linarith : -k < (2 : ℝ)), Real.rpow_two, Gamma_add_two hk]
  field_simp

/-- `Var(X) = 1/k`。
    The variance is `Var(X) = 1/k`. -/
theorem variance_eq {k : ℝ} (hk : 0 < k) : variance k = 1 / k := by
  unfold variance
  rw [moment_two hk, moment_one hk]
  field_simp
  ring

/-- 质量分数密度归一化：`∫_0^∞ w_k = E[X] = 1`。
    The mass-fraction density is normalized because `E[X] = 1`. -/
theorem massDensity_integral_eq_one {k : ℝ} (hk : 0 < k) :
    ∫ x in Set.Ioi (0 : ℝ), massDensity k x = 1 := by
  have h : ∫ x in Set.Ioi (0 : ℝ), massDensity k x = moment k 1 := by
    unfold moment
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro x _
    simp [massDensity, Real.rpow_one]
  rw [h, moment_one hk]

/-! ## Dispersity -/

/-- 由矩比给出的分散度 `E[X²]/E[X]² = 1 + 1/k`。
    The moment-ratio dispersity equals `1 + 1/k`. -/
theorem dispersityOfMoments_eq {k : ℝ} (hk : 0 < k) :
    dispersityOfMoments k = 1 + 1 / k := by
  unfold dispersityOfMoments
  rw [moment_one hk, moment_two hk, one_pow, div_one]
  field_simp

/-- 重均摩尔质量 `M_w = M_n (1 + 1/k)`。
    The weight-average molar mass is `M_w = M_n (1 + 1/k)`. -/
theorem weightAverageMass_eq {Mn k : ℝ} (hMn : 0 < Mn) (hk : 0 < k) :
    weightAverageMass Mn k = Mn * (1 + 1 / k) := by
  unfold weightAverageMass
  rw [moment_one hk, moment_two hk, div_one]
  field_simp

/-- 分散度 `D = M_w/M_n = 1 + 1/k`。
    Dispersity `D = M_w/M_n = 1 + 1/k`. -/
theorem dispersity_eq {Mn k : ℝ} (hMn : 0 < Mn) (hk : 0 < k) :
    dispersity Mn k = 1 + 1 / k := by
  unfold dispersity
  rw [weightAverageMass_eq hMn hk]
  field_simp

/-- 两种分散度定义一致：`M_w/M_n = E[X²]/E[X]²`。
    The two dispersity definitions agree. -/
theorem dispersity_eq_dispersityOfMoments {Mn k : ℝ} (hMn : 0 < Mn) (hk : 0 < k) :
    dispersity Mn k = dispersityOfMoments k := by
  rw [dispersity_eq hMn hk, dispersityOfMoments_eq hk]

/-- 有限形状参数下分散度严格大于 1，即分布严格宽于单分散。
    For finite shape parameter the dispersity is strictly greater than one,
    i.e. the ensemble is strictly broader than monodisperse. -/
theorem one_lt_dispersity {Mn k : ℝ} (hMn : 0 < Mn) (hk : 0 < k) :
    1 < dispersity Mn k := by
  rw [dispersity_eq hMn hk]
  have : 0 < 1 / k := div_pos one_pos hk
  linarith

/-- `k → ∞` 时 `D → 1`：形状参数增大时分布趋近单分散。
    `D → 1` as `k → ∞`: the ensemble approaches monodispersity. -/
theorem dispersity_tendsto_one {Mn : ℝ} (hMn : 0 < Mn) :
    Tendsto (fun k : ℝ => dispersity Mn k) atTop (nhds 1) := by
  have hev : (fun k : ℝ => dispersity Mn k) =ᶠ[atTop] (fun k : ℝ => 1 + 1 / k) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    exact dispersity_eq hMn hk
  rw [tendsto_congr' hev]
  have hinv : Tendsto (fun k : ℝ => 1 / k) atTop (nhds 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero (𝕜 := ℝ)
  simpa using tendsto_const_nhds.add hinv

/-! ## The `x` factor between the two density conventions -/

/-- 在 `x > 1` 处质量分数密度严格大于数量分数密度：两种约定相差因子 `x`。
    For `x > 1` the mass-fraction density strictly exceeds the number-fraction
    density: the two conventions differ by the factor `x`. -/
theorem numberDensity_lt_massDensity {k x : ℝ} (hk : 0 < k) (hx : 1 < x) :
    numberDensity k x < massDensity k x := by
  have hx0 : 0 < x := by linarith
  have hpos : 0 < numberDensity k x := numberDensity_pos hk hx0
  have hfac : 0 < x - 1 := by linarith
  have hdiff : massDensity k x - numberDensity k x = (x - 1) * numberDensity k x := by
    unfold massDensity
    ring
  have hprod : 0 < (x - 1) * numberDensity k x := mul_pos hfac hpos
  linarith

/-- 缺因子 `x` 时不能把数量分数密度与质量分数密度混用。
    Without the factor `x` the two density conventions must not be interchanged. -/
theorem massDensity_ne_numberDensity {k x : ℝ} (hk : 0 < k) (hx : 1 < x) :
    massDensity k x ≠ numberDensity k x :=
  ne_of_gt (numberDensity_lt_massDensity hk hx)

/-! ## Concrete instances (non-vacuity witnesses) -/

/-- 具体实例：`k = 1` 时 `D = 2`（指数分布情形）。
    Concrete instance: `D = 2` at `k = 1` (the exponential case). -/
theorem dispersity_at_one : dispersity 1 1 = 2 := by
  rw [dispersity_eq (by norm_num) (by norm_num)]
  norm_num

/-- 具体实例：`k = 4` 时 `D = 5/4`。
    Concrete instance: `D = 5/4` at `k = 4`. -/
theorem dispersity_at_four : dispersity 1 4 = 5 / 4 := by
  rw [dispersity_eq (by norm_num) (by norm_num)]
  norm_num

/-- 具体实例：`k = 2` 时 `E[X²] = 3/2`。
    Concrete instance: `E[X²] = 3/2` at `k = 2`. -/
theorem moment_two_at_two : moment 2 2 = 3 / 2 := by
  rw [moment_two (by norm_num)]
  norm_num

/-- 具体实例：`k = 4` 时 `Var(X) = 1/4`。
    Concrete instance: `Var(X) = 1/4` at `k = 4`. -/
theorem variance_at_four : variance 4 = 1 / 4 := by
  rw [variance_eq (by norm_num)]

/-! ## Bundled statement -/

/-- 理论卡全部结论的合取成立。
    All the claims of the theory card hold simultaneously. -/
theorem main : MainStatement := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact numberDensity_integral_eq_one hk
  · intro k r hk hr
    exact moment_formula hk hr
  · intro k hk
    exact moment_one hk
  · intro k hk
    exact moment_two hk
  · intro k hk
    exact variance_eq hk
  · intro Mn k hMn hk
    exact dispersity_eq hMn hk
  · intro Mn hMn
    exact dispersity_tendsto_one hMn
  · intro k hk
    exact massDensity_integral_eq_one hk
  · intro k x hk hx
    exact numberDensity_lt_massDensity hk hx

end ChemLean.SZD

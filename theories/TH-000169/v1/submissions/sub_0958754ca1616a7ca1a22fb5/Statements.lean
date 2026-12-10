/-
  Theory TH-000169 — Fermi–Dirac and Bose–Einstein Occupation Distributions
  Statements module: the card's assertions as machine-checked theorems.

  Mapping to the theory card:
  * Fermi–Dirac mean occupation `f_FD(ε) = 1/(exp(β(ε-μ))+1)` → `fFD`.
  * Bose–Einstein mean occupation `f_BE(ε) = 1/(exp(β(ε-μ))-1)` → `fBE`.
  * `0 ≤ f_FD ≤ 1` → `fd_bounds`.
  * `f_BE > 0` when the denominator is positive → `be_pos`,
    and the denominator is positive exactly when `μ < ε` → `be_pos_of_lt`.
  * `f_BE` has no finite upper bound → `be_unbounded`.
  * Dilute limit `exp(β(ε-μ)) ≫ 1` and Maxwell–Boltzmann form
    `exp(-β(ε-μ))` → `dilute_fd_ratio`, `dilute_be_ratio`,
    `dilute_fd_difference`, `dilute_be_difference`,
    `dilute_fd_abs_tendsto`, `dilute_be_abs_tendsto`.
  * All assertions packaged → `fdbe_main`.
  * Finite kernel instantiation of the fermionic occupation →
    `fermionEnsemble_prob_one`, `fermionEnsemble_avg_eq_fd`.

  理论卡 TH-000169 —— Fermi–Dirac 与 Bose–Einstein 占据分布，陈述模块：
  理论卡的断言作为机器可检验定理。

  与理论卡的映射：
  * Fermi–Dirac 平均占据 `f_FD(ε) = 1/(exp(β(ε-μ))+1)` → `fFD`。
  * Bose–Einstein 平均占据 `f_BE(ε) = 1/(exp(β(ε-μ))-1)` → `fBE`。
  * `0 ≤ f_FD ≤ 1` → `fd_bounds`。
  * 分母为正时 `f_BE > 0` → `be_pos`，且分母为正恰等价于 `μ < ε` →
    `be_pos_of_lt`。
  * `f_BE` 无有限上界 → `be_unbounded`。
  * 稀薄极限 `exp(β(ε-μ)) ≫ 1` 与 Maxwell–Boltzmann 形式
    `exp(-β(ε-μ))` → `dilute_fd_ratio`、`dilute_be_ratio`、
    `dilute_fd_difference`、`dilute_be_difference`、
    `dilute_fd_abs_tendsto`、`dilute_be_abs_tendsto`。
  * 所有断言打包 → `fdbe_main`。
  * 费米子占据的有限 kernel 实例化 → `fermionEnsemble_prob_one`、
    `fermionEnsemble_avg_eq_fd`。
-/
import Proofs

open Filter Topology

namespace FDBE

/-! ### 1. Fermi–Dirac range -/

/-- **Fermi–Dirac occupations lie in `[0, 1]`.**
For every inverse temperature `β`, energy `ε`, and chemical potential `μ`,
`0 ≤ f_FD(ε) ≤ 1`.

**Fermi–Dirac 占据位于 `[0, 1]`。**
对任意逆温度 `β`、能量 `ε` 与化学势 `μ`，`0 ≤ f_FD(ε) ≤ 1`。
-/
theorem fd_bounds (β ε μ : ℝ) : 0 ≤ fFD β ε μ ∧ fFD β ε μ ≤ 1 :=
  fFD_bounds β ε μ

/-! ### 2. Bose–Einstein positivity and absence of an upper bound -/

/-- **Bose–Einstein positivity under a positive denominator.**
If `exp(β(ε-μ)) - 1 > 0`, then `f_BE(ε) > 0`.

**正分母下的 Bose–Einstein 正性。**
若 `exp(β(ε-μ)) - 1 > 0`，则 `f_BE(ε) > 0`。
-/
theorem be_pos (β ε μ : ℝ) (h : 0 < boseDenom β ε μ) : 0 < fBE β ε μ :=
  fBE_pos_of_denom_pos β ε μ h

/-- **Bose–Einstein positivity from `μ < ε`.**
For positive inverse temperature `β`, the denominator is positive exactly when
`μ < ε`, so then `f_BE(ε) > 0`.

**由 `μ < ε` 得到 Bose–Einstein 正性。**
当逆温度 `β > 0` 时，分母为正恰等价于 `μ < ε`，故此时 `f_BE(ε) > 0`。
-/
theorem be_pos_of_lt (β ε μ : ℝ) (hβ : 0 < β) (h : μ < ε) : 0 < fBE β ε μ :=
  fBE_pos_of_lt β ε μ hβ h

/-- **The Bose–Einstein occupation has no finite upper bound.**
For every inverse temperature `β > 0`, chemical potential `μ`, and bound `C`,
there exists an energy `ε > μ` with `C < f_BE(ε)`.

**Bose–Einstein 占据没有有限上界。**
对任意 `β > 0`、化学势 `μ` 与上界 `C`，存在能量 `ε > μ` 使得
`C < f_BE(ε)`。
-/
theorem be_unbounded (β μ : ℝ) (hβ : 0 < β) :
    ∀ C : ℝ, ∃ ε : ℝ, μ < ε ∧ C < fBE β ε μ :=
  fBE_unbounded β μ hβ

/-! ### 3. Dilute limit and Maxwell–Boltzmann form -/

/-- **Fermi–Dirac ratio to Maxwell–Boltzmann tends to one.**
With `x = β(ε-μ)` and `z = exp(-x)`, the ratio `f_FD/z = 1/(1+z)` tends to
`1` as `x → +∞`.

**Fermi–Dirac 与 Maxwell–Boltzmann 的比值趋于 1。**
令 `x = β(ε-μ)`、`z = exp(-x)`，则比值 `f_FD/z = 1/(1+z)` 在 `x → +∞`
时趋于 `1`。
-/
theorem dilute_fd_ratio : Tendsto (fun x : ℝ => fdX x / mbX x) atTop (𝓝 1) :=
  fdX_ratio_tendsto

/-- **Bose–Einstein ratio to Maxwell–Boltzmann tends to one.**
With `x = β(ε-μ)` and `z = exp(-x)`, the ratio `f_BE/z = 1/(1-z)` tends to
`1` as `x → +∞`.

**Bose–Einstein 与 Maxwell–Boltzmann 的比值趋于 1。**
令 `x = β(ε-μ)`、`z = exp(-x)`，则比值 `f_BE/z = 1/(1-z)` 在 `x → +∞`
时趋于 `1`。
-/
theorem dilute_be_ratio : Tendsto (fun x : ℝ => beX x / mbX x) atTop (𝓝 1) :=
  beX_ratio_tendsto

/-- **Exact Fermi–Dirac dilute-limit error identity.**
`f_FD - f_MB = -z²/(1+z)` with `z = exp(-x)`.

**Fermi–Dirac 稀薄极限误差恒等式。**
`f_FD - f_MB = -z²/(1+z)`，其中 `z = exp(-x)`。
-/
theorem dilute_fd_difference (x : ℝ) :
    fdX x - mbX x = -((mbX x)^2 / (1 + mbX x)) :=
  fdX_sub_mbX x

/-- **Exact Bose–Einstein dilute-limit error identity.**
For `x ≠ 0`, `f_BE - f_MB = z²/(1-z)` with `z = exp(-x)`.

**Bose–Einstein 稀薄极限误差恒等式。**
当 `x ≠ 0` 时 `f_BE - f_MB = z²/(1-z)`，其中 `z = exp(-x)`。
-/
theorem dilute_be_difference (x : ℝ) (hx : x ≠ 0) :
    beX x - mbX x = (mbX x)^2 / (1 - mbX x) :=
  beX_sub_mbX x hx

/-- **Absolute Fermi–Dirac difference tends to zero.** -/
theorem dilute_fd_abs_tendsto : Tendsto (fun x : ℝ => fdX x - mbX x) atTop (𝓝 0) :=
  fdX_sub_mbX_tendsto

/-- **Absolute Bose–Einstein difference tends to zero.** -/
theorem dilute_be_abs_tendsto : Tendsto (fun x : ℝ => beX x - mbX x) atTop (𝓝 0) :=
  beX_sub_mbX_tendsto

/-! ### 4. Main package -/

/-- **Main result: the two quantum occupation distributions.**
For every chemical potential `μ` and inverse temperature `β > 0`:

1. `0 ≤ f_FD(ε) ≤ 1` for every energy `ε`;
2. `f_BE(ε) > 0` whenever the bosonic denominator is positive;
3. `f_BE` has no finite upper bound on the allowed region `ε > μ`;
4. the ratios `f_FD/f_MB` and `f_BE/f_MB` both tend to `1` in the dilute
   limit `x = β(ε-μ) → +∞`.

**主定理：两种量子占据分布。**
对任意化学势 `μ` 与逆温度 `β > 0`：

1. 对所有能量 `ε`，`0 ≤ f_FD(ε) ≤ 1`；
2. 当玻色分母为正时，`f_BE(ε) > 0`；
3. `f_BE` 在允许区域 `ε > μ` 上没有有限上界；
4. 在稀薄极限 `x = β(ε-μ) → +∞` 下，比值 `f_FD/f_MB` 与 `f_BE/f_MB`
   均趋于 `1`。
-/
theorem fdbe_main (β μ : ℝ) (hβ : 0 < β) :
    (∀ ε : ℝ, 0 ≤ fFD β ε μ ∧ fFD β ε μ ≤ 1) ∧
    (∀ ε : ℝ, 0 < boseDenom β ε μ → 0 < fBE β ε μ) ∧
    (∀ C : ℝ, ∃ ε : ℝ, μ < ε ∧ C < fBE β ε μ) ∧
    Tendsto (fun x : ℝ => fdX x / mbX x) atTop (𝓝 1) ∧
    Tendsto (fun x : ℝ => beX x / mbX x) atTop (𝓝 1) :=
  ⟨fun ε => fd_bounds β ε μ, fun ε h => be_pos β ε μ h,
    be_unbounded β μ hβ, dilute_fd_ratio, dilute_be_ratio⟩

/-! ### 5. Non-triviality witnesses -/

/-- At zero argument the Fermi–Dirac occupation is exactly `1/2`. -/
theorem fdX_zero : fdX 0 = 1 / 2 := by
  norm_num [fdX]

/-- At `x = log 2` the Bose–Einstein occupation is exactly `1`. -/
theorem beX_log_two : beX (Real.log 2) = 1 := by
  unfold beX
  rw [Real.exp_log (by norm_num)]
  norm_num

/-- At `x = log(3/2)` the Bose–Einstein occupation is exactly `2`, already
exceeding the Fermi–Dirac upper bound `1`. -/
theorem beX_log_three_halves : beX (Real.log (3 / 2)) = 2 := by
  unfold beX
  rw [Real.exp_log (by norm_num)]
  norm_num

/-- At `x = log 3` the Fermi–Dirac occupation is exactly `1/4`. -/
theorem fdX_log_three : fdX (Real.log 3) = 1 / 4 := by
  unfold fdX
  rw [Real.exp_log (by norm_num)]
  norm_num

/-- **Non-triviality: the Fermi–Dirac bound is attained at an interior point.**
`f_FD(0) = 1/2`, so the range `[0,1]` is not satisfied only by degenerate
endpoints.

**非平凡性：Fermi–Dirac 界在内部点取到。**
`f_FD(0) = 1/2`，故取值范围 `[0,1]` 并非只由退化端点满足。
-/
theorem nontriviality_fd_value : 0 < fdX 0 ∧ fdX 0 < 1 := by
  rw [fdX_zero]
  norm_num

/-- **Non-triviality: the Bose–Einstein occupation takes finite positive
values.** `f_BE(log 2) = 1 > 0`.

**非平凡性：Bose–Einstein 占据取有限正值。**
`f_BE(log 2) = 1 > 0`。
-/
theorem nontriviality_be_value : 0 < beX (Real.log 2) := by
  rw [beX_log_two]
  norm_num

/-- **Non-triviality: the Bose–Einstein occupation exceeds one.**
`f_BE(log(3/2)) = 2`, so there is no upper bound analogous to `f_FD ≤ 1`.

**非平凡性：Bose–Einstein 占据超过 1。**
`f_BE(log(3/2)) = 2`，故不存在类似 `f_FD ≤ 1` 的上界。
-/
theorem nontriviality_be_exceeds_one : ∃ x : ℝ, 0 < x ∧ 1 < beX x := by
  obtain ⟨x, hx, hCx⟩ := beX_unbounded 1
  exact ⟨x, hx, hCx⟩

/-- **Non-triviality: away from the dilute limit FD is strictly below MB.**
At `x = 0`, `f_FD = 1/2 < 1 = f_MB`.

**非平凡性：远离稀薄极限时 FD 严格低于 MB。**
在 `x = 0` 处，`f_FD = 1/2 < 1 = f_MB`。
-/
theorem nontriviality_fd_below_mb : fdX 0 < mbX 0 := by
  simpa [fdX_zero, mbX] using fdX_lt_mbX 0

/-- **Non-triviality: away from the dilute limit BE is strictly above MB.**
At `x = log 2`, `f_MB = 1/2 < 1 = f_BE`.

**非平凡性：远离稀薄极限时 BE 严格高于 MB。**
在 `x = log 2` 处，`f_MB = 1/2 < 1 = f_BE`。
-/
theorem nontriviality_mb_below_be : mbX (Real.log 2) < beX (Real.log 2) := by
  have hx : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simpa [beX_log_two] using mbX_lt_beX (Real.log 2) hx

/-- **Non-triviality: the ratio is not identically one.**
At `x = 0`, `f_FD/f_MB = 1/2 ≠ 1`, so the dilute-limit ratio statement has
content.

**非平凡性：比值并非恒等于 1。**
在 `x = 0` 处 `f_FD/f_MB = 1/2 ≠ 1`，故稀薄极限比值陈述有实质内容。
-/
theorem nontriviality_ratio_at_zero : fdX 0 / mbX 0 = 1 / 2 := by
  rw [fdX_zero]
  norm_num [mbX]

/-- **Non-triviality: the bosonic positivity hypothesis is satisfiable.**
`boseDenom 1 (log 2) 0 = exp(log 2) - 1 = 1 > 0`.

**非平凡性：玻色正性假设可满足。**
`boseDenom 1 (log 2) 0 = exp(log 2) - 1 = 1 > 0`。
-/
theorem nontriviality_denom_pos : 0 < boseDenom 1 (Real.log 2) 0 :=
  (boseDenom_pos_iff 1 (Real.log 2) 0 one_pos).mpr (Real.log_pos (by norm_num))

end FDBE

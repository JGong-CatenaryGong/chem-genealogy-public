/-
  ChemRelation — proofs for the relation exploration between TH-000007
  (Kramers Rate Theory) and TH-000012 (Smoluchowski Diffusion).

  Content, all under the explicit bridge data of `BarrierBridge`:

  1. Factorisation through the right interface. Both Kramers rates are the
     product of a purely left-side prefactor with the *same* right-side
     object, the Gibbs/Boltzmann density `B.density` evaluated at the marked
     point `B.xb`:
     `k_H = (ω₀ω_b/(2πγ))·B.density(x_b)`,
     `k_TST = (ω₀/(2π))·B.density(x_b)`.

  2. The right interface certifies that this shared factor is a
     detailed-balance object: `J(x_b) = 0` and
     `p'(x_b)+βp(x_b)V'(x_b) = 0` for `p = B.density`, by the accepted right
     primary theorem `Smoluchowski.zero_current_iff_local_detailed_balance`.

  3. The shared factor cancels in the comparison. Because it is strictly
     positive, `k_H < k_TST` is equivalent to the prefactor inequality, and
     the exact ratio is the Kramers transmission coefficient alone,
     `k_H / k_TST = ω_b/γ`. Hence the ordering and the ratio are independent
     of `β` and of the Smoluchowski side.

  4. Invariance statements: the ordering depends only on `(ω_b, γ)`, so two
     bridges differing in `β`, `E_b`, `D`, `V` or `x_b` (but agreeing on
     `ω_b`, `γ`) have the same ordering and the same rate ratio.

  Nothing here derives a rate from the current, and nothing derives the
  current from a rate; see `Definitions` and `report.json` for the recorded
  premise gaps.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Definitions

namespace ChemRelation

/-! ## 1. Factorisation of both Kramers rates through the right-endpoint density -/

/-- 高摩擦速率的分解（中文）：`k_H = (ω₀ω_b/(2πγ))·p(x_b)`，其中 `p` 是右端
Smoluchowski 接口在桥参数下的 Boltzmann 密度。

Factorisation of the high-friction rate: `k_H = (ω₀ω_b/(2πγ))·p(x_b)`, where
`p` is the right-endpoint Smoluchowski Boltzmann density at the bridge
parameters. -/
theorem highFrictionRate_eq_prefactor_mul_density (B : BarrierBridge) :
    Kramers.highFrictionRate B.M =
      (B.M.omega0 * B.M.omegab / (2 * Real.pi * B.M.gamma)) * B.density B.xb := by
  rw [Kramers.highFrictionRate, ← B.density_eq_expFactor]

/-- 过渡态平台的分解（中文）：`k_TST = (ω₀/(2π))·p(x_b)`，与 `k_H` 共用同一个
右端 Boltzmann 密度因子。

Factorisation of the transition-state plateau: `k_TST = (ω₀/(2π))·p(x_b)`,
sharing the very same right-endpoint Boltzmann density factor as `k_H`. -/
theorem tstPlateau_eq_prefactor_mul_density (B : BarrierBridge) :
    Kramers.tstPlateau B.M =
      (B.M.omega0 / (2 * Real.pi)) * B.density B.xb := by
  rw [Kramers.tstPlateau, ← B.density_eq_expFactor]

/-! ## 2. The shared factor is a right-endpoint detailed-balance density -/

/-- 标定点处 Smoluchowski 电流为零（中文）：对桥所携带的 Boltzmann 密度 `p`，
`J(x_b) = 0`。直接调用右端已接受定理 `Smoluchowski.boltzmann_current_zero`；
不需要任何区域假设。

Zero Smoluchowski current at the marked point: for the Boltzmann density `p`
carried by the bridge, `J(x_b) = 0`. This invokes the accepted right-endpoint
theorem `Smoluchowski.boltzmann_current_zero`; no regime hypothesis is
needed. -/
theorem barrier_current_zero (B : BarrierBridge) :
    Smoluchowski.current B.D B.M.beta B.density B.V B.xb = 0 :=
  Smoluchowski.boltzmann_current_zero B.D_ne B.M.beta_pos B.V_diff B.xb

/-- 标定点处局部细致平衡（中文）：`p'(x_b)+βp(x_b)V'(x_b) = 0`。由右端主定理
`Smoluchowski.zero_current_iff_local_detailed_balance` 作用于
`barrier_current_zero` 得到，因此使用了右端的**主声明**而非仅定义展开。

Local detailed balance at the marked point: `p'(x_b)+βp(x_b)V'(x_b) = 0`.
Obtained by applying the accepted right-endpoint **primary** theorem
`Smoluchowski.zero_current_iff_local_detailed_balance` to
`barrier_current_zero`, so the right primary declaration is genuinely used. -/
theorem barrier_localDetailedBalance (B : BarrierBridge) :
    Smoluchowski.localDetailedBalance B.M.beta B.density B.V B.xb :=
  (Smoluchowski.zero_current_iff_local_detailed_balance B.D_ne B.M.beta_pos
    (fun y => B.density_pos y) B.V_diff
    (fun y => B.density_differentiable y)).1 (barrier_current_zero B)

/-! ## 3. The shared factor cancels: ordering and ratio -/

/-- 共享因子约去（中文）：由于 `p(x_b) > 0`，`k_H < k_TST` 当且仅当前因子不等式
`ω₀ω_b/(2πγ) < ω₀/(2π)` 成立。右端 Boltzmann 密度只是严格正的公共乘子。

The shared factor cancels: since `p(x_b) > 0`, `k_H < k_TST` holds iff the
prefactor inequality `ω₀ω_b/(2πγ) < ω₀/(2π)` holds. The right-endpoint
Boltzmann density is only a strictly positive common multiplier. -/
theorem ordering_iff_prefactor (B : BarrierBridge) :
    Kramers.highFrictionRate B.M < Kramers.tstPlateau B.M ↔
      B.M.omega0 * B.M.omegab / (2 * Real.pi * B.M.gamma) <
        B.M.omega0 / (2 * Real.pi) := by
  rw [highFrictionRate_eq_prefactor_mul_density B,
    tstPlateau_eq_prefactor_mul_density B]
  exact mul_lt_mul_iff_of_pos_right (B.density_pos B.xb)

/-- 精确速率比（中文）：`k_H / k_TST = κ = ω_b/γ`。Boltzmann 因子在比值中
恰好约去，故比值只由 Kramers 侧的透射系数决定。

Exact rate ratio: `k_H / k_TST = κ = ω_b/γ`. The Boltzmann factor cancels
exactly in the ratio, so the ratio is fixed by the Kramers transmission
coefficient alone. -/
theorem ratio_eq_transmission (B : BarrierBridge) :
    Kramers.highFrictionRate B.M / Kramers.tstPlateau B.M =
      Kramers.transmission B.M := by
  have hne : Kramers.tstPlateau B.M ≠ 0 :=
    ne_of_gt (Kramers.tstPlateau_pos B.M)
  rw [Kramers.highFrictionRate_eq_tst_mul_transmission]
  field_simp [hne]

/-- 速率比的显式形式（中文）：`k_H / k_TST = ω_b/γ`，不出现 `β`、`E_b`、`D`、
`V` 或 `x_b`。

Explicit rate ratio: `k_H / k_TST = ω_b/γ`, with no occurrence of `β`, `E_b`,
`D`, `V` or `x_b`. -/
theorem ratio_eq_omegab_div_gamma (B : BarrierBridge) :
    Kramers.highFrictionRate B.M / Kramers.tstPlateau B.M =
      B.M.omegab / B.M.gamma := by
  rw [ratio_eq_transmission]
  rfl

/-- 序关系只由透射系数决定（中文）：对任意 Kramers 模型，
`k_H < k_TST ↔ κ < 1`。

The ordering is decided by the transmission coefficient alone: for every
Kramers model, `k_H < k_TST ↔ κ < 1`. -/
theorem ordering_iff_transmission (M : Kramers.KramersModel) :
    Kramers.highFrictionRate M < Kramers.tstPlateau M ↔
      Kramers.transmission M < 1 := by
  rw [Kramers.rate_lt_tst_iff, Kramers.transmission_lt_one_iff]

/-- 高摩擦区的严格比较在桥几何下依然成立（中文）：若 `ω_b < γ`，则
`k_H < k_TST`，与桥前提所选的 `E_b`、`β`、`D`、`V`、`x_b` 无关。

The strict high-friction comparison survives the bridge geometry: if
`ω_b < γ`, then `k_H < k_TST`, independently of the `E_b`, `β`, `D`, `V`,
`x_b` selected by the bridge. -/
theorem barrier_highFriction_strict (B : BarrierBridge)
    (hregime : B.M.omegab < B.M.gamma) :
    Kramers.highFrictionRate B.M < Kramers.tstPlateau B.M :=
  Kramers.highFrictionRate_lt_tstPlateau B.M hregime

/-! ## 4. Invariance: the ordering and the ratio ignore the Smoluchowski side -/

/-- 序关系的 `β`/`E_b` 无关性（中文）：两个 Kramers 模型只要 `γ` 与 `ω_b`
相同（`β`、`E_b`、`ω₀`、`m` 任意），其高摩擦严格比较的真值相同。

Ordering is independent of `β` and `E_b`: two Kramers models that agree on
`γ` and `ω_b` (with `β`, `E_b`, `ω₀`, `m` arbitrary) have the same truth value
for the strict high-friction comparison. -/
theorem ordering_independent_of_beta_and_barrier (M M' : Kramers.KramersModel)
    (hg : M'.gamma = M.gamma) (ho : M'.omegab = M.omegab) :
    (Kramers.highFrictionRate M' < Kramers.tstPlateau M') ↔
      (Kramers.highFrictionRate M < Kramers.tstPlateau M) := by
  rw [Kramers.rate_lt_tst_iff M', Kramers.rate_lt_tst_iff M, hg, ho]

/-- 速率比的桥无关性（中文）：两个桥只要 `γ` 与 `ω_b` 相同，其精确速率比
相同；`β`、`E_b`、`D`、`V`、`x_b` 都不影响该比值。

The rate ratio is bridge-independent: two bridges that agree on `γ` and `ω_b`
have the same exact rate ratio; `β`, `E_b`, `D`, `V` and `x_b` do not affect
it. -/
theorem ratio_independent_of_bridge (B B' : BarrierBridge)
    (hg : B'.M.gamma = B.M.gamma) (ho : B'.M.omegab = B.M.omegab) :
    Kramers.highFrictionRate B.M / Kramers.tstPlateau B.M =
      Kramers.highFrictionRate B'.M / Kramers.tstPlateau B'.M := by
  rw [ratio_eq_omegab_div_gamma, ratio_eq_omegab_div_gamma, hg, ho]

/-! ## 5. Failure of the naive implications (distinguishability) -/

/-- 右端不足以判定左端序关系（中文）：即使标定点处 `J(x_b) = 0` 与局部细致
平衡成立，Kramers 的严格比较仍可能失败——只要 `γ < ω_b`。这是“右端局部
细致平衡 ⇒ 左端严格压低”这一候选蕴含的反例方向。

The right endpoint cannot decide the left ordering: even though `J(x_b) = 0`
and local detailed balance hold at the marked point, the Kramers strict
comparison may fail — namely when `γ < ω_b`. This is the counterexample
direction for the candidate implication "right local detailed balance ⇒ left
strict suppression". -/
theorem detailedBalance_not_implying_ordering (B : BarrierBridge)
    (h : B.M.gamma < B.M.omegab) :
    Smoluchowski.current B.D B.M.beta B.density B.V B.xb = 0 ∧
      Smoluchowski.localDetailedBalance B.M.beta B.density B.V B.xb ∧
      ¬ (Kramers.highFrictionRate B.M < Kramers.tstPlateau B.M) := by
  refine ⟨barrier_current_zero B, barrier_localDetailedBalance B, ?_⟩
  rw [Kramers.rate_lt_tst_iff]
  exact not_lt.mpr (le_of_lt h)

end ChemRelation

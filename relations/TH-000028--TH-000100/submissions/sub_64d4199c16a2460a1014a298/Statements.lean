/-
  Statements and non-empty concrete witnesses for the conditional composition
  between TH-000028 (Förster resonance energy transfer) and TH-000100
  (Strickler–Berg integrated absorption–emission relation).

  TH-000028 与 TH-000100 关系（条件组合）的声明与非空具体见证。
-/
import Proofs

noncomputable section

namespace ChemRelation

open ChemLean.Kernel

/-- **Primary relation declaration.**  Conditional composition of the left
Förster weak-coupling rate efficiency and distance law with the right
Strickler–Berg radiative/nonradiative roles, under the explicit bridge premise
`k_D = k_r + k_nr`.

**主关系声明。** 在显式桥前提 `k_D = k_r + k_nr` 下，将左侧 Förster 弱耦合
速率效率/距离律与右侧 Strickler–Berg 辐射/非辐射角色条件组合。 -/
theorem Result {kr knr kD R0 R : ℝ}
    (hbridge : bridgePremise kr knr kD)
    (hkr : 0 < kr) (hknr : 0 ≤ knr) (hR0 : 0 < R0) (hR : 0 < R) :
    ResultStatement kr knr kD R0 R :=
  result hbridge hkr hknr hR0 hR

namespace Witness

/-- Non-empty concrete witness: `k_r = 2`, `k_nr = 1`, `k_D = 3`, `R₀ = 1`,
`R = 2`, satisfying all hypotheses of `ChemRelation.Result` (in particular the
bridge `3 = 2 + 1`).

非空具体见证：`k_r = 2`、`k_nr = 1`、`k_D = 3`、`R₀ = 1`、`R = 2`，满足
`ChemRelation.Result` 的全部假设（特别是桥 `3 = 2 + 1`）。 -/
theorem witness_Result : ResultStatement 2 1 3 1 2 :=
  Result (kr := 2) (knr := 1) (kD := 3) (R0 := 1) (R := 2)
    (by unfold bridgePremise; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Explicit numerical non-triviality checks at the witness point:
`observedLifetime 2 1 = 1/3 = (k_D)⁻¹`, `radiativeLifetime 2 = 1/2`,
`τ < τ₀`, `Φ_f = 2/3`, `transferEfficiency 2 1 = 1/65`,
`rateEfficiency 3 (transferRate 3 2 1) = 1/65`,
`transferRate 3 2 1 = 3/64`, at `R = R₀` one has `transferRate 3 1 1 = 3`,
`rateEfficiency 3 3 = 1/2`, residual yield `1/3 = (2/3)/2`, and the
transfer-to-yield ratio is `3/128 = (3/64)/2`.

见证点处的显式数值非平凡性检验：`observedLifetime 2 1 = 1/3 = (k_D)⁻¹`，
`radiativeLifetime 2 = 1/2`，`τ < τ₀`，`Φ_f = 2/3`，
`transferEfficiency 2 1 = 1/65`，
`rateEfficiency 3 (transferRate 3 2 1) = 1/65`，
`transferRate 3 2 1 = 3/64`；在 `R = R₀` 处 `transferRate 3 1 1 = 3`，
`rateEfficiency 3 3 = 1/2`，剩余产率 `1/3 = (2/3)/2`，转移/产率之比为
`3/128 = (3/64)/2`。 -/
theorem witness_values :
    bridgePremise 2 1 3 ∧
    (3 : ℝ) = (SB.observedLifetime 2 1)⁻¹ ∧
    SB.observedLifetime 2 1 = 1 / 3 ∧
    SB.radiativeLifetime 2 = 1 / 2 ∧
    SB.observedLifetime 2 1 < SB.radiativeLifetime 2 ∧
    SB.fluorescenceYield 2 1 = 2 / 3 ∧
    Forster.transferEfficiency 2 1 = 1 / 65 ∧
    Forster.transferRate 3 2 1 = 3 / 64 ∧
    Forster.rateEfficiency 3 (Forster.transferRate 3 2 1) = 1 / 65 ∧
    Forster.transferRate 3 1 1 = 3 ∧
    Forster.rateEfficiency 3 (Forster.transferRate 3 1 1) = 1 / 2 ∧
    fretResidualYield 2 1 (Forster.transferRate 3 1 1) = 1 / 3 ∧
    fretResidualYield 2 1 (Forster.transferRate 3 1 1) =
      SB.fluorescenceYield 2 1 / 2 ∧
    Forster.rateEfficiency 3 (Forster.transferRate 3 2 1) /
        fretResidualYield 2 1 (Forster.transferRate 3 2 1) = 3 / 128 ∧
    Forster.rateEfficiency 3 (Forster.transferRate 3 2 1) +
        fretResidualYield 2 1 (Forster.transferRate 3 2 1) +
        1 / (2 + 1 + Forster.transferRate 3 2 1) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [bridgePremise, fretResidualYield, Forster.transferEfficiency,
      Forster.rateEfficiency, Forster.transferRate, SB.observedLifetime,
      SB.radiativeLifetime, SB.fluorescenceYield]

/-- Boundary/exclusion witness: the bridge premise is a genuine extra premise,
not derivable from either interface alone.  With `k_r = 2`, `k_nr = 1` and
`k_D = 1`, `bridgePremise 2 1 1` is false; the left interface still satisfies
its own rate law (`rateEfficiency 1 (transferRate 1 2 1) = 1/65`), while the
right interface gives `(observedLifetime 2 1)⁻¹ = 3 ≠ 1`.

边界/排除见证：桥前提是真正的额外前提，不能仅由任何一方接口推出。取
`k_r = 2`、`k_nr = 1`、`k_D = 1`，`bridgePremise 2 1 1` 为假；左接口仍满足
自身速率律（`rateEfficiency 1 (transferRate 1 2 1) = 1/65`），而右接口给出
`(observedLifetime 2 1)⁻¹ = 3 ≠ 1`。 -/
theorem boundary_bridge_fails :
    ¬ bridgePremise 2 1 1 ∧
    Forster.rateEfficiency 1 (Forster.transferRate 1 2 1) = 1 / 65 ∧
    (SB.observedLifetime 2 1)⁻¹ = 3 ∧
    (1 : ℝ) ≠ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold bridgePremise
    norm_num
  · norm_num [Forster.rateEfficiency, Forster.transferRate]
  · norm_num [SB.observedLifetime]
  · norm_num

/-- Exclusion of identifying the transfer rate with the radiative rate: at
`R = R₀` the transfer rate equals the total decay rate `k_D = k_r + k_nr = 3`,
not the SB radiative rate `k_r = 2`, and at `R = 2R₀` it is `3/64 ≠ 2`.  The
transfer and radiative channels play distinct roles; the composition uses
`k_D = k_r + k_nr`, not `k_T = k_r`.

排除把转移速率等同于辐射速率：在 `R = R₀` 处转移速率等于总衰变速率
`k_D = k_r + k_nr = 3`，而不是 SB 辐射速率 `k_r = 2`；在 `R = 2R₀` 处为
`3/64 ≠ 2`。转移通道与辐射通道角色不同，组合使用的是 `k_D = k_r + k_nr`，
而非 `k_T = k_r`。 -/
theorem boundary_transfer_not_radiative :
    Forster.transferRate 3 1 1 = 3 ∧
    (2 : ℝ) ≠ 3 ∧
    Forster.transferRate 3 2 1 = 3 / 64 ∧
    (2 : ℝ) ≠ 3 / 64 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Forster.transferRate]

/-- Exclusion of a full determination of `R₀` from the Strickler–Berg band
data inside the two interfaces: `R₀` remains a free parameter on the left.
With fixed SB rates `k_r = 2`, `k_nr = 1` and fixed distance `R = 2`,
`R₀ = 1` gives efficiency `1/65` while `R₀ = 2` gives `1/2`.  Hence the
microscopic link from spectral overlap to `R₀` is outside the formalized
interfaces and is not claimed.

排除在双方接口内由 Strickler–Berg 谱带数据完全确定 `R₀`：`R₀` 在左侧仍是自由
参数。固定 SB 速率 `k_r = 2`、`k_nr = 1` 与固定距离 `R = 2`，`R₀ = 1` 时效率
为 `1/65`，`R₀ = 2` 时为 `1/2`。因此由光谱重叠到 `R₀` 的微观联系不在已形式化
接口内，本关系不作此声称。 -/
theorem boundary_R0_not_determined :
    Forster.transferEfficiency 2 1 = 1 / 65 ∧
    Forster.transferEfficiency 2 2 = 1 / 2 ∧
    (1 / 65 : ℝ) ≠ 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [Forster.transferEfficiency]

/-- Zero-nonradiative witness: `k_r = 1`, `k_nr = 0`, `k_D = k_r = 1`,
`R₀ = 1`, `R = 1`.  The SB observed and radiative lifetimes coincide, the FRET
efficiency is `1/2`, and the residual donor fluorescence yield is also `1/2`,
so they sum to one.

无非辐射见证：`k_r = 1`、`k_nr = 0`、`k_D = k_r = 1`、`R₀ = 1`、`R = 1`。
SB 实测寿命与辐射寿命相等，FRET 效率为 `1/2`，剩余供体荧光产率也为 `1/2`，
二者之和为 1。 -/
theorem witness_zero_nonradiative :
    SB.observedLifetime 1 0 = SB.radiativeLifetime 1 ∧
    Forster.rateEfficiency 1 (Forster.transferRate 1 1 1) = 1 / 2 ∧
    SB.fluorescenceYield 1 (Forster.transferRate 1 1 1) = 1 / 2 ∧
    (1 : ℝ) / 2 + 1 / 2 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [SB.observedLifetime, SB.radiativeLifetime]
  · norm_num [Forster.rateEfficiency, Forster.transferRate]
  · norm_num [SB.fluorescenceYield, Forster.transferRate]
  · norm_num

end Witness

end ChemRelation

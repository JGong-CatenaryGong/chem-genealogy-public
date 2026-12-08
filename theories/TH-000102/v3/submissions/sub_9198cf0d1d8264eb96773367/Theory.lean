/-
  TH-000102 — Manley–Rowe 光子通量关系
  TH-000102 — Manley–Rowe photon-flux relations

  `Theory.lean`：主定理。 / The main theorems.

  理论要点（据 Theory Card 中文表述）：共线无损和频满足 `ω₃ = ω₁ + ω₂`；定义光子通量
  `Φ_j = I_j/(ℏω_j)`（共同作用面积）；约定波 1、2 被消耗、波 3 被产生时
  `dΦ₁/dz = dΦ₂/dz = -dΦ₃/dz`，于是 `Φ₁+Φ₃`、`Φ₂+Φ₃`、`Φ₁-Φ₂` 是传播不变量；
  只有同时满足 `ω₃ = ω₁ + ω₂` 才得到 `d(I₁+I₂+I₃)/dz = 0`。

  Key points: collinear lossless SFG with `ω₃ = ω₁ + ω₂`; photon fluxes `Φ_j = I_j/(ℏω_j)`
  on a common interaction area; with waves 1, 2 depleted and wave 3 generated,
  `dΦ₁/dz = dΦ₂/dz = -dΦ₃/dz`, hence `Φ₁+Φ₃`, `Φ₂+Φ₃`, `Φ₁-Φ₂` are propagation invariants;
  `d(I₁+I₂+I₃)/dz = 0` follows only together with the frequency-matching condition.
-/
import Proofs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

noncomputable section

namespace MANLEY

open ChemLean.Kernel

/-! ## ① 通量定义的自洽性 / Consistency of the flux definition -/

/-- 通量与光强互为反演：`ℏω·(I/(ℏω)) = I`。 / Flux and intensity are inverse to each other. -/
theorem flux_intensity_roundtrip : fluxRoundTripStatement := by
  intro hbar omega I hh ho
  unfold intensity photonFlux
  field_simp

/-- 正光强给出正光子通量（卡片假设 `I_j > 0`、`ℏ, ω > 0`）。
    Positive intensity yields a positive photon flux. -/
theorem photon_flux_pos : fluxPositiveStatement := by
  intro hbar omega I hh ho hI
  unfold photonFlux
  positivity

/-- 通量斜率与光强斜率的关系 `dΦ/dz = (dI/dz)/(ℏω)`。
    The flux slope in terms of the intensity slope. -/
theorem flux_slope : fluxSlopeStatement := by
  intro hbar omega dI I z hh ho hI
  simpa [photonFlux] using hI.div_const (hbar * omega)

/-! ## ② 三个传播不变量 / The three propagation invariants -/

/-- 逐点形式：三个组合的斜率处处为零。 / Pointwise: all three combinations have zero slope. -/
theorem flux_invariant_slopes : fluxInvariantSlopesStatement := by
  intro P1 P2 P3 R z h1 h2 h3
  exact ⟨slope_sum13 P1 P3 R z h1 h3, slope_sum23 P2 P3 R z h2 h3, slope_diff12 P1 P2 R z h1 h2⟩

/-- `Φ₁ + Φ₃` 沿传播守恒。 / `Φ₁ + Φ₃` is conserved along propagation. -/
theorem flux_sum13_const : fluxSum13ConstStatement := by
  intro P1 P2 P3 R hMR a b
  exact const_of_zero_slope (invSumF P1 P3)
    (fun z => slope_sum13 P1 P3 R z (hMR z).1 (hMR z).2.2) a b

/-- `Φ₂ + Φ₃` 沿传播守恒。 / `Φ₂ + Φ₃` is conserved along propagation. -/
theorem flux_sum23_const : fluxSum23ConstStatement := by
  intro P1 P2 P3 R hMR a b
  exact const_of_zero_slope (invSumF P2 P3)
    (fun z => slope_sum23 P2 P3 R z (hMR z).2.1 (hMR z).2.2) a b

/-- `Φ₁ − Φ₂` 沿传播守恒。 / `Φ₁ − Φ₂` is conserved along propagation. -/
theorem flux_diff12_const : fluxDiff12ConstStatement := by
  intro P1 P2 P3 R hMR a b
  exact const_of_zero_slope (invDiffF P1 P2)
    (fun z => slope_diff12 P1 P2 R z (hMR z).1 (hMR z).2.1) a b

/-! ## ③ 总光强：频率匹配才守恒 / Total intensity: conserved only with frequency matching -/

/-- 总光强的斜率恒为 `ℏ R(z)(ω₁+ω₂−ω₃)`。 / The slope of the total intensity. -/
theorem total_intensity_derivative : totalIntensityDerivativeStatement := by
  intro hbar w1 w2 w3 P1 P2 P3 R z h1 h2 h3
  have hraw := totalIntensity_hasDerivAt hbar w1 w2 w3 P1 P2 P3 R z h1 h2 h3
  have key : (hbar * w1 * R z + hbar * w2 * R z) + hbar * w3 * (-(R z))
      = hbar * R z * (w1 + w2 - w3) := slope_collapse hbar w1 w2 w3 (R z)
  rw [key] at hraw
  exact hraw

/-- 主定理：`ω₃ = ω₁ + ω₂` 时 `I₁ + I₂ + I₃` 沿传播守恒。
    Main theorem: when `ω₃ = ω₁ + ω₂`, the total intensity is conserved. -/
theorem total_intensity_const : totalIntensityConstStatement := by
  intro hbar w1 w2 w3 P1 P2 P3 R hMR hE hh a b
  refine const_of_zero_slope (totalIntensity hbar w1 w2 w3 P1 P2 P3) (fun z => ?_) a b
  have h := total_intensity_derivative hbar w1 w2 w3 P1 P2 P3 R z
    (hMR z).1 (hMR z).2.1 (hMR z).2.2
  simpa [hE] using h

/-- 失配且确有转换时总光强不驻定：能量守恒并非仅由光子平衡给出。
    Off resonance with nonzero conversion the total intensity is not stationary:
    photon balance alone does not give energy conservation. -/
theorem total_intensity_not_stationary : totalIntensityNotStationaryStatement := by
  intro hbar w1 w2 w3 P1 P2 P3 R z h1 h2 h3 hh hR hE hcon
  have hd := total_intensity_derivative hbar w1 w2 w3 P1 P2 P3 R z h1 h2 h3
  have huniq : 0 = hbar * R z * (w1 + w2 - w3) := hcon.unique hd
  have hne : hbar * R z * (w1 + w2 - w3) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hh hR) ?_
    exact (mismatch_iff w1 w2 w3).mpr hE
  exact hne huniq.symm

/-! ## ④ 离散光子记账 / Discrete photon bookkeeping -/

/-- “两泵浦各少一个光子、和频多一个光子”保持三个整数不变量。
    Annihilating one photon from each pump and creating one sum-frequency photon
    preserves the three integer invariants. -/
theorem cascade_invariants : cascadeInvariantStatement := by
  intro k n1 n2 n3
  refine ⟨?_, ?_, ?_⟩
  · simp only [cascade]
    ring
  · simp only [cascade]
    ring
  · simp only [cascade]
    ring

/-- 离散能量记账：一次 `k` 事件转换改变 `−k(ω₁+ω₂−ω₃)`，即 `k(ω₃−ω₁−ω₂)`。
    Discrete energy bookkeeping for one conversion of `k` events. -/
theorem quantum_energy_balance : quantumEnergyBalanceStatement := by
  intro w1 w2 w3 k n1 n2 n3
  simp only [quantumEnergy, cascade]
  push_cast
  ring

/-- 频率匹配时离散能量守恒。 / With frequency matching the discrete energy is conserved. -/
theorem quantum_energy_conserved : quantumEnergyConservedStatement := by
  intro w1 w2 w3 k n1 n2 n3 hE
  rw [quantum_energy_balance, hE]
  ring

/-- 不变量不是把结论写进定义：`k ≠ 0` 时泵浦光子数确实减少。
    The invariants are not definitional: for `k ≠ 0` the pump photon number really drops. -/
theorem cascade_changes_pumps : cascadeChangesPumpsStatement := by
  intro k n1 n2 n3 hk
  simp only [cascade]
  intro h
  exact hk (by linarith)

/-! ## ⑤ 量纲核对 / Dimension check -/

/-- 光子通量的量纲为 `L⁻²T⁻¹`（每面积每秒），与 `I/(ℏω)` 一致。
    The photon flux has dimension `L⁻²T⁻¹`, as `I/(ℏω)` requires. -/
theorem photon_flux_dimension : photonFluxDimensionStatement := by
  unfold photonFluxDimensionStatement
  decide

end MANLEY

end

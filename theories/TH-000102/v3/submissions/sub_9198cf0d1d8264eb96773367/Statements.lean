/-
  TH-000102 — Manley–Rowe 光子通量关系
  `Statements.lean`：待证命题（`Prop` 值定义），供机械核对与关系分析。
  Statements: the propositions to be proved, as `Prop`-valued definitions.
-/
import Definitions

noncomputable section

namespace MANLEY

open ChemLean.Kernel

/-! ## ① 通量定义的自洽性 / Consistency of the flux definition -/

/-- `I = ℏω · (I/(ℏω))`：通量定义不丢信息。 / The flux definition loses no information. -/
def fluxRoundTripStatement : Prop :=
  ∀ (hbar omega I : ℝ), hbar ≠ 0 → omega ≠ 0 → intensity hbar omega (photonFlux hbar omega I) = I

/-- 正光强给出正光子通量（卡片假设 `I_j > 0`）。 / Positive intensity gives a positive flux. -/
def fluxPositiveStatement : Prop :=
  ∀ (hbar omega I : ℝ), 0 < hbar → 0 < omega → 0 < I → 0 < photonFlux hbar omega I

/-- 通量斜率和光强斜率由 `dΦ/dz = (dI/dz)/(ℏω)` 相联。
    Flux slope and intensity slope are linked by `dΦ/dz = (dI/dz)/(ℏω)`. -/
def fluxSlopeStatement : Prop :=
  ∀ (hbar omega dI : ℝ) (I : Profile) (z : ℝ), hbar ≠ 0 → omega ≠ 0 →
    HasDerivAt I dI z →
      HasDerivAt (fun w => photonFlux hbar omega (I w)) (dI / (hbar * omega)) z

/-! ## ② 三个不变量 / The three invariants -/

/-- 耦合波关系（微分形式）：`dΦ₁/dz = dΦ₂/dz = -dΦ₃/dz`，记共同斜率为 `R`。
    The coupled-wave relations in differential form: waves 1 and 2 are depleted at the
    common rate `R`, wave 3 grows at `R`. -/
def coupledWaveRelations (P1 P2 P3 R : Profile) : Prop :=
  ∀ z, HasDerivAt P1 (R z) z ∧ HasDerivAt P2 (R z) z ∧ HasDerivAt P3 (-(R z)) z

/-- 逐点形式：三个组合的斜率在每一点都为零。
    Pointwise form: the slope of each of the three combinations vanishes everywhere. -/
def fluxInvariantSlopesStatement : Prop :=
  ∀ (P1 P2 P3 R : Profile) (z : ℝ),
    HasDerivAt P1 (R z) z → HasDerivAt P2 (R z) z → HasDerivAt P3 (-(R z)) z →
      HasDerivAt (invSumF P1 P3) 0 z ∧ HasDerivAt (invSumF P2 P3) 0 z ∧
        HasDerivAt (invDiffF P1 P2) 0 z

/-- `Φ₁ + Φ₃` 是传播不变量。 / `Φ₁ + Φ₃` is a propagation invariant. -/
def fluxSum13ConstStatement : Prop :=
  ∀ (P1 P2 P3 R : Profile), coupledWaveRelations P1 P2 P3 R →
    ∀ a b : ℝ, invSumF P1 P3 a = invSumF P1 P3 b

/-- `Φ₂ + Φ₃` 是传播不变量。 / `Φ₂ + Φ₃` is a propagation invariant. -/
def fluxSum23ConstStatement : Prop :=
  ∀ (P1 P2 P3 R : Profile), coupledWaveRelations P1 P2 P3 R →
    ∀ a b : ℝ, invSumF P2 P3 a = invSumF P2 P3 b

/-- `Φ₁ − Φ₂` 是传播不变量。 / `Φ₁ − Φ₂` is a propagation invariant. -/
def fluxDiff12ConstStatement : Prop :=
  ∀ (P1 P2 P3 R : Profile), coupledWaveRelations P1 P2 P3 R →
    ∀ a b : ℝ, invDiffF P1 P2 a = invDiffF P1 P2 b

/-! ## ③ 总光强 / The total intensity -/

/-- 总光强的斜率恒为 `ℏ R(z)(ω₁ + ω₂ − ω₃)`。 / The slope of the total intensity is `ℏ R(z)(ω₁ + ω₂ − ω₃)`. -/
def totalIntensityDerivativeStatement : Prop :=
  ∀ (hbar w1 w2 w3 : ℝ) (P1 P2 P3 R : Profile) (z : ℝ),
    HasDerivAt P1 (R z) z → HasDerivAt P2 (R z) z → HasDerivAt P3 (-(R z)) z →
      HasDerivAt (totalIntensity hbar w1 w2 w3 P1 P2 P3) (hbar * R z * (w1 + w2 - w3)) z

/-- 频率匹配时总光强沿传播守恒：`d(I₁+I₂+I₃)/dz = 0`。
    With frequency matching the total intensity is conserved along propagation. -/
def totalIntensityConstStatement : Prop :=
  ∀ (hbar w1 w2 w3 : ℝ) (P1 P2 P3 R : Profile),
    coupledWaveRelations P1 P2 P3 R → w3 = w1 + w2 → hbar ≠ 0 →
      ∀ a b : ℝ,
        totalIntensity hbar w1 w2 w3 P1 P2 P3 a = totalIntensity hbar w1 w2 w3 P1 P2 P3 b

/-- 失配且确有转换时总光强不驻定：能量守恒只在频率匹配下成立。
    Off resonance, with nonzero conversion, the total intensity is not stationary. -/
def totalIntensityNotStationaryStatement : Prop :=
  ∀ (hbar w1 w2 w3 : ℝ) (P1 P2 P3 R : Profile) (z : ℝ),
    HasDerivAt P1 (R z) z → HasDerivAt P2 (R z) z → HasDerivAt P3 (-(R z)) z →
      hbar ≠ 0 → R z ≠ 0 → w3 ≠ w1 + w2 →
        ¬ HasDerivAt (totalIntensity hbar w1 w2 w3 P1 P2 P3) 0 z

/-! ## ④ 离散光子记账 / Discrete photon bookkeeping -/

/-- 每湮灭两个泵浦光子产生一个和频光子时，三个整数不变量都保持不变。
    Annihilating one photon from each pump and creating one sum-frequency photon leaves
    `n₁+n₃`, `n₂+n₃` and `n₁−n₂` unchanged. -/
def cascadeInvariantStatement : Prop :=
  ∀ k n1 n2 n3 : ℤ,
    (cascade k n1 n2 n3).1 + (cascade k n1 n2 n3).2.2 = n1 + n3 ∧
      (cascade k n1 n2 n3).2.1 + (cascade k n1 n2 n3).2.2 = n2 + n3 ∧
        (cascade k n1 n2 n3).1 - (cascade k n1 n2 n3).2.1 = n1 - n2

/-- 离散形式的能量记账：一次 `k` 事件转换使光子数能量改变 `−k(ω₁+ω₂−ω₃) = k(ω₃−ω₁−ω₂)`。
    Discrete energy bookkeeping: one conversion of `k` events changes the photon-number
    energy by `−k(ω₁+ω₂−ω₃) = k(ω₃−ω₁−ω₂)`. -/
def quantumEnergyBalanceStatement : Prop :=
  ∀ (w1 w2 w3 : ℝ) (k n1 n2 n3 : ℤ),
    quantumEnergy w1 w2 w3 (cascade k n1 n2 n3).1 (cascade k n1 n2 n3).2.1
        (cascade k n1 n2 n3).2.2
      = quantumEnergy w1 w2 w3 n1 n2 n3 - (k : ℝ) * (w1 + w2 - w3)

/-- 频率匹配时离散能量守恒。 / With frequency matching the discrete energy is conserved. -/
def quantumEnergyConservedStatement : Prop :=
  ∀ (w1 w2 w3 : ℝ) (k n1 n2 n3 : ℤ), w3 = w1 + w2 →
    quantumEnergy w1 w2 w3 (cascade k n1 n2 n3).1 (cascade k n1 n2 n3).2.1
        (cascade k n1 n2 n3).2.2
      = quantumEnergy w1 w2 w3 n1 n2 n3

/-- 不变量不是把结论写进定义：参与转换的泵浦光子数确实改变。
    The invariants are not definitional: the pump photon numbers really change. -/
def cascadeChangesPumpsStatement : Prop :=
  ∀ k n1 n2 n3 : ℤ, k ≠ 0 → (cascade k n1 n2 n3).1 ≠ n1

/-! ## ⑤ 量纲核对 / Dimension check -/

/-- 光子通量的量纲是“每面积每秒”，即 `L⁻²T⁻¹`。 / The photon flux has dimension `L⁻²T⁻¹`. -/
def photonFluxDimensionStatement : Prop :=
  photonFluxDim = { L := -2, M := 0, T := -1, I := 0, Θ := 0, N := 0, J := 0 }

end MANLEY

end

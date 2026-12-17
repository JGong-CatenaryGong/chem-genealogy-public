import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
Interface copy of right theory TH-000102 (version 3, submission sub_9198cf0d1d8264eb96773367).
Declarations and signatures are unchanged.
-/
/-
  TH-000102 — Manley–Rowe 光子通量关系
  TH-000102 — Manley–Rowe photon-flux relations

  `Definitions.lean`：载体与定义。 / Carriers and definitions.

  理论要点（据 Theory Card 中文表述）：共线、无损和频过程满足 `ω₃ = ω₁ + ω₂`；
  光子通量定义为 `Φ_j = I_j / (ℏ ω_j)`，采用共同作用面积；约定波 1、2 被消耗、波 3 被产生时
  耦合波关系为 `dΦ₁/dz = dΦ₂/dz = -dΦ₃/dz`，故 `Φ₁+Φ₃`、`Φ₂+Φ₃`、`Φ₁-Φ₂` 是传播不变量；
  再结合 `ω₃ = ω₁ + ω₂` 才得到 `d(I₁+I₂+I₃)/dz = 0`。

  Key points: collinear lossless SFG with `ω₃ = ω₁ + ω₂`; photon fluxes `Φ_j = I_j/(ℏ ω_j)`
  under a common interaction area; with waves 1, 2 depleted and wave 3 generated the
  coupled-wave relations read `dΦ₁/dz = dΦ₂/dz = -dΦ₃/dz`, so `Φ₁+Φ₃`, `Φ₂+Φ₃`, `Φ₁-Φ₂`
  are propagation invariants; only together with `ω₃ = ω₁ + ω₂` does this give
  `d(I₁+I₂+I₃)/dz = 0`.
-/

noncomputable section

namespace MANLEY

open ChemLean.Kernel

/-! ## ① 光子通量与光强 / Photon flux and intensity -/

/-- 光子通量 `Φ = I / (ℏ ω)`：共同作用面积下，光强除以单光子能量。
    Photon flux `Φ = I / (ℏ ω)`: intensity divided by the photon energy, for a common
    interaction area. -/
def photonFlux (hbar omega I : ℝ) : ℝ := I / (hbar * omega)

/-- 由光子通量回收光强 `I = ℏ ω Φ`。 / Coherent intensity `I = ℏ ω Φ` recovered from a flux. -/
def intensity (hbar omega Phi : ℝ) : ℝ := hbar * omega * Phi

/-- 传播剖面：物理量作为传播坐标 `z` 的函数。 / A propagation profile: a quantity as a function of `z`. -/
abbrev Profile : Type := ℝ → ℝ

/-! ## ② 不变量组合与总光强 / Invariant combinations and the total intensity -/

/-- Manley–Rowe 不变量 `Φ₁ + Φ₃`。 / The Manley–Rowe invariant `Φ₁ + Φ₃`. -/
def invSumF (P Q : Profile) : Profile := fun z => P z + Q z

/-- Manley–Rowe 不变量 `Φ₁ - Φ₂`。 / The Manley–Rowe invariant `Φ₁ - Φ₂`. -/
def invDiffF (P Q : Profile) : Profile := fun z => P z - Q z

/-- 由光子通量剖面给出的光强剖面 `z ↦ ℏ ω Φ(z)`。
    The intensity profile `z ↦ ℏ ω Φ(z)` carried by a photon-flux profile. -/
def weighted (hbar omega : ℝ) (P : Profile) : Profile := fun z => hbar * omega * P z

/-- 总光强 `I₁ + I₂ + I₃`。 / The total intensity `I₁ + I₂ + I₃` of the three waves. -/
def totalIntensity (hbar w1 w2 w3 : ℝ) (P1 P2 P3 : Profile) : Profile :=
  fun z => weighted hbar w1 P1 z + weighted hbar w2 P2 z + weighted hbar w3 P3 z

/-! ## ③ 离散光子记账 / Discrete photon bookkeeping -/

/-- 一次包含 `k` 个事件的转换：每个泵浦各湮灭 `k` 个光子，和频波产生 `k` 个光子。
    One conversion of `k` events: each pump loses `k` photons, the sum-frequency wave gains `k`.

    返回 `(n₁ − k, n₂ − k, n₃ + k)`，用 `ℤ` 以免截断减法丢掉“消耗”这一方向。
    Returns `(n₁ − k, n₂ − k, n₃ + k)`; `ℤ` is used so that depletion is not truncated. -/
def cascade (k n1 n2 n3 : ℤ) : ℤ × ℤ × ℤ := (n1 - k, n2 - k, n3 + k)

/-- 三波的光子数能量（以 `ℏ` 为单位）：`ω₁n₁ + ω₂n₂ + ω₃n₃`。
    Photon-number energy of the three waves in units of `ℏ`: `ω₁n₁ + ω₂n₂ + ω₃n₃`. -/
def quantumEnergy (w1 w2 w3 : ℝ) (n1 n2 n3 : ℤ) : ℝ :=
  w1 * (n1 : ℝ) + w2 * (n2 : ℝ) + w3 * (n3 : ℝ)

/-! ## ④ 量纲 / Dimensions -/

/-- 光强的量纲：功率除以面积，`M L² T⁻³ / L² = M T⁻³`。
    Dimension of an intensity, power per unit area: `M L² T⁻³ / L² = M T⁻³`. -/
def intensityDim : Dimension := { M := 1, T := -3 }

/-- 光子通量的量纲 `I / (ℏ ω)`：`M T⁻³ − (L²M T⁻¹ + T⁻¹) = L⁻²T⁻¹`，即“每面积每秒的粒子数”。
    Dimension of a photon flux `I / (ℏ ω)`: one over area times time. -/
def photonFluxDim : Dimension := intensityDim - (Dimension.action + Dimension.frequency)

/-! ## ⑤ 单位约定 / Unit conventions -/

/-- 能量单位与零点约定。 / Energy unit and reference zero. -/
def energyConvention : QuantityConvention :=
  { symbol := "E", unit := "J",
    reference := "coherent SI joule; energy written as ℏ·(angular frequency)" }

/-- 光子通量的单位与参考约定。 / Unit and reference convention of the photon flux. -/
def fluxConvention : QuantityConvention :=
  { symbol := "Φ", unit := "1/(m^2 s)",
    reference := "common interaction area; one photon carries ℏω" }

end MANLEY

end

/-
  TH-000102 — Manley–Rowe 光子通量关系
  `Statements.lean`：待证命题（`Prop` 值定义），供机械核对与关系分析。
  Statements: the propositions to be proved, as `Prop`-valued definitions.
-/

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

/-
  TH-000102 — Manley–Rowe 光子通量关系
  `Proofs.lean`：辅助引理（桥接与代数事实）。
  Auxiliary lemmas: bridging equalities and algebraic facts.
-/

noncomputable section

namespace MANLEY

/-! ## ① 桥接引理：把定义化的组合改写成可用的函数形式
       Bridging lemmas: rewrite the defined combinations into usable function form -/

/-- `invSumF P Q = P + Q`。 -/
theorem invSumF_eq_add (P Q : Profile) : invSumF P Q = P + Q := by
  funext z
  simp [invSumF]

/-- `invDiffF P Q = P - Q`。 -/
theorem invDiffF_eq_sub (P Q : Profile) : invDiffF P Q = P - Q := by
  funext z
  simp [invDiffF]

/-- `totalIntensity` 的右结合展开。 / `totalIntensity` in explicit left-associated form. -/
theorem totalIntensity_eq (hbar w1 w2 w3 : ℝ) (P1 P2 P3 : Profile) :
    totalIntensity hbar w1 w2 w3 P1 P2 P3
      = (weighted hbar w1 P1 + weighted hbar w2 P2) + weighted hbar w3 P3 := by
  funext z
  simp [totalIntensity, weighted]

/-- 单波的加权剖面就是 `ℏω` 乘剖面。 / A weighted profile is literally `ℏω` times the profile. -/
theorem weighted_apply (hbar omega : ℝ) (P : Profile) (z : ℝ) :
    weighted hbar omega P z = hbar * omega * P z := rfl

/-! ## ② 各组合的逐点斜率 / Pointwise slopes of the combinations -/

/-- `Φ₁ + Φ₃` 的斜率为零。 / The slope of `Φ₁ + Φ₃` vanishes. -/
theorem slope_sum13 (P1 P3 R : Profile) (z : ℝ)
    (h1 : HasDerivAt P1 (R z) z) (h3 : HasDerivAt P3 (-(R z)) z) :
    HasDerivAt (invSumF P1 P3) 0 z := by
  rw [invSumF_eq_add]
  simpa using h1.add h3

/-- `Φ₂ + Φ₃` 的斜率为零。 / The slope of `Φ₂ + Φ₃` vanishes. -/
theorem slope_sum23 (P2 P3 R : Profile) (z : ℝ)
    (h2 : HasDerivAt P2 (R z) z) (h3 : HasDerivAt P3 (-(R z)) z) :
    HasDerivAt (invSumF P2 P3) 0 z := by
  rw [invSumF_eq_add]
  simpa using h2.add h3

/-- `Φ₁ − Φ₂` 的斜率为零：两泵浦被同速率消耗。
    The slope of `Φ₁ − Φ₂` vanishes: both pumps are depleted at the same rate. -/
theorem slope_diff12 (P1 P2 R : Profile) (z : ℝ)
    (h1 : HasDerivAt P1 (R z) z) (h2 : HasDerivAt P2 (R z) z) :
    HasDerivAt (invDiffF P1 P2) 0 z := by
  rw [invDiffF_eq_sub]
  simpa using h1.sub h2

/-! ## ③ 总光强的斜率分解 / Splitting the total-intensity slope -/

/-- 总光强的斜率是三项之和。 / The total-intensity slope is the sum of three terms. -/
theorem totalIntensity_hasDerivAt (hbar w1 w2 w3 : ℝ) (P1 P2 P3 R : Profile) (z : ℝ)
    (h1 : HasDerivAt P1 (R z) z) (h2 : HasDerivAt P2 (R z) z) (h3 : HasDerivAt P3 (-(R z)) z) :
    HasDerivAt (totalIntensity hbar w1 w2 w3 P1 P2 P3)
      ((hbar * w1 * R z + hbar * w2 * R z) + hbar * w3 * (-(R z))) z := by
  rw [totalIntensity_eq]
  have t1 : HasDerivAt (weighted hbar w1 P1) (hbar * w1 * R z) z := h1.const_mul (hbar * w1)
  have t2 : HasDerivAt (weighted hbar w2 P2) (hbar * w2 * R z) z := h2.const_mul (hbar * w2)
  have t3 : HasDerivAt (weighted hbar w3 P3) (hbar * w3 * (-(R z))) z := h3.const_mul (hbar * w3)
  exact (t1.add t2).add t3

/-- 代数化：三项之和等于 `ℏ R(z)(ω₁ + ω₂ − ω₃)`。
    The three terms collapse to `ℏ R(z)(ω₁ + ω₂ − ω₃)`. -/
theorem slope_collapse (hbar w1 w2 w3 : ℝ) (r : ℝ) :
    (hbar * w1 * r + hbar * w2 * r) + hbar * w3 * (-r) = hbar * r * (w1 + w2 - w3) := by
  ring

/-- `ω₁ + ω₂ − ω₃ ≠ 0` 与频率失配等价。 / `ω₁ + ω₂ − ω₃ ≠ 0` is the same as frequency mismatch. -/
theorem mismatch_iff (w1 w2 w3 : ℝ) : w1 + w2 - w3 ≠ 0 ↔ w3 ≠ w1 + w2 := by
  constructor
  · intro h hw
    exact h (by rw [hw]; ring)
  · intro h hw
    exact h (by linarith)

/-! ## ④ 零斜率蕴含传播不变量 / Zero slope entails a propagation invariant -/

/-- **核心引理**：若剖面的斜率在每一点为零，则该剖面沿传播是常数。
    **Key lemma**: a profile whose slope vanishes everywhere is constant along `z`.

    这一步用 Mathlib 的中值定理形式 `is_const_of_deriv_eq_zero`，把逐点零斜率转成
    两点之间的等值，也就是卡片所说的“传播不变量”。
    This uses Mathlib's mean-value form `is_const_of_deriv_eq_zero` to turn a pointwise
    vanishing slope into equality at two planes, i.e. a propagation invariant. -/
theorem const_of_zero_slope (f : Profile) (h : ∀ z, HasDerivAt f 0 z) (a b : ℝ) : f a = f b := by
  have hd : Differentiable ℝ f := fun z => (h z).differentiableAt
  have hzero : ∀ z, deriv f z = 0 := fun z => (h z).deriv
  exact is_const_of_deriv_eq_zero hd hzero a b

/-- 斜率恒为零的函数版本：把已知斜率 `c` 化归到零斜率引理。
    The same for a known slope function `c` that vanishes identically. -/
theorem const_of_slope (f : Profile) (c : ℝ → ℝ) (h : ∀ z, HasDerivAt f (c z) z)
    (hc : ∀ z, c z = 0) (a b : ℝ) : f a = f b :=
  const_of_zero_slope f (fun z => by
    have hz := h z
    rw [hc z] at hz
    exact hz) a b

end MANLEY

end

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

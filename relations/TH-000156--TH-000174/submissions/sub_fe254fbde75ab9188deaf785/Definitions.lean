/-
Bridge layer for the CCR ↔ HEN relation study (TH-000156 vs TH-000174).

The two accepted interfaces are imported read-only (`Proofs.LeftInterface`,
`Proofs.RightInterface`); nothing here redefines or edits their declarations.
This file adds only the bridge vocabulary that lets the left theory's
uncertainty relation be compared with the right theory's hydrogenic scales:

* `coulombK` — the Coulomb coupling `k = e²/(4πε₀)`;
* `bohrMomentum` — the natural hydrogenic momentum `p_μ = μe²/(4πε₀ℏ) = ℏ/a_μ`;
* `groundLevel` — the hydrogenic ground level `E₁ = HEN.levelEnergy μ mₑ Z E_R 1`
  with `E_R = HEN.rydbergEnergy mₑ e ε₀ ℏ`;
* `tradeoff` — the uncertainty–Coulomb trade-off
  `ℏ²/(2μr²) − Zk/r` at spread radius `r`: kinetic scale `p²/(2μ)` at `p = ℏ/r`
  (the product `Δx·Δp = ℏ`, i.e. twice the Heisenberg bound `ℏ/2`) minus the
  Coulomb potential at distance `r`;
* `sharpTradeoff` — the Robertson-sharpened trade-off `ℏ²/(8μr²) − Zk/r`,
  whose kinetic term is the sharp consequence `σ_p²/(2μ) ≥ ℏ²/(8μσ_x²)` of
  `σ_x σ_p ≥ ℏ/2`;
* `eps0Dim` and the dimension equations tying the hydrogenic closed forms to the
  left theory's `CCR.momentumDim` / `CCR.length_add_momentumDim`.

Everything is real-valued (SI conventions of the right interface); no unit
conversion is performed.

桥接层：只添加桥接词汇，不改动两侧接口的任何声明。`tradeoff` 是「不确定性–Coulomb」
权衡函数 `ℏ²/(2μr²) − Zk/r`（对应乘积 Δx·Δp = ℏ），`sharpTradeoff` 是左侧锐
Robertson–Heisenberg 界给出的版本 `ℏ²/(8μr²) − Zk/r`（对应 Δx·Δp ≥ ℏ/2）。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

noncomputable section

open scoped ComplexInnerProductSpace ComplexConjugate
open ChemLean.Kernel (Dimension Quantity PhysicalConstants)

/-! ## The Coulomb coupling and hydrogenic scales -/

/-- The Coulomb coupling constant times the elementary charge squared,
`k = e²/(4πε₀)`. -/
def coulombK (e eps0 : ℝ) : ℝ := e ^ 2 / (4 * Real.pi * eps0)

/-- The natural hydrogenic momentum, `p_μ = μe²/(4πε₀ℏ) = ℏ/a_μ`. -/
def bohrMomentum (mu e eps0 hbar : ℝ) : ℝ :=
  mu * e ^ 2 / (4 * Real.pi * eps0 * hbar)

/-- The hydrogenic ground level `E₁`, built from the right theory's
`HEN.levelEnergy` and `HEN.rydbergEnergy`. -/
def groundLevel (mu me Z e eps0 hbar : ℝ) : ℝ :=
  HEN.levelEnergy mu me Z (HEN.rydbergEnergy me e eps0 hbar) 1

/-- Uncertainty–Coulomb trade-off at length scale `r`:
`ℏ²/(2μr²) − Zk/r`.  The kinetic term is `p²/(2μ)` at `p = ℏ/r`, i.e. at the
uncertainty product `Δx·Δp = ℏ`. -/
def tradeoff (hbar mu Z e eps0 r : ℝ) : ℝ :=
  hbar ^ 2 / (2 * mu * r ^ 2) - Z * coulombK e eps0 / r

/-- Robertson-sharpened trade-off at length scale `r`:
`ℏ²/(8μr²) − Zk/r`.  The kinetic term is the sharp bound
`σ_p²/(2μ) ≥ ℏ²/(8μσ_x²)` implied by `σ_x σ_p ≥ ℏ/2` (left theorem
`CCR.heisenberg_of_ccr`). -/
def sharpTradeoff (hbar mu Z e eps0 r : ℝ) : ℝ :=
  hbar ^ 2 / (8 * mu * r ^ 2) - Z * coulombK e eps0 / r

/-! ## Elementary positivity and product facts -/

/-- The right theory's Bohr radius is positive for positive data. -/
theorem bohrRadius_pos {mu e eps0 hbar : ℝ} (hmu : 0 < mu) (he : 0 < e)
    (heps : 0 < eps0) (hh : 0 < hbar) :
    0 < HEN.bohrRadius mu e eps0 hbar := by
  unfold HEN.bohrRadius
  positivity

/-- The natural hydrogenic momentum is positive for positive data. -/
theorem bohrMomentum_pos {mu e eps0 hbar : ℝ} (hmu : 0 < mu) (he : 0 < e)
    (heps : 0 < eps0) (hh : 0 < hbar) :
    0 < bohrMomentum mu e eps0 hbar := by
  unfold bohrMomentum
  positivity

/-- **Bohr pair product.**  The Bohr radius and the natural hydrogenic momentum
satisfy `a_μ · p_μ = ℏ`. -/
theorem bohrPair_product {mu e eps0 hbar : ℝ} (hmu : 0 < mu) (he : 0 < e)
    (heps : 0 < eps0) (hh : 0 < hbar) :
    HEN.bohrRadius mu e eps0 hbar * bohrMomentum mu e eps0 hbar = hbar := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmu' : mu ≠ 0 := hmu.ne'
  have he' : e ≠ 0 := he.ne'
  have heps' : eps0 ≠ 0 := heps.ne'
  have hh' : hbar ≠ 0 := hh.ne'
  unfold HEN.bohrRadius bohrMomentum
  field_simp [hpi, hmu', he', heps', hh'] <;> ring

/-- **Bohr pair versus the left bound.**  The same product equals `2·(ℏ/2)`,
i.e. twice the left theory's Heisenberg lower bound `CCR.heisenbergBound ℏ`. -/
theorem bohrPair_twice_heisenbergBound {mu e eps0 hbar : ℝ} (hmu : 0 < mu)
    (he : 0 < e) (heps : 0 < eps0) (hh : 0 < hbar) :
    HEN.bohrRadius mu e eps0 hbar * bohrMomentum mu e eps0 hbar =
      2 * CCR.heisenbergBound hbar := by
  rw [bohrPair_product hmu he heps hh]
  unfold CCR.heisenbergBound
  ring

/-- Closed form of the ground level in terms of the natural momentum:
`E₁ = −Z² p_μ²/(2μ)`. -/
theorem groundLevel_eq_bohrMomentum {mu me Z e eps0 hbar : ℝ} (hmu : 0 < mu)
    (hme : 0 < me) (he : 0 < e) (heps : 0 < eps0) (hh : 0 < hbar) :
    groundLevel mu me Z e eps0 hbar =
      -((Z * bohrMomentum mu e eps0 hbar) ^ 2) / (2 * mu) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmu' : mu ≠ 0 := hmu.ne'
  have hme' : me ≠ 0 := hme.ne'
  have he' : e ≠ 0 := he.ne'
  have heps' : eps0 ≠ 0 := heps.ne'
  have hh' : hbar ≠ 0 := hh.ne'
  unfold groundLevel HEN.levelEnergy HEN.rydbergEnergy bohrMomentum
  field_simp [hpi, hmu', hme', he', heps', hh'] <;> ring

/-! ## The uncertainty–Coulomb trade-off identities -/

/-- **Exact square decomposition of the trade-off `Δx·Δp = ℏ`.**
`tradeoff − E₁ = ℏ²/(2μ) · (1/r − Z/a_μ)²`. -/
theorem tradeoff_sub_groundLevel {mu me Z e eps0 hbar r : ℝ} (hmu : 0 < mu)
    (hme : 0 < me) (he : 0 < e) (heps : 0 < eps0) (hh : 0 < hbar) (hr : r ≠ 0) :
    tradeoff hbar mu Z e eps0 r - groundLevel mu me Z e eps0 hbar =
      hbar ^ 2 / (2 * mu) * (1 / r - Z / HEN.bohrRadius mu e eps0 hbar) ^ 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmu' : mu ≠ 0 := hmu.ne'
  have hme' : me ≠ 0 := hme.ne'
  have he' : e ≠ 0 := he.ne'
  have heps' : eps0 ≠ 0 := heps.ne'
  have hh' : hbar ≠ 0 := hh.ne'
  unfold tradeoff coulombK groundLevel HEN.levelEnergy HEN.rydbergEnergy HEN.bohrRadius
  field_simp [hpi, hmu', hme', he', heps', hh', hr] <;> ring

/-- **Exact square decomposition of the sharp Robertson trade-off.**
`sharpTradeoff − 4E₁ = ℏ²/(8μ) · (1/r − 4Z/a_μ)²`. -/
theorem sharpTradeoff_sub_four_groundLevel {mu me Z e eps0 hbar r : ℝ} (hmu : 0 < mu)
    (hme : 0 < me) (he : 0 < e) (heps : 0 < eps0) (hh : 0 < hbar) (hr : r ≠ 0) :
    sharpTradeoff hbar mu Z e eps0 r - 4 * groundLevel mu me Z e eps0 hbar =
      hbar ^ 2 / (8 * mu) * (1 / r - 4 * Z / HEN.bohrRadius mu e eps0 hbar) ^ 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmu' : mu ≠ 0 := hmu.ne'
  have hme' : me ≠ 0 := hme.ne'
  have he' : e ≠ 0 := he.ne'
  have heps' : eps0 ≠ 0 := heps.ne'
  have hh' : hbar ≠ 0 := hh.ne'
  unfold sharpTradeoff coulombK groundLevel HEN.levelEnergy HEN.rydbergEnergy HEN.bohrRadius
  field_simp [hpi, hmu', hme', he', heps', hh', hr] <;> ring

/-! ## The left kernel constant `CCR.hbar` as the hydrogenic `ℏ` -/

/-- With `ℏ := (CCR.hbar C).val` (the kernel's reduced Planck constant
`h/(2π)`, dimension action), the hydrogenic Bohr pair product holds. -/
theorem bohrPair_kernelHbar (C : PhysicalConstants) {mu e eps0 : ℝ} (hmu : 0 < mu)
    (he : 0 < e) (heps : 0 < eps0) :
    HEN.bohrRadius mu e eps0 (CCR.hbar C).val *
        bohrMomentum mu e eps0 (CCR.hbar C).val = (CCR.hbar C).val :=
  bohrPair_product hmu he heps (CCR.hbar_pos C)

/-- With `ℏ := (CCR.hbar C).val`, the hydrogenic scale pair sits at twice the
left theory's Heisenberg lower bound. -/
theorem bohrPair_kernelHbar_bound (C : PhysicalConstants) {mu e eps0 : ℝ} (hmu : 0 < mu)
    (he : 0 < e) (heps : 0 < eps0) :
    HEN.bohrRadius mu e eps0 (CCR.hbar C).val *
        bohrMomentum mu e eps0 (CCR.hbar C).val =
      2 * CCR.heisenbergBound (CCR.hbar C).val :=
  bohrPair_twice_heisenbergBound hmu he heps (CCR.hbar_pos C)

/-- The same identity written with the kernel value `C.h/(2π)` itself. -/
theorem bohrPair_kernelHbar_val (C : PhysicalConstants) {mu e eps0 : ℝ}
    (hmu : 0 < mu) (he : 0 < e) (heps : 0 < eps0) :
    HEN.bohrRadius mu e eps0 (C.h / (2 * Real.pi)) *
        bohrMomentum mu e eps0 (C.h / (2 * Real.pi)) = C.h / (2 * Real.pi) := by
  rw [← CCR.hbar_val C]
  exact bohrPair_product hmu he heps (CCR.hbar_pos C)

/-! ## Dimension layer: tying the hydrogenic scales to the kernel -/

/-- SI dimension of the vacuum permittivity `ε₀`: `M⁻¹ L⁻³ T⁴ I²`. -/
def eps0Dim : Dimension := { L := -3, M := -1, T := 4, I := 2 }

/-- Dimension of the Bohr radius built from `(ε₀, ℏ, μ, e)`: it is a length. -/
theorem bohrRadius_dim :
    eps0Dim + Dimension.action + Dimension.action - Dimension.mass -
      Dimension.charge - Dimension.charge = Dimension.length := by
  decide

/-- Dimension of the natural hydrogenic momentum `μe²/(4πε₀ℏ)`: it is exactly
the left theory's `CCR.momentumDim` `M L T⁻¹`. -/
theorem bohrMomentum_dim :
    Dimension.mass + Dimension.charge + Dimension.charge - eps0Dim -
      Dimension.action = CCR.momentumDim := by
  decide

/-- Dimension of the Rydberg energy `mₑe⁴/(2(4πε₀)²ℏ²)`: it is the right
theory's `HEN.energyDimension` (`Dimension.energy`).  The proof rewrites
`Dimension.action` through the left theorem `CCR.length_add_momentumDim`
before deciding the integer exponents. -/
theorem rydberg_dim :
    Dimension.mass + Dimension.charge + Dimension.charge + Dimension.charge +
      Dimension.charge - (eps0Dim + eps0Dim) -
      (Dimension.action + Dimension.action) = HEN.energyDimension := by
  rw [← CCR.length_add_momentumDim]
  decide

/-- The dimension of the Bohr pair product is the action dimension, by the left
theory's dimension theorem `CCR.length_add_momentumDim` itself. -/
theorem bohrPair_dim : Dimension.length + CCR.momentumDim = Dimension.action :=
  CCR.length_add_momentumDim

end

end ChemRelation
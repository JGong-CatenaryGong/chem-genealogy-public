/-
Bridge layer for the LZ ↔ HEN relation study (TH-000008 vs TH-000174).

The two accepted interfaces are imported read-only (`Proofs.LeftInterface`,
`Proofs.RightInterface`); nothing here redefines or edits their declarations.
This file adds only the bridge vocabulary:

* `hydrogenicGap` — the two-level gap `E₂ - E₁` of the hydrogenic spectrum,
  built from the right theory's `HEN.levelEnergy`;
* `rampedCharge`, `rampedGap` — the charge number is ramped linearly in time,
  `Z(t) = Z₀ + v t`, and the gap is followed along the ramp;
* `gapAmplitude`, `slopeScale`, `instantaneousSlope`, `effectiveSlope` — the
  coefficients of the quadratic gap law and its derivative, which is the only
  quantity the Landau–Zener law can consume as its slope `α`;
* `HydrogenicSweep` and `HydrogenicSweep.model` — the composition itself: a
  hydrogenic data set together with an externally supplied electronic coupling
  `V` is packaged as a left-theory `LZ.LandauZenerModel`;
* `bridgePremise` — the explicit bridge premise `BR-SLOPE ∧ BR-COUPLING`,
  discharged by construction in `bridgePremise_model`.

Notation. `t` is time in seconds, `Z₀` the charge number at the reference time
`t = 0`, `v` the ramp rate of the charge number (per second), `ER` the Rydberg
energy in joules and `mu`, `me` the reduced and electron masses.  Everything is
real-valued; no unit conversion is performed beyond the shared SI convention.

桥接层：只添加桥接词汇，不改动两侧接口的任何声明。`hydrogenicGap` 是类氢能谱的
二能级能隙 `E₂ - E₁`；`rampedGap` 让电荷数按 `Z(t)=Z₀+vt` 线性扫掠并沿扫掠跟踪能隙；
`HydrogenicSweep.model` 把类氢数据与外部给定的电子耦合 `V` 组装成左侧的
`LZ.LandauZenerModel`；`bridgePremise` 是显式桥前提（斜率识别与耦合识别）。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

noncomputable section

/-! ## The hydrogenic two-level gap -/

/-- The gap between the `n = 2` and `n = 1` levels of the hydrogenic spectrum,
`E₂ - E₁`, built from the right theory's `HEN.levelEnergy`. -/
def hydrogenicGap (mu me Z ER : ℝ) : ℝ :=
  HEN.levelEnergy mu me Z ER 2 - HEN.levelEnergy mu me Z ER 1

/-- Closed form of the hydrogenic gap: `E₂ - E₁ = (3/4)(μ/mₑ)Z²E_R`. -/
theorem hydrogenicGap_eq (mu me Z ER : ℝ) :
    hydrogenicGap mu me Z ER = (3 / 4) * (mu / me) * Z ^ 2 * ER := by
  unfold hydrogenicGap HEN.levelEnergy
  norm_num
  ring

/-! ## Linear ramp of the charge number -/

/-- The charge number along a linear ramp, `Z(t) = Z₀ + v t`. -/
def rampedCharge (Z0 v t : ℝ) : ℝ := Z0 + v * t

/-- The hydrogenic gap followed along the ramp, `t ↦ E₂(Z(t)) - E₁(Z(t))`. -/
def rampedGap (mu me Z0 v ER : ℝ) (t : ℝ) : ℝ :=
  hydrogenicGap mu me (rampedCharge Z0 v t) ER

/-- Amplitude of the quadratic gap law, `(3/4)(μ/mₑ)E_R`. -/
def gapAmplitude (mu me ER : ℝ) : ℝ := (3 / 4) * (mu / me) * ER

/-- Slope coefficient, `2 · gapAmplitude = (3/2)(μ/mₑ)E_R`. -/
def slopeScale (mu me ER : ℝ) : ℝ := 2 * gapAmplitude mu me ER

/-- Instantaneous slope of the ramped gap at time `t`,
`d/dt [(3/4)(μ/mₑ)(Z₀+vt)²E_R] = (3/2)(μ/mₑ)(Z₀+vt)vE_R`. -/
def instantaneousSlope (mu me Z0 v ER : ℝ) (t : ℝ) : ℝ :=
  slopeScale mu me ER * ((Z0 + v * t) * v)

/-- The slope at the reference time `t = 0`, i.e. the value fed to the
Landau–Zener law as its parameter `α`. -/
def effectiveSlope (mu me Z0 v ER : ℝ) : ℝ :=
  instantaneousSlope mu me Z0 v ER 0

/-! ## The composition: a hydrogenic sweep as a Landau–Zener model -/

/-- Hydrogenic data together with an externally supplied electronic coupling,
packaged as a left-theory Landau–Zener model.

The field `slope_ne` is not decoration: the left theory requires `α ≠ 0`, and the
bridge slope vanishes exactly at the degenerate crossing `Z₀ = 0` or `v = 0`
(see `effectiveSlope_eq_zero_iff` in `Statements.lean`). -/
structure HydrogenicSweep where
  /-- Reduced mass `μ`. -/
  mu : ℝ
  /-- Electron mass `mₑ`. -/
  me : ℝ
  /-- Charge number at the reference time. -/
  Z0 : ℝ
  /-- Ramp rate of the charge number. -/
  v : ℝ
  /-- Rydberg energy `E_R` (infinite-nuclear-mass convention). -/
  ER : ℝ
  /-- Reduced Planck constant. -/
  hbar : ℝ
  /-- Electronic coupling between the two levels (not fixed by the right theory). -/
  V : ℝ
  mu_pos : 0 < mu
  me_pos : 0 < me
  ER_pos : 0 < ER
  hbar_pos : 0 < hbar
  slope_ne : effectiveSlope mu me Z0 v ER ≠ 0

namespace HydrogenicSweep

/-- **The bridge construction.**  The left-theory model whose coupling is `V`,
whose slope is the hydrogenic gap slope at the reference charge, and whose `ℏ`
is the hydrogenic one. -/
def model (S : HydrogenicSweep) : LZ.LandauZenerModel where
  V := S.V
  α := effectiveSlope S.mu S.me S.Z0 S.v S.ER
  hbar := S.hbar
  α_ne := S.slope_ne
  hbar_pos := S.hbar_pos

end HydrogenicSweep

/-! ## The explicit bridge premise -/

/-- **Bridge premise.**  `BR-SLOPE`: the LZ slope is the slope of the hydrogenic
gap at the reference charge.  `BR-COUPLING`: the LZ coupling is the electronic
coupling between the two hydrogenic levels.  The identity of `ℏ` is shared
through `ChemLean.Kernel.PhysicalConstants` and is a convention, not a premise. -/
def bridgePremise (M : LZ.LandauZenerModel) (mu me Z0 v ER V : ℝ) : Prop :=
  M.α = effectiveSlope mu me Z0 v ER ∧ M.V = V

/-- The bridge construction satisfies the bridge premise by definition; this is
the non-vacuous witness that the premise is inhabited. -/
theorem bridgePremise_model (S : HydrogenicSweep) :
    bridgePremise S.model S.mu S.me S.Z0 S.v S.ER S.V :=
  ⟨rfl, rfl⟩

end

end ChemRelation
/-
  Relation package `ChemRelation` — TH-000087 (Franck–Condon / Huang–Rhys Poisson) ↔
  TH-000100 (Strickler–Berg integrated absorption–emission relation).

  This module fixes the *bridge vocabulary*: the symbols of the left theory are mapped onto
  the slots of the right theory, and the bridge premise under which the composition is carried
  out is recorded as a structure.

  # Symbol mapping (see `report.json` → `symbol_mapping`)

  | left (TH-000087, `FCPOIS`)            | right (TH-000100, `SB`)                     |
  | ------------------------------------- | ------------------------------------------- |
  | final vibrational quantum number `v`  | vibronic component index `i : Fin N`        |
  | `FCPOIS.fcIntensity S v` (Poisson)    | band weight `w i` (`SB.avgInvCube`'s `F i`) |
  | `S = λ/(ħω)` (Huang–Rhys factor)      | control parameter of the band shape         |

  Concretely:

  * `poissonWeightSum S v` / `fcBandWeight S v i` — the *normalised* Franck–Condon weights of a
    finite band: the left theory's Poisson intensities `P_{v_i}`, renormalised by their finite
    total.  This is the only place where an index of the right theory (`i : Fin N`) is fed by a
    quantum number of the left theory (`v : ℕ`).
  * `fcCubeTotal nu w` — the cube-weighted total `∑_i w_i ν̃_i³` that replaces the right theory's
    `∑_j ν̃_j³` when the band carries a non-uniform vibronic envelope.
  * `fcShape nu w i = w_i ν̃_i³ / ∑_j w_j ν̃_j³` — the emission shape `F` of the card
    (`∫ν̃⁻³F dν̃ / ∫F dν̃`) when the same vibronic weights `w` control *both* the band integral and
    the emitted photon distribution.  It is the `w ≡ 1` special case that coincides with the right
    theory's `SB.constMomentShape` (`fcShape_uniform_eq_constMomentShape`).
  * `fcBandEps g w i = g * w_i` — the per-component band integral contribution
    `ε_i` (`∫ε dlnν̃` in quadrature form) under a *constant electronic* transition moment: the
    electronic factor `g` is common to all lines, the Franck–Condon factor `w_i` is not.
  * `fcBandRate` — the right theory's band formula evaluated on those two objects.
  * `fcLineWavenumber nu0 omega v = ν̃_00 - v ω̃` — the wavenumber ladder on which the left
    theory's Poisson distribution lives (a vibrational progression of spacing `ω̃`).

  # Bridge premise

  `FCBandBridge` bundles the hypotheses under which the two theories are composed; it is kept
  explicit in every statement of `Statements.lean` (see `report.json` → `bridge_premises`).

  本模块固定**桥接词汇**：把左理论（TH-000087，`FCPOIS`）的符号映射到右理论（TH-000100，`SB`）的
  槽位上，并把桥前提记录为结构 `FCBandBridge`。左侧的 Poisson 强度 `P_{v_i}` 经有限带归一化后
  成为右侧的带权重 `w`；同一组权重同时进入发射谱形 `fcShape`（∝ `w ν̃³`）与带积分 `fcBandEps`
  （`g w`），这是"常数电子跃迁矩 + Franck–Condon 包络"的逐线表述。右侧原有的 `constMomentShape`
  （∝ `ν̃³`）恰是权重全等的退化情形。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open scoped BigOperators

noncomputable section

/-! ## Symbol mapping: the Franck–Condon weights of a finite band -/

/-- Total Poisson weight carried by the components of a finite band,
`Z_P = ∑_j P_{v_j}` with `P_v = FCPOIS.fcIntensity S v`.

左理论 Poisson 强度在有限带各分量上的总和 `∑_j P_{v_j}`。 -/
def poissonWeightSum {N : ℕ} (S : ℝ) (v : Fin N → ℕ) : ℝ :=
  ∑ j, FCPOIS.fcIntensity S (v j)

/-- **Symbol mapping `v ↦ i`.**  The normalised Franck–Condon weight of the band component `i`,
`w_i = P_{v_i} / ∑_j P_{v_j}`: the left theory's Poisson intensity of the final vibrational
level `v_i`, renormalised over the band.  This is the object that the right theory's spectral
shape `F` and band integral `ε` are built from.

**符号映射 `v ↦ i`。** 带分量 `i` 的归一化 Franck–Condon 权重 `w_i = P_{v_i}/∑_j P_{v_j}`：
左理论在末振动能级 `v_i` 上的 Poisson 强度在带上归一化，右理论的谱形 `F` 与带积分 `ε` 都由它构造。 -/
def fcBandWeight {N : ℕ} (S : ℝ) (v : Fin N → ℕ) (i : Fin N) : ℝ :=
  FCPOIS.fcIntensity S (v i) / poissonWeightSum S v

/-- **Symbol mapping `P_v ↦ F_i`.**  The cube-weighted total of the band, `∑_i w_i ν̃_i³`.  For the
uniform envelope `w ≡ 1` it reduces to the right theory's `∑_j ν̃_j³`
(`fcCubeTotal_uniform`).

**符号映射 `P_v ↦ F_i`。** 带的立方加权总和 `∑_i w_i ν̃_i³`；在权重全等 `w ≡ 1` 时退化为右理论的
`∑_j ν̃_j³`（`fcCubeTotal_uniform`）。 -/
def fcCubeTotal {N : ℕ} (nu w : Fin N → ℝ) : ℝ :=
  ∑ i, w i * nu i ^ 3

/-- **Symbol mapping `P_v ↦ F_i` (shape).**  The normalised emission shape of a band whose
vibronic weights are `w`: `F_i = w_i ν̃_i³ / ∑_j w_j ν̃_j³`.  With a constant electronic
transition moment the emitted intensity of component `i` is `∝ ν̃_i³ · |FC_i|²`, so the emitted
photon distribution carries the *same* weights `w` as the band integral; `fcShape` is exactly the
card's `F` in that case.  The right theory's `SB.constMomentShape` is the `w ≡ 1` instance
(`fcShape_uniform_eq_constMomentShape`).

**符号映射 `P_v ↦ F_i`（谱形）。** 权重为 `w` 的带的归一化发射谱形
`F_i = w_i ν̃_i³/∑_j w_j ν̃_j³`：恒定电子跃迁矩下分量 `i` 的发射强度 `∝ ν̃_i³·|FC_i|²`，
因此发射光子分布与带积分共享同一组权重；右侧的 `SB.constMomentShape` 是 `w ≡ 1` 的特例。 -/
def fcShape {N : ℕ} (nu w : Fin N → ℝ) (i : Fin N) : ℝ :=
  w i * nu i ^ 3 / fcCubeTotal nu w

/-- **Symbol mapping `|⟨v'|0⟩|² g ↦ ε_i`.**  The per-component band integral contribution
`ε_i = g · w_i`: the electronic transition moment `g` (the card's `|μ|²`, constant across the
band) times the Franck–Condon weight of the line.  In the right theory's quadrature the band
integral is `∫ε dlnν̃ = ∑_i ε_i = g ∑_i w_i` (`integratedAbsorption_fcBandEps`).

**符号映射 `|⟨v'|0⟩|² g ↦ ε_i`。** 各分量的带积分贡献 `ε_i = g·w_i`：电子跃迁矩 `g`（卡片的
`|μ|²`，在带上为常数）乘以该谱线的 Franck–Condon 权重。右理论求积形式下带积分为
`∑_i ε_i = g ∑_i w_i`。 -/
def fcBandEps {N : ℕ} (g : ℝ) (w : Fin N → ℝ) : Fin N → ℝ :=
  fun i => g * w i

/-- **The composed band rate.**  The right theory's `SB.bandRate` evaluated on the
Franck–Condon-weighted shape `fcShape nu w` and the Franck–Condon-weighted band integral
`fcBandEps g w`:
`k_r = κ n² ⟨ν̃_f⁻³⟩_Av⁻¹ (g_l/g_u) ∑_i g w_i`.

**组合带速率。** 把右理论的 `SB.bandRate` 作用在 FC 加权谱形 `fcShape nu w` 与 FC 加权带积分
`fcBandEps g w` 上。 -/
def fcBandRate {N : ℕ} (kappa n gl gu g : ℝ) (nu w : Fin N → ℝ) : ℝ :=
  SB.bandRate kappa n gl gu nu (fcShape nu w) (fcBandEps g w)

/-- **Symbol mapping `v ↦ ν̃`.**  The wavenumber ladder of a vibrational progression:
`ν̃_v = ν̃_00 - v ω̃`, with `ν̃_00` the 0–0 wavenumber and `ω̃` the vibrational spacing (in
`cm⁻¹`, the right theory's wavenumber unit).  The left theory's distribution over `v` becomes,
through this map, a distribution over the band's wavenumbers.

**符号映射 `v ↦ ν̃`。** 振动序列的波数阶梯 `ν̃_v = ν̃_00 - v ω̃`（`cm⁻¹`，右理论的波数单位）；
左理论关于 `v` 的分布经此映射成为带上波数的分布。 -/
def fcLineWavenumber (nu00 omega : ℝ) (v : ℕ) : ℝ :=
  nu00 - v * omega

/-! ## The bridge premise -/

/-- **Bridge premise of the relation.**  A band of `N ≥ 1` vibronic components whose wavenumbers
are positive (`cm⁻¹`), whose per-component band integral contributions are `g · w_i` with `g > 0`
the constant electronic transition moment, and whose weights `w` are the *normalised* Poisson
weights of the left theory at a positive Huang–Rhys factor (`w = fcBandWeight S v`).

The premise is the formal content of "the band's vibronic envelope is the Franck–Condon
distribution of the displaced oscillator, and the electronic transition moment is constant across
the band".  Every statement of `Statements.lean` carries it explicitly.

**关系的桥前提。** 带含 `N ≥ 1` 个振动分量、波数为正（`cm⁻¹`）、各分量的带积分贡献为 `g·w_i`
（`g > 0` 为常数电子跃迁矩）、权重 `w` 是左理论在正 Huang–Rhys 因子处的**归一化** Poisson 权重
（`w = fcBandWeight S v`）。该前提是"带的振动包络即位移谐振子的 Franck–Condon 分布、且电子跃迁矩
在带上为常数"的形式化内容；`Statements.lean` 的每条结论都显式携带它。 -/
structure FCBandBridge (S : ℝ) {N : ℕ} (v : Fin N → ℕ) (nu w : Fin N → ℝ) (g : ℝ) : Prop where
  /-- The band is nonempty and the component wavenumbers are positive. -/
  nu_pos : ∀ i, 0 < nu i
  /-- The Huang–Rhys factor is positive, so every Poisson weight is positive. -/
  S_pos : 0 < S
  /-- The electronic transition moment is a positive constant across the band. -/
  g_pos : 0 < g
  /-- The weights are the normalised Franck–Condon weights of the band. -/
  weights_eq : w = fcBandWeight S v

/-- The bridge premise is inhabited: the two-component demo band of the right theory
(`SB.demoNu`, wavenumbers `20000` and `25000 cm⁻¹`) carries the normalised Poisson weights of the
left theory at `S = 2` on the vibrational levels `v = 0, 1`.

桥前提非空：右理论的二分量示例带 `SB.demoNu`（波数 `20000`、`25000 cm⁻¹`）在 `S = 2` 时承载
左理论在 `v = 0, 1` 上的归一化 Poisson 权重。 -/
def demoWeights : Fin 2 → ℝ := fcBandWeight 2 ![0, 1]

/-- The demo bridge premise: `S = 2`, `v = (0, 1)`, `ν̃ = (20000, 25000)`, `g = 1`.

示例桥前提：`S = 2`、`v = (0,1)`、`ν̃ = (20000, 25000)`、`g = 1`。 -/
theorem demoBridge : FCBandBridge 2 ![0, 1] SB.demoNu demoWeights 1 where
  nu_pos := SB.demoNu_pos
  S_pos := by norm_num
  g_pos := by norm_num
  weights_eq := rfl

end

end ChemRelation
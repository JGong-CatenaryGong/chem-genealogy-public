/-
  ChemLean relation — TH-000240 (Two-Site Frenkel Exciton Bright and Dark State
  Selection) vs TH-000232 (Photon-Counting Quantum Yield of a Single Prompt
  Emitting State).

  Bridge layer / 桥接层.

  [English] The left theory TH-000240 supplies a pure two-site Frenkel model
  with eigenstates `|±⟩`, transition dipoles `μ_±`, and the radiative-rate law
  `k_rad = κ |μ|²`.  For parallel dipoles the `+` channel is bright with
  `k_+ = 2 κ |μ|²` and the `-` channel is dark (`k_- = 0`); for antiparallel
  dipoles the two labels are exchanged.  The right theory TH-000232 supplies a
  single homogeneous prompt emitting state with radiative rate `kr > 0`,
  nonradiative rate `knr ≥ 0`, initial population `N0 > 0`, and the
  photon-counting quantum yield `Φ = kr/(kr + knr)`.

  The bridge identifies the right-hand radiative rate `kr` with the left-hand
  radiative rate of ONE selected exciton eigenchannel (bright or monomer
  reference), adds a homogeneous nonradiative rate `knr` which is absent from
  the left interface, and applies the right single-state model separately to
  each selected channel with no population transfer between the Frenkel
  eigenstates.  The composed yields are the right-hand `PHOTONQY.quantumYield`
  evaluated at the left-hand channel rates.  The dark channel has `k_rad = 0`,
  so the right model's hypothesis `kr > 0` fails there; it is recorded as a
  boundary (BP5) and its definitional yield `0` is computed from the right-hand
  integral definition without invoking the right-hand positive-rate theorem.

  [中文] 左工件 TH-000240 给出纯二位点 Frenkel 模型：本征态 `|±⟩`、跃迁偶极
  `μ_±` 以及辐射速率规律 `k_rad = κ |μ|²`。平行偶极时 `+` 通道为亮通道
  （`k_+ = 2 κ |μ|²`），`-` 通道为暗通道（`k_- = 0`）；反平行偶极时两者标签
  互换。右工件 TH-000232 给出单一均质瞬时发光态：辐射速率 `kr > 0`、非辐射
  速率 `knr ≥ 0`、初始布居 `N0 > 0`，以及光子计数量子产率
  `Φ = kr/(kr + knr)`。

  下方桥把右工件的辐射速率 `kr` 认同为左工件某一选定激子本征通道（亮通道或
  单体参考）的辐射速率，加入一个左工件接口中没有的均质非辐射速率 `knr`，并
  把右工件单态模型分别应用于每个选定通道，假设 Frenkel 本征态之间没有布居
  转移。复合产率就是把右工件 `PHOTONQY.quantumYield` 在左工件通道速率处求值。
  暗通道满足 `k_rad = 0`，因此右工件假设 `kr > 0` 在此失效；它被记录为边界
  （BP5），其定义性产率 `0` 由右工件积分定义直接算出，而不调用右工件的正速率
  定理。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

noncomputable section

/-- Alias for the left-hand three-component transition-dipole vector. -/
abbrev Dipole : Type := FRENKEL2.Dipole

/-- **Bright-channel radiative rate (parallel dipoles).**  The left-hand
    radiative rate `κ |μ_+|²` of the `+` eigenstate for `μ_1 = μ_2 = μ`,
    i.e. `FRENKEL2.radiativeRate κ (FRENKEL2.muPlus μ μ)`.

    **亮通道辐射速率（平行偶极）。** 左工件 `μ_1 = μ_2 = μ` 时 `+` 本征态的
    辐射速率 `κ |μ_+|²`，即 `FRENKEL2.radiativeRate κ (FRENKEL2.muPlus μ μ)`。 -/
def brightRate (kappa : ℝ) (mu : Dipole) : ℝ :=
  FRENKEL2.radiativeRate kappa (FRENKEL2.muPlus mu mu)

/-- **Dark-channel radiative rate (parallel dipoles).**  The left-hand
    radiative rate `κ |μ_-|²` of the `-` eigenstate for `μ_1 = μ_2 = μ`; the
    left selection theorem proves this equals `0`.

    **暗通道辐射速率（平行偶极）。** 左工件 `μ_1 = μ_2 = μ` 时 `-` 本征态的
    辐射速率 `κ |μ_-|²`；左选择定理证明它等于 `0`。 -/
def darkRate (kappa : ℝ) (mu : Dipole) : ℝ :=
  FRENKEL2.radiativeRate kappa (FRENKEL2.muMinus mu mu)

/-- **Antiparallel bright-channel rate.**  For `μ_1 = -μ_2 = μ` the left `-`
    eigenstate is bright; this is its left-hand radiative rate.

    **反平行亮通道速率。** 对 `μ_1 = -μ_2 = μ`，左 `-` 本征态为亮；此为其左
    工件辐射速率。 -/
def antiBrightRate (kappa : ℝ) (mu : Dipole) : ℝ :=
  FRENKEL2.radiativeRate kappa (FRENKEL2.muMinus mu (-mu))

/-- **Antiparallel dark-channel rate.**  For `μ_1 = -μ_2 = μ` the left `+`
    eigenstate is dark; this is its left-hand radiative rate (left proves `0`).

    **反平行暗通道速率。** 对 `μ_1 = -μ_2 = μ`，左 `+` 本征态为暗；此为其左
    工件辐射速率（左工件证明为 `0`）。 -/
def antiDarkRate (kappa : ℝ) (mu : Dipole) : ℝ :=
  FRENKEL2.radiativeRate kappa (FRENKEL2.muPlus mu (-mu))

/-- **Monomer reference rate.**  The left-hand `FRENKEL2.monomerRate κ μ`
    (`κ |μ|²`), used as the single-site reference channel.

    **单体参考速率。** 左工件的 `FRENKEL2.monomerRate κ μ`（`κ |μ|²`），作为
    单点参考通道。 -/
def monomerRef (kappa : ℝ) (mu : Dipole) : ℝ :=
  FRENKEL2.monomerRate kappa mu

/-- **Composed bright-channel yield (symbol mapping).**  The right-hand
    photon-counting quantum yield evaluated at the left-hand bright-channel
    rate `kr = brightRate κ μ` and the added nonradiative rate `knr`:
    `Φ_bright = PHOTONQY.quantumYield N0 (brightRate κ μ) knr`.

    **复合亮通道产率（符号映射）。** 把右工件光子计数量子产率在左工件亮通道
    速率 `kr = brightRate κ μ` 与新增非辐射速率 `knr` 处求值：
    `Φ_bright = PHOTONQY.quantumYield N0 (brightRate κ μ) knr`。 -/
def brightYield (N0 kappa knr : ℝ) (mu : Dipole) : ℝ :=
  PHOTONQY.quantumYield N0 (brightRate kappa mu) knr

/-- **Composed monomer-reference yield.**  The right-hand yield at
    `kr = monomerRef κ μ` with the same `knr`.

    **复合单体参考产率。** 在 `kr = monomerRef κ μ` 与相同 `knr` 处求值的右工件
    产率。 -/
def monomerYield (N0 kappa knr : ℝ) (mu : Dipole) : ℝ :=
  PHOTONQY.quantumYield N0 (monomerRef kappa mu) knr

/-- **Composed dark-channel yield.**  The right-hand yield at
    `kr = darkRate κ μ = 0`; evaluated from the right-hand integral definition
    because the right theorem requires `kr > 0`.

    **复合暗通道产率。** 在 `kr = darkRate κ μ = 0` 处求值的右工件产率；因右
    定理要求 `kr > 0`，它由右工件积分定义直接求值。 -/
def darkYield (N0 kappa knr : ℝ) (mu : Dipole) : ℝ :=
  PHOTONQY.quantumYield N0 (darkRate kappa mu) knr

/-- **Composed antiparallel bright yield.** -/
def antiBrightYield (N0 kappa knr : ℝ) (mu : Dipole) : ℝ :=
  PHOTONQY.quantumYield N0 (antiBrightRate kappa mu) knr

/-- **Composed antiparallel dark yield.** -/
def antiDarkYield (N0 kappa knr : ℝ) (mu : Dipole) : ℝ :=
  PHOTONQY.quantumYield N0 (antiDarkRate kappa mu) knr

/-- **Bridge premise bundle.**  The identification of the right single prompt
    state with one selected left Frenkel eigenchannel is valid when the left
    proportionality constant and monomer squared dipole are positive (so the
    bright channel meets the right requirement `kr > 0`), the initial
    population is positive, and the added homogeneous nonradiative rate is
    nonnegative.  These hypotheses are retained explicitly in
    `ChemRelation.Result`; they are not derived from either accepted artifact
    (left A4 leaves `κ` arbitrary, and the left has no `knr` or `N0`).

    **桥前提束。** 当左工件比例常数与单体平方偶极均为正（使亮通道满足右工件
    `kr > 0` 要求）、初始布居为正、新增均质非辐射速率非负时，把右工件单态认同
    为某一选定左 Frenkel 本征通道的识别成立。这些假设显式保留在
    `ChemRelation.Result` 中，不由任一方已接受工件推出（左 A4 允许 `κ` 任意，
    左工件也没有 `knr` 或 `N0`）。 -/
def bridgePremise (kappa : ℝ) (mu : Dipole) (N0 knr : ℝ) : Prop :=
  0 < kappa ∧ 0 < FRENKEL2.dipoleNormSq mu ∧ 0 < N0 ∧ 0 ≤ knr

/-- **Unit/reference convention record** for the composite model.  The rates
    `brightRate`, `darkRate`, `monomerRef`, `kr`, `knr` and `Φ` use the
    left-hand dipole-rate unit and the right-hand inverse-second rate unit; the
    initial population `N0` and the yields are dimensionless; time is in
    seconds.  No thermodynamic reference state is introduced.

    **复合模型的单位/参考态约定。** 速率 `brightRate`、`darkRate`、
    `monomerRef`、`kr`、`knr` 以及 `Φ` 采用左工件偶极–速率单位与右工件
    s⁻¹ 速率单位；初始布居 `N0` 与产率无量纲；时间以秒计；不引入热力学
    参考态。 -/
def compositeConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "kr, knr, N0, Phi, N_gamma, tau; brightRate, darkRate, monomerRef"
  unit :=
    "rates (kr, knr, brightRate, darkRate, monomerRef) are inverse-time; " ++
    "N0 is dimensionless excited-state count; Phi and N_gamma are dimensionless; " ++
    "tau is time in seconds; dipole components carry a coherent dipole unit"
  reference :=
    "left-hand site basis {|1>,|2>} and fixed geometry; right-hand single " ++
    "homogeneous prompt emitting state with initial population N0 at t = 0; " ++
    "no additional thermodynamic reference state"

end

end ChemRelation

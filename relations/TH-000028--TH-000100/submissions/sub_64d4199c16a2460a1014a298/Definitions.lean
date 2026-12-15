/-
  ChemRelation — relation between TH-000028 (Förster resonance energy transfer,
  FRET) and TH-000100 (Strickler–Berg integrated absorption–emission relation).

  Bridge layer / 桥接层.

  The left hand (TH-000028) exposes the weak-coupling Förster rate form
  `k_T(R) = k_D (R₀/R)^6`, the efficiency `E = k_T/(k_T + k_D)`, and its
  distance law `E(R) = 1/(1+(R/R₀)^6)` with an abstract donor decay rate `k_D`.
  The right hand (TH-000100) exposes the Strickler–Berg radiative rate `k_r`
  computed from an absorption band, the radiative lifetime `τ₀ = k_r⁻¹`, the
  observed lifetime `τ = (k_r+k_nr)⁻¹` and the fluorescence yield
  `Φ_f = k_r/(k_r+k_nr)`.

  Neither accepted interface identifies the left donor decay rate `k_D` with
  the right total decay rate `k_r + k_nr`.  That identification is kept as the
  explicit bridge premise `bridgePremise kr knr kD : kD = kr + knr` (equivalently
  `k_D = (observedLifetime kr knr)⁻¹`).  The purely algebraic branching-ratio
  identification `rateEfficiency knr kr = fluorescenceYield kr knr` is
  definitional and discharged in `Proofs.lean`.

  左工件 TH-000028 给出弱耦合 Förster 速率形式 `k_T(R)=k_D(R₀/R)^6`、效率
  `E=k_T/(k_T+k_D)` 与距离规律 `E(R)=1/(1+(R/R₀)^6)`，其中供体衰变速率 `k_D`
  是抽象参数；右工件 TH-000100 给出由吸收带计算出的 Strickler–Berg 辐射速率
  `k_r`、辐射寿命 `τ₀=k_r⁻¹`、实测寿命 `τ=(k_r+k_nr)⁻¹` 与荧光产率
  `Φ_f=k_r/(k_r+k_nr)`。

  两张已接受接口都没有把左工件的供体衰变速率 `k_D` 识别为右工件的总衰变速率
  `k_r+k_nr`。本关系把这一识别保留为显式桥前提
  `bridgePremise kr knr kD : kD = kr + knr`（等价于
  `k_D = (observedLifetime kr knr)⁻¹`）。纯代数的分支比识别
  `rateEfficiency knr kr = fluorescenceYield kr knr` 是定义性的，在
  `Proofs.lean` 中直接证出。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

noncomputable section

namespace ChemRelation

/-- Unit/coordinate convention for the relation: all rate parameters
(`k_T`, `k_D`, `k_r`, `k_nr`) are in the same coherent rate unit (s⁻¹), the
distances `R`, `R₀` are real numbers in one coherent length unit (the left
interface's `Dimension.length`), efficiencies/yields are dimensionless, and
no numerical fitting or unit conversion is performed.

关系单位约定：速率参数（`k_T`、`k_D`、`k_r`、`k_nr`）取同一相干速率单位
（s⁻¹），距离 `R`、`R₀` 取同一相干长度单位（左接口的 `Dimension.length`），
效率/产率无量纲，不做数值拟合或单位换算。 -/
def relationConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "k_T, k_D, k_r, k_nr, R, R₀, E, τ₀, τ, Φ_f"
  unit := "rates in s⁻¹; lengths in one coherent SI length unit; efficiencies/yields dimensionless"
  reference := "donor total decay rate k_D = k_r + k_nr; no numerical conversion"

/-- **Explicit bridge premise.**  The FRET donor decay rate `k_D` in the
left weak-coupling rate representation equals the total Strickler–Berg donor
decay rate `k_r + k_nr` (radiative plus nonradiative), i.e. the inverse of the
right observed lifetime.

**显式桥前提。** 左侧弱耦合速率表示中的 Förster 供体衰变速率 `k_D` 等于右侧
Strickler–Berg 供体总衰变速率 `k_r + k_nr`（辐射加非辐射），即右工件实测寿命
的倒数。 -/
def bridgePremise (kr knr kD : ℝ) : Prop :=
  kD = kr + knr

/-- The donor's residual radiative branching ratio when an extra transfer
channel of rate `kT` competes with the Strickler–Berg radiative and
nonradiative channels: `Φ_f^{T} = k_r/(k_r + k_nr + k_T)`.  This is the right
interface's `SB.fluorescenceYield kr (knr + kT)`.

存在速率为 `kT` 的额外转移通道时，供体的剩余辐射分支比
`Φ_f^{T}=k_r/(k_r+k_nr+k_T)`，即右接口的 `SB.fluorescenceYield kr (knr + kT)`。 -/
def fretResidualYield (kr knr kT : ℝ) : ℝ :=
  SB.fluorescenceYield kr (knr + kT)

/-- **Primary relation statement.**  Under the bridge `bridgePremise kr knr kD`
(so `k_D = k_r + k_nr = (observedLifetime kr knr)⁻¹`), the left Förster rate
efficiency `rateEfficiency kD (transferRate kD R R0)` agrees with the card's
distance efficiency `transferEfficiency R R0 = 1/(1+(R/R₀)^6)`; at `R = R₀`
the transfer rate equals the total decay rate `k_D` and the efficiency is
`1/2`; the right residual donor fluorescence yield is halved there; and in
general the transfer efficiency, residual radiative yield and nonradiative
branching partition to one, with transfer-to-radiative yield ratio `k_T/k_r`.

**主关系陈述。** 在桥前提 `bridgePremise kr knr kD`（即
`k_D = k_r + k_nr = (observedLifetime kr knr)⁻¹`）下，左侧 Förster 速率效率
`rateEfficiency kD (transferRate kD R R0)` 与理论卡距离效率
`transferEfficiency R R0 = 1/(1+(R/R₀)^6)` 一致；在 `R = R₀` 处转移速率等于
总衰变速率 `k_D` 且效率为 `1/2`，右侧剩余供体荧光产率在该处减半；一般地，
转移效率、剩余辐射产率与非辐射分支之和为 1，且转移效率与剩余辐射产率之比
为 `k_T/k_r`。 -/
def ResultStatement (kr knr kD R0 R : ℝ) : Prop :=
  kD = (SB.observedLifetime kr knr)⁻¹ ∧
  Forster.rateEfficiency kD (Forster.transferRate kD R R0) =
    Forster.transferEfficiency R R0 ∧
  Forster.transferEfficiency R R0 = 1 / (1 + (R / R0) ^ 6) ∧
  Forster.rateEfficiency kD (Forster.transferRate kD R0 R0) = 1 / 2 ∧
  Forster.transferRate kD R0 R0 = kD ∧
  fretResidualYield kr knr (Forster.transferRate kD R0 R0) =
    SB.fluorescenceYield kr knr / 2 ∧
  Forster.rateEfficiency kD (Forster.transferRate kD R R0) +
      fretResidualYield kr knr (Forster.transferRate kD R R0) +
      knr / (kr + knr + Forster.transferRate kD R R0) = 1 ∧
  Forster.rateEfficiency kD (Forster.transferRate kD R R0) /
      fretResidualYield kr knr (Forster.transferRate kD R R0) =
    Forster.transferRate kD R R0 / kr

end ChemRelation

/-
  Relation bridge layer: TH-000028 (Förster Resonance Energy Transfer, v3)
  and TH-000090 (Fermi Golden Rule for Photon Absorption, v3).

  The left interface provides the closed-form Förster efficiency
  `E(R) = 1 / (1 + (R / R₀)^6)` and the conditional weak-coupling rate bridge
  `k_T(R) = k_D (R₀ / R)^6`, `E = k_T / (k_T + k_D)` (left gap A6).
  The right interface provides the golden-rule continuum rate
  `w = (2π / ℏ) * ‖V(Ef)‖^2 * ρ(Ef)` at `Ef = Ei + ℏ ω` for positive `ℏ, ω`
  and nonnegative resonant density `ρ(Ef)`.

  The candidate relation explored here is conditional composition: identify the
  FGR continuum rate with the Förster transfer rate by an explicit,
  non-derived bridge premise.  The bridge records the standard weak-coupling
  dipole–dipole scaling `V(Ef) = g (R₀ / R)^3` and the golden-rule prefactor
  matching `(2π / ℏ) g^2 ρ(Ef) = k_D`.  Neither equation is a theorem of
  either accepted card; `TransferBridge` is therefore an explicit hypothesis
  (`explicit_hypothesis` B1) of the main result, not a definitional identity.

  桥接层：TH-000028（Förster 共振能量转移）与 TH-000090（光子吸收的
  Fermi 黄金定则）。左侧提供闭式效率与条件性弱耦合速率桥（左缺口 A6）；
  右侧提供连续谱黄金律速率 `(2π/ℏ)‖V(Ef)‖²ρ(Ef)`。本关系检验条件组合：
  通过显式桥前提把 FGR 总速率识别为 Förster 转移速率，并记录偶极—偶极
  标度 `V(Ef)=g(R₀/R)^3` 与黄金律前因子匹配 `(2π/ℏ)g²ρ(Ef)=k_D`。
  这两个等式都不是任一卡片的定理，因此保留为显式假设 B1。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

/-- Candidate bridge premise B1 between the FRET weak-coupling rate model and
the FGR continuum golden-rule rate.

  For positive donor decay rate `k_D`, positive distance `R` and positive
  Förster radius `R₀`, the structure packages FGR data `(Ei, ℏ, ω, V, ρ)` with
  positive `ℏ, ω`, nonnegative resonant density, dipole–dipole coupling scaling
  `V(Ef) = g (R₀ / R)^3` at the FGR resonance `Ef = Ei + ℏ ω`, and the
  golden-rule prefactor matching `(2π / ℏ) g^2 ρ(Ef) = k_D`.

  It is deliberately a structure of explicit hypotheses: the match between
  donor–acceptor transfer and the photon-absorption FGR formula is a modeling
  bridge, not a theorem derivable from either accepted interface. -/
structure TransferBridge (kD R R0 : ℝ) where
  /-- Initial-state energy in the FGR resonance formula. / FGR 共振公式中的初态能量。 -/
  Ei : ℝ
  /-- Reduced Planck constant, required positive. / 约化普朗克常数，要求为正。 -/
  hbar : ℝ
  /-- Incident angular frequency, required positive. / 入射角频率，要求为正。 -/
  omega : ℝ
  /-- Complex coupling matrix element as a function of final energy. / 复耦合矩阵元函数。 -/
  V : ℝ → ℂ
  /-- Final-state density per unit energy. / 按能量归一的末态密度。 -/
  rho : ℝ → ℝ
  /-- Positivity of donor decay rate. / 供体衰变速率正性。 -/
  hkD : 0 < kD
  /-- Positivity of donor–acceptor distance. / 供体—受体距离正性。 -/
  hR : 0 < R
  /-- Positivity of Förster radius. / Förster 半径正性。 -/
  hR0 : 0 < R0
  /-- Positivity of reduced Planck constant (right gap positive_constants). / 约化普朗克常数正性。 -/
  hbar_pos : 0 < hbar
  /-- Positivity of angular frequency (right gap positive_constants). / 角频率正性。 -/
  omega_pos : 0 < omega
  /-- Nonnegative density at the selected resonance (right gap density_sign). / 共振点态密度非负。 -/
  rho_nonneg : 0 ≤ rho (FGR.selectedEnergy Ei hbar omega)
  /-- Real dipole–dipole coupling amplitude. / 实偶极—偶极耦合幅度。 -/
  g : ℝ
  /-- B1a: inverse-cube distance scaling `V(Ef) = g (R₀/R)^3`. / 偶极耦合的逆三次方标度。 -/
  coupling_eq :
    V (FGR.selectedEnergy Ei hbar omega) =
      ((g * (R0 / R) ^ 3 : ℝ) : ℂ)
  /-- B1b: golden-rule prefactor matches the donor decay rate. / 黄金律前因子与供体衰变速率匹配。 -/
  prefactor_eq :
    (2 * Real.pi / hbar) * g ^ 2 * rho (FGR.selectedEnergy Ei hbar omega) = kD

/-- Symbol mapping: the FGR continuum rate attached to a bridge instance. -/
noncomputable def mappedRate {kD R R0 : ℝ} (b : TransferBridge kD R R0) : ℝ :=
  FGR.totalRate b.Ei b.hbar b.omega b.V b.rho

/-- Symbol mapping: the FRET rate efficiency evaluated at the bridged FGR rate. -/
noncomputable def mappedEfficiency {kD R R0 : ℝ} (b : TransferBridge kD R R0) : ℝ :=
  Forster.rateEfficiency kD (mappedRate b)

end ChemRelation

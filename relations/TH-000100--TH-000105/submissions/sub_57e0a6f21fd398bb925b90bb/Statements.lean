import Definitions
import Proofs

/-!
# Bridge SB ⟷ FANO: statements and witnesses

Main declaration `ChemRelation.Result`: for a two-component band whose shape weights are the
Fano profile, with one component exactly at the interference zero `ε = -q` and the other
carrying nonzero weight, (i) the Strickler–Berg inverse-cube average collapses to the
surviving single-line average and (ii) the Strickler–Berg band rate equals the surviving
component's single-line rate.

The witnesses below are concrete: a band at 20000 and 25000 cm⁻¹ with `D = 1`, `q = 3`,
component 1 at `ε = -3`; a band concentrated at the `q = 0` antiresonance (inadmissible
shape); and the peak-versus-centre reweighting of the Fano profile.
-/

namespace ChemRelation

open ChemLean.Kernel

/-- **Main statement.** Fano zero-weight collapse inside the Strickler–Berg band formula.

**主声明。** Strickler–Berg 带公式中的 Fano 零权塌缩。 -/
def Result (kappa n gl gu D q : ℝ) (nu eps bandInt : Fin 2 → ℝ) : Prop :=
  eps 1 = -q →
  fanoShape D q eps 0 ≠ 0 →
    (SB.avgInvCube nu (fanoShape D q eps) = SB.singleLineAvg (nu 0) ∧
      SB.bandRate kappa n gl gu nu (fanoShape D q eps) bandInt
        = SB.lineRate kappa n gl gu (SB.integratedAbsorption bandInt) (nu 0))

/-- The main statement holds.

主声明成立。 -/
theorem Result_proof (kappa n gl gu D q : ℝ) (nu eps bandInt : Fin 2 → ℝ) :
    Result kappa n gl gu D q nu eps bandInt := by
  intro hzero hne
  exact ⟨avgInvCube_collapse hzero hne, bandRate_collapse hzero hne⟩

/-! ## Concrete witnesses -/

/-- Witness band: two vibronic components at 20000 and 25000 cm⁻¹.

见证谱带：位于 20000 与 25000 cm⁻¹ 的两个振动分量。 -/
def wNu : Fin 2 → ℝ := ![20000, 25000]

/-- Witness reduced energies: component 0 at the antiresonance centre, component 1 at the
interference zero `ε = -q` with `q = 3`.

见证约化能量：分量 0 位于反共振中心，分量 1 位于干涉零点 `ε = -q`（`q = 3`）。 -/
def wEps : Fin 2 → ℝ := ![0, -3]

/-- Witness per-component band integrals.

见证逐分量带积分。 -/
def wBand : Fin 2 → ℝ := ![1, 1]

/-- In the witness band the Fano zero removes the 25000 cm⁻¹ component exactly: the
inverse-cube average equals `(20000³)⁻¹`.

在见证谱带中 Fano 零点精确去掉 25000 cm⁻¹ 分量：逆三次方平均等于 `(20000³)⁻¹`。 -/
theorem witness_zero_kills_component :
    SB.avgInvCube wNu (fanoShape 1 3 wEps) = ((20000 : ℝ) ^ 3)⁻¹ := by
  norm_num [wNu, wEps, fanoShape, SB.avgInvCube, FANO.profile, Fin.sum_univ_two]

/-- The same band with flat weights gives a different average, so the Fano zero is not a
bookkeeping artefact: it changes the Strickler–Berg rate.

同一谱带取平坦权重给出不同的平均值，故 Fano 零点不是记账假象：它改变 Strickler–Berg 速率。 -/
theorem witness_zero_differs_from_flat :
    SB.avgInvCube wNu (fanoShape 1 3 wEps) ≠ SB.avgInvCube wNu (fun _ => 1) := by
  intro h
  rw [witness_zero_kills_component] at h
  norm_num [wNu, SB.avgInvCube, Fin.sum_univ_two] at h

/-- Concrete non-vacuous instance of the main statement: `κ = 2.880×10⁻⁹`, `n = 1.5`,
`g_l = g_u = 1`, `D = 1`, `q = 3` on the witness band.

主声明的具体非空实例：在见证谱带上取 `κ = 2.880×10⁻⁹`、`n = 1.5`、`g_l = g_u = 1`、
`D = 1`、`q = 3`。 -/
theorem witness_nonvacuous :
    SB.bandRate (288 / 10 ^ 11) 1.5 1 1 wNu (fanoShape 1 3 wEps) wBand
      = SB.lineRate (288 / 10 ^ 11) 1.5 1 1 (SB.integratedAbsorption wBand) 20000 :=
  (bandRate_collapse (kappa := 288 / 10 ^ 11) (n := 1.5) (gl := 1) (gu := 1)
    (D := 1) (q := 3) (nu := wNu) (eps := wEps) (bandInt := wBand)
    (by norm_num [wEps]) (by norm_num [wEps, fanoShape, FANO.profile]))

/-- A band concentrated at the `q = 0` antiresonance is not an admissible Strickler–Berg
shape: the two interfaces cannot both be used there without extra structure.

集中于 `q = 0` 反共振的谱带不是合法 Strickler–Berg 谱形：在该处不经额外结构无法同时使用两个接口。 -/
theorem witness_antiresonance_not_admissible (D : ℝ) :
    ¬ AdmissibleFanoShape D 0 (fun _ : Fin 2 => (0 : ℝ)) :=
  not_shapeWeights_antiresonance D

/-- Witness of shape reweighting: with `D ≠ 0`, `q ≠ 0` the Fano peak at `ε = 1/q` exceeds
the centre value, so the Fano shape differs from the constant-moment shape that the left
theory's exact band identity requires.

谱形重新加权的见证：`D ≠ 0`、`q ≠ 0` 时 `ε = 1/q` 处的 Fano 峰值高于中心值，
故 Fano 谱形不同于左理论精确带恒等式所需的恒定矩谱形。 -/
theorem witness_reweight (D q : ℝ) (hD : D ≠ 0) (hq : q ≠ 0) :
    FANO.profile D q 0 < FANO.profile D q (1 / q) :=
  fano_weight_reweight hD hq

end ChemRelation

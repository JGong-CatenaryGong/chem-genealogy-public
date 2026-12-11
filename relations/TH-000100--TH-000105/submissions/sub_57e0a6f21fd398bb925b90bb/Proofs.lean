import Definitions

/-!
# Bridge SB ⟷ FANO: proofs

Main chain:

1. `fanoShape_eq_zero_of_atZero` — a component at `ε = -q` carries zero Fano weight
   (`FANO.profile_zero`).
2. `avgInvCube_collapse` — for a two-component band, a zero weight removes that component
   from the Strickler–Berg inverse-cube average exactly, leaving `(ν₀³)⁻¹`.
3. `bandRate_collapse` — consequently the Strickler–Berg band rate of the Fano-distorted band
   equals the single-line rate of the surviving component.
4. `not_shapeWeights_antiresonance` — a band concentrated at the `q = 0` antiresonance has
   vanishing total weight, so it violates `SB.ShapeWeights`.
5. `fano_weight_reweight` — the Fano peak at `ε = 1/q` always outweighs the centre `ε = 0`,
   so the shape is not the constant-moment shape of the left theory.
-/

namespace ChemRelation

open ChemLean.Kernel

/-- A component sitting at the interference zero `ε = -q` has zero Fano weight.

位于干涉零点 `ε = -q` 的分量其 Fano 权重为零。 -/
theorem fanoShape_eq_zero_of_atZero {N : ℕ} {D q : ℝ} {eps : Fin N → ℝ} {j : Fin N}
    (h : AtInterferenceZero q eps j) : fanoShape D q eps j = 0 := by
  unfold fanoShape at *
  unfold AtInterferenceZero at h
  rw [h]
  exact FANO.profile_zero D q

/-- **Zero-weight collapse.** In a two-component band whose second component sits at the
interference zero and whose first component carries nonzero weight, the Strickler–Berg
inverse-cube average is exactly the single-line average of the surviving component.

**零权塌缩。** 在第二分量位于干涉零点、第一分量权重非零的两分量谱带中，
Strickler–Berg 逆三次方平均恰为存活分量的单线平均。 -/
theorem avgInvCube_collapse {D q : ℝ} {nu eps : Fin 2 → ℝ}
    (hzero : eps 1 = -q) (hne : fanoShape D q eps 0 ≠ 0) :
    SB.avgInvCube nu (fanoShape D q eps) = SB.singleLineAvg (nu 0) := by
  have hz : fanoShape D q eps 1 = 0 := fanoShape_eq_zero_of_atZero (j := 1) hzero
  unfold SB.avgInvCube SB.singleLineAvg
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hz]
  simp only [zero_div, add_zero]
  field_simp

/-- **Band-rate collapse.** The Strickler–Berg band rate of the Fano-distorted band equals
the single-line rate of the component that survives the interference zero.

**带速率塌缩。** Fano 畸变谱带的 Strickler–Berg 带速率等于越过干涉零点的存活分量的单线速率。 -/
theorem bandRate_collapse {kappa n gl gu D q : ℝ} {nu eps bandInt : Fin 2 → ℝ}
    (hzero : eps 1 = -q) (hne : fanoShape D q eps 0 ≠ 0) :
    SB.bandRate kappa n gl gu nu (fanoShape D q eps) bandInt
      = SB.lineRate kappa n gl gu (SB.integratedAbsorption bandInt) (nu 0) := by
  have ha : SB.avgInvCube nu (fanoShape D q eps) = SB.singleLineAvg (nu 0) :=
    avgInvCube_collapse hzero hne
  unfold SB.bandRate SB.sbRate SB.lineRate SB.singleLineAvg at *
  rw [ha, inv_inv]
  ring

/-- A band whose components all sit at the `q = 0` antiresonance centre carries zero total
weight, hence is not an admissible Strickler–Berg shape.

所有分量都位于 `q = 0` 反共振中心处的谱带总权重为零，因此不是合法的 Strickler–Berg 谱形。 -/
theorem not_shapeWeights_antiresonance (D : ℝ) :
    ¬ AdmissibleFanoShape D 0 (fun _ : Fin 2 => (0 : ℝ)) := by
  intro h
  have hsum : (∑ i : Fin 2, fanoShape D 0 (fun _ : Fin 2 => (0 : ℝ)) i) = 0 := by
    rw [Fin.sum_univ_two]
    simp [fanoShape, FANO.profile_q_zero_zero]
  have hpos : ¬ (0 : ℝ) < ∑ i : Fin 2, fanoShape D 0 (fun _ : Fin 2 => (0 : ℝ)) i := by
    rw [hsum]
    exact lt_irrefl 0
  exact hpos h.2

/-- The Fano peak at `ε = 1/q` outweighs the centre `ε = 0` for `D ≠ 0`, `q ≠ 0`: the shape
reweights the components, so it is not the left theory's constant-moment shape.

`D ≠ 0`、`q ≠ 0` 时 `ε = 1/q` 处的 Fano 峰值重于中心 `ε = 0`：谱形对分量重新加权，
因此不是左理论的恒定矩谱形。 -/
theorem fano_weight_reweight {D q : ℝ} (hD : D ≠ 0) (hq : q ≠ 0) :
    FANO.profile D q 0 < FANO.profile D q (1 / q) := by
  have hcenter : FANO.profile D q 0 = D ^ 2 * q ^ 2 := by
    unfold FANO.profile
    norm_num
  rw [hcenter, FANO.profile_at_inv D q hq]
  have hD2 : 0 < D ^ 2 := by
    have h : 0 < D * D := mul_self_pos.mpr hD
    simpa [sq] using h
  nlinarith [hD2]

end ChemRelation

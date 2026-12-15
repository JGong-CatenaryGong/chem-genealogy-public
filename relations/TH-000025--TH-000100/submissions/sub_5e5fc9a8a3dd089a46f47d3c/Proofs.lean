/-
  Proofs for the relation between TH-000025 and TH-000100.

  The lemmas below establish that the right-hand degeneracy factor
  `g_l/g_u` is exactly the inverse of the left-hand absorption-coefficient
  factor `g_u/g_l`, and that under the left-hand detailed balance the
  right-hand single-line and constant-moment band rates can be written through
  the left-hand stimulated-emission coefficient `B_21`.

  此处证明关系 TH-000025 与 TH-000100 的桥接引理：右工件的简并度因子
  `g_l/g_u` 恰为左工件吸收系数因子 `g_u/g_l` 的倒数；并且在左工件细平衡下，
  右工件的单线速率与恒定跃迁矩谱带速率可以用左工件的受激发射系数 `B_21`
  表示。
-/
import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ChemRelation

/-- **Degeneracy bridge, algebraic form.**  For nonzero `g_u`, the left-hand
detailed balance `g_l B_12 = g_u B_21` is equivalent to
`(g_l/g_u) B_12 = B_21`.

  **简并度桥（代数形式）。** 当 `g_u ≠ 0` 时，左工件的细平衡
  `g_l B_12 = g_u B_21` 等价于 `(g_l/g_u) B_12 = B_21`。 -/
theorem detailedBalance_iff_degeneracyBridge {gl gu B12 B21 : ℝ} (hgu : gu ≠ 0) :
    Einstein.detailedBalance gl gu B12 B21 ↔ DegeneracyBridge gl gu B12 B21 := by
  unfold Einstein.detailedBalance DegeneracyBridge SB.degeneracyRatio
  constructor
  · intro h
    rw [div_mul_eq_mul_div, div_eq_iff hgu]
    rw [h]
    ring
  · intro h
    rw [div_mul_eq_mul_div, div_eq_iff hgu] at h
    rw [h]
    ring

/-- **Absorption-coefficient bridge.**  The right-hand degeneracy ratio is the
reciprocal of the left-hand absorption-coefficient factor:
`(g_l/g_u) * ((g_u/g_l) B_21) = B_21`.  Thus the right-hand factor is precisely
the conversion from the left-hand absorption coefficient to the emission
coefficient.

  **吸收系数桥。** 右工件简并度比是左工件吸收系数因子的倒数：
  `(g_l/g_u) * ((g_u/g_l) B_21) = B_21`。因此右工件因子正是从左工件吸收系数到
  发射系数的转换。 -/
theorem absorptionCoefficient_mul_degeneracyRatio {gl gu B21 : ℝ}
    (hgl : gl ≠ 0) (hgu : gu ≠ 0) :
    SB.degeneracyRatio gl gu * Einstein.absorptionCoefficient gl gu B21 = B21 := by
  unfold SB.degeneracyRatio Einstein.absorptionCoefficient
  field_simp

/-- **Interface-level absorption-coefficient bridge.**  Using the left-hand
main biconditional `Einstein.absorptionCoefficient_eq_iff`, the equality of the
card's absorption coefficient and `B_12` is equivalent to the right-hand
degeneracy bridge.

  **接口层吸收系数桥。** 利用左工件主双条件句
  `Einstein.absorptionCoefficient_eq_iff`，卡片吸收系数等于 `B_12` 等价于
  右工件的简并度桥。 -/
theorem absorptionCoefficient_eq_iff_degeneracyBridge {gl gu B12 B21 : ℝ}
    (hgl : gl ≠ 0) (hgu : gu ≠ 0) :
    Einstein.absorptionCoefficient gl gu B21 = B12 ↔
      DegeneracyBridge gl gu B12 B21 := by
  rw [Einstein.absorptionCoefficient_eq_iff hgl]
  exact detailedBalance_iff_degeneracyBridge hgu

/-- **Bundled-interface bridge.**  For any accepted left-hand two-level bundle
`E : Einstein.TwoLevelEinstein`, the right-hand degeneracy ratio times the
bundle's absorption coefficient returns the bundle's stimulated-emission
coefficient.  This uses the structure projections `E.g1_pos`, `E.g2_pos`.

  **打包接口桥。** 对任意左工件两能级打包对象 `E : Einstein.TwoLevelEinstein`，
  右工件简并度比乘以该打包对象的吸收系数给出其受激发射系数。证明使用结构投影
  `E.g1_pos`、`E.g2_pos`。 -/
theorem twoLevel_degeneracyBridge (E : Einstein.TwoLevelEinstein) :
    SB.degeneracyRatio E.g1 E.g2 * E.absorptionCoefficient = E.B21 := by
  unfold Einstein.TwoLevelEinstein.absorptionCoefficient Einstein.absorptionCoefficient
  unfold SB.degeneracyRatio
  have hgl : E.g1 ≠ 0 := ne_of_gt E.g1_pos
  have hgu : E.g2 ≠ 0 := ne_of_gt E.g2_pos
  field_simp

/-- **Single-line rate bridge.**  Under left-hand detailed balance, the
right-hand single-line rate with the bridged band integral `eps = α B_12` equals
`κ n² α B_21 ν³`: the right-hand formula depends on the emission coefficient
`B_21` through the left-hand detailed-balance conversion.

  **单线速率桥。** 在左工件细平衡下，取桥接带积分 `eps = α B_12`，右工件单线速率
  等于 `κ n² α B_21 ν³`：右工件公式通过左工件细平衡转换以发射系数 `B_21` 表示。 -/
theorem lineRate_bridge {kappa n gl gu B12 B21 alpha nu : ℝ} (hgu : gu ≠ 0)
    (hbal : Einstein.detailedBalance gl gu B12 B21) :
    SB.lineRate kappa n gl gu (alpha * B12) nu =
      kappa * n ^ 2 * alpha * B21 * nu ^ 3 := by
  have hr : SB.degeneracyRatio gl gu * B12 = B21 :=
    (detailedBalance_iff_degeneracyBridge hgu).mp hbal
  unfold SB.lineRate
  rw [← hr]
  unfold SB.degeneracyRatio
  ring

/-- **Constant-moment band bridge (sum of lines).**  Under left-hand detailed
balance, the right-hand constant-moment band rate with `eps = α B_12` equals the
sum of the single-line rates written through `B_21`.

  **恒定跃迁矩谱带桥（线和）。** 在左工件细平衡下，取 `eps = α B_12`，右工件恒定
  跃迁矩谱带速率等于用 `B_21` 表示的各单线速率之和。 -/
theorem bandRate_bridge_lines {N : ℕ} (hN : 0 < N) (nu : Fin N → ℝ)
    (hnu : ∀ i, 0 < nu i) {kappa n gl gu B12 B21 alpha : ℝ} (_hgu : gu ≠ 0)
    (_hbal : Einstein.detailedBalance gl gu B12 B21) :
    SB.bandRate kappa n gl gu nu (SB.constMomentShape nu) (fun _ => alpha * B12) =
      ∑ i, SB.lineRate kappa n gl gu (alpha * B12) (nu i) :=
  SB.bandRate_eq_sum_lineRates_constFun hN nu hnu kappa n gl gu (alpha * B12)

/-- **Constant-moment band bridge (emission coefficient form).**  Under
left-hand detailed balance, the right-hand constant-moment band rate with
`eps = α B_12` is `κ n² α B_21 ∑ ν_i³`.

  **恒定跃迁矩谱带桥（发射系数形式）。** 在左工件细平衡下，取
  `eps = α B_12`，右工件恒定跃迁矩谱带速率等于
  `κ n² α B_21 ∑ ν_i³`。 -/
theorem bandRate_bridge_sum {N : ℕ} (hN : 0 < N) (nu : Fin N → ℝ)
    (hnu : ∀ i, 0 < nu i) {kappa n gl gu B12 B21 alpha : ℝ} (hgu : gu ≠ 0)
    (hbal : Einstein.detailedBalance gl gu B12 B21) :
    SB.bandRate kappa n gl gu nu (SB.constMomentShape nu) (fun _ => alpha * B12) =
      ∑ i, kappa * n ^ 2 * alpha * B21 * (nu i) ^ 3 := by
  rw [bandRate_bridge_lines hN nu hnu hgu hbal]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact lineRate_bridge hgu hbal

end ChemRelation

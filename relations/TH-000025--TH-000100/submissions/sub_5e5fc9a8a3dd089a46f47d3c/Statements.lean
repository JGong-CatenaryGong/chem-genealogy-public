/-
  Main declarations for the relation between TH-000025 and TH-000100.

  The conditional composition proved below combines
  * the left-hand Einstein detailed balance `g_l B_12 = g_u B_21` (TH-000025),
  * the right-hand Strickler–Berg degeneracy factor `g_l/g_u` and its
    constant-transition-moment band identity `SB.bandRate_eq_sum_lineRates_constFun`
    (TH-000100),
  * the explicit bridge premise that the right-hand per-component band integral
    is `α B_12` with `0 < α` (`BandIntegralBridge`).

  It does not claim the full quantitative Strickler–Berg relation: the
  spontaneous-emission conversion `A_21 ∝ ν̃³ B_21`, the numerical prefactor
  derivation, and the continuous-band limit are not formalized by either
  accepted artifact.

  本文件给出 TH-000025 与 TH-000100 之间关系的主声明与具体见证。
-/
import Proofs

namespace ChemRelation

/-- **Main declaration: conditional composition of Einstein detailed balance
and the Strickler–Berg band relation.**

Let `g_l, g_u > 0` be the lower/upper degeneracies and `B_12, B_21` the
left-hand Einstein absorption/stimulated-emission coefficients satisfying the
card's detailed balance `g_l B_12 = g_u B_21`.  Let a broad band be given by
`N ≥ 1` components with positive wavenumbers `ν_i`, finite normalized
constant-transition-moment shape, and band integral `eps` satisfying the
explicit bridge `eps_i = α B_12` with `α > 0` (and let `κ, n` be the
right-hand prefactor and refractive index).

Then:
1. the left-hand card's absorption coefficient equals `B_12`;
2. the right-hand degeneracy ratio is exactly the left-hand detailed-balance
   conversion `(g_l/g_u) B_12 = B_21`;
3. the right-hand degeneracy ratio is the reciprocal of the left-hand
   absorption-coefficient factor;
4. the right-hand Strickler–Berg band rate equals the sum of its single-line
   rates, and
5. that band rate can be written through the left-hand emission coefficient as
   `∑ κ n² α B_21 ν_i³`.

  **主声明：Einstein 细平衡与 Strickler–Berg 谱带关系的条件组合。**

  设 `g_l, g_u > 0` 为低/高能级简并度，`B_12, B_21` 为左工件的 Einstein 吸收/受激
  发射系数并满足卡片的细平衡 `g_l B_12 = g_u B_21`。设宽谱带由 `N ≥ 1` 个正波数
  `ν_i` 的分量给出，其有限归一化恒定跃迁矩谱带积分为 `eps`，且满足显式桥前提
  `eps_i = α B_12`、`α > 0`（`κ, n` 为右工件前因子与折射率）。

  则：
  1. 左工件卡片的吸收系数等于 `B_12`；
  2. 右工件简并度比恰为左工件细平衡转换 `(g_l/g_u) B_12 = B_21`；
  3. 右工件简并度比是左工件吸收系数因子的倒数；
  4. 右工件 Strickler–Berg 谱带速率等于其各单线速率之和；
  5. 该谱带速率可用左工件发射系数写成 `∑ κ n² α B_21 ν_i³`。 -/
theorem Result {N : ℕ} (hN : 0 < N) (nu : Fin N → ℝ) (hnu : ∀ i, 0 < nu i)
    {kappa n gl gu B12 B21 alpha : ℝ} (hgl : 0 < gl) (hgu : 0 < gu)
    (hbal : Einstein.detailedBalance gl gu B12 B21)
    (eps : Fin N → ℝ) (hbridge : BandIntegralBridge eps alpha B12) :
    (Einstein.absorptionCoefficient gl gu B21 = B12) ∧
    (SB.degeneracyRatio gl gu * B12 = B21) ∧
    (SB.degeneracyRatio gl gu * Einstein.absorptionCoefficient gl gu B21 = B21) ∧
    (SB.bandRate kappa n gl gu nu (SB.constMomentShape nu) eps =
      ∑ i, SB.lineRate kappa n gl gu (alpha * B12) (nu i)) ∧
    (SB.bandRate kappa n gl gu nu (SB.constMomentShape nu) eps =
      ∑ i, kappa * n ^ 2 * alpha * B21 * (nu i) ^ 3) := by
  have hgl0 : gl ≠ 0 := ne_of_gt hgl
  have hgu0 : gu ≠ 0 := ne_of_gt hgu
  have heps : eps = fun _ : Fin N => alpha * B12 := funext hbridge.2
  have hlines :
      SB.bandRate kappa n gl gu nu (SB.constMomentShape nu) eps =
        ∑ i, SB.lineRate kappa n gl gu (alpha * B12) (nu i) := by
    rw [heps]
    exact bandRate_bridge_lines hN nu hnu hgu0 hbal
  have hsum :
      SB.bandRate kappa n gl gu nu (SB.constMomentShape nu) eps =
        ∑ i, kappa * n ^ 2 * alpha * B21 * (nu i) ^ 3 := by
    rw [heps]
    exact bandRate_bridge_sum hN nu hnu hgu0 hbal
  exact ⟨(Einstein.absorptionCoefficient_eq_iff hgl0).mpr hbal,
    (detailedBalance_iff_degeneracyBridge hgu0).mp hbal,
    absorptionCoefficient_mul_degeneracyRatio hgl0 hgu0,
    hlines, hsum⟩

namespace Witness

/-- **Non-empty concrete witness.**  Take `g_l = 1`, `g_u = 2`, `B_12 = 1`,
`B_21 = 1/2`, so `g_l B_12 = g_u B_21 = 1`; take `κ = 1`, `n = 1`,
`α = 1`, a one-component band at `ν = 1`, and `eps = 1 = α B_12`.  Then the
left-hand absorption coefficient is `1`, the right-hand degeneracy bridge gives
`(1/2) * 1 = 1/2`, and the right-hand band rate is `1/2`.  The main theorem
`ChemRelation.Result` instantiates at these values, so its hypotheses are
simultaneously satisfiable and its conclusion is not vacuous.

  **非空具体见证。** 取 `g_l = 1`、`g_u = 2`、`B_12 = 1`、`B_21 = 1/2`，故
  `g_l B_12 = g_u B_21 = 1`；取 `κ = 1`、`n = 1`、`α = 1`，单分量谱带取
  `ν = 1`，以及 `eps = 1 = α B_12`。于是左工件吸收系数为 `1`，右工件简并度桥给出
  `(1/2) * 1 = 1/2`，右工件谱带速率为 `1/2`。主定理 `ChemRelation.Result` 在这些
  取值上实例化，因此其假设可同时满足且结论非空。 -/
theorem witness_Result :
    Einstein.detailedBalance (1 : ℝ) 2 1 (1 / 2) ∧
    BandIntegralBridge (fun _ : Fin 1 => (1 : ℝ)) 1 1 ∧
    Einstein.absorptionCoefficient (1 : ℝ) 2 (1 / 2) = 1 ∧
    SB.degeneracyRatio (1 : ℝ) 2 * (1 : ℝ) = (1 / 2 : ℝ) ∧
    SB.bandRate (1 : ℝ) 1 1 2 (fun _ : Fin 1 => (1 : ℝ))
      (SB.constMomentShape (fun _ : Fin 1 => (1 : ℝ)))
      (fun _ : Fin 1 => (1 : ℝ)) = (1 / 2 : ℝ) := by
  have h := Result (N := 1) (by norm_num) (fun _ : Fin 1 => (1 : ℝ))
    (by intro i; norm_num)
    (kappa := 1) (n := 1) (gl := 1) (gu := 2) (B12 := 1) (B21 := 1 / 2)
    (alpha := 1) (by norm_num) (by norm_num)
    (by unfold Einstein.detailedBalance; norm_num)
    (fun _ : Fin 1 => (1 : ℝ))
    (by
      refine ⟨by norm_num, ?_⟩
      intro i
      norm_num)
  refine ⟨?_, ?_, h.1, h.2.1, ?_⟩
  · unfold Einstein.detailedBalance
    norm_num
  · refine ⟨by norm_num, ?_⟩
    intro i
    norm_num
  · rw [h.2.2.2.1]
    simp [SB.lineRate]

end Witness

end ChemRelation

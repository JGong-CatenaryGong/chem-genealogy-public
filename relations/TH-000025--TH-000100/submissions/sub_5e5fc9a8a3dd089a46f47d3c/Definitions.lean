/-
  Relation between TH-000025 (Einstein A/B detailed-balance relation) and
  TH-000100 (Strickler–Berg integrated absorption–emission relation).

  Bridge layer: the right-hand theory multiplies the integrated absorption by
  the lower/upper degeneracy ratio `g_l/g_u` (`SB.degeneracyRatio`), while the
  left-hand theory proves that the card's absorption coefficient
  `(g_2/g_1) * B_21` equals `B_12` precisely under the degeneracy-weighted
  detailed balance `g_1 B_12 = g_2 B_21`.  With the identification
  `g_1 = g_l`, `g_2 = g_u`, the right-hand factor is therefore exactly the
  factor that converts the absorption coefficient `B_12` into the
  stimulated-emission coefficient `B_21`.

  A second, physical bridge is kept as an explicit predicate: the right-hand
  per-component band integral is proportional to the left-hand Einstein
  absorption coefficient, `eps_i = alpha * B_12`, with a positive constant
  `alpha`.  Neither formalization proves that proportionality, so it is never
  hidden: it is a predicate below and an explicit hypothesis of the main
  theorem's instantiation.

  关系：TH-000025（Einstein 系数细平衡关系）与 TH-000100（Strickler–Berg 积分
  吸收-发射关系）。

  桥接层：右工件在积分吸收前乘以低/高态简并度比 `g_l/g_u`（`SB.degeneracyRatio`），
  而左工件证明卡片的吸收系数 `(g_2/g_1) * B_21` 恰在带简并度权重的细平衡
  `g_1 B_12 = g_2 B_21` 下等于 `B_12`。在识别 `g_1 = g_l`、`g_2 = g_u` 后，右工件
  的因子正是把吸收系数 `B_12` 转换为受激发射系数 `B_21` 的因子。

  第二条物理桥前提作为显式谓词保留：右工件每个分量的带积分与左工件的 Einstein
  吸收系数成正比，`eps_i = alpha * B_12`，其中 `alpha` 为正。两个工件都未证明这一
  比例关系，因此它不被隐藏：它在下文中是谓词，并作为主定理实例化的显式假设。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

/-- **Degeneracy bridge.**  The right-hand Strickler–Berg degeneracy ratio
`g_l/g_u` turns the left-hand Einstein absorption coefficient `B_12` into the
stimulated-emission coefficient `B_21`.

  **简并度桥。** 右工件 Strickler–Berg 的简并度比 `g_l/g_u` 把左工件的 Einstein
  吸收系数 `B_12` 变为受激发射系数 `B_21`。 -/
def DegeneracyBridge (gl gu B12 B21 : ℝ) : Prop :=
  SB.degeneracyRatio gl gu * B12 = B21

/-- **Band-integral bridge.**  The right-hand per-component band-integral
contribution `eps i` (the quadrature form of
`∫ ε(ν̃) d ln ν̃`) is proportional to the left-hand Einstein absorption
coefficient `B_12` with a common positive constant `α` (`0 < α`).  This predicate is the
explicit bridge premise; it is not proved by either accepted artifact.

  **带积分桥。** 右工件每个分量的带积分贡献 `eps i`（`∫ ε(ν̃) d ln ν̃` 的求积形式）
  与左工件的 Einstein 吸收系数 `B_12` 通过共同正数 `α` 成正比。该谓词是本关系
  的显式桥前提，双方已接受工件都未证明它。 -/
def BandIntegralBridge {N : ℕ} (eps : Fin N → ℝ) (α B12 : ℝ) : Prop :=
  0 < α ∧ ∀ i, eps i = α * B12

end ChemRelation

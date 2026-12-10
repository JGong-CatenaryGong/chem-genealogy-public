/-
  Relation artifact — TH-000025 (Einstein A/B Coefficient Detailed-Balance Relation)
  versus TH-000027 (Fluorescence-Phosphorescence).

  This module fixes the symbol mapping and the bridge premises used by
  `Proofs.lean` and `Statements.lean`.  It introduces no theorem about either
  card; every claim of the relation is stated and proved in the later modules.

  Symbol mapping (符号映射), left → right, on a level scheme
  `L : FluorPhos.LevelScheme`:

  * `mappedG1 L`  := `L.kF`                        (lower "degeneracy"),
  * `mappedG2 L`  := `L.kISC * L.kP / L.t1Total`   (upper "degeneracy"),
  * `mappedB12 L` := `L.phosphorescenceYield`      (absorption coefficient),
  * `mappedB21 L` := `L.fluorescenceYield`         (stimulated-emission coefficient).

  With this mapping the left card's displayed absorption coefficient
  `(g2 / g1) * B21` computes to
  `(kISC * kP / (kP + kNR)) / kF * kF / (kF + kISC + kIC)
   = kISC * kP / ((kF + kISC + kIC) * (kP + kNR)) = Phi_P`,
  i.e. exactly the right card's phosphorescence yield, and
  `g2 / g1 = (kISC / kF) * (kP / (kP + kNR))` is exactly the right card's
  phosphorescence/fluorescence ratio.  `Proofs.lean` turns both observations
  into theorems.

  Bridge premises (桥前提), all kept explicit rather than hidden:

  * B1 `mappedQuadruple` — the mapping is a total, definitional function from
    level schemes to Einstein quadruples (`bridgeMapping`).
  * B2 `bridgeDetailedBalance` — on the image of the mapping the left card's
    detailed-balance predicate `g1 B12 = g2 B21` holds (`bridge_detailedBalance`).
  * B3 `bridgeDenominators` — the mapped denominators are nonzero, so the left
    card's quotients `(g2/g1) * B21` and `B12 / B21` are defined
    (`mappedG1_ne_zero`, `mappedB21_pos`).
  * B4 `formalCorrespondenceOnly` — the correspondence is a *formal* algebraic
    one between real numbers.  Neither card supplies a chemical derivation of
    quantum yields from Einstein coefficients (the left card explicitly leaves
    that to "additional kinetic assumptions"), and no unit conversion is
    performed: the left B coefficients carry `m^3 J^-1 s^-2` while the right
    rates carry `s^-1` and its yields are dimensionless.  This premise is a
    restriction on the interpretation of the relation, recorded as a premise
    gap in `report.json`; it is not a hypothesis of any theorem below.

  关系工件 —— TH-000025（Einstein 系数细平衡关系）与 TH-000027（荧光与磷光）。

  本模块固定符号映射与桥前提，供 `Proofs.lean` 与 `Statements.lean` 使用；本身不陈述
  任何关于两张理论卡的定理，关系的全部内容都在后续模块中陈述并证明。

  符号映射（左 → 右），作用于能级方案 `L : FluorPhos.LevelScheme`：

  * `mappedG1 L`  := `L.kF`（“下能级简并度”），
  * `mappedG2 L`  := `L.kISC * L.kP / L.t1Total`（“上能级简并度”），
  * `mappedB12 L` := `L.phosphorescenceYield`（吸收系数），
  * `mappedB21 L` := `L.fluorescenceYield`（受激发射系数）。

  在该映射下，左卡显示的吸收系数 `(g2 / g1) * B21` 计算为
  `(kISC * kP / (kP + kNR)) / kF * kF / (kF + kISC + kIC)
   = kISC * kP / ((kF + kISC + kIC) * (kP + kNR)) = Phi_P`，
  恰是右卡的磷光产率；而 `g2 / g1 = (kISC / kF) * (kP / (kP + kNR))` 恰是右卡的
  磷光/荧光产率比。`Proofs.lean` 把这两个观察变成定理。

  桥前提（全部显式保留，不隐藏）：

  * B1 `mappedQuadruple` —— 映射是从能级方案到 Einstein 四元组的总的、定义性函数
    （`bridgeMapping`）。
  * B2 `bridgeDetailedBalance` —— 在映射的像上，左卡的细平衡谓词 `g1 B12 = g2 B21` 成立
    （`bridge_detailedBalance`）。
  * B3 `bridgeDenominators` —— 映射后的分母非零，故左卡的商 `(g2/g1) * B21` 与
    `B12 / B21` 有定义（`mappedG1_ne_zero`、`mappedB21_pos`）。
  * B4 `formalCorrespondenceOnly` —— 该对应是实数之间的*形式*代数对应。两张卡片都没有
    提供由 Einstein 系数导出量子产率的化学推导（左卡明确把此事留给“额外的动力学
    假设”），也不做任何单位换算：左卡 B 系数的单位是 `m^3 J^-1 s^-2`，右卡速率单位是
    `s^-1`、产率无量纲。该前提是对关系解释范围的限制，记录在 `report.json` 的
    premise gaps 中；它不是下列任何定理的假设。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

/-! ## Symbol mapping -/

/-- Mapped lower-level degeneracy: the fluorescence rate constant `k_F`.

    映射后的下能级“简并度”：荧光速率常数 `k_F`。 -/
noncomputable def mappedG1 (L : FluorPhos.LevelScheme) : ℝ := L.kF

/-- Mapped upper-level degeneracy: `k_ISC * k_P / (k_P + k_NR)`, the
    intersystem-crossing rate weighted by the intra-T₁ phosphorescence branching
    fraction.  Its ratio to `mappedG1` is the card's phosphorescence /
    fluorescence yield ratio.

    映射后的上能级“简并度”：`k_ISC * k_P / (k_P + k_NR)`，即系间窜越速率乘 T₁ 内部
    磷光分支比。它与 `mappedG1` 之比恰是卡片的磷光/荧光产率比。 -/
noncomputable def mappedG2 (L : FluorPhos.LevelScheme) : ℝ :=
  L.kISC * L.kP / L.t1Total

/-- Mapped Einstein absorption coefficient `B12`: the phosphorescence yield.

    映射后的 Einstein 吸收系数 `B12`：磷光产率。 -/
noncomputable def mappedB12 (L : FluorPhos.LevelScheme) : ℝ :=
  L.phosphorescenceYield

/-- Mapped Einstein stimulated-emission coefficient `B21`: the fluorescence
    yield.

    映射后的 Einstein 受激发射系数 `B21`：荧光产率。 -/
noncomputable def mappedB21 (L : FluorPhos.LevelScheme) : ℝ :=
  L.fluorescenceYield

/-- The mapped Einstein quadruple `(g1, g2, B12, B21)` of a level scheme.  This
    is bridge premise B1: the mapping is total and purely definitional.

    能级方案对应的 Einstein 四元组 `(g1, g2, B12, B21)`。这是桥前提 B1：映射是
    总的、纯定义性的。 -/
noncomputable def mappedQuadruple (L : FluorPhos.LevelScheme) : ℝ × ℝ × ℝ × ℝ :=
  (mappedG1 L, mappedG2 L, mappedB12 L, mappedB21 L)

/-! ## Bridge premises as predicates -/

/-- B1: the mapping is definitional (holds by `rfl`).

    B1：映射是定义性的（由 `rfl` 成立）。 -/
theorem bridgeMapping (L : FluorPhos.LevelScheme) :
    mappedQuadruple L = (L.kF, L.kISC * L.kP / L.t1Total,
      L.phosphorescenceYield, L.fluorescenceYield) := rfl

/-- B2 (as a predicate): the left card's detailed-balance predicate holds on the
    mapped quadruple.

    B2（谓词形式）：左卡的细平衡谓词在映射后的四元组上成立。 -/
def bridgeDetailedBalance (L : FluorPhos.LevelScheme) : Prop :=
  Einstein.detailedBalance (mappedG1 L) (mappedG2 L) (mappedB12 L) (mappedB21 L)

/-- B3 (as a predicate): the mapped denominators are nonzero.

    B3（谓词形式）：映射后的分母非零。 -/
def bridgeDenominators (L : FluorPhos.LevelScheme) : Prop :=
  mappedG1 L ≠ 0 ∧ mappedB21 L ≠ 0

/-- The left card's ratio form evaluated on the mapped quadruple.

    在映射四元组上求值的左卡比值形式。 -/
def bridgeRatio (L : FluorPhos.LevelScheme) : Prop :=
  mappedB12 L / mappedB21 L = mappedG2 L / mappedG1 L

/-- The left card's displayed absorption coefficient `(g2 / g1) * B21` evaluated
    on the mapped quadruple.

    在映射四元组上求值的左卡显示吸收系数 `(g2 / g1) * B21`。 -/
def bridgeLeftCoefficient (L : FluorPhos.LevelScheme) : Prop :=
  Einstein.absorptionCoefficient (mappedG1 L) (mappedG2 L) (mappedB21 L) = mappedB12 L

/-- The right card's main result for a level scheme (its public statement
    `FluorPhos.phosphorescenceRatio_formula`).

    右卡关于某能级方案的主结论（其公开陈述 `FluorPhos.phosphorescenceRatio_formula`）。 -/
def bridgeRightFormula (L : FluorPhos.LevelScheme) : Prop :=
  L.phosphorescenceYield / L.fluorescenceYield =
    (L.kISC / L.kF) * (L.kP / (L.kP + L.kNR))

/-! ## The common scaling used by both cards -/

/-- Rescale the two S₁ rates `k_F` and `k_ISC` by a common positive factor `c`.
    This is the right-card counterpart of the left card's invariance of
    detailed balance under a common rescaling of `B12` and `B21`: both main
    results depend only on the ratio `k_ISC / k_F`, so both are invariant,
    while the individual yields are not.

    把两个 S₁ 速率 `k_F` 与 `k_ISC` 共同乘以正因子 `c`。这是左卡“细平衡在 `B12`、
    `B21` 共同缩放下不变”的右卡对应物：两个主结果都只依赖比值 `k_ISC / k_F`，
    因此都不变，而单个产率会变。 -/
noncomputable def scaledScheme (L : FluorPhos.LevelScheme) (c : ℝ)
    (hc : 0 < c) : FluorPhos.LevelScheme where
  kF := c * L.kF
  kISC := c * L.kISC
  kIC := L.kIC
  kP := L.kP
  kNR := L.kNR
  kF_nonneg := le_of_lt (mul_pos hc L.kF_pos)
  kISC_nonneg := mul_nonneg (le_of_lt hc) L.kISC_nonneg
  kIC_nonneg := L.kIC_nonneg
  kP_nonneg := L.kP_nonneg
  kNR_nonneg := L.kNR_nonneg
  kF_pos := mul_pos hc L.kF_pos
  s1Total_pos := by
    show 0 < c * L.kF + c * L.kISC + L.kIC
    have h1 : 0 < c * L.kF := mul_pos hc L.kF_pos
    have h2 : 0 ≤ c * L.kISC := mul_nonneg (le_of_lt hc) L.kISC_nonneg
    have h3 : 0 ≤ L.kIC := L.kIC_nonneg
    linarith
  t1Total_pos := L.t1Total_pos

@[simp] theorem scaledScheme_kF (L : FluorPhos.LevelScheme) (c : ℝ) (hc : 0 < c) :
    (scaledScheme L c hc).kF = c * L.kF := rfl

@[simp] theorem scaledScheme_kISC (L : FluorPhos.LevelScheme) (c : ℝ) (hc : 0 < c) :
    (scaledScheme L c hc).kISC = c * L.kISC := rfl

@[simp] theorem scaledScheme_kIC (L : FluorPhos.LevelScheme) (c : ℝ) (hc : 0 < c) :
    (scaledScheme L c hc).kIC = L.kIC := rfl

@[simp] theorem scaledScheme_kP (L : FluorPhos.LevelScheme) (c : ℝ) (hc : 0 < c) :
    (scaledScheme L c hc).kP = L.kP := rfl

@[simp] theorem scaledScheme_kNR (L : FluorPhos.LevelScheme) (c : ℝ) (hc : 0 < c) :
    (scaledScheme L c hc).kNR = L.kNR := rfl

end ChemRelation

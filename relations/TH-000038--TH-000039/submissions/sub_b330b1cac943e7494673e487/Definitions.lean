/-
ChemLean relation package — Definitions layer.

Task: job_dc09d314b69f060262e11c01 (explore_relation).
Left endpoint:  TH-000038  Stern–Volmer Quenching (version 3, namespace `SternVolmer`).
Right endpoint: TH-000039  Stokes Shift          (version 3, namespace `StokesShift`).

Candidate relation analysed here: both accepted artifacts derive a response
that is affine in one real variable `q`:

* left:  `I0/I = 1 + K_SV*q`, `K_SV = kq/k0`;
* right: the vertical gap `S1(q)-S0(q) = (lam+e00) - 2*lam*q`,
  whose slope magnitude is the Stokes shift `2*lam`.

The two `q` symbols denote different physical quantities (molar concentration
versus a dimensionless nuclear coordinate), so the comparison is made only at
the level of the shared kernel `AffineResponse` algebra.  This file records the
bridge premises, the symbol mapping, and the single definitional bridge used by
the relation.  It does not identify the physical quantities themselves.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open ChemLean.Kernel

/-! ## 1. Bridge premises -/

/-- Identifiers of the explicit bridge premises.  None of them is a theorem of
either accepted artifact alone. -/
inductive BridgePremiseId
  /-- Both responses are read as affine functions of one common real variable. -/
  | sharedAffineVariable
  /-- The left intercept `1` is matched to the right intercept `lam + e00`. -/
  | interceptAlignment
  /-- The left slope `K_SV` is matched to the right slope `-2*lam`. -/
  | slopeAlignment
  /-- The physical positivity region `0 < k0`, `0 < kq`, `0 < lam`. -/
  | physicalPositivityRegion
  /-- No unit conversion between `M^-1` (left slope) and energy (right slope). -/
  | noUnitBridge
  deriving DecidableEq, Repr

/-- A bridge premise with provenance and discharge status. -/
structure BridgePremise where
  id : BridgePremiseId
  statement_en : String
  statement_zh : String
  source : String
  status : String
  discharged_by : String
  deriving Repr

/-- The explicit bridge premises of this relation.  `status` is one of
`hypothesis` (carried as a Lean hypothesis), `definitional` (proved by
unfolding), `open` (not formalised; reported as a premise gap), or
`incompatible` (provably excluded in the physical region). -/
def bridgePremises : List BridgePremise :=
  [ { id := .sharedAffineVariable
      statement_en :=
        "The left ratio `I0/I` and the right vertical gap `S1(q)-S0(q)` are both \
         read as affine functions of one common real variable `q`.  The left `q` \
         is a molar concentration and the right `q` is a dimensionless nuclear \
         coordinate; only the real affine algebra is shared, not the physical \
         quantity."
      statement_zh :=
        "左侧比值 `I0/I` 与右侧垂直能隙 `S1(q)-S0(q)` 都被读作同一个实变量 `q` 的仿射函数。\
         左侧 `q` 是摩尔浓度，右侧 `q` 是无量纲核坐标；只共享实仿射代数，不共享物理量。"
      source := "constructed: both interfaces expose affine response functions"
      status := "hypothesis"
      discharged_by :=
        "`ChemRelation.stokesGap_eq_response` and \
         `ChemRelation.conditional_agreement`" }
  , { id := .interceptAlignment
      statement_en :=
        "The left intercept equals the right intercept: `1 = lam + e00`.  This is \
         an algebraic alignment condition, not a consequence of either card."
      statement_zh :=
        "左侧截距等于右侧截距：`1 = lam + e00`。这是代数对齐条件，不是任一卡片的推论。"
      source := "constructed: `ChemRelation.SameAffineParameters`"
      status := "hypothesis"
      discharged_by := "`ChemRelation.conditional_agreement`" }
  , { id := .slopeAlignment
      statement_en :=
        "The left slope equals the right slope: `K_SV = -2*lam`.  Under the physical \
         positivity `K_SV = kq/k0 > 0` and `-2*lam < 0`, so this premise is \
         incompatible with the physical region and only supports a conditional \
         algebraic composition."
      statement_zh :=
        "左侧斜率等于右侧斜率：`K_SV = -2*lam`。在物理正性 `K_SV = kq/k0 > 0` 与 \
         `-2*lam < 0` 下，该前提与物理区域不相容，只支撑条件代数组合。"
      source := "constructed: `ChemRelation.SameAffineParameters`"
      status := "incompatible"
      discharged_by :=
        "`ChemRelation.conditional_agreement` (conditional only); excluded in the \
         physical region by `ChemRelation.no_function_agreement_of_pos`" }
  , { id := .physicalPositivityRegion
      statement_en :=
        "The physical region uses `0 < k0`, `0 < kq` and `0 < lam`.  The left card \
         states only `k0 ≠ 0`; the positive rate constants are explicit extra \
         hypotheses of the direction results, and `0 < lam` is the right card's \
         explicit hypothesis."
      statement_zh :=
        "物理区域使用 `0 < k0`、`0 < kq` 与 `0 < lam`。左侧卡片只声明 `k0 ≠ 0`；速率常数为正\
         是方向性结果的显式额外假设，`0 < lam` 是右侧卡片的显式假设。"
      source := "left interface A3/A4; right interface A1"
      status := "hypothesis"
      discharged_by := "`ChemRelation.no_function_agreement_of_pos`" }
  , { id := .noUnitBridge
      statement_en :=
        "No conversion is supplied between the left slope unit `M^-1` and the right \
         slope unit energy.  Comparing the two numbers is a formal algebraic \
         comparison; it is not a unit-coherent chemical identity."
      statement_zh :=
        "没有提供左侧斜率单位 `M^-1` 与右侧斜率单位能量之间的换算。比较两个数值只是形式代数\
         比较，不是单位相干的化学恒等式。"
      source := "constructed: dimensional analysis of the two interfaces"
      status := "open"
      discharged_by := "not discharged (reported in `premise_gaps`)" }
  ]

/-! ## 2. Symbol mapping -/

/-- A left/right symbol pair together with its intended mapping. -/
structure SymbolPair where
  left : String
  right : String
  mapping_en : String
  mapping_zh : String
  deriving Repr

/-- Symbols that are actually compared, and the one pair that is deliberately
*not* identified (the two physical `q` meanings). -/
def symbolMapping : List SymbolPair :=
  [ { left := "`SternVolmer.sternVolmerRatio k0 kq q`"
      right := "`StokesShift.verticalGap (groundSurface lam) (excitedSurface lam e00) q`"
      mapping_en :=
        "Both are affine functions of the real variable `q`; this is the only \
         object compared by the relation."
      mapping_zh :=
        "两者都是实变量 `q` 的仿射函数；这是关系唯一比较的对象。" }
  , { left := "`SternVolmer.sternVolmerConstant k0 kq = kq/k0`"
      right := "`-2*lam` (slope of the vertical gap)"
      mapping_en :=
        "Slope correspondence.  It is positive on the left in the physical region \
         and negative on the right; the affine agreement uses the algebraic value \
         `K_SV = -2*lam`, which is incompatible with positivity."
      mapping_zh :=
        "斜率对应。物理区域中左侧为正、右侧为负；仿射一致使用代数值 `K_SV = -2*lam`，\
         与正性不相容。" }
  , { left := "`1` (Stern–Volmer intercept)"
      right := "`lam + e00` (vertical-gap intercept)"
      mapping_en :=
        "Intercept correspondence.  The conditional agreement requires \
         `1 = lam + e00`; the right card leaves `e00` otherwise free."
      mapping_zh :=
        "截距对应。条件一致要求 `1 = lam + e00`；右侧卡片其他情况下不限制 `e00`。" }
  , { left := "`SternVolmer.sternVolmerResponse k0 kq : AffineResponse`"
      right := "`ChemRelation.stokesGapResponse lam e00 : AffineResponse`"
      mapping_en :=
        "Both are instances of the shared kernel `ChemLean.Kernel.AffineResponse`; \
         this is the interface at which the conditional composition is stated."
      mapping_zh :=
        "两者都是共享 kernel `ChemLean.Kernel.AffineResponse` 的实例；条件组合在此接口上陈述。" }
  , { left := "`q` (quencher concentration, mol/L)"
      right := "`q` (dimensionless nuclear coordinate)"
      mapping_en :=
        "NOT identified physically.  The shared symbol is the source of the \
         mathematical comparison and of its main limitation; the relation records \
         the dimension mismatch as an open premise gap."
      mapping_zh :=
        "物理上不识别。共享符号既是数学比较的来源，也是其主要限制；关系把量纲不匹配登记为\
         开放的前提缺口。" }
  , { left := "`SternVolmer.sternVolmerConvention`"
      right := "`StokesShift.stokesConvention`"
      mapping_en :=
        "Both are kernel `QuantityConvention` values, but with different symbols, \
         units and reference states; they are not identified."
      mapping_zh :=
        "两者都是 kernel `QuantityConvention`，但符号、单位与参考态不同；不作识别。" }
  ]

/-! ## 3. The affine bridge -/

/-- The right-hand vertical gap written as a shared-kernel affine response. -/
def stokesGapResponse (lam e00 : ℝ) : AffineResponse where
  slope := -2 * lam
  intercept := lam + e00
  convention := StokesShift.stokesConvention

/-- **Definitional bridge.** The right vertical gap is the affine response with
slope `-2*lam` and intercept `lam+e00`.  This is proved by unfolding the
right-hand surfaces; it is not a physical identification. -/
theorem stokesGap_eq_response (lam e00 q : ℝ) :
    StokesShift.verticalGap (StokesShift.groundSurface lam)
        (StokesShift.excitedSurface lam e00) q
      = (stokesGapResponse lam e00).response q := by
  unfold StokesShift.verticalGap StokesShift.groundSurface StokesShift.excitedSurface
    stokesGapResponse AffineResponse.response
  ring

/-- The exact affine alignment condition used by the conditional composition. -/
def SameAffineParameters (k0 kq lam e00 : ℝ) : Prop :=
  SternVolmer.sternVolmerConstant k0 kq = -2 * lam ∧ 1 = lam + e00

end ChemRelation

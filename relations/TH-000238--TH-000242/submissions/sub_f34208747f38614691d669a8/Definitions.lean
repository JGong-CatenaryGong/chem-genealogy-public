/-
  Bridge definitions for the relation between TH-000238 (Preformed Dimer
  Mass-Action Population Model) and TH-000242 (Excited-State Intramolecular
  Proton Transfer Population and Isotope-Dependent Yield).

  Both accepted interfaces contain a binary population split whose two
  components add to one.  On the left, for `K > 0` and `C > 0`, the accepted
  fractions are

      m/C = 2/(1 + √(1 + 8KC)),      2d/C = 1 - m/C,

  which can be rewritten with the dimensionless effective ratio
  `r = (√(1 + 8KC) - 1)/2` as `1/(1+r)` and `r/(1+r)`.  On the right, for an
  irreversible two-state ESIPT parameter record `p`, the accepted integrated
  branch yield is `Y_T = k_PT/(k_N + k_PT)`, which can be rewritten with the
  dimensionless rate ratio `q = k_PT/k_N` as `q/(1+q)`, with normal-loss
  complement `1/(1+q)`.

  The mathematical bridges below only identify these dimensionless ratios and
  the canonical binary fractions `r/(1+r)` and `1/(1+r)`.  They do not identify
  the ground-state dimer concentrations with excited-state populations, do not
  identify the association constant `K` with a rate constant, and perform no
  unit conversion.  Such physical identifications are excluded (BP5) or left
  open (BP6, BP7).

  本文件定义 TH-000238（预形成二聚体质量作用布居模型）与 TH-000242（激发态
  分子内质子转移布居与同位素依赖产率）关系的桥。双方已接受接口都含有一个
  两部分之和为 1 的二元布居分配：左侧在 `K > 0`、`C > 0` 时，分数可写为
  `m/C = 1/(1+r)` 与 `2d/C = r/(1+r)`，其中无量纲有效比
  `r = (√(1 + 8KC) - 1)/2`；右侧对不可逆二态 ESIPT 参数记录 `p`，积分分支
  产率可写为 `Y_T = q/(1+q)`，互补量为 `1/(1+q)`，其中 `q = k_PT/k_N`。
  以下桥只识别这些无量纲比值与规范二元分数，不把基态二聚体浓度识别为激发态
  布居，不把缔合常数 `K` 识别为速率常数，也不做单位换算；这些物理识别在
  BP5 中被排除、在 BP6/BP7 中保持 open。
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace ChemRelation

noncomputable section

/-- Effective dimensionless left ratio `r = (√(1 + 8KC) - 1)/2`.
    左侧有效无量纲比 `r = (√(1 + 8KC) - 1)/2`。 -/
def effectiveLeftRatio (K C : ℝ) : ℝ :=
  (DIMEREQ.discriminantSqrt K C - 1) / 2

/-- Effective dimensionless right ratio `q = k_PT/k_N`.
    右侧有效无量纲比 `q = k_PT/k_N`。 -/
def effectiveRightRatio (p : ESIPT.Params) : ℝ :=
  p.k_PT / p.k_N

/-- Canonical binary fraction `r/(1+r)` for a positive dimensionless ratio.
    正无量纲比 `r` 的规范二元分数 `r/(1+r)`。 -/
def binaryFraction (r : ℝ) : ℝ :=
  r / (1 + r)

/-- Canonical complementary fraction `1/(1+r)`.
    规范互补分数 `1/(1+r)`。 -/
def binaryComplement (r : ℝ) : ℝ :=
  1 / (1 + r)


/-- **BP1 (left canonical binary-fraction bridge).**  For `K > 0` and `C > 0`
    the dimensionless effective ratio `r = (√(1 + 8KC) - 1)/2` rewrites the
    accepted left fractions as `2d/C = r/(1+r)` and `m/C = 1/(1+r)`.

    BP1（左侧规范二元分数桥）：在 `K > 0`、`C > 0` 时，无量纲有效比
    `r = (√(1 + 8KC) - 1)/2` 把已接受的左侧分数改写为
    `2d/C = r/(1+r)` 与 `m/C = 1/(1+r)`。 -/
def leftCanonicalBridge (K C : ℝ) : Prop :=
  DIMEREQ.dimerFraction K C = binaryFraction (effectiveLeftRatio K C) ∧
    DIMEREQ.monomerFraction K C = binaryComplement (effectiveLeftRatio K C)

/-- **BP2 (right canonical binary-fraction bridge).**  For every right
    irreversible two-state ESIPT parameter record `p`, the dimensionless rate
    ratio `q = k_PT/k_N` rewrites the accepted branch yield and its complement
    as `Y_T = q/(1+q)` and `1 - Y_T = 1/(1+q)`.

    BP2（右侧规范二元分数桥）：对任意右侧不可逆二态 ESIPT 参数记录 `p`，
    无量纲速率比 `q = k_PT/k_N` 把已接受的分支产率及其互补量改写为
    `Y_T = q/(1+q)` 与 `1 - Y_T = 1/(1+q)`。 -/
def rightCanonicalBridge (p : ESIPT.Params) : Prop :=
  ESIPT.branchYield p = binaryFraction (effectiveRightRatio p) ∧
    1 - ESIPT.branchYield p = binaryComplement (effectiveRightRatio p)

/-- **BP3 (effective-ratio match).**  The dimensionless right-hand rate ratio
    equals the left-hand effective concentration ratio.

    BP3（有效比匹配）：右侧无量纲速率比等于左侧有效浓度比。 -/
def ratioMatch (K C : ℝ) (p : ESIPT.Params) : Prop :=
  effectiveRightRatio p = effectiveLeftRatio K C

/-- **BP3 consequence (fraction identification).**  Under the ratio match the
    left dimer-unit fraction equals the right tautomer branch yield and the
    left monomer fraction equals the right normal-loss complement.

    BP3 的推论（分数识别）：在有效比匹配下，左侧二聚体单元分数等于右侧互变
    异构形分支产率，左侧单体分数等于右侧正常形损失互补量。 -/
def fractionIdentification (K C : ℝ) (p : ESIPT.Params) : Prop :=
  DIMEREQ.dimerFraction K C = ESIPT.branchYield p ∧
    DIMEREQ.monomerFraction K C = 1 - ESIPT.branchYield p

/-- Concrete right-hand parameter record matched to a left `(K, C)`:
    `k_N = 1`, `k_PT = r`, `k_T = 1`, where `r = (√(1+8KC)-1)/2 > 0`.

    与左侧 `(K, C)` 匹配的具体右侧参数记录：`k_N = 1`、`k_PT = r`、
    `k_T = 1`，其中 `r = (√(1+8KC)-1)/2 > 0`。 -/
def matchedParams (K C : ℝ) (hK : 0 < K) (hC : 0 < C) : ESIPT.Params where
  k_N := 1
  k_PT := effectiveLeftRatio K C
  k_T := 1
  hN := by norm_num
  hPT := by
    unfold effectiveLeftRatio
    have hs := DIMEREQ.one_lt_discriminantSqrt hK hC
    linarith
  hT := by norm_num

/-- Unit convention for the dimensionless effective-ratio comparison; reuses
    the kernel `QuantityConvention` record.

    无量纲有效比比较的单位约定；复用内核 `QuantityConvention` 记录。 -/
def ratioConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "r = (√(1+8KC)-1)/2 = k_PT/k_N"
  unit := "1 (dimensionless)"
  reference := "effective binary competition ratio shared by DIMEREQ fractions and ESIPT branch yield"

end

end ChemRelation

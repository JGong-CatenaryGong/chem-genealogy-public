/-
  ChemRelation — statements and non-triviality witnesses for the
  `equivalence` exploration between TH-000016 (External Calibration) and
  TH-000021 (Standard Addition).

  Primary result `ChemRelation.Result`: for any bridge premise `B`, any fixed
  unknown concentration `c`, any two distinct added amounts `x₁ ≠ x₂`, and any
  two affine models `M`, `N`:

      left's "M and N give the same response at every added amount"
      ⇔
      right's two-point decoder returns the same parameter pair for M and N.

  The bridge premise `B` is explicit and inhabited by
  `ChemRelation.canonicalBridge`; no physical hypothesis is postulated.

  Boundary/exclusion results (from `Proofs.lean`):
  * `decodePair_snd_eq_blank_iff` — the right decoded `b` equals the left
    blank only when `m = 0` or `c = 0`; this is the exact exclusion locus of
    the naive symbol identification;
  * `responseAgreement_iff_zeroResponseAgreement` — the operational form for
    nonzero sensitivities: equal responses ⇔ equal slopes and equal
    extrapolated zero-response additions.

  Concrete witnesses in `ChemRelation.Examples`:
  * `modelA`, `modelC`, `modelD` with explicit decoders `(2,7)`, `(3,7)`,
    `(2,10)` show the decoder pair distinguishes both slope and blank
    differences;
  * `modelA` and `modelB` are distinct structure values (different convention
    records) with identical response, witnessing the positive direction;
  * `modelE` is the blank-free case `x₀ = -c`;
  * `canonicalBridge` is an explicit inhabitant of the bridge premise.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

namespace ChemRelation

open ChemLean.Kernel

/-- 主关系定理（中文）：在显式桥前提 `B` 下，对任意固定未知浓度 `c`、任意两个
不同加入量 `x₁≠x₂` 与任意两个仿射模型 `M`、`N`，左端“两模型对所有加入量响应
一致”当且仅当右端两点解码器对两者返回相同参数对 `(m, m·c+b)`。这是两套校准
理论核心判据之间的精确等价；桥前提由 `canonicalBridge` 非空见证，未被无条件
公设。

Primary relation theorem: under the explicit bridge premise `B`, for any fixed
unknown concentration `c`, any two distinct added amounts `x₁≠x₂`, and any two
affine models `M`, `N`, left's "the two models agree at every added amount"
holds iff the right two-point decoder returns the same parameter pair
`(m, m·c+b)` for both. This is an exact equivalence between the core criteria
of the two calibration theories; the bridge premise has the explicit
inhabitant `canonicalBridge` and is not postulated unconditionally. -/
theorem Result (B : BridgePremise) (c x₁ x₂ : ℝ) (h : x₁ ≠ x₂)
    (M N : AffineResponse) :
    responseAgreement c M N ↔ decoderAgreement c x₁ x₂ M N :=
  responseAgreement_iff_decoderAgreement B c x₁ x₂ h M N

/-- 操作形式主定理（中文）：在两侧灵敏度均非零时，左端全加入量响应一致等价于
右端“斜率一致且零响应外推点一致”。这是 `Equivalence` 关系在外推操作判据上的
补充表述。

Operational form of the main theorem: when both sensitivities are nonzero,
left's all-additions response agreement is equivalent to right's "equal slopes
and equal zero-response extrapolation points". This is a complementary
operational statement of the `equivalence` relation. -/
theorem Result_operational (c : ℝ) (M N : AffineResponse)
    (hm : M.slope ≠ 0) (hn : N.slope ≠ 0) :
    responseAgreement c M N ↔ M.slope = N.slope ∧ zeroResponseAgreement c M N :=
  responseAgreement_iff_zeroResponseAgreement c M N hm hn

namespace Examples

/-- 见证模型 A（中文）：灵敏度 `2`、空白 `1`，kernel 默认约定记录。

Witness model A: sensitivity `2`, blank `1`, kernel default convention. -/
def modelA : AffineResponse :=
  { slope := 2, intercept := 1 }

/-- 见证模型 B（中文）：与 A 相同的灵敏度与空白，但约定符号为 `S_B`、参考态
为 `external calibration`，因此在结构层与 A 不同。

Witness model B: same sensitivity and blank as A, but convention symbol `S_B`
and reference `external calibration`, hence distinct from A as a structure
value. -/
def modelB : AffineResponse :=
  { slope := 2
    intercept := 1
    convention :=
      { symbol := "S_B"
        unit := "instrument-units"
        reference := "external calibration" } }

/-- 见证模型 C（中文）：灵敏度 `3`、空白 `1`，用于斜率差异见证。

Witness model C: sensitivity `3`, blank `1`, used for the slope-difference
witness. -/
def modelC : AffineResponse :=
  { slope := 3, intercept := 1 }

/-- 见证模型 D（中文）：灵敏度 `2`、空白 `4`，用于空白差异见证。

Witness model D: sensitivity `2`, blank `4`, used for the blank-difference
witness. -/
def modelD : AffineResponse :=
  { slope := 2, intercept := 4 }

/-- 见证模型 E（中文）：灵敏度 `2`、空白 `0`，用于无空白特例 `x₀=-c`。

Witness model E: sensitivity `2`, blank `0`, used for the blank-free special
case `x₀=-c`. -/
def modelE : AffineResponse :=
  { slope := 2, intercept := 0 }

/-- A 与 B 结构不等（中文）：约定符号不同（`S` 与 `S_B`），说明正向见证不是
同一结构值的平凡自反。

A and B are structurally distinct: their convention symbols differ (`S` versus
`S_B`), so the positive witness is not the trivial reflexivity of one structure
value. -/
theorem modelA_ne_modelB : modelA ≠ modelB := by
  intro h
  have hsym := congrArg (fun M : AffineResponse => M.convention.symbol) h
  have h' : ("S" : String) = "S_B" := hsym
  exact absurd h' (by decide)

/-- 正向见证（中文）：在 `c=3, x₁=0, x₂=2` 处，结构上不同的 A 与 B 仍对所有
加入量响应一致，且两点解码参数对一致——主等价的正向非空洞实例。

Positive witness: at `c=3, x₁=0, x₂=2`, the structurally distinct A and B still
agree at every added amount and their two-point decoded parameter pairs agree
— a non-vacuous instance of the forward direction of the main equivalence. -/
theorem witness_agree :
    responseAgreement 3 modelA modelB ∧ decoderAgreement 3 0 2 modelA modelB := by
  have hresp : responseAgreement 3 modelA modelB := by
    intro x
    simp [modelA, modelB, ExternalCalibration.responseUnderAddition,
      ExternalCalibration.totalConcentration, AffineResponse.response]
  exact ⟨hresp,
    (responseAgreement_iff_decoderAgreement canonicalBridge 3 0 2 (by norm_num)
      modelA modelB).mp hresp⟩

/-- 斜率差异见证（中文）：A 与 C 的灵敏度不同（`2` 与 `3`），因此既无全加入量
响应一致，也无解码参数对一致——主等价的反向排除实例。

Slope-difference witness: A and C have different sensitivities (`2` versus
`3`), so neither all-additions response agreement nor decoded-pair agreement
holds — a non-vacuity witness for the backward exclusion. -/
theorem witness_slope_differ :
    ¬ responseAgreement 3 modelA modelC ∧
      ¬ decoderAgreement 3 0 2 modelA modelC := by
  have hiff := responseAgreement_iff_decoderAgreement canonicalBridge 3 0 2
    (by norm_num) modelA modelC
  have hno : ¬ responseAgreement 3 modelA modelC := by
    intro hresp
    have hp := ExternalCalibration.parameters_eq_of_response_agreement 3 modelA modelC hresp
    have hs : (2 : ℝ) = 3 := hp.1
    norm_num at hs
  exact ⟨hno, fun hdec => hno (hiff.mpr hdec)⟩

/-- 空白差异见证（中文）：A 与 D 的空白不同（`1` 与 `4`），因此响应与解码参数
对都不一致；显式解码值分别为 `(2,7)` 与 `(2,10)`。

Blank-difference witness: A and D have different blanks (`1` versus `4`), so
neither the responses nor the decoded pairs agree; the explicit decoded values
are `(2,7)` and `(2,10)`. -/
theorem witness_blank_differ :
    ¬ responseAgreement 3 modelA modelD ∧
      ¬ decoderAgreement 3 0 2 modelA modelD := by
  have hiff := responseAgreement_iff_decoderAgreement canonicalBridge 3 0 2
    (by norm_num) modelA modelD
  have hno : ¬ responseAgreement 3 modelA modelD := by
    intro hresp
    have hp := ExternalCalibration.parameters_eq_of_response_agreement 3 modelA modelD hresp
    have hb : (1 : ℝ) = 4 := hp.2
    norm_num at hb
  exact ⟨hno, fun hdec => hno (hiff.mpr hdec)⟩

/-- A 的显式解码参数（中文）：`c=3, x₁=0, x₂=2` 时两点解码得到
`(2, 7) = (m, m·c+b)`。

Explicit decoded parameters of A: at `c=3, x₁=0, x₂=2` the two-point decoder
returns `(2, 7) = (m, m·c+b)`. -/
theorem witness_decoded_A :
    decodePair modelA 3 0 2 = (2, 7) := by
  rw [decodePair_eq canonicalBridge modelA 3 0 2 (by norm_num)]
  norm_num [modelA]

/-- D 的显式解码参数（中文）：`c=3, x₁=0, x₂=2` 时得到 `(2, 10)`；第二分量
`10 = 2·3+4` 与 A 的 `7 = 2·3+1` 不同，定量见证空白差异被解码器捕获。

Explicit decoded parameters of D: at `c=3, x₁=0, x₂=2` the decoder returns
`(2, 10)`; the second component `10 = 2·3+4` differs from A's `7 = 2·3+1`,
quantitatively witnessing that the decoder captures the blank difference. -/
theorem witness_decoded_D :
    decodePair modelD 3 0 2 = (2, 10) := by
  rw [decodePair_eq canonicalBridge modelD 3 0 2 (by norm_num)]
  norm_num [modelD]

/-- A 的解码第二分量不等于其空白（中文）：`(2,7)` 的第二分量 `7` 是零加入
响应 `2·3+1`，而空白是 `1`；这落实右卡 `b=y₁-mx₁` 与左卡空白 `b` 的
定义缺口的排除点。

A's decoded second component is not its blank: the second component `7` of
`(2,7)` is the zero-addition response `2·3+1`, while the blank is `1`. This
instantiates the exclusion locus of the definitional gap between the right
card's `b=y₁-mx₁` and the left card's blank `b`. -/
theorem witness_decoded_ne_blank :
    (decodePair modelA 3 0 2).2 ≠ modelA.intercept := by
  rw [witness_decoded_A]
  norm_num [modelA]

/-- 零响应外推见证（中文）：A 在 `c=3` 处的零响应外推点为
`-(2·3+1)/2 = -7/2`。

Zero-response extrapolation witness: A at `c=3` extrapolates to zero response
at `-(2·3+1)/2 = -7/2`. -/
theorem witness_zero_response :
    zeroResponsePoint modelA 3 = -(7 / 2 : ℝ) := by
  rw [zeroResponsePoint_eq modelA (by norm_num [modelA]) 3]
  norm_num [modelA]

/-- 无空白特例见证（中文）：E 的空白为零，故 `c=3` 处零响应外推点等于
`-3 = -c`，与右端定理 `blank_zero_zero_response_addition` 一致。

Blank-free special-case witness: E has zero blank, so at `c=3` the
zero-response extrapolation point equals `-3 = -c`, in agreement with the
right-endpoint theorem `blank_zero_zero_response_addition`. -/
theorem witness_blank_free :
    zeroResponsePoint modelE 3 = -3 := by
  rw [zeroResponsePoint_eq_neg_c_of_blank_zero modelE (by norm_num [modelE]) 3 rfl]

end Examples

end ChemRelation

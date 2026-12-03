/-
  ChemRelation — proofs for the `equivalence` exploration between TH-000016
  (External Calibration, `ExternalCalibration`) and TH-000021 (Standard
  Addition, `StandardAddition`).

  Content:
  * `decodePair_eq` — under the bridge premise, the right two-point decoder
    applied to the left response recovers exactly the pair
    `(M.slope, M.slope * c + M.intercept)`; the second component is the
    zero-addition response, not the blank alone;
  * `responseAgreement_iff_decoderAgreement` — the main equivalence: left's
    "the two responses agree at every added amount" is equivalent to right's
    "the two-point decoded parameter pairs agree", for any two distinct
    added amounts;
  * `decodePair_snd_eq_blank_iff` — compatibility boundary: the right card's
    decoded `b` equals the left blank exactly when `m = 0` or `c = 0`, so the
    naive identification `decoded b = blank` is excluded off that locus;
  * `zeroResponsePoint_eq` — the right zero-response extrapolation point in
    closed form `-c - b/m` for `m ≠ 0`;
  * `responseAgreement_iff_zeroResponseAgreement` — operational form: for
    nonzero sensitivities, left's all-additions agreement is equivalent to
    equal slopes together with equal extrapolated zero-response additions;
  * `zeroResponsePoint_eq_neg_c_of_blank_zero` — the blank-free special case
    `x₀ = -c`, quoting the right-endpoint theorem
    `StandardAddition.blank_zero_zero_response_addition`.

  The bridge premise is always an explicit argument; nothing is postulated
  unconditionally. Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0),
  kernel-1.0.0.
-/
import Definitions

namespace ChemRelation

open ChemLean.Kernel

/-- 解码参数对（中文）：在桥前提下，右端两点解码器作用于左端响应，返回
`(M.slope, M.slope*c + M.intercept)`。第一分量是灵敏度；第二分量是零加入
响应，而不是空白本身（见 `decodePair_snd_eq_blank_iff`）。

Decoded parameter pair: under the bridge premise, the right two-point decoder
applied to the left response returns `(M.slope, M.slope*c + M.intercept)`.
The first component is the sensitivity; the second is the zero-addition
response, not the blank itself (see `decodePair_snd_eq_blank_iff`). -/
theorem decodePair_eq (B : BridgePremise) (M : AffineResponse) (c x₁ x₂ : ℝ)
    (h : x₁ ≠ x₂) :
    decodePair M c x₁ x₂ = (M.slope, M.slope * c + M.intercept) := by
  unfold decodePair
  rw [B.decoderSlope_eq M c x₁ x₂ h]
  have hi := B.decoderIntercept_eq M c x₁ x₂ h
  rw [B.decoderSlope_eq M c x₁ x₂ h] at hi
  exact congrArg (fun t => (M.slope, t)) hi

/-- 主等价（中文）：在桥前提下，对任意固定未知浓度 `c` 与任意两个不同加入量
`x₁≠x₂`，左端的“两模型对所有加入量响应一致”当且仅当右端两点解码器给出的
参数对一致。正向使用左端主定理的可识别性（灵敏度与空白相等），再代入右端
解码器；反向使用右端解码器恢复 `(m, m·c+b)`，从中分离出 `m` 与 `b`，再调用
左端“参数相等则响应一致”方向。

Main equivalence: under the bridge premise, for any fixed unknown
concentration `c` and any two distinct added amounts `x₁≠x₂`, the left
predicate "the two models agree at every added amount" holds iff the right
two-point decoder returns the same parameter pair. The forward direction uses
the left identifiability theorem (equal sensitivities and blanks) and then the
right decoder; the backward direction uses the right decoder's recovery of
`(m, m·c+b)` to separate `m` and `b`, then invokes the left "equal parameters
imply agreement" direction. -/
theorem responseAgreement_iff_decoderAgreement (B : BridgePremise) (c x₁ x₂ : ℝ)
    (h : x₁ ≠ x₂) (M N : AffineResponse) :
    responseAgreement c M N ↔ decoderAgreement c x₁ x₂ M N := by
  constructor
  · intro hresp
    have hparams :=
      ExternalCalibration.parameters_eq_of_response_agreement c M N hresp
    have hM := decodePair_eq B M c x₁ x₂ h
    have hN := decodePair_eq B N c x₁ x₂ h
    unfold decoderAgreement
    rw [hM, hN, hparams.1, hparams.2]
  · intro hdec
    unfold decoderAgreement at hdec
    have hM := decodePair_eq B M c x₁ x₂ h
    have hN := decodePair_eq B N c x₁ x₂ h
    have hslope : M.slope = N.slope := by
      have hp := congrArg Prod.fst hdec
      rw [hM, hN] at hp
      simpa using hp
    have hsum : M.slope * c + M.intercept = N.slope * c + N.intercept := by
      have hp := congrArg Prod.snd hdec
      rw [hM, hN] at hp
      simpa using hp
    have hintercept : M.intercept = N.intercept := by
      rw [hslope] at hsum
      linarith
    exact ExternalCalibration.response_agreement_of_parameters_eq c M N
      ⟨hslope, hintercept⟩

/-- 相容性边界（中文）：在桥前提下，右端解码参数对的第二分量等于左端空白
`M.intercept`，当且仅当 `M.slope = 0` 或 `c = 0`。因此把右卡符号 `b=y₁-mx₁`
直接等同于左卡空白 `b` 只在排除点轨迹上成立；一般情形第二分量是零加入响应
`m·c+b`。

Compatibility boundary: under the bridge premise, the second component of the
right decoded pair equals the left blank `M.intercept` iff `M.slope = 0` or
`c = 0`. Hence identifying the right card's symbol `b=y₁-mx₁` directly with the
left blank `b` is valid only on the excluded locus; in general the second
component is the zero-addition response `m·c+b`. -/
theorem decodePair_snd_eq_blank_iff (B : BridgePremise) (M : AffineResponse)
    (c x₁ x₂ : ℝ) (h : x₁ ≠ x₂) :
    (decodePair M c x₁ x₂).2 = M.intercept ↔ M.slope = 0 ∨ c = 0 := by
  rw [decodePair_eq B M c x₁ x₂ h]
  constructor
  · intro hEq
    have hmul : M.slope * c = 0 := by linarith
    exact mul_eq_zero.mp hmul
  · rintro (hm | hc)
    · simp [hm]
    · simp [hc]

/-- 零响应外推点闭式（中文）：当 `M.slope ≠ 0` 时，
`x₀ = -(m·c+b)/m = -c - b/m`。

Closed form of the zero-response extrapolation point: for `M.slope ≠ 0`,
`x₀ = -(m·c+b)/m = -c - b/m`. -/
theorem zeroResponsePoint_eq (M : AffineResponse) (hm : M.slope ≠ 0) (c : ℝ) :
    zeroResponsePoint M c = -c - M.intercept / M.slope := by
  unfold zeroResponsePoint StandardAddition.zeroResponseAddition
  field_simp [hm]
  ring

/-- 操作等价（中文）：在两侧灵敏度均非零时，左端的“全加入量响应一致”当且仅当
两模型的灵敏度相等且右端零响应外推点相同。这把左端可识别性表述为右端的
外推操作判据。

Operational equivalence: when both sensitivities are nonzero, left's
all-additions response agreement holds iff the sensitivities agree and the right
zero-response extrapolation points agree. This expresses the left
identifiability statement as the right extrapolation criterion. -/
theorem responseAgreement_iff_zeroResponseAgreement (c : ℝ) (M N : AffineResponse)
    (hm : M.slope ≠ 0) (hn : N.slope ≠ 0) :
    responseAgreement c M N ↔ M.slope = N.slope ∧ zeroResponseAgreement c M N := by
  constructor
  · intro hresp
    have hparams :=
      ExternalCalibration.parameters_eq_of_response_agreement c M N hresp
    refine ⟨hparams.1, ?_⟩
    unfold zeroResponseAgreement zeroResponsePoint
    rw [hparams.1, hparams.2]
  · rintro ⟨hs, hz⟩
    have hz' : zeroResponsePoint M c = zeroResponsePoint N c := hz
    rw [zeroResponsePoint_eq M hm c, zeroResponsePoint_eq N hn c] at hz'
    have hdiv : M.intercept / M.slope = N.intercept / N.slope := by linarith
    have hdiv' : M.intercept / M.slope = N.intercept / M.slope := by
      rw [← hs] at hdiv
      exact hdiv
    have hb : M.intercept = N.intercept := by
      field_simp [hm] at hdiv'
      linarith
    exact ExternalCalibration.response_agreement_of_parameters_eq c M N ⟨hs, hb⟩

/-- 无空白特例（中文）：当空白 `b=0` 且 `m≠0` 时，右端零响应外推点为
`x₀ = -c`。这里直接引用右端已接受定理
`StandardAddition.blank_zero_zero_response_addition`。

Blank-free special case: when the blank `b=0` and `m≠0`, the right
zero-response extrapolation point is `x₀ = -c`. This directly quotes the
accepted right-endpoint theorem
`StandardAddition.blank_zero_zero_response_addition`. -/
theorem zeroResponsePoint_eq_neg_c_of_blank_zero (M : AffineResponse)
    (hm : M.slope ≠ 0) (c : ℝ) (hb : M.intercept = 0) :
    zeroResponsePoint M c = -c := by
  unfold zeroResponsePoint
  exact StandardAddition.blank_zero_zero_response_addition M hm c hb

end ChemRelation

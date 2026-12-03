/-
  ChemRelation — statements of the distinguishability exploration between
  TH-000015 Competitive Inhibition (namespace `COMP`) and
  TH-000019 Noncompetitive Inhibition (namespace `NCOMP`).

  Main result / 主结果
  -------------------
  `ResultStatement` bundles:

  1. `shared_parent_left`, `shared_parent_right`, `mixed_parent_agreement`:
     both card laws are one-parameter slices of the same mixed-inhibition
     parent `V·S/(α·K + β·S)`; the competitive law is the `β = 1` slice and
     the noncompetitive law is the diagonal `α = β` slice.

  2. `distinguishability_iff`: at matched `V`, `K` and substrate domain
     `S ≥ 0`, the two rate functions are identical **iff** both inhibition
     factors equal `1`.  This is the exact verdict: the theories are
     observationally distinguishable at the steady-state rate interface,
     and their only coincidence is the uninhibited boundary.

  3. `two_point_separation`: measurements at `S = K` and `S = 2K` already
     separate every parameter pair except the uninhibited one.

  4. `uninhibited_coincidence`: at `α = 1` both laws reduce to the common
     Michaelis–Menten law `V·S/(K+S)`.

  5. `matched_apparent_parameter_scaling`: at a matched inhibition factor
     `αL = αR = α`, the competitive apparent pair `(V, αK)` equals `α` times
     the noncompetitive apparent pair `(V/α, K)` componentwise.  This is the
     precise algebraic relation between the two cards' apparent-parameter
     statements.

  6. `family_reparametrization_left` / `family_reparametrization_right`:
     each card law can be written as the other family's `α = 1` member after
     rescaling `V` or `K`.  This is a parameter-space coincidence of the two
     rate-law families, not a same-parameter equivalence; the same-parameter
     verdict is given by `distinguishability_iff`.

  The concrete witnesses in `Examples` are nonempty: `demoBridge` is a
  positive parameter bridge, `demoBridge_leftRate`/`demoBridge_rightRate`
  evaluate the two predictions at `S = 1`, and `demo_uninhibited` evaluates
  the common uninhibited value.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Proofs

set_option linter.unusedVariables false

namespace ChemRelation

/-- 主结果陈述（中文）：两条卡片级速率律是同一混合抑制母律的不同切片；
在匹配的 `V`、`K` 与物理定义域 `S ≥ 0` 上，两侧速率函数恒等当且仅当两个
抑制因子都为 `1`；`S = K` 与 `S = 2K` 两点测量即可区分除未抑制点外的所有
参数；在 `α = 1` 处两者都退化为同一 Michaelis–Menten 速率；匹配因子下
两侧表观参数逐分量相差因子 `α`；两族速率律在参数空间经 `α = 1` 重写后
互相包含，但这不是同参数等价。

Primary result statement: the two card-level rate laws are different slices
of one mixed-inhibition parent law.  On matched `V`, `K` and the physical
domain `S ≥ 0`, the rate functions are identical iff both inhibition factors
equal `1`; two measurements at `S = K` and `S = 2K` distinguish every
parameter pair except the uninhibited point; at `α = 1` both reduce to the
same Michaelis–Menten rate; at a matched factor the apparent parameters
differ componentwise by `α`; and the two rate-law families are mutually
contained under an `α = 1` reparametrization, which is a parameter-space
coincidence and not a same-parameter equivalence. -/
structure ResultStatement : Prop where
  /-- 左端竞争性速率是混合抑制母律在 `β = 1` 的切片。
  The left competitive rate is the `β = 1` slice of the mixed parent. -/
  shared_parent_left : ∀ (V K S α : ℝ),
      COMP.competitiveRate V K S α = COMP.mixedRate V K S α 1
  /-- 右端非竞争性速率是混合抑制母律在对角线 `α = β` 的切片。
  The right noncompetitive rate is the diagonal `α = β` slice of the mixed parent. -/
  shared_parent_right : ∀ {V K S α : ℝ}, 0 < α → 0 < K → 0 < S →
      NCOMP.noncompetitiveRate V K S α = NCOMP.mixedRate V K S α α
  /-- 两侧混合抑制母律是同一公式。
  The two mixed-inhibition parent laws are the same formula. -/
  mixed_parent_agreement : ∀ (V K S α β : ℝ),
      COMP.mixedRate V K S α β = NCOMP.mixedRate V K S α β
  /-- 精确可区分性判据：速率函数在 `S ≥ 0` 上恒等当且仅当两个因子都为 `1`。
  Exact distinguishability criterion: agreement on `S ≥ 0` iff both factors are `1`. -/
  distinguishability_iff : ∀ (B : RateLawBridge),
      (∀ S : ℝ, 0 ≤ S →
        RateLawBridge.leftRate B S = RateLawBridge.rightRate B S) ↔
          (B.αL = 1 ∧ B.αR = 1)
  /-- 两点判据：`S = K` 与 `S = 2K` 两处相等当且仅当两个因子都为 `1`。
  Two-point criterion: equality at `S = K` and `S = 2K` iff both factors are `1`. -/
  two_point_separation : ∀ (B : RateLawBridge),
      (RateLawBridge.leftRate B B.K = RateLawBridge.rightRate B B.K ∧
        RateLawBridge.leftRate B (2 * B.K) =
          RateLawBridge.rightRate B (2 * B.K)) ↔
            (B.αL = 1 ∧ B.αR = 1)
  /-- 未抑制重合：`α = 1` 时两侧都等于共同的 Michaelis–Menten 速率。
  Uninhibited coincidence: at `α = 1` both equal the common Michaelis–Menten rate. -/
  uninhibited_coincidence : ∀ (V K S : ℝ),
      COMP.competitiveRate V K S 1 = NCOMP.noncompetitiveRate V K S 1 ∧
        COMP.competitiveRate V K S 1 = COMP.mmRate V K S
  /-- 匹配因子下两侧表观参数逐分量相差因子 `α`。
  At a matched factor the apparent parameters differ componentwise by `α`. -/
  matched_apparent_parameter_scaling : ∀ (B : RateLawBridge), B.αL = B.αR →
      COMP.apparentVmax B.V 1 = B.αR * NCOMP.apparentVmax B.V B.αR ∧
        COMP.apparentKm B.K B.αL 1 =
          B.αR * NCOMP.apparentKm B.K B.αR B.αR
  /-- 族层面重写（非竞争 → 竞争 `α = 1`，`V ↦ V/α`）。
  Family reparametrization (noncompetitive -> competitive `α = 1`, `V ↦ V/α`). -/
  family_reparametrization_left : ∀ (V K S α : ℝ),
      NCOMP.noncompetitiveRate V K S α =
        COMP.competitiveRate (V / α) K S 1
  /-- 族层面重写（竞争 → 非竞争 `α = 1`，`K ↦ αK`）。
  Family reparametrization (competitive -> noncompetitive `α = 1`, `K ↦ αK`). -/
  family_reparametrization_right : ∀ (V K S α : ℝ),
      COMP.competitiveRate V K S α =
        NCOMP.noncompetitiveRate V (α * K) S 1

/-- 主结果（中文）：`ResultStatement` 成立。关系类型为可区分性，不是等价：
两族速率律只在未抑制点 `αL = αR = 1` 重合；其余参数下稳态速率测量可以区分
两种理论。

Primary result: `ResultStatement` holds.  The relation is distinguishability,
not equivalence: the two rate-law families coincide only at the uninhibited
point `αL = αR = 1`; at every other parameter steady-state rate measurements
distinguish the theories. -/
theorem Result : ResultStatement where
  shared_parent_left := fun V K S α => competitive_slice V K S α
  shared_parent_right := fun {V K S α} hα hK hS =>
    noncompetitive_slice hα hK hS
  mixed_parent_agreement := fun V K S α β => mixedRate_agreement V K S α β
  distinguishability_iff := fun B => agreement_iff B
  two_point_separation := fun B => two_point_iff B
  uninhibited_coincidence := fun V K S =>
    ⟨uninhibited_left_eq_right V K S, uninhibited_left_eq_mm V K S⟩
  matched_apparent_parameter_scaling := fun B hmatch =>
    apparent_parameters_scale B hmatch
  family_reparametrization_left := fun V K S α =>
    noncompetitive_eq_competitive_one V K S α
  family_reparametrization_right := fun V K S α =>
    competitive_eq_noncompetitive_one V K S α

/-! ## Named corollaries -/

/-- 未抑制共同速率（中文）：`α = 1` 时两条卡片级速率律都等于
`V·S/(K+S)`。

Common uninhibited rate: at `α = 1` both card-level rate laws equal
`V·S/(K+S)`. -/
theorem uninhibited_common_rate (V K S : ℝ) :
    COMP.competitiveRate V K S 1 = COMP.mmRate V K S ∧
      NCOMP.noncompetitiveRate V K S 1 = COMP.mmRate V K S :=
  ⟨uninhibited_left_eq_mm V K S, uninhibited_right_eq_mm V K S⟩

/-- 可区分性（中文）：只要两个抑制因子不同时为 `1`，就存在 `S ≥ 0`
把两侧速率分开。

Distinguishability: unless both inhibition factors equal one, some `S ≥ 0`
separates the two rates. -/
theorem distinguishability (B : RateLawBridge)
    (h : ¬ (B.αL = 1 ∧ B.αR = 1)) :
    ∃ S : ℝ, 0 ≤ S ∧ B.leftRate S ≠ B.rightRate S :=
  distinguishable_of_not_uninhibited B h

/-- 匹配因子判据（中文）：若两侧抑制因子相等，则速率函数恒等当且仅当该
公共因子为 `1`。

Matched-factor criterion: if the two inhibition factors are equal, the rate
functions are identical iff the common factor is `1`. -/
theorem matched_rate_equivalence (B : RateLawBridge) (hmatch : B.αL = B.αR) :
    (∀ S : ℝ, 0 ≤ S → B.leftRate S = B.rightRate S) ↔ B.αL = 1 :=
  matched_agreement_iff B hmatch

namespace Examples

/-- 具体正参数桥（中文）：`V = 1`、`K = 1`、`αL = 2`、`αR = 1`。

Concrete positive parameter bridge: `V = 1`, `K = 1`, `αL = 2`, `αR = 1`. -/
def demoBridge : RateLawBridge where
  V := 1
  K := 1
  αL := 2
  αR := 1
  V_pos := by norm_num
  K_pos := by norm_num
  αL_pos := by norm_num
  αR_pos := by norm_num

/-- 具体桥的非空性（中文）：存在一个 `RateLawBridge` 实例。

Nonemptiness of the bridge: there is a term of `RateLawBridge`. -/
theorem demoBridge_nonempty : Nonempty RateLawBridge :=
  ⟨demoBridge⟩

/-- 在 `S = 1` 处左侧竞争性速率为 `1/3`（中文）。

At `S = 1` the left competitive rate is `1/3`. -/
theorem demoBridge_leftRate : demoBridge.leftRate 1 = 1 / 3 := by
  norm_num [RateLawBridge.leftRate, COMP.competitiveRate, demoBridge]

/-- 在 `S = 1` 处右侧非竞争性速率为 `1/2`（中文）。

At `S = 1` the right noncompetitive rate is `1/2`. -/
theorem demoBridge_rightRate : demoBridge.rightRate 1 = 1 / 2 := by
  norm_num [RateLawBridge.rightRate, NCOMP.noncompetitiveRate, demoBridge]

/-- 具体可区分见证（中文）：同一组 `(V,K,S) = (1,1,1)` 下，
竞争性预言 `1/3` 与非竞争性预言 `1/2` 不同。

Concrete distinguishability witness: at the same `(V,K,S) = (1,1,1)`, the
competitive prediction `1/3` differs from the noncompetitive prediction
`1/2`. -/
theorem demo_distinguishable : demoBridge.leftRate 1 ≠ demoBridge.rightRate 1 := by
  rw [demoBridge_leftRate, demoBridge_rightRate]
  norm_num

/-- 未抑制重合的具体见证（中文）：`V = K = S = 1`、`α = 1` 时，
两侧速率都等于 `1/2`。

Concrete uninhibited-coincidence witness: at `V = K = S = 1` and `α = 1`,
both rates equal `1/2`. -/
theorem demo_uninhibited :
    COMP.competitiveRate 1 1 1 1 = 1 / 2 ∧
      NCOMP.noncompetitiveRate 1 1 1 1 = 1 / 2 := by
  constructor <;>
    norm_num [COMP.competitiveRate, NCOMP.noncompetitiveRate]

/-- 匹配 `α = 2` 的具体可区分见证（中文）：`V = K = S = 1` 时，
竞争性速率为 `1/3`、非竞争性速率为 `1/4`。

Concrete matched-`α = 2` distinguishability witness: at `V = K = S = 1`,
the competitive rate is `1/3` and the noncompetitive rate is `1/4`. -/
theorem demo_matched_distinguishable :
    COMP.competitiveRate 1 1 1 2 = 1 / 3 ∧
      NCOMP.noncompetitiveRate 1 1 1 2 = 1 / 4 := by
  constructor <;>
    norm_num [COMP.competitiveRate, NCOMP.noncompetitiveRate]

/-- 表观参数缩放的具体见证（中文）：`V = 2`、`K = 3`、`α = 4` 时，
竞争性表观对为 `(2, 12)`，非竞争性表观对为 `(1/2, 3)`，逐分量为 `4` 倍。

Concrete apparent-parameter scaling witness: at `V = 2`, `K = 3`, `α = 4`,
the competitive apparent pair is `(2, 12)`, the noncompetitive apparent pair
is `(1/2, 3)`, and the former is `4` times the latter componentwise. -/
theorem demo_apparent_parameters :
    COMP.apparentVmax 2 1 = 4 * NCOMP.apparentVmax 2 4 ∧
      COMP.apparentKm 3 4 1 = 4 * NCOMP.apparentKm 3 4 4 := by
  constructor <;>
    norm_num [COMP.apparentVmax, NCOMP.apparentVmax,
      COMP.apparentKm, NCOMP.apparentKm]

/-- 族层面重写的具体见证（中文）：`V = 2`、`K = 3`、`S = 6`、`α = 4` 时，
非竞争性速率等于 `V ↦ V/4`、`α = 1` 的竞争性速率（两者都是 `1/3`）。

Concrete family-reparametrization witness: at `V = 2`, `K = 3`, `S = 6`,
`α = 4`, the noncompetitive rate equals the `V ↦ V/4`, `α = 1` competitive
rate (both `1/3`). -/
theorem demo_reparametrization :
    NCOMP.noncompetitiveRate 2 3 6 4 = COMP.competitiveRate (2 / 4) 3 6 1 := by
  norm_num [NCOMP.noncompetitiveRate, COMP.competitiveRate]

/-- 主结果的具体实例（中文）：在 `demoBridge` 上，两侧速率在 `S = 1` 处
不同且左值为 `1/3`；这排除了空前提上的假证明。

Concrete instance of the main result: on `demoBridge` the two rates differ at
`S = 1` and the left value is `1/3`; this rules out a vacuous proof. -/
theorem demo_Result :
    demoBridge.leftRate 1 ≠ demoBridge.rightRate 1 ∧
      demoBridge.leftRate 1 = 1 / 3 :=
  ⟨demo_distinguishable, demoBridge_leftRate⟩

end Examples

end ChemRelation

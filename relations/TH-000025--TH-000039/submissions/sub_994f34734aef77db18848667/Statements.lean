/-
  ChemRelation — 关系工件 / relation artifact
  TH-000025 (Einstein 系数细平衡关系) × TH-000039 (Stokes 位移)

  Statements.lean — 主声明与全部关系结论 /
                    the main declaration and every relation result

  【中文】结论分三层：
  * `SchemaStatement`：两卡共用的代数模式——同一读数逐点加上同一个公共偏移后，
    两点差分不变；仿射读数的两点差分等于"斜率 × 构型差"，与截距无关。
  * `InstancesStatement`：左卡主定理（细平衡）在对数坐标下正是该模式，右卡主定理
    （Stokes 位移 = 2λ）在能量坐标下正是该模式；两侧各自的原始主定理同时原样
    保留（端点引用），并给出两个"规范不变性"。
  * `DistinguishingStatement`：两卡的补偿群不同（左卡乘性标度、右卡加性零点），
    因此两个实例不可互换——这是本关系被判为"数学巧合"而不是等价/蕴含的可检验理由。

  [English] The results come in three layers:
  * `SchemaStatement`: the algebraic pattern shared by the two cards — adding one
    common pointwise offset to a reading leaves its two-point difference
    unchanged, and the two-point difference of an affine reading is
    `slope × configuration gap`, independent of the intercept.
  * `InstancesStatement`: the left card's main theorem (detailed balance) is
    exactly this pattern in log coordinates, and the right card's main theorem
    (Stokes shift `= 2λ`) is exactly this pattern in energy coordinates; both
    cards' original main theorems are kept verbatim (endpoint references),
    together with the two gauge-invariance statements.
  * `DistinguishingStatement`: the two cards' compensation groups differ
    (multiplicative scale on the left, additive zero on the right), so the two
    instances cannot be interchanged — the checkable reason the relation is a
    mathematical coincidence rather than an equivalence or an implication.
-/
import Definitions

namespace ChemRelation

open ChemLean.Kernel

noncomputable section

/-! ## 1. 共享模式 / the shared schema -/

/-- 【中文】**共享模式（主引理）**：给同一读数在每个构型上加上同一个公共偏移 `c`，
两点差分不变。左卡的"两个 B 系数同乘一个正因子"在对数坐标下正是这个形状
（`log (c*x) = log x + log c`，见 `logRatio_scale`）；右卡的"两条势能面同加一个
常数"也是这个形状（见 `gapFun_eq_affine` 与 `stokesShift_eq_schema`）。

[English] **The shared schema (master lemma)**: adding one common offset `c` to a
reading at every configuration leaves the two-point difference unchanged.  The
left card's "multiply both B coefficients by one positive factor" has exactly
this shape in log coordinates (`log (c*x) = log x + log c`, see `logRatio_scale`);
the right card's "add one constant to the upper surface" has the same shape (see
`gapFun_eq_affine` and `stokesShift_eq_schema`). -/
theorem twoPointDiff_offset (g : ℝ → ℝ) (c qA qE : ℝ) :
    twoPointDiff (fun q => g q + c) qA qE = twoPointDiff g qA qE := by
  unfold twoPointDiff
  ring

/-- 【中文】**共享模式的仿射特例**：仿射读数的两点差分等于 `斜率 × 构型差`，截距
（含右卡的 `e₀₀`）整块消去。该引理由 `twoPointDiff_offset` 推出，不是另一条独立
假设。

[English] **Affine special case of the schema**: the two-point difference of an
affine reading equals `slope × configuration gap`, with the intercept (which
carries the right card's `e₀₀`) cancelled as a whole.  This lemma is derived from
`twoPointDiff_offset`; it is not an independent assumption. -/
theorem twoPointDiff_affine (slope intercept qA qE : ℝ) :
    twoPointDiff (affineReading slope intercept) qA qE = slope * (qA - qE) := by
  have h := twoPointDiff_offset (fun q : ℝ => slope * q) intercept qA qE
  unfold affineReading
  rw [h]
  unfold twoPointDiff
  ring

/-- 【中文】对数比值就是 `Real.log` 的两点差分：`logRatio B12 B21 =
twoPointDiff Real.log B12 B21`。这把左卡的乘性补偿搬进与右卡相同的坐标系。

[English] The logarithmic ratio is literally the two-point difference of
`Real.log`: `logRatio B12 B21 = twoPointDiff Real.log B12 B21`.  This moves the
left card's multiplicative compensation into the same coordinate system as the
right card's additive one. -/
theorem logRatio_eq_twoPointDiff (B12 B21 : ℝ) :
    logRatio B12 B21 = twoPointDiff Real.log B12 B21 := rfl

/-- 【中文】`log (c*x) = log x + log c`（`c > 0`、`x > 0`）：乘性标度在对数坐标下
就是逐点加性偏移，即左右两卡补偿群之间的字典。

[English] `log (c*x) = log x + log c` for `c > 0`, `x > 0`: a multiplicative
scale is a pointwise additive offset in log coordinates, i.e. the dictionary
between the two cards' compensation groups. -/
theorem log_mul_eq_offset (c x : ℝ) (hc : 0 < c) (hx : 0 < x) :
    Real.log (c * x) = Real.log x + Real.log c := by
  rw [Real.log_mul (ne_of_gt hc) (ne_of_gt hx)]
  ring

/-- 【中文】左卡的乘性补偿不变性：两个 B 系数同乘一个正因子，对数比值不变。证明
走"乘性 → 加性（`log_mul_eq_offset`）→ `twoPointDiff_offset`"这条路，因此它与
右卡的位移不变性用的是同一条引理。

[English] The left card's multiplicative compensation invariance: multiplying both
B coefficients by one positive factor leaves the logarithmic ratio unchanged.  The
proof goes "multiplicative → additive (`log_mul_eq_offset`) →
`twoPointDiff_offset`", so it uses the very same lemma as the right card's shift
invariance. -/
theorem logRatio_scale (c B12 B21 : ℝ) (hc : 0 < c) (h12 : 0 < B12) (h21 : 0 < B21) :
    logRatio (c * B12) (c * B21) = logRatio B12 B21 := by
  have h1 : Real.log (c * B12) = Real.log B12 + Real.log c := log_mul_eq_offset c B12 hc h12
  have h2 : Real.log (c * B21) = Real.log B21 + Real.log c := log_mul_eq_offset c B21 hc h21
  have hoff : twoPointDiff (fun q => Real.log q + Real.log c) B12 B21 =
      twoPointDiff Real.log B12 B21 := twoPointDiff_offset Real.log (Real.log c) B12 B21
  rw [logRatio_eq_twoPointDiff, logRatio_eq_twoPointDiff]
  unfold twoPointDiff
  rw [h1, h2]
  simpa only [twoPointDiff] using hoff

/-- 【中文】`SchemaStatement`：共享模式及其两个必要读法的命题形式。

[English] `SchemaStatement`: the shared pattern together with its two readings, in
propositional form. -/
abbrev SchemaStatement : Prop :=
  (∀ (g : ℝ → ℝ) (c qA qE : ℝ),
      twoPointDiff (fun q => g q + c) qA qE = twoPointDiff g qA qE) ∧
  (∀ (slope intercept qA qE : ℝ),
      twoPointDiff (affineReading slope intercept) qA qE = slope * (qA - qE)) ∧
  (∀ (B12 B21 : ℝ), logRatio B12 B21 = twoPointDiff Real.log B12 B21)

/-- 【中文】`Schema`：共享模式成立。

[English] `Schema`: the shared pattern holds. -/
theorem Schema : SchemaStatement :=
  ⟨twoPointDiff_offset, twoPointDiff_affine, logRatio_eq_twoPointDiff⟩

/-! ## 2. 左卡（Einstein 细平衡）作为该模式的实例 /
       the left card (Einstein detailed balance) as an instance -/

/-- 【中文】细平衡的对数形式：当两个简并度与两个 B 系数都为正时，
`g₁B₁₂ = g₂B₂₁` 等价于"B 读数对的对数差 = 简并度读数对的对数差"。这就是"每隔
一个子能级的内禀系数相等"的乘性写法。

[English] Logarithmic form of detailed balance: with positive degeneracies and
positive B coefficients, `g₁B₁₂ = g₂B₂₁` is equivalent to "the log-difference of
the B pair equals the log-difference of the degeneracy pair" — the multiplicative
form of "the intrinsic coefficient of every sublevel pair is the same". -/
theorem detailedBalance_iff_logRatio {g1 g2 B12 B21 : ℝ}
    (hg1 : 0 < g1) (hg2 : 0 < g2) (h12 : 0 < B12) (h21 : 0 < B21) :
    Einstein.detailedBalance g1 g2 B12 B21 ↔ logRatio B12 B21 = logRatio g2 g1 := by
  unfold Einstein.detailedBalance logRatio
  constructor
  · intro h
    have hlog : Real.log (g1 * B12) = Real.log (g2 * B21) := by rw [h]
    rw [Real.log_mul (ne_of_gt hg1) (ne_of_gt h12),
        Real.log_mul (ne_of_gt hg2) (ne_of_gt h21)] at hlog
    linarith
  · intro h
    have hlog : Real.log (g1 * B12) = Real.log (g2 * B21) := by
      rw [Real.log_mul (ne_of_gt hg1) (ne_of_gt h12),
          Real.log_mul (ne_of_gt hg2) (ne_of_gt h21)]
      linarith
    have hexp := congrArg Real.exp hlog
    rwa [Real.exp_log (mul_pos hg1 h12), Real.exp_log (mul_pos hg2 h21)] at hexp

/-- 【中文】左卡的"规范不变性"：两个 B 系数同乘一个正因子，细平衡真值不变。即
卡片只固定比值 `B₁₂/B₂₁`，不固定绝对标度。

[English] The left card's gauge invariance: multiplying both B coefficients by one
positive factor does not change the truth value of detailed balance, i.e. the card
fixes only the ratio `B₁₂/B₂₁`, not the absolute scale. -/
theorem detailedBalance_scale_iff (c : ℝ) (hc : 0 < c) {g1 g2 B12 B21 : ℝ}
    (hg1 : 0 < g1) (hg2 : 0 < g2) (h12 : 0 < B12) (h21 : 0 < B21) :
    Einstein.detailedBalance g1 g2 (c * B12) (c * B21) ↔
      Einstein.detailedBalance g1 g2 B12 B21 := by
  rw [detailedBalance_iff_logRatio hg1 hg2 (mul_pos hc h12) (mul_pos hc h21),
      detailedBalance_iff_logRatio hg1 hg2 h12 h21,
      logRatio_scale c B12 B21 hc h12 h21]

/-- 【中文】左卡的"势形式"（原样转引 `Einstein.detailedBalance_iff_exists_reduced`）：
细平衡等价于两个 B 系数来自同一个约化系数 `k`。这与对数形式一起说明左卡的内容是
一个"势差"，公共标度是规范自由度。

[English] The left card's potential form (quoted from
`Einstein.detailedBalance_iff_exists_reduced`): detailed balance is equivalent to
both B coefficients coming from one reduced coefficient `k`.  Together with the
logarithmic form this says the left card's content is a potential difference, with
the common scale as gauge freedom. -/
theorem detailedBalance_iff_reduced {g1 g2 B12 B21 : ℝ} (hg1 : g1 ≠ 0) (hg2 : g2 ≠ 0) :
    Einstein.detailedBalance g1 g2 B12 B21 ↔
      ∃ k : ℝ, B12 = k / g1 ∧ B21 = k / g2 :=
  Einstein.detailedBalance_iff_exists_reduced hg1 hg2

/-- 【中文】左卡读数的见证：`g₁ = 2, g₂ = 1, B₁₂ = 1, B₂₁ = 2` 满足细平衡，且把
两个 B 同乘 2 后对数比值不变。

[English] A witness for the left reading: `g₁ = 2, g₂ = 1, B₁₂ = 1, B₂₁ = 2`
satisfies detailed balance, and multiplying both B coefficients by 2 leaves the
logarithmic ratio unchanged. -/
theorem witness_left :
    Einstein.detailedBalance 2 1 1 2 ∧ logRatio (2 * 1) (2 * 2) = logRatio 1 2 := by
  constructor
  · norm_num [Einstein.detailedBalance]
  · exact logRatio_scale 2 1 2 (by norm_num) (by norm_num) (by norm_num)

/-! ## 3. 右卡（Stokes 位移）作为同一模式的实例 /
       the right card (Stokes shift) as an instance of the same pattern -/

/-- 【中文】右卡的竖直能隙就是 `gapFun`（定义层对齐，逐字复用右卡接口）。

[English] The right card's vertical gap is `gapFun` (definition-level alignment,
reusing the right interface verbatim). -/
theorem gapFun_eq_verticalGap (lam e00 q : ℝ) :
    gapFun lam e00 q =
      StokesShift.verticalGap (StokesShift.groundSurface lam)
        (StokesShift.excitedSurface lam e00) q := rfl

/-- 【中文】右卡的能隙是仿射的：`gapFun λ e₀₀ = affineReading (-2λ) (λ + e₀₀)`。
`e₀₀` 与 `λ` 都只进入截距。

[English] The right card's gap is affine:
`gapFun λ e₀₀ = affineReading (-2λ) (λ + e₀₀)`.  Both `e₀₀` and `λ` enter only
through the intercept. -/
theorem gapFun_eq_affine (lam e00 : ℝ) :
    gapFun lam e00 = affineReading (gapSlope lam) (gapIntercept lam e00) := by
  funext q
  unfold gapFun gapSlope gapIntercept affineReading
  unfold StokesShift.verticalGap StokesShift.groundSurface StokesShift.excitedSurface
  ring

/-- 【中文】右卡主量的两点差分形式：Stokes 位移就是能隙在 `q = 0` 与 `q = 1` 上的
两点差分（与右卡 `stokesShift` 的定义逐字一致）。

[English] The two-point-difference form of the right card's main quantity: the
Stokes shift is the two-point difference of the gap at `q = 0` and `q = 1`
(verbatim the right card's definition of `stokesShift`). -/
theorem stokesShift_eq_twoPointDiff (lam e00 : ℝ) :
    StokesShift.stokesShift lam e00 = twoPointDiff (gapFun lam e00) 0 1 := rfl

/-- 【中文】**右卡主定理 = 共享模式的实例**：把能隙写成仿射读数后，位移直接由
`twoPointDiff_affine` 给出，截距（含 `e₀₀`）不出现。

[English] **The right card's main theorem as an instance of the shared pattern**:
after writing the gap as an affine reading, the shift is given directly by
`twoPointDiff_affine`, with the intercept (hence `e₀₀`) absent. -/
theorem stokesShift_eq_schema (lam e00 : ℝ) :
    StokesShift.stokesShift lam e00 = gapSlope lam * (0 - 1) := by
  rw [stokesShift_eq_twoPointDiff, gapFun_eq_affine, twoPointDiff_affine]

/-- 【中文】由共享模式算出的位移就是右卡主定理的 `2λ`：两条路线给出同一个数。

[English] The shift computed from the shared pattern is exactly the `2λ` of the
right card's main theorem: the two routes give the same number. -/
theorem stokesShift_eq_two_lambda (lam e00 : ℝ) :
    StokesShift.stokesShift lam e00 = 2 * lam := by
  rw [stokesShift_eq_schema]
  unfold gapSlope
  ring

/-- 【中文】右卡的"规范不变性"（原样转引 `StokesShift.stokes_shift_independent_of_e00`）：
固定 λ 时，位移与 `e₀₀` 无关。

[English] The right card's gauge invariance (quoted from
`StokesShift.stokes_shift_independent_of_e00`): at fixed λ the shift does not
depend on `e₀₀`. -/
theorem stokesShift_independent_of_e00 (lam e00₁ e00₂ : ℝ) :
    StokesShift.stokesShift lam e00₁ = StokesShift.stokesShift lam e00₂ :=
  StokesShift.stokes_shift_independent_of_e00 lam e00₁ e00₂

/-- 【中文】右卡读数的见证：`λ = 1` 时 `e₀₀ = 0` 与 `e₀₀ = 5` 给出同一个位移 2，
而能隙截距分别是 1 与 6。

[English] A witness for the right reading: at `λ = 1`, `e₀₀ = 0` and `e₀₀ = 5`
give the same shift 2, while the gap intercepts are 1 and 6 respectively. -/
theorem witness_right :
    StokesShift.stokesShift 1 0 = 2 ∧ StokesShift.stokesShift 1 5 = 2 ∧
      gapIntercept 1 5 = 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [stokesShift_eq_two_lambda]; norm_num
  · rw [stokesShift_eq_two_lambda]; norm_num
  · unfold gapIntercept; norm_num

/-- 【中文】`InstancesStatement`：两卡主定理（原文）+ 两侧规范不变性 + 共享模式的
两次实例化，命题形式。

[English] `InstancesStatement`: both cards' main theorems (verbatim), both gauge
invariances, and the two instantiations of the shared pattern, in propositional
form. -/
abbrev InstancesStatement : Prop :=
  (∀ (g1 g2 B12 B21 : ℝ), 0 < g1 → 0 < g2 → 0 < B12 → 0 < B21 →
      (Einstein.detailedBalance g1 g2 B12 B21 ↔ logRatio B12 B21 = logRatio g2 g1)) ∧
  (∀ (g1 g2 B12 B21 : ℝ), g1 ≠ 0 →
      (Einstein.absorptionCoefficient g1 g2 B21 = B12 ↔
        Einstein.detailedBalance g1 g2 B12 B21)) ∧
  (∀ (c g1 g2 B12 B21 : ℝ), 0 < c → 0 < g1 → 0 < g2 → 0 < B12 → 0 < B21 →
      (Einstein.detailedBalance g1 g2 (c * B12) (c * B21) ↔
        Einstein.detailedBalance g1 g2 B12 B21)) ∧
  (∀ (lam e00 : ℝ), StokesShift.stokesShift lam e00 =
      twoPointDiff (gapFun lam e00) 0 1 ∧
    gapFun lam e00 = affineReading (gapSlope lam) (gapIntercept lam e00) ∧
    StokesShift.stokesShift lam e00 = gapSlope lam * (0 - 1)) ∧
  (∀ (lam e00 : ℝ), StokesShift.stokesShift lam e00 = 2 * lam) ∧
  (∀ (lam e00₁ e00₂ : ℝ),
      StokesShift.stokesShift lam e00₁ = StokesShift.stokesShift lam e00₂)

/-- 【中文】`Instances`：两卡主量都是共享模式的实例。

[English] `Instances`: both cards' main quantities are instances of the shared
pattern. -/
theorem Instances : InstancesStatement :=
  ⟨fun _ _ _ _ hg1 hg2 h12 h21 => detailedBalance_iff_logRatio hg1 hg2 h12 h21,
   fun _ _ _ _ hg1 => Einstein.absorptionCoefficient_eq_iff hg1,
   fun c _ _ _ _ hc hg1 hg2 h12 h21 => detailedBalance_scale_iff c hc hg1 hg2 h12 h21,
   fun _ _ => ⟨stokesShift_eq_twoPointDiff _ _, gapFun_eq_affine _ _, stokesShift_eq_schema _ _⟩,
   fun _ _ => stokesShift_eq_two_lambda _ _,
   fun _ _ _ => stokesShift_independent_of_e00 _ _ _⟩

/-! ## 4. 可区分性：两个补偿群不同 / distinguishability: the compensation groups differ -/

/-- 【中文】左卡不是加性补偿不变的：`g₁ = 2, g₂ = 1, B₁₂ = 1, B₂₁ = 2` 满足细平衡，
但把两个 B 系数同时加 1 之后不再满足。因此左卡的规范群是乘性的，不能替换成右卡的
加性零点。

[English] The left card is not additively compensated: `g₁ = 2, g₂ = 1, B₁₂ = 1,
B₂₁ = 2` satisfies detailed balance, but adding 1 to both B coefficients destroys
it.  Hence the left card's gauge group is multiplicative and cannot be replaced by
the right card's additive zero. -/
theorem detailedBalance_not_additively_compensated :
    Einstein.detailedBalance 2 1 1 2 ∧ ¬ Einstein.detailedBalance 2 1 (1 + 1) (2 + 1) := by
  constructor
  · norm_num [Einstein.detailedBalance]
  · norm_num [Einstein.detailedBalance]

/-- 【中文】右卡不是乘性补偿不变的：把 `λ` 从 1 放大到 2，位移从 2 变成 4。因此
右卡的规范群是加性的，不能替换成左卡的乘性标度。

[English] The right card is not multiplicatively compensated: doubling `λ` from 1
to 2 changes the shift from 2 to 4.  Hence the right card's gauge group is additive
and cannot be replaced by the left card's multiplicative scale. -/
theorem stokesShift_not_multiplicatively_compensated :
    StokesShift.stokesShift 1 0 = 2 ∧ StokesShift.stokesShift 2 0 = 4 := by
  constructor
  · rw [stokesShift_eq_two_lambda]; norm_num
  · rw [stokesShift_eq_two_lambda]; norm_num

/-- 【中文】`DistinguishingStatement`：两卡的补偿群互不适用，命题形式。

[English] `DistinguishingStatement`: each card's compensation group fails for the
other, in propositional form. -/
abbrev DistinguishingStatement : Prop :=
  (Einstein.detailedBalance 2 1 1 2 ∧ ¬ Einstein.detailedBalance 2 1 (1 + 1) (2 + 1)) ∧
  (StokesShift.stokesShift 1 0 = 2 ∧ StokesShift.stokesShift 2 0 = 4)

/-- 【中文】`Distinguishing`：两卡的补偿群互不适用，故两个实例只是"同一模式的两个
实例"，不能互相翻译成物理结论。

[English] `Distinguishing`: each card's compensation group fails for the other, so
the two are only "two instances of one pattern" and cannot be translated into each
other's physical conclusions. -/
theorem Distinguishing : DistinguishingStatement :=
  ⟨detailedBalance_not_additively_compensated,
   stokesShift_not_multiplicatively_compensated⟩

/-! ## 5. 具体见证 / concrete witnesses -/

/-- 【中文】两个见证在同一条引理上取同一个数：`twoPointDiff (affineReading (-2) 7) 0 1 = 2`
（右卡形状）与 `twoPointDiff Real.log 2 4 = logRatio 2 4`（左卡形状）。

[English] Two witnesses evaluating the same lemma on the same number:
`twoPointDiff (affineReading (-2) 7) 0 1 = 2` (right-card shape) and
`twoPointDiff Real.log 2 4 = logRatio 2 4` (left-card shape). -/
theorem witness_schema :
    twoPointDiff (affineReading (-2) 7) 0 1 = 2 ∧
      twoPointDiff Real.log 2 4 = logRatio 2 4 := by
  constructor
  · rw [twoPointDiff_affine]; norm_num
  · exact (logRatio_eq_twoPointDiff 2 4).symm

/-- 【中文】非空性见证：两卡主定理的假设都可满足，且两个补偿群各自有非平凡实例。

[English] Non-vacuity witness: the hypotheses of both main theorems are
satisfiable, and both compensation groups have non-trivial instances. -/
theorem witness_nonvacuous :
    (∃ g1 g2 B12 B21 : ℝ,
        Einstein.detailedBalance g1 g2 B12 B21 ∧ 0 < g1 ∧ 0 < g2 ∧ 0 < B12 ∧ 0 < B21) ∧
      (∃ lam e00 : ℝ, 0 < lam ∧ StokesShift.stokesShift lam e00 = 2 * lam) := by
  constructor
  · exact ⟨2, 1, 1, 2, by norm_num [Einstein.detailedBalance],
      by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, by norm_num, stokesShift_eq_two_lambda 1 0⟩

/-! ## 6. 主声明 / the main declaration -/

/-- 【中文】**主声明 `ChemRelation.Result`**：在明确候选空间（两侧接口的实数模型、
各自的正性约定、无任何量纲桥）内，两卡的主量是同一个"两点差分消去公共部分"模式的
两个实例，且两个补偿群不同（因此不是等价、不是蕴含、不是物理同一）。

[English] **Main declaration `ChemRelation.Result`**: inside the declared candidate
space (both interfaces' real-valued models, their positivity conventions, and no
dimensionful bridge), the two cards' main quantities are two instances of one
"two-point difference cancels the common part" pattern, and the two compensation
groups differ (hence this is neither an equivalence, nor an implication, nor a
physical identity). -/
theorem Result :
    SchemaStatement ∧ InstancesStatement ∧ DistinguishingStatement :=
  ⟨Schema, Instances, Distinguishing⟩

end

end ChemRelation

/-
  ChemRelation — Statements.lean

  主声明 `ChemRelation.Result` 与各分项声明、非空具体见证、边界/排除点引理。

  Main declaration `ChemRelation.Result`, its named components, the non-empty
  concrete witnesses, and the boundary / exclusion lemmas.

  关系判定：`mathematicalCoincidence`（数学巧合），`proved`。
  Kasha 规则（TH-000032）与相位匹配 SHG（TH-000103）的观测量的结构相同：都是
  「尺度 × [0,1] 无量纲分数」的分数分解值；两侧主结果都是同一分数分解模式的两个
  极值刻画（分数 = 0 与分数 = 1）。**不主张任何化学蕴含、模型内等价或结果等价**：
  两个模型不共享任何物理参数或可观测量，见 `report.json` 的 `candidate_space`、
  `limitations` 与 `not_established_candidates`。
-/
import Definitions

namespace ChemRelation

open scoped BigOperators

noncomputable section

/-! ### 部分一：共享分数分解模式 / Part 1: the shared fractional-decomposition pattern -/

/-- 共享模式核心（中文）：任给分数分解，若每个尺度为正，则
(a) 分解值非负且不超过尺度之和；(b) 分解值为零当且仅当每个权重为零；
(c) 分解值达到尺度之和当且仅当每个权重取满分 1。
(a) 是两侧有界性结论的公共来源，(b) 是两侧零点集结论的公共来源，(c) 是两侧
「极值可达/饱和」结论的公共来源。

Core of the shared pattern: for any fractional decomposition whose scales are
all positive, (a) the value is nonnegative and bounded by the sum of the scales,
(b) the value vanishes iff every weight vanishes, and (c) the value reaches the
sum of the scales iff every weight is saturated at `1`.  (a) is the common source
of both endpoints' boundedness results, (b) of both zero-set results, and (c) of
both saturation/attainment results. -/
def SchemaCore : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (D : FractionalDecomposition ι),
    (∀ i ∈ D.I, 0 < D.scale i) →
      (0 ≤ D.value ∧ D.value ≤ ∑ i ∈ D.I, D.scale i ∧
        (D.value = 0 ↔ ∀ i ∈ D.I, D.weight i = 0) ∧
        (D.value = ∑ i ∈ D.I, D.scale i ↔ ∀ i ∈ D.I, D.weight i = 1))

theorem schema_core : SchemaCore := by
  intro ι _ D hpos
  exact ⟨D.value_nonneg, D.value_le_sum_scale, D.value_eq_zero_iff hpos,
    D.value_eq_sum_scale_iff hpos⟩

/-- 模式桥（中文）：两侧不可约观测量确实是同一模式的分解值——左端点是高能级发射产额
`upperYield`，右端点是二次谐波强度绝对值 `|shgIntensity|`。这一桥由**证明**关闭，
不是假设：`kashaDecomposition_value` 与 `shgDecomposition_value`。

Pattern bridge: the two irreducible observables are indeed values of the same
pattern — the upper-level emission yield `upperYield` on the left, the absolute
second-harmonic intensity `|shgIntensity|` on the right.  The bridge is closed by
proof, not assumed: `kashaDecomposition_value` and `shgDecomposition_value`. -/
def PatternBridge : Prop :=
  (∀ {N : ℕ} (L : Kasha.LevelSystem N) (s : Fin N),
      (kashaDecomposition L s).value = L.upperYield s) ∧
  (∀ (eta I1 L dk : ℝ),
      (shgDecomposition eta I1 L dk).value = |SHG.shgIntensity eta I1 L dk|)

theorem pattern_bridge : PatternBridge :=
  ⟨fun L s => kashaDecomposition_value L s,
    fun eta I1 L dk => shgDecomposition_value eta I1 L dk⟩

/-- 尺度分离（中文）：两侧的无量纲分数都与各自的「尺度/单位」无关。左端点：把两个速率
按同一因子 `c > 0` 缩放（更换速率单位）不改变高能级发射产额；右端点：分数分解的权重与
振幅参数 `η`、`I₁` 无关。故两侧的结果都只由无量纲分数决定。

Scale separation: the dimensionless fraction on each side is independent of that
side's scale/unit.  Left: rescaling both rates by the same `c > 0` (a change of
rate unit) leaves the upper-level emission yield unchanged.  Right: the weight of
the fractional decomposition does not depend on the amplitude parameters `η` and
`I₁`.  Hence both results are determined by the dimensionless fraction alone. -/
def ScaleSeparation : Prop :=
  (∀ {N : ℕ} (L : Kasha.LevelSystem N) (c : ℝ) (hc : 0 < c) (s : Fin N),
      (kashaRescale L c hc).upperYield s = L.upperYield s) ∧
  (∀ (eta I1 eta' I1' L dk : ℝ),
      (shgDecomposition eta I1 L dk).weight = (shgDecomposition eta' I1' L dk).weight)

theorem scale_separation : ScaleSeparation :=
  ⟨fun L c hc s => kashaRescale_upperYield L c hc s,
    fun eta I1 eta' I1' L dk => shgDecomposition_weight_independent eta I1 eta' I1' L dk⟩

/-! ### 部分二：左端点实例——Kasha 判据与饱和 / Part 2: the left endpoint instance -/

/-- Kasha 判据（中文）：最低发射能级 `s` 之上的高能级发射产额为零当且仅当 `s` 之上每个
能级的辐射率为零。这是左端点主定理 `upperYield_eq_zero_iff` 的**模式推导**：把该产额读作
`scale ≡ 1` 的分数分解，再用模式的「零值刻画」(b) 与左端点的
`emissionContribution_eq_zero_iff`。

Kasha criterion: the upper-level emission yield above the lowest emitting level
`s` vanishes iff every level above `s` has zero radiative rate.  This is a
*pattern derivation* of the left endpoint's primary theorem
`upperYield_eq_zero_iff`: read the yield as the fractional decomposition with
`scale ≡ 1`, then apply the pattern's zero-value characterization (b) together
with the left endpoint's `emissionContribution_eq_zero_iff`. -/
def KashaZeroCriterion : Prop :=
  ∀ {N : ℕ} (L : Kasha.LevelSystem N) (s : Fin N),
    L.upperYield s = 0 ↔ ∀ n : Fin N, s < n → L.rad n = 0

theorem kasha_zero_criterion : KashaZeroCriterion := by
  intro N L s
  rw [← kashaDecomposition_value L s]
  rw [FractionalDecomposition.value_eq_zero_iff (kashaDecomposition L s)
    (kashaDecomposition_scale_pos L s)]
  constructor
  · intro h n hn
    exact (Kasha.LevelSystem.emissionContribution_eq_zero_iff L n).mp
      (h n (Kasha.mem_upperLevels.mpr hn))
  · intro h n hn
    exact (Kasha.LevelSystem.emissionContribution_eq_zero_iff L n).mpr
      (h n (Kasha.mem_upperLevels.mp hn))

/-- 发射贡献取满分 1 当且仅当该能级没有内转换通道（左端点 A2/A3 的直接推论）。
An emission contribution is saturated at `1` iff the level has no
internal-conversion channel (a direct consequence of the left endpoint's A2/A3). -/
theorem kasha_emissionContribution_eq_one_iff {N : ℕ} (L : Kasha.LevelSystem N)
    (n : Fin N) : L.emissionContribution n = 1 ↔ L.ic n = 0 := by
  simp only [Kasha.LevelSystem.emissionContribution, Kasha.LevelSystem.totalDecay]
  rw [div_eq_one_iff_eq (ne_of_gt (L.total_pos n))]
  constructor <;> intro h <;> linarith

/-- Kasha 饱和（中文，新结果）：高能级发射产额取到其最大可能值（高能级个数）当且仅当
`s` 之上每个能级都没有内转换通道，即每个高能级都是纯辐射的。这是模式的「饱和刻画」(c)
在左端点上的实例，也就是 Kasha 规则的**反极端**（所有高能级都在发光）；它与 Kasha
判据的零极端一起给出 `upperYield` 的完整值域刻画。

Kasha saturation (a new result): the upper-level emission yield reaches its
maximal possible value (the number of upper levels) iff no level above `s` has an
internal-conversion channel, i.e. every upper level is purely radiative.  This is
the pattern's saturation characterization (c) instantiated on the left endpoint,
the **opposite extreme** of Kasha's rule (all upper levels emit); together with
the zero extreme of the Kasha criterion it pins down the full range of
`upperYield`. -/
def KashaSaturation : Prop :=
  ∀ {N : ℕ} (L : Kasha.LevelSystem N) (s : Fin N),
    L.upperYield s = ((Kasha.upperLevels s).card : ℝ) ↔ ∀ n : Fin N, s < n → L.ic n = 0

theorem kasha_saturation : KashaSaturation := by
  intro N L s
  rw [← kashaDecomposition_value L s]
  have hscale : (∑ i ∈ (kashaDecomposition L s).I, (kashaDecomposition L s).scale i)
      = ((Kasha.upperLevels s).card : ℝ) := by
    simp [kashaDecomposition, Finset.sum_const, nsmul_eq_mul]
  rw [← hscale]
  rw [FractionalDecomposition.value_eq_sum_scale_iff (kashaDecomposition L s)
    (kashaDecomposition_scale_pos L s)]
  constructor
  · intro h n hn
    exact (kasha_emissionContribution_eq_one_iff L n).mp (h n (Kasha.mem_upperLevels.mpr hn))
  · intro h n hn
    exact (kasha_emissionContribution_eq_one_iff L n).mpr (h n (Kasha.mem_upperLevels.mp hn))

/-- 尺度 × 分数恒等式（中文）：辐射率恰好是「总衰变率 × 发射贡献」。左端点的
`emissionContribution_le_one`（分数不超过 1）等价于 `rad ≤ rad + ic`，即 A2。

Scale-times-fraction identity: the radiative rate is exactly "total decay rate ×
emission contribution".  The left endpoint's `emissionContribution_le_one` (the
fraction is at most `1`) is equivalent to `rad ≤ rad + ic`, i.e. to A2. -/
theorem kasha_rate_split {N : ℕ} (L : Kasha.LevelSystem N) (n : Fin N) :
    L.rad n = L.totalDecay n * L.emissionContribution n := by
  have hpos : L.totalDecay n ≠ 0 := ne_of_gt (L.total_pos n)
  simp only [Kasha.LevelSystem.emissionContribution]
  rw [mul_div_cancel₀]
  exact hpos

/-! ### 部分三：右端点实例——SHG 的上界、零点集与包络可达 / Part 3: the right endpoint instance -/

/-- SHG 振幅上界（中文）：强度的绝对值不超过卡片乘积形式中的尺度 `|η| I₁² L²`，
即 `|sinc| ≤ 1`。这是模式界 (a) 在右端点上的实例，且不需要 `Δk ≠ 0`。

SHG amplitude bound: the absolute intensity never exceeds the scale
`|η| I₁² L²` of the card's product form, i.e. `|sinc| ≤ 1`.  This is the pattern
bound (a) instantiated on the right endpoint, and it needs no `Δk ≠ 0`. -/
def SHGAmplitudeBound : Prop :=
  ∀ (eta I1 dk L : ℝ), |SHG.shgIntensity eta I1 L dk| ≤ |eta| * I1 ^ 2 * L ^ 2

theorem shgDecomposition_sum_scale (eta I1 L dk : ℝ) :
    (∑ i ∈ (shgDecomposition eta I1 L dk).I, (shgDecomposition eta I1 L dk).scale i)
      = |eta| * I1 ^ 2 * L ^ 2 := by
  simp [shgDecomposition]

theorem shgMismatchDecomposition_sum_scale (eta I1 dk L : ℝ) :
    (∑ i ∈ (shgMismatchDecomposition eta I1 dk L).I,
        (shgMismatchDecomposition eta I1 dk L).scale i)
      = |eta| * I1 ^ 2 * (4 / dk ^ 2) := by
  simp [shgMismatchDecomposition]

theorem shg_amplitude_bound : SHGAmplitudeBound := by
  intro eta I1 dk L
  rw [← shgDecomposition_value eta I1 L dk]
  have h := FractionalDecomposition.value_le_sum_scale (shgDecomposition eta I1 L dk)
  rw [shgDecomposition_sum_scale] at h
  exact h

/-- SHG 失配包络（中文）：固定非零失配 `Δk` 时，强度随 `L` 有界，且界与 `L` 无关——
这正是右端点定理 `shgIntensity_abs_le_mismatch`（`MismatchBoundStatement`）的模式推导
（`scale = |η| I₁² 4/Δk²`、`weight = sin²(ΔkL/2)`）。

SHG mismatch envelope: for fixed nonzero mismatch `Δk` the intensity is bounded
in `L` by an `L`-independent envelope — the pattern derivation of the right
endpoint's `shgIntensity_abs_le_mismatch` (`MismatchBoundStatement`), with
`scale = |η| I₁² 4/Δk²` and `weight = sin²(ΔkL/2)`. -/
def SHGEnvelopeBound : Prop :=
  ∀ (eta I1 dk : ℝ), dk ≠ 0 → ∀ L : ℝ,
    |SHG.shgIntensity eta I1 L dk| ≤ |eta| * I1 ^ 2 * 4 / dk ^ 2

theorem shg_envelope_bound : SHGEnvelopeBound := by
  intro eta I1 dk hdk L
  rw [← shgMismatchDecomposition_value eta I1 dk L hdk]
  have h := FractionalDecomposition.value_le_sum_scale (shgMismatchDecomposition eta I1 dk L)
  rw [shgMismatchDecomposition_sum_scale,
    show |eta| * I1 ^ 2 * (4 / dk ^ 2) = |eta| * I1 ^ 2 * 4 / dk ^ 2 from by ring] at h
  exact h

/-- sinc 平方为零当且仅当相位失配落在非零整数倍的 π 上（右端点 `PhaseMismatchZero`）。
The squared sinc vanishes iff the phase mismatch is a nonzero integer multiple of
π (the right endpoint's `PhaseMismatchZero`). -/
theorem shg_sinc_sq_eq_zero_iff (dk L : ℝ) :
    (Real.sinc (dk * L / 2)) ^ 2 = 0 ↔ SHG.PhaseMismatchZero dk L := by
  constructor
  · intro h
    have hx : Real.sinc (dk * L / 2) = 0 := sq_eq_zero_iff.mp h
    by_cases h0 : dk * L / 2 = 0
    · rw [h0, Real.sinc_zero] at hx
      exact absurd hx (by norm_num)
    · rw [Real.sinc_of_ne_zero h0] at hx
      have hsin : Real.sin (dk * L / 2) = 0 := by
        rcases div_eq_zero_iff.mp hx with h' | h'
        · exact h'
        · exact absurd h' h0
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
      have hm0 : m ≠ 0 := by
        intro hmz
        rw [hmz] at hm
        simp at hm
        exact h0 hm.symm
      exact ⟨m, hm0, hm.symm⟩
  · rintro ⟨m, hm0, hmx⟩
    have hx : dk * L / 2 ≠ 0 := by
      rw [hmx]
      exact mul_ne_zero (Int.cast_ne_zero.mpr hm0) Real.pi_ne_zero
    rw [Real.sinc_of_ne_zero hx, hmx, Real.sin_int_mul_pi]
    norm_num

/-- SHG 完整零点集（中文，新结果）：强度为零当且仅当振幅为零（`η I₁² = 0`）或
`L = 0` 或相位失配落在非零整数倍 π 上。右端点只证明了充分方向
（`ZeroLocusStatement`：失配零点处为零）；这里给出**当且仅当**的完整刻画，且对
`Δk = 0` 也成立（此时 `PhaseMismatchZero` 不可能，零点只剩振幅与 `L` 两种）。

Complete SHG zero set (a new result): the intensity vanishes iff the amplitude
vanishes (`η I₁² = 0`), or `L = 0`, or the phase mismatch is a nonzero integer
multiple of π.  The right endpoint proves only the sufficient direction
(`ZeroLocusStatement`: zero at the mismatch zeros); here is the full iff
characterization, valid also at `Δk = 0` (then `PhaseMismatchZero` is impossible
and only the amplitude and `L = 0` remain). -/
def SHGZeroSet : Prop :=
  ∀ (eta I1 dk L : ℝ),
    SHG.shgIntensity eta I1 L dk = 0 ↔
      (eta * I1 ^ 2 = 0 ∨ L = 0 ∨ SHG.PhaseMismatchZero dk L)

theorem shg_zero_set : SHGZeroSet := by
  intro eta I1 dk L
  rw [← abs_eq_zero (a := SHG.shgIntensity eta I1 L dk), ← shgDecomposition_value eta I1 L dk]
  have hsingle : (shgDecomposition eta I1 L dk).value =
      (|eta| * I1 ^ 2 * L ^ 2) * (Real.sinc (dk * L / 2)) ^ 2 := by
    unfold FractionalDecomposition.value FractionalDecomposition.term shgDecomposition
    simp
  rw [hsingle, mul_eq_zero]
  constructor
  · rintro (hscale | hsinc)
    · by_cases hL : L = 0
      · exact Or.inr (Or.inl hL)
      · left
        have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
        have h1 : |eta| * I1 ^ 2 = 0 := by
          rcases mul_eq_zero.mp hscale with h' | h'
          · exact h'
          · exact absurd h' hL2
        have h2 : |eta * I1 ^ 2| = 0 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg I1), h1]
        exact abs_eq_zero.mp h2
    · right
      exact Or.inr ((shg_sinc_sq_eq_zero_iff dk L).mp hsinc)
  · rintro (hamp | hL | hphase)
    · left
      have h2 : |eta * I1 ^ 2| = 0 := by
        rw [abs_eq_zero]
        exact hamp
      have h1 : |eta| * I1 ^ 2 = 0 := by
        rwa [abs_mul, abs_of_nonneg (sq_nonneg I1)] at h2
      simp [h1]
    · left
      rw [hL]
      simp
    · right
      exact (shg_sinc_sq_eq_zero_iff dk L).mpr hphase

/-- SHG 包络可达（中文，新结果）：失配包络 `|η| I₁² 4/Δk²` 在 `Δk L / 2 = π/2`
（取 `L = π/Δk`）处被精确取到。这是模式的「饱和刻画」(c) 在右端点上的实例：权重
`sin²(ΔkL/2)` 取满分 1。

Sharpness of the SHG envelope (a new result): the envelope
`|η| I₁² 4/Δk²` is attained exactly at `Δk L / 2 = π/2` (take `L = π/Δk`).
This is the pattern's saturation characterization (c) instantiated on the right
endpoint: the weight `sin²(ΔkL/2)` is saturated at `1`. -/
def SHGEnvelopeAttained : Prop :=
  ∀ (eta I1 dk : ℝ), dk ≠ 0 →
    |SHG.shgIntensity eta I1 (Real.pi / dk) dk| = |eta| * I1 ^ 2 * 4 / dk ^ 2

theorem shg_envelope_attained : SHGEnvelopeAttained := by
  intro eta I1 dk hdk
  rw [← shgMismatchDecomposition_value eta I1 dk (Real.pi / dk) hdk]
  have harg : dk * (Real.pi / dk) / 2 = Real.pi / 2 := by
    field_simp
  have hval : (shgMismatchDecomposition eta I1 dk (Real.pi / dk)).value
      = |eta| * I1 ^ 2 * (4 / dk ^ 2) := by
    simp [FractionalDecomposition.value, FractionalDecomposition.term,
      shgMismatchDecomposition]
    rw [harg, Real.sin_pi_div_two]
    ring
  rw [hval]
  ring

/-! ### 部分四：模式假设的必要性 / Part 4: essentiality of the pattern's hypotheses -/

/-- 模式第一条假设（权重非负）不可去掉（中文）：存在权重函数使其和为零而某个权重非零。
见证直接取自左端点：裸速率表 `cancellingRad = (1,1,1)`、`cancellingIc = (0,1,-3)`
使两个上能级的发射贡献 `1/2` 与 `-1/2` 相消，而辐射率非零——即左端点自己的
`counterexample_without_nonneg`。这正是模式中「非负权重」假设必要的原因，也说明
Kasha 判据不是重言式，其证明必须使用 A1/A2。

The pattern's first hypothesis (nonnegative weights) cannot be dropped: there is a
weight function whose sum vanishes while some weight does not.  The witness is
taken directly from the left endpoint: the bare rate tables
`cancellingRad = (1,1,1)` and `cancellingIc = (0,1,-3)` make the two upper-level
emission contributions `1/2` and `-1/2` cancel although the radiative rate is
nonzero — the left endpoint's own `counterexample_without_nonneg`.  This is
exactly why the pattern's "nonnegative weight" hypothesis is needed, and it shows
that the Kasha criterion is not a tautology and its proof must use A1/A2. -/
def SchemaWeightNonnegEssential : Prop :=
  ¬ (∀ (I : Finset (Fin 3)) (w : Fin 3 → ℝ),
      (∑ n ∈ I, w n) = 0 ↔ ∀ n ∈ I, w n = 0)

theorem schema_weight_nonneg_essential : SchemaWeightNonnegEssential := by
  intro h
  have hsum : (∑ n ∈ Kasha.upperLevels (0 : Fin 3),
      Kasha.Examples.cancellingRad n /
        (Kasha.Examples.cancellingRad n + Kasha.Examples.cancellingIc n)) = 0 :=
    Kasha.Examples.counterexample_without_nonneg.1
  have hall : ∀ n ∈ Kasha.upperLevels (0 : Fin 3),
      Kasha.Examples.cancellingRad n /
        (Kasha.Examples.cancellingRad n + Kasha.Examples.cancellingIc n) = 0 :=
    (h (Kasha.upperLevels (0 : Fin 3))
      (fun n => Kasha.Examples.cancellingRad n /
        (Kasha.Examples.cancellingRad n + Kasha.Examples.cancellingIc n))).mp hsum
  have hmem : (1 : Fin 3) ∈ Kasha.upperLevels (0 : Fin 3) := by decide
  have hcontra : Kasha.Examples.cancellingRad (1 : Fin 3) /
      (Kasha.Examples.cancellingRad (1 : Fin 3) +
        Kasha.Examples.cancellingIc (1 : Fin 3)) = 0 := hall 1 hmem
  norm_num [Kasha.Examples.cancellingRad, Kasha.Examples.cancellingIc] at hcontra

/-- 模式第二条假设（有限正尺度）不可去掉（中文）：相位匹配 `Δk = 0` 时尺度退化，
强度 `η I₁² L²` 随 `L` 无界，不存在与 `L` 无关的界。因此右端点有界性定理的
`Δk ≠ 0` 假设是本质的，也是模式「有限尺度」假设的本质性见证。

The pattern's second hypothesis (finite positive scale) cannot be dropped: at
phase matching `Δk = 0` the scale degenerates and the intensity `η I₁² L²` is
unbounded in `L`, so no `L`-independent bound exists.  Hence the `Δk ≠ 0`
hypothesis of the right endpoint's boundedness theorem is essential, and this is
the essentiality witness for the pattern's "finite scale" hypothesis. -/
def SchemaScaleFiniteEssential : Prop :=
  ¬ (∃ B : ℝ, ∀ L : ℝ, |SHG.shgIntensity 1 1 L 0| ≤ B)

theorem schema_scale_finite_essential : SchemaScaleFiniteEssential := by
  rintro ⟨B, hB⟩
  have hL : B < (|B| + 1) ^ 2 := by
    nlinarith [le_abs_self B, abs_nonneg B, sq_nonneg (|B| + 1)]
  have h := hB (|B| + 1)
  have hval : |SHG.shgIntensity 1 1 (|B| + 1) 0| = (|B| + 1) ^ 2 := by
    simp [SHG.shgIntensity]
  rw [hval] at h
  linarith

/-! ### 部分五：非空具体见证 / Part 5: non-empty concrete witnesses -/

/-- 左端点见证（中文）：在左端点自己的两个见证体系上，模式值分别是 Kasha 情形的
`0`（`kashaSystem`）与反 Kasha 情形的 `1/2`（`antiKashaSystem`）——非退化，且覆盖
两个极端之间的中间值。

Left-endpoint witness: at the left endpoint's own two witness systems the pattern
value is `0` (the Kasha case, `kashaSystem`) and `1/2` (the anti-Kasha case,
`antiKashaSystem`) — non-degenerate, and covering an intermediate value between
the two extremes. -/
theorem witness_kasha_schema :
    (kashaDecomposition Kasha.Examples.kashaSystem 0).value = 0 ∧
      (kashaDecomposition Kasha.Examples.antiKashaSystem 0).value = 1 / 2 := by
  constructor
  · rw [kashaDecomposition_value]
    exact Kasha.Examples.kashaSystem_upperYield
  · rw [kashaDecomposition_value]
    exact Kasha.Examples.antiKashaSystem_upperYield

/-- 右端点见证（中文）：在右端点自己的见证数值上，模式值分别是相位匹配的
`|36| = 36`（`η = 1, I₁ = 2, L = 3, Δk = 0`）与失配零点的 `0`
（`η = 1, I₁ = 2, L = π, Δk = 2`，`Δk L/2 = π`）。

Right-endpoint witness: at the right endpoint's own witness values the pattern
value is `|36| = 36` at phase matching (`η = 1, I₁ = 2, L = 3, Δk = 0`) and `0` at
a mismatch zero (`η = 1, I₁ = 2, L = π, Δk = 2`, `Δk L/2 = π`). -/
theorem witness_shg_schema :
    (shgDecomposition 1 2 3 0).value = 36 ∧
      (shgDecomposition 1 2 Real.pi 2).value = 0 := by
  constructor
  · rw [shgDecomposition_value]
    have h : SHG.shgIntensity 1 2 3 0 = 36 := SHG.shg_nontrivial_witness.1
    rw [h]
    norm_num
  · rw [shgDecomposition_value]
    have hz : SHG.shgIntensity 1 2 Real.pi 2 = 0 :=
      SHG.shgIntensity_zero_of_phaseMismatchZero 1 2 2 Real.pi (by norm_num)
        ⟨1, by norm_num, by ring⟩
    rw [hz, abs_zero]

/-- 模式零值刻画的非空实例（中文）：反 Kasha 体系的模式值 `1/2` 非零，因此「产额为零
当且仅当所有高能级辐射率为零」在该体系上不是空真——它的确给出否定结论。

A non-empty instance of the pattern's zero-value characterization: the anti-Kasha
system's pattern value `1/2` is nonzero, so "the yield vanishes iff every upper
level has zero radiative rate" is not vacuously true on it — it yields a genuine
negative conclusion. -/
theorem witness_schema_forces_nonzero :
    (kashaDecomposition Kasha.Examples.antiKashaSystem 0).value ≠ 0 := by
  rw [kashaDecomposition_value, Kasha.Examples.antiKashaSystem_upperYield]
  norm_num

/-! ### 部分六：边界与排除点 / Part 6: boundary and exclusion lemmas -/

/-- 边界（中文）：反 Kasha 体系满足左端点全部假设（非负速率、正总衰变率），但其高能级
发射产额为 `1/2 ≠ 0`——Kasha 判据的**否定侧**有真实实例，模式零值刻画在该实例上给出
非空结论。

Boundary: the anti-Kasha system satisfies every left-endpoint hypothesis
(nonnegative rates, positive total decay) yet has upper-level emission yield
`1/2 ≠ 0` — the **negative side** of the Kasha criterion has a real instance, and
the pattern's zero-value characterization gives a non-vacuous conclusion on it. -/
theorem boundary_kasha_antiKasha :
    Kasha.Examples.antiKashaSystem.upperYield 0 ≠ 0 := by
  rw [Kasha.Examples.antiKashaSystem_upperYield]
  norm_num

/-- 边界（中文）：相位匹配 `Δk = 0` 且在非零振幅、非零长度处，SHG 强度**不为零**——
右端点的零点集在相位匹配处是空的（`PhaseMismatchZero 0 L` 不可能）。这说明两侧的
「分数 = 0」在物理含义上不同：Kasha 侧 0 对应规则的成立（完全没有高能级发光），
SHG 侧 0 对应相消干涉（完全失配），而 SHG 的「分数 = 1」对应相位匹配的最大转换。

Boundary: at phase matching `Δk = 0` with nonzero amplitude and nonzero length the
SHG intensity is **nonzero** — the right endpoint's zero set is empty at phase
matching (`PhaseMismatchZero 0 L` is impossible).  This shows that "fraction = 0"
means different physics on the two sides: on the Kasha side `0` is the rule
holding (no upper-level emission at all), on the SHG side `0` is destructive
interference (complete mismatch), while the SHG "fraction = 1" is phase-matched
maximal conversion. -/
theorem boundary_shg_matched_ne_zero (eta I1 L : ℝ) (hη : eta ≠ 0) (hI : I1 ≠ 0)
    (hL : L ≠ 0) : SHG.shgIntensity eta I1 L 0 ≠ 0 := by
  rw [SHG.shgIntensity_matched]
  exact mul_ne_zero (mul_ne_zero hη (pow_ne_zero 2 hI)) (pow_ne_zero 2 hL)

/-- 排除点（中文）：右端点的 `PhaseMismatchZero` 在 `Δk = 0` 处不可满足，故相位匹配
不属于「失配零点」分支。

Exclusion: the right endpoint's `PhaseMismatchZero` is unsatisfiable at
`Δk = 0`, so phase matching does not belong to the "mismatch zero" branch. -/
theorem exclusion_phaseMismatchZero_dk_zero (L : ℝ) :
    ¬ SHG.PhaseMismatchZero 0 L := by
  rintro ⟨m, hm0, hm⟩
  have h : (0 : ℝ) = (m : ℝ) * Real.pi := by
    simpa using hm.symm
  rcases mul_eq_zero.mp h.symm with h' | h'
  · exact hm0 (Int.cast_injective (α := ℝ) h')
  · exact Real.pi_ne_zero h'

/-! ### 主声明 / The main declaration -/

/-- **主结果（`mathematicalCoincidence`，`proved`）。** Kasha 规则（TH-000032）与
相位匹配 SHG（TH-000103）的观测量落在同一个分数分解模式内：`value = ∑ scale·weight`，
`scale ≥ 0`、`weight ∈ [0,1]`；模式本身给出四条序代数结论（非负、尺度上界、零值刻画、
饱和刻画），两侧的主结果各是这些结论在各自尺度/权重上的实例。具体地：

1. 模式桥 `PatternBridge`：左观测量 `upperYield` 与右观测量 `|shgIntensity|` 都是
   模式的分解值（由证明关闭，非假设）；
2. 模式核心 `SchemaCore`：非负 + 尺度上界 + 零值刻画 + 饱和刻画；
3. Kasha 判据 `KashaZeroCriterion`（模式零值刻画 + 左端点
   `emissionContribution_eq_zero_iff`）；
4. Kasha 饱和 `KashaSaturation`（模式饱和刻画；新结果，Kasha 规则的反极端）；
5. SHG 振幅上界 `SHGAmplitudeBound`（`|sinc| ≤ 1`）；
6. SHG 失配包络 `SHGEnvelopeBound`（右端点 `shgIntensity_abs_le_mismatch` 的模式推导）；
7. SHG 完整零点集 `SHGZeroSet`（新结果，含当且仅当与 `Δk = 0` 分支）；
8. SHG 包络可达 `SHGEnvelopeAttained`（新结果，`ΔkL/2 = π/2` 处取等）；
9. 尺度分离 `ScaleSeparation`（两侧无量纲分数与尺度/单位无关）；
10. 模式假设必要性：非负权重（左端点 `counterexample_without_nonneg` 见证）与有限
    尺度（`Δk = 0` 无界见证）都不可去掉。

**判定边界**：本结果**不是**化学蕴含、模型内等价或结果等价；两个模型不共享任何物理
参数或可观测量，两侧的「分数 = 0」物理含义也不同（见 `boundary_shg_matched_ne_zero`）。
模式共享是数学形式层面的巧合，因此 `relation_kind = mathematicalCoincidence`。

**Main result (`mathematicalCoincidence`, `proved`).** The observables of Kasha's
rule (TH-000032) and of phase-matched SHG (TH-000103) lie in one and the same
fractional-decomposition pattern `value = ∑ scale·weight` with `scale ≥ 0` and
`weight ∈ [0,1]`; the pattern yields four order-algebraic conclusions
(nonnegativity, scale bound, zero-value characterization, saturation
characterization), and each endpoint's central results are instances of them on
its own scale/weight.  Concretely: (1) the pattern bridge identifies
`upperYield` and `|shgIntensity|` as pattern values by proof; (2) the pattern core;
(3) the Kasha criterion; (4) Kasha saturation (new, the opposite extreme of
Kasha's rule); (5) the SHG amplitude bound; (6) the SHG mismatch envelope (a
pattern derivation of the right endpoint's `shgIntensity_abs_le_mismatch`);
(7) the complete SHG zero set (new, iff plus the `Δk = 0` branch); (8) sharpness
of the SHG envelope (new, attained at `ΔkL/2 = π/2`); (9) scale separation on
both sides; (10) essentiality of the pattern's two hypotheses (nonnegative
weights witnessed by the left endpoint's `counterexample_without_nonneg`, finite
scale witnessed by unboundedness at `Δk = 0`).

**Boundary of the verdict**: this is *not* a chemical implication, a model
equivalence or a result equivalence; the two models share no physical parameter
or observable, and the physical meaning of "fraction = 0" differs on the two
sides (see `boundary_shg_matched_ne_zero`).  The shared pattern is a coincidence
at the level of mathematical form, hence `relation_kind =
mathematicalCoincidence`. -/
theorem Result :
    PatternBridge ∧ SchemaCore ∧ KashaZeroCriterion ∧ KashaSaturation ∧
      SHGAmplitudeBound ∧ SHGEnvelopeBound ∧ SHGZeroSet ∧ SHGEnvelopeAttained ∧
      ScaleSeparation ∧ SchemaWeightNonnegEssential ∧ SchemaScaleFiniteEssential :=
  ⟨pattern_bridge, schema_core, kasha_zero_criterion, kasha_saturation,
    shg_amplitude_bound, shg_envelope_bound, shg_zero_set, shg_envelope_attained,
    scale_separation, schema_weight_nonneg_essential, schema_scale_finite_essential⟩

end

end ChemRelation

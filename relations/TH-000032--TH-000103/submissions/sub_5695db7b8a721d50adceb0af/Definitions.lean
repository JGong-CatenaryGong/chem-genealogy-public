/-
  ChemRelation — Definitions.lean

  关系：TH-000032（Kasha 规则，左端点）↔ TH-000103（二次谐波产生的相位匹配，右端点）
  的**数学巧合**（`mathematicalCoincidence`）：两张卡片的可观测量都落在同一个
  「分数分解」模式（尺度 × 无量纲分数）内，两侧主结果都是该模式的两个极值刻画。

  Relation: TH-000032 (Kasha Rule, left endpoint) ↔ TH-000103 (Phase-Matched
  Second-Harmonic Generation, right endpoint), a **mathematical coincidence**:
  both cards' observables are instances of one and the same *fractional
  decomposition* pattern (a nonnegative scale times a dimensionless weight in
  `[0,1]`), and each endpoint's central result is an extremal characterization
  of that pattern.

  This module contains the shared pattern (`FractionalDecomposition`), its
  order-algebraic lemmas, and the two explicit symbol mappings (instances) from
  the endpoints' declarations.  No physical bridge premise is invented: the only
  interpreted object is the *pattern*, and the pattern fits both observables by
  proof (`kashaDecomposition_value`, `shgDecomposition_value`), not by fiat.
  The interpretive residue is recorded in `report.json` (`premise_gaps`,
  `bridge_premises`, `candidate_space`).

  双语说明见每个声明的文档注释（`_zh` / `_en`）。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open scoped BigOperators

noncomputable section

/-! ### 共享模式 / The shared pattern -/

/-- 分数分解（中文）：一个有限可加分解 `value = ∑_{i∈I} scale_i * weight_i`，其中每个
尺度 `scale_i` 非负、每个权重 `weight_i` 属于 `[0,1]`。这是两条理论共有的形式：
Kasha 侧取 `scale ≡ 1`、`weight = rad_n/(rad_n+ic_n)`（本征能级量子产额）；SHG 侧取
`scale = |η| I₁² L²`、`weight = sinc²(ΔkL/2)`（或失配包络形式下的 `|η| I₁² 4/Δk²`
与 `sin²(ΔkL/2)`）。

Fractional decomposition: a finite additive decomposition
`value = ∑_{i∈I} scale_i * weight_i` with nonnegative scales `scale_i` and
weights `weight_i` in `[0,1]`.  This is the form shared by both theories: on the
Kasha side `scale ≡ 1` and `weight = rad_n/(rad_n+ic_n)` (the intrinsic level
quantum yield); on the SHG side `scale = |η| I₁² L²` and
`weight = sinc²(ΔkL/2)` (or, in the mismatch-envelope form, `|η| I₁² 4/Δk²`
with `sin²(ΔkL/2)`). -/
structure FractionalDecomposition (ι : Type*) [DecidableEq ι] where
  /-- 有限指标集。The finite index set. -/
  I : Finset ι
  /-- 尺度（非负）。The nonnegative scale. -/
  scale : ι → ℝ
  /-- 权重（`[0,1]` 内的无量纲分数）。The dimensionless weight, a fraction in `[0,1]`. -/
  weight : ι → ℝ
  scale_nonneg : ∀ i ∈ I, 0 ≤ scale i
  weight_nonneg : ∀ i ∈ I, 0 ≤ weight i
  weight_le_one : ∀ i ∈ I, weight i ≤ 1

namespace FractionalDecomposition

variable {ι : Type*} [DecidableEq ι]

/-- 单项（中文）：分解的第 `i` 项 `scale_i * weight_i`。

The `i`-th term `scale_i * weight_i` of the decomposition. -/
def term (D : FractionalDecomposition ι) (i : ι) : ℝ :=
  D.scale i * D.weight i

/-- 分解值（中文）：`∑_{i∈I} scale_i * weight_i`。

The value of the decomposition: `∑_{i∈I} scale_i * weight_i`. -/
def value (D : FractionalDecomposition ι) : ℝ :=
  ∑ i ∈ D.I, D.term i

/-- 单项非负。Each term is nonnegative. -/
theorem term_nonneg (D : FractionalDecomposition ι) {i : ι} (hi : i ∈ D.I) :
    0 ≤ D.term i :=
  mul_nonneg (D.scale_nonneg i hi) (D.weight_nonneg i hi)

/-- 分解值非负（双侧非负性）。The value is nonnegative (both endpoints' nonnegativity). -/
theorem value_nonneg (D : FractionalDecomposition ι) : 0 ≤ D.value := by
  unfold value
  exact Finset.sum_nonneg fun i hi => D.term_nonneg hi

/-- 尺度上界（中文）：分解值不超过各尺度之和——权重不超过 1 的直接推论。

Scale bound: the value never exceeds the sum of the scales, a direct
consequence of every weight being at most `1`. -/
theorem value_le_sum_scale (D : FractionalDecomposition ι) :
    D.value ≤ ∑ i ∈ D.I, D.scale i := by
  unfold value
  refine Finset.sum_le_sum fun i hi => ?_
  rw [term]
  calc D.scale i * D.weight i ≤ D.scale i * 1 :=
        mul_le_mul_of_nonneg_left (D.weight_le_one i hi) (D.scale_nonneg i hi)
    _ = D.scale i := mul_one _

/-- 单项为零的刻画（中文）：在尺度为正处，单项为零当且仅当权重为零。

At a positive scale, a term vanishes iff its weight vanishes. -/
theorem term_eq_zero_iff (D : FractionalDecomposition ι) {i : ι} (_hi : i ∈ D.I)
    (hpos : 0 < D.scale i) : D.term i = 0 ↔ D.weight i = 0 := by
  rw [term, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h (ne_of_gt hpos)
    · exact h
  · exact Or.inr

/-- 零值刻画（中文）：各尺度为正时，分解值为零当且仅当每个权重为零。这是「非负项
之和为零则每项为零」在分数分解上的形式，Kasha 判据与 SHG 零点集都归结到它。

Zero-value characterization: when every scale is positive, the value vanishes
iff every weight vanishes — the "a sum of nonnegative terms is zero only if each
term is" lemma in fractional-decomposition form.  Both the Kasha criterion and
the SHG zero set reduce to it. -/
theorem value_eq_zero_iff (D : FractionalDecomposition ι)
    (hpos : ∀ i ∈ D.I, 0 < D.scale i) :
    D.value = 0 ↔ ∀ i ∈ D.I, D.weight i = 0 := by
  unfold value
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i hi => D.term_nonneg hi)]
  constructor
  · intro h i hi
    exact (D.term_eq_zero_iff hi (hpos i hi)).mp (h i hi)
  · intro h i hi
    exact (D.term_eq_zero_iff hi (hpos i hi)).mpr (h i hi)

/-- 饱和刻画（中文）：各尺度为正时，分解值等于尺度之和当且仅当每个权重都取满分 1。
两侧的「极值可达」结论（Kasha：每个高能级纯辐射；SHG：包络在 `ΔkL/2 = π/2` 处达到）
都是它的实例。

Saturation characterization: when every scale is positive, the value equals the
total scale iff every weight is saturated at `1`.  Both endpoints' "the extremum
is attained" results (Kasha: every upper level purely radiative; SHG: the
envelope is attained at `ΔkL/2 = π/2`) are instances of it. -/
theorem value_eq_sum_scale_iff (D : FractionalDecomposition ι)
    (hpos : ∀ i ∈ D.I, 0 < D.scale i) :
    D.value = ∑ i ∈ D.I, D.scale i ↔ ∀ i ∈ D.I, D.weight i = 1 := by
  constructor
  · intro h i hi
    have hsum : (∑ j ∈ D.I, (D.scale j - D.term j)) = 0 := by
      rw [Finset.sum_sub_distrib]
      unfold value at h
      rw [h, sub_self]
    have hnn : ∀ j ∈ D.I, 0 ≤ D.scale j - D.term j := by
      intro j hj
      rw [term]
      nlinarith [D.scale_nonneg j hj, D.weight_le_one j hj]
    have hzero : D.scale i - D.term i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum i hi
    rw [term] at hzero
    have hw : D.scale i * D.weight i = D.scale i * 1 := by
      rw [mul_one]
      linarith
    exact mul_left_cancel₀ (ne_of_gt (hpos i hi)) hw
  · intro h
    unfold value
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [term, h i hi, mul_one]

end FractionalDecomposition

/-! ### 符号映射 1：Kasha 侧实例 / Symbol mapping 1: the Kasha-side instance -/

/-- Kasha 侧分数分解（中文）：把「高能级发射产额」读作分数分解，取
`scale ≡ 1`（无量纲，因此尺度不引入任何物理量）与
`weight n = rad_n/(rad_n+ic_n)`（左端点 `LevelSystem.emissionContribution`），指标集为
`s` 之上的能级 `Kasha.upperLevels s`。左端点的非负性假设 A1/A2 与正性假设 A3 恰好
使尺度非负、权重落在 `[0,1]`（`emissionContribution_nonneg`、`emissionContribution_le_one`）。

Kasha-side fractional decomposition: read the upper-level emission yield as the
value of a fractional decomposition with `scale ≡ 1` (dimensionless, so the
scale carries no physical quantity) and `weight n = rad_n/(rad_n+ic_n)` (the
left endpoint's `LevelSystem.emissionContribution`), indexed by the levels above
`s` (`Kasha.upperLevels s`).  The left endpoint's nonnegativity hypotheses
A1/A2 and positivity A3 are exactly what make the scale nonnegative and the
weights fractions in `[0,1]` (`emissionContribution_nonneg`,
`emissionContribution_le_one`). -/
def kashaDecomposition {N : ℕ} (L : Kasha.LevelSystem N) (s : Fin N) :
    FractionalDecomposition (Fin N) where
  I := Kasha.upperLevels s
  scale := fun _ => 1
  weight := fun n => L.emissionContribution n
  scale_nonneg := fun _ _ => zero_le_one
  weight_nonneg := fun n _ => L.emissionContribution_nonneg n
  weight_le_one := fun n _ => L.emissionContribution_le_one n

/-- 符号映射 1（中文）：分解值正是左端点的高能级发射产额 `upperYield`（不是新量）。

Symbol mapping 1: the value of the decomposition is exactly the left endpoint's
upper-level emission yield `upperYield` (not a new quantity). -/
theorem kashaDecomposition_value {N : ℕ} (L : Kasha.LevelSystem N) (s : Fin N) :
    (kashaDecomposition L s).value = L.upperYield s := by
  unfold FractionalDecomposition.value Kasha.LevelSystem.upperYield
  refine Finset.sum_congr rfl fun n _ => ?_
  show (kashaDecomposition L s).term n = L.emissionContribution n
  rw [FractionalDecomposition.term]
  simp [kashaDecomposition]

/-- Kasha 侧尺度为正（常值 1）。The Kasha-side scale is positive (the constant `1`). -/
theorem kashaDecomposition_scale_pos {N : ℕ} (L : Kasha.LevelSystem N) (s : Fin N) :
    ∀ i ∈ (kashaDecomposition L s).I, 0 < (kashaDecomposition L s).scale i := by
  intro i _
  simp [kashaDecomposition]

/-- 符号映射 1 的尺度分离（中文）：把两侧速率按同一单位共同放大 `c > 0` 倍（即更换速率
单位）不改变任何发射贡献，因而不改变高能级发射产额。这把左端点 `units_conventions` 中
「判据对速率单位的任何一致缩放不变」的约定提升为定理。

Scale separation of symbol mapping 1: rescaling every rate by the same factor
`c > 0` (a change of rate unit) changes no emission contribution, hence no
upper-level emission yield.  This turns the left endpoint's
`units_conventions` claim "the criterion is invariant under any consistent
rescaling of the rate unit" into a theorem. -/
def kashaRescale {N : ℕ} (L : Kasha.LevelSystem N) (c : ℝ) (hc : 0 < c) :
    Kasha.LevelSystem N where
  rad := fun n => c * L.rad n
  ic := fun n => c * L.ic n
  rad_nonneg := fun n => mul_nonneg hc.le (L.rad_nonneg n)
  ic_nonneg := fun n => mul_nonneg hc.le (L.ic_nonneg n)
  total_pos := fun n => by
    have h := L.total_pos n
    have h' : c * L.rad n + c * L.ic n = c * (L.rad n + L.ic n) := by ring
    rw [h']
    exact mul_pos hc h

/-- 速率单位缩放不改变发射贡献。Rate-unit rescaling leaves emission contributions unchanged. -/
theorem kashaRescale_emissionContribution {N : ℕ} (L : Kasha.LevelSystem N) (c : ℝ)
    (hc : 0 < c) (n : Fin N) :
    (kashaRescale L c hc).emissionContribution n = L.emissionContribution n := by
  simp only [Kasha.LevelSystem.emissionContribution, Kasha.LevelSystem.totalDecay,
    kashaRescale]
  rw [show c * L.rad n + c * L.ic n = c * (L.rad n + L.ic n) from by ring]
  exact mul_div_mul_left _ _ (ne_of_gt hc)

/-- 速率单位缩放不改变分数分解的权重（尺度恒为 1，权重不变）。

Rate-unit rescaling leaves the weights of the fractional decomposition unchanged
(the scale is identically `1`, the weight is invariant). -/
theorem kashaDecomposition_weight_rescale {N : ℕ} (L : Kasha.LevelSystem N) (c : ℝ)
    (hc : 0 < c) (s : Fin N) :
    (kashaDecomposition (kashaRescale L c hc) s).weight = (kashaDecomposition L s).weight := by
  funext n
  exact kashaRescale_emissionContribution L c hc n

/-- 速率单位缩放不改变高能级发射产额。Rate-unit rescaling leaves `upperYield` unchanged. -/
theorem kashaRescale_upperYield {N : ℕ} (L : Kasha.LevelSystem N) (c : ℝ)
    (hc : 0 < c) (s : Fin N) :
    (kashaRescale L c hc).upperYield s = L.upperYield s := by
  unfold Kasha.LevelSystem.upperYield
  exact Finset.sum_congr rfl fun n _ => kashaRescale_emissionContribution L c hc n

/-! ### 符号映射 2：SHG 侧实例 / Symbol mapping 2: the SHG-side instance -/

/-- SHG 侧分数分解（卡片原式，中文）：`scale = |η| I₁² L²`、`weight = sinc²(ΔkL/2)`，
指标集为单点。这正是卡片所给强度律 `I₂ = η I₁² L² sinc²(ΔkL/2)` 的分数分解读法；由
`Real.abs_sinc_le_one`，权重落在 `[0,1]`（此处不需要 `Δk ≠ 0`）。

SHG-side fractional decomposition (the card's own form): `scale = |η| I₁² L²` and
`weight = sinc²(ΔkL/2)`, indexed by a single point.  This is precisely the
card's intensity law `I₂ = η I₁² L² sinc²(ΔkL/2)` read as a fractional
decomposition; `Real.abs_sinc_le_one` puts the weight in `[0,1]` (no `Δk ≠ 0`
needed here). -/
def shgDecomposition (eta I1 L dk : ℝ) : FractionalDecomposition Unit where
  I := Finset.univ
  scale := fun _ => |eta| * I1 ^ 2 * L ^ 2
  weight := fun _ => (Real.sinc (dk * L / 2)) ^ 2
  scale_nonneg := fun _ _ =>
    mul_nonneg (mul_nonneg (abs_nonneg eta) (sq_nonneg I1)) (sq_nonneg L)
  weight_nonneg := fun _ _ => sq_nonneg _
  weight_le_one := fun _ _ => (sq_le_one_iff_abs_le_one _).mpr (Real.abs_sinc_le_one _)

/-- SHG 侧分数分解（失配包络形式，中文）：`scale = |η| I₁² 4/Δk²`（与 `L` 无关的包络）、
`weight = sin²(ΔkL/2)`。在 `Δk ≠ 0` 时这是卡片强度律的等价改写（右端点
`shgIntensity_eq_sin_form`），正是右端点有界性定理所用的形式。

SHG-side fractional decomposition (mismatch-envelope form): `scale = |η| I₁² 4/Δk²`
(the `L`-independent envelope) and `weight = sin²(ΔkL/2)`.  For `Δk ≠ 0` this is
an equivalent rewriting of the card's intensity law (the right endpoint's
`shgIntensity_eq_sin_form`), and it is exactly the form the right endpoint's
boundedness theorem uses. -/
def shgMismatchDecomposition (eta I1 dk L : ℝ) : FractionalDecomposition Unit where
  I := Finset.univ
  scale := fun _ => |eta| * I1 ^ 2 * (4 / dk ^ 2)
  weight := fun _ => (Real.sin (dk * L / 2)) ^ 2
  scale_nonneg := fun _ _ =>
    mul_nonneg (mul_nonneg (abs_nonneg eta) (sq_nonneg I1))
      (div_nonneg (by norm_num) (sq_nonneg dk))
  weight_nonneg := fun _ _ => sq_nonneg _
  weight_le_one := fun _ _ => Real.sin_sq_le_one _

/-- 符号映射 2（中文）：卡片原式分解的值正是右端点二次谐波强度的绝对值
（强度本身可因 `η < 0` 为负，故取绝对值；这不在数值上改变零点集）。

Symbol mapping 2: the value of the card-form decomposition is exactly the
absolute value of the right endpoint's second-harmonic intensity (the intensity
itself may be negative when `η < 0`, hence the absolute value; this does not
change the zero set). -/
theorem shgDecomposition_value (eta I1 L dk : ℝ) :
    (shgDecomposition eta I1 L dk).value = |SHG.shgIntensity eta I1 L dk| := by
  have hval : (shgDecomposition eta I1 L dk).value =
      (|eta| * I1 ^ 2 * L ^ 2) * (Real.sinc (dk * L / 2)) ^ 2 := by
    unfold FractionalDecomposition.value FractionalDecomposition.term shgDecomposition
    simp
  rw [hval]
  have h1 : (0 : ℝ) ≤ I1 ^ 2 := sq_nonneg I1
  have h2 : (0 : ℝ) ≤ L ^ 2 := sq_nonneg L
  have h3 : (0 : ℝ) ≤ (Real.sinc (dk * L / 2)) ^ 2 := sq_nonneg _
  unfold SHG.shgIntensity
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3]

/-- 符号映射 2'（中文）：失配包络分解的值同样是右端点强度的绝对值，`Δk ≠ 0` 时成立
（由右端点 `shgIntensity_eq_sin_form`）。

Symbol mapping 2': the value of the mismatch-envelope decomposition is likewise
the absolute intensity, valid for `Δk ≠ 0` by the right endpoint's
`shgIntensity_eq_sin_form`. -/
theorem shgMismatchDecomposition_value (eta I1 dk L : ℝ) (hdk : dk ≠ 0) :
    (shgMismatchDecomposition eta I1 dk L).value = |SHG.shgIntensity eta I1 L dk| := by
  have hval : (shgMismatchDecomposition eta I1 dk L).value =
      (|eta| * I1 ^ 2 * (4 / dk ^ 2)) * (Real.sin (dk * L / 2)) ^ 2 := by
    unfold FractionalDecomposition.value FractionalDecomposition.term
      shgMismatchDecomposition
    simp
  rw [hval, SHG.shgIntensity_eq_sin_form eta I1 dk L hdk]
  have h1 : (0 : ℝ) ≤ I1 ^ 2 := sq_nonneg I1
  have h2 : (0 : ℝ) ≤ 4 / dk ^ 2 := div_nonneg (by norm_num) (sq_nonneg dk)
  have h3 : (0 : ℝ) ≤ (Real.sin (dk * L / 2)) ^ 2 := sq_nonneg _
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3]

/-- 尺度分离的 SHG 侧（中文）：SHG 分数分解的权重与尺度参数 `η`、`I₁` 无关——改变
振幅只改变尺度，不改变无量纲分数。这与 Kasha 侧「权重与速率单位无关」是同一条尺度
分离性质。

SHG-side scale separation: the weight of the SHG fractional decomposition does
not depend on the amplitude parameters `η` and `I₁` — changing the amplitude
changes only the scale, never the dimensionless fraction.  This is the same
scale-separation property as the Kasha side's "the weight is independent of the
rate unit". -/
theorem shgDecomposition_weight_independent (eta I1 eta' I1' L dk : ℝ) :
    (shgDecomposition eta I1 L dk).weight = (shgDecomposition eta' I1' L dk).weight :=
  rfl

end

end ChemRelation

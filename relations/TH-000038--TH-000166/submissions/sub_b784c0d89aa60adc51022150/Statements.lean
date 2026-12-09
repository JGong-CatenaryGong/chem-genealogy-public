/-
  ChemRelation — 关系工件 / relation artifact
  TH-000038 (Stern–Volmer Quenching) × TH-000166 (Beer–Lambert Absorption Law)

  Statements.lean — 主声明 `ChemRelation.Result`、相容性边界与具体见证
  / main declaration `ChemRelation.Result`, compatibility boundaries and
  concrete witnesses

  【中文】关系结论：**条件组合（conditionalComposition）**。在候选空间内，把
  Stern–Volmer 模型放进"猝灭剂同时是激发波长下唯一吸收体"的实验几何，则左卡的
  动态猝灭因子 `I0/I` 与右卡的 Beer–Lambert 吸光度 `A` 组合成一条双方都没有单独
  陈述的定律：表观（未校正的）比值等于 `(1 + K_SV q) · 10^{A}`，其中
  `A = ε b q` 正是右卡主定理给出的吸光度。组合恒等式在 `A = 0`（光学薄极限、
  无吸收）时精确退化为纯 Stern–Volmer 定律；在 `A > 0` 时严格大于纯 SV 读数，
  这既是内滤伪影的定量形式，也是两理论可区分性的见证。

  [English] Relation conclusion: **conditional composition**. Inside the
  candidate space, when the Stern–Volmer model is placed in the experimental
  geometry where the quencher is the only absorber at the excitation wavelength,
  the left card's dynamic quenching factor `I0/I` and the right card's
  Beer–Lambert absorbance `A` compose into a law that neither card states on its
  own: the apparent (uncorrected) ratio equals `(1 + K_SV q) · 10^{A}`, where
  `A = ε b q` is exactly the absorbance delivered by the right card's main
  theorem. The composition reduces exactly to the pure Stern–Volmer law at
  `A = 0` (optically thin limit, no absorption) and is strictly larger than the
  pure SV reading when `A > 0`, which is both the quantitative form of the
  inner-filter artefact and the witness that the two theories are
  distinguishable.
-/
import Definitions

namespace ChemRelation

open ChemLean.Kernel

noncomputable section

/-! ## Inner-filter algebra / 内滤代数 -/

/-- 【中文】`10^{-A}` 的倒数是 `10^{A}`：透射比与内滤因子互逆。

[English] The inverse of `10^{-A}` is `10^{A}`: transmittance and the
inner-filter factor are mutually inverse. -/
theorem inv_ten_pow_neg (A : ℝ) : ((10 : ℝ) ^ (-A))⁻¹ = (10 : ℝ) ^ A := by
  rw [Real.rpow_neg (x := 10) (by norm_num : (0 : ℝ) ≤ 10) A]
  exact inv_inv _

/-- 【中文】表观比值的内滤形式：若透射比为 `T = 10^{-A}`，则
`observedRatio = sternVolmerRatio * 10^{A}`。

[English] Inner-filter form of the apparent ratio: for transmittance
`T = 10^{-A}`, `observedRatio = sternVolmerRatio * 10^{A}`. -/
theorem observedRatio_pow (k0 kq q A : ℝ) :
    observedRatio k0 kq q ((10 : ℝ) ^ (-A))
      = SternVolmer.sternVolmerRatio k0 kq q * (10 : ℝ) ^ A := by
  unfold observedRatio
  rw [div_eq_mul_inv, inv_ten_pow_neg]

/-! ## Main declaration / 主声明 -/

/-- 【中文】**关系主定理（条件组合）**：设左卡的本征衰变率 `k0 ≠ 0`、猝灭速率
常数 `kq`、猝灭剂浓度 `q`；右卡的单色光束 `P` 在光程 `[0,b]` 上满足
`P' = -(α q) P`（`dP/P = -α q dx`），入射功率 `P(0) > 0`，`α ≥ 0`，`b > 0`。
令 `A = ε b q = (α/ln 10) b q` 为 kernel 接口 `Beer.interface α b` 的吸光度。则

1. 表观比值满足组合定律
   `observedRatio k0 kq q (P b / P 0) = sternVolmerRatio k0 kq q * 10^{A}`；
2. 该 `A` 同时就是右卡主定理的吸光度读数
   `decadicAbsorbance (P 0) (P b) = A`；
3. 左卡主恒等式 `sternVolmerRatio k0 kq q = 1 + K_SV q` 成立。

三项合起来说明：两侧形式化描述的是同一台实验的两个因子，组合结论
`(I0/I)_app = (1 + K_SV q)·10^{ε b q}` 不属于任何一侧单独陈述。

[English] **Main relation theorem (conditional composition)**: let the left
card have intrinsic decay rate `k0 ≠ 0`, quenching rate constant `kq` and
quencher concentration `q`; let the right card's monochromatic beam `P` satisfy
`P' = -(α q) P` (i.e. `dP/P = -α q dx`) on the path `[0,b]`, with incident
power `P(0) > 0`, `α ≥ 0` and `b > 0`. Let `A = ε b q = (α/ln 10) b q` be the
absorbance of the kernel interface `Beer.interface α b`. Then

1. the apparent ratio satisfies the composed law
   `observedRatio k0 kq q (P b / P 0) = sternVolmerRatio k0 kq q * 10^{A}`;
2. this `A` is exactly the right card's absorbance reading
   `decadicAbsorbance (P 0) (P b) = A`;
3. the left card's main identity `sternVolmerRatio k0 kq q = 1 + K_SV q` holds.

Together the three items say that the two formalizations describe two factors of
one experiment, and the composed conclusion
`(I0/I)_app = (1 + K_SV q)·10^{ε b q}` is stated by neither card alone. -/
theorem Result {P : ℝ → ℝ} {k0 kq α b q : ℝ}
    (hα : 0 ≤ α) (hb : 0 < b) (hP0 : 0 < P 0) (hk0 : k0 ≠ 0)
    (hlaw : Beer.attenuationLaw P (α * q) b) :
    observedRatio k0 kq q (P b / P 0)
        = SternVolmer.sternVolmerRatio k0 kq q
          * (10 : ℝ) ^ ((Beer.interface α b hα hb).absorbance q)
      ∧ Beer.decadicAbsorbance (P 0) (P b) = (Beer.interface α b hα hb).absorbance q
      ∧ SternVolmer.sternVolmerRatio k0 kq q
        = 1 + SternVolmer.sternVolmerConstant k0 kq * q := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Beer.transmittance_pow (P := P) (α := α) (b := b) (C := q) hα hb hP0 hlaw]
    exact observedRatio_pow k0 kq q ((Beer.interface α b hα hb).absorbance q)
  · exact Beer.beer_lambert_law (P := P) (α := α) (b := b) (C := q) hα hb hP0 hlaw
  · exact SternVolmer.sternVolmer_ratio_eq k0 kq q hk0

/-! ## The measurement model of BP3 / BP3 的测量模型 -/

/-- 【中文】桥前提 BP3 的代数落点：用 `q` 与 `q = 0` 两次测量强度之比定义的"表观
比值"，正好等于 `observedRatio`（`T = PT/P0` 为样品在 `q` 处的透射比）。因此 BP3
不是额外的物理假设，而是"固定几何下探测强度正比于激发光透射比"这一测量模型的
定义性结果。

[English] Algebraic landing point of bridge premise BP3: the "apparent ratio" formed
from the measured intensities at `q` and at `q = 0` is exactly `observedRatio`
(with `T = PT/P0` the sample transmittance at `q`). Hence BP3 is not an extra
physical assumption but a definitional consequence of the measurement model
"at fixed geometry the detected intensity is proportional to the excitation
transmittance". -/
theorem measuredIntensity_ratio {I0 k0 kq q P0 PT : ℝ}
    (hI0 : I0 ≠ 0) (hP0 : P0 ≠ 0) (hk0 : k0 ≠ 0) :
    measuredIntensity I0 k0 kq 0 P0 P0 / measuredIntensity I0 k0 kq q P0 PT
      = observedRatio k0 kq q (PT / P0) := by
  have hsv0 : SternVolmer.sternVolmerRatio k0 kq 0 = 1 := by
    rw [SternVolmer.sternVolmer_ratio_eq k0 kq 0 hk0]
    ring
  unfold measuredIntensity observedRatio
  rw [hsv0, div_self hP0, mul_one, div_one]
  calc I0 / (I0 * (PT / P0) / SternVolmer.sternVolmerRatio k0 kq q)
      = I0 * SternVolmer.sternVolmerRatio k0 kq q / (I0 * (PT / P0)) :=
        div_div_eq_mul_div _ _ _
    _ = SternVolmer.sternVolmerRatio k0 kq q / (PT / P0) := mul_div_mul_left _ _ hI0

/-! ## Regime limit / 光学薄极限 -/

/-- 【中文】**光学薄极限（regimeLimit 侧面）**：若 `α = 0`（样品在激发波长下不
吸收，`A = 0`），则表观比值精确等于纯 Stern–Volmer 比值——左卡是右卡透明极限
`A → 0` 下的精确退化。

[English] **Optically thin limit**: if `α = 0` (the sample does not absorb at the
excitation wavelength, `A = 0`), the apparent ratio equals the pure
Stern–Volmer ratio exactly: the left card is the exact degeneration of the
composition in the transparent limit `A → 0`. -/
theorem thin_limit {P : ℝ → ℝ} {k0 kq α b q : ℝ}
    (hα0 : α = 0) (hb : 0 ≤ b) (hP0 : 0 < P 0)
    (hlaw : Beer.attenuationLaw P (α * q) b) :
    observedRatio k0 kq q (P b / P 0) = SternVolmer.sternVolmerRatio k0 kq q := by
  subst hα0
  have hb' : b ∈ Set.Icc 0 b := Set.right_mem_Icc.mpr hb
  have hs : P b = P 0 := by
    have h := Beer.solution hlaw b hb'
    simpa using h
  rw [hs]
  unfold observedRatio
  rw [div_self (ne_of_gt hP0), div_one]

/-! ## Distinguishability / 可区分性 -/

/-- 【中文】**严格放大**：若 `k0 > 0`、`kq ≥ 0`、`q ≥ 0` 且 `A > 0`，则表观比值
严格大于纯 SV 比值——内滤伪影把读数单向放大，因此两理论在该区域可区分。

[English] **Strict inflation**: if `k0 > 0`, `kq ≥ 0`, `q ≥ 0` and `A > 0`, the
apparent ratio is strictly larger than the pure SV ratio: the inner-filter
artefact inflates the reading one-sidedly, so the two theories are
distinguishable in this regime. -/
theorem innerFilter_strict {k0 kq q A : ℝ}
    (hk0 : 0 < k0) (hkq : 0 ≤ kq) (hq : 0 ≤ q) (hA : 0 < A) :
    SternVolmer.sternVolmerRatio k0 kq q
      < observedRatio k0 kq q ((10 : ℝ) ^ (-A)) := by
  rw [observedRatio_pow]
  have hpos : 0 < SternVolmer.sternVolmerRatio k0 kq q := by
    rw [SternVolmer.sternVolmer_ratio_eq k0 kq q (ne_of_gt hk0)]
    have hnonneg : 0 ≤ SternVolmer.sternVolmerConstant k0 kq * q :=
      mul_nonneg (div_nonneg hkq (le_of_lt hk0)) hq
    linarith
  have hgt : (1 : ℝ) < (10 : ℝ) ^ A := Real.one_lt_rpow (by norm_num) hA
  calc SternVolmer.sternVolmerRatio k0 kq q
      = SternVolmer.sternVolmerRatio k0 kq q * 1 := by ring
    _ < SternVolmer.sternVolmerRatio k0 kq q * (10 : ℝ) ^ A :=
        mul_lt_mul_of_pos_left hgt hpos

/-- 【中文】**可区分性**：在 `A > 0` 时内滤读数与纯 SV 读数不相等，故两理论
不可互相替代。

[English] **Distinguishability**: for `A > 0` the inner-filter reading differs
from the pure SV reading, so the two theories are not interchangeable. -/
theorem observable_distinguishable {k0 kq q A : ℝ}
    (hk0 : 0 < k0) (hkq : 0 ≤ kq) (hq : 0 ≤ q) (hA : 0 < A) :
    observedRatio k0 kq q ((10 : ℝ) ^ (-A)) ≠ SternVolmer.sternVolmerRatio k0 kq q :=
  ne_of_gt (innerFilter_strict hk0 hkq hq hA)

/-- 【中文】**排除点（只有吸收、没有猝灭剂）**：`q = 0` 时纯 SV 比值为 1，而
表观比值仍为 `10^{A} ≠ 1`。若把任意吸收体误当作猝灭剂，就会读出一个"假猝灭"，
因此桥前提 BP1/BP2 不能被删除。

[English] **Exclusion point (absorbance without quencher)**: at `q = 0` the pure
SV ratio is 1 while the apparent ratio is still `10^{A} ≠ 1`. Mistaking an
arbitrary absorber for the quencher produces a "fake quenching" reading, so the
bridge premises BP1/BP2 cannot be dropped. -/
theorem boundary_inner_filter_mimics_quenching {A : ℝ} (hA : 0 < A) :
    SternVolmer.sternVolmerRatio 2 3 0 = 1 ∧
      observedRatio 2 3 0 ((10 : ℝ) ^ (-A)) ≠ 1 := by
  have hsv : SternVolmer.sternVolmerRatio 2 3 0 = 1 := by
    norm_num [SternVolmer.sternVolmerRatio, SternVolmer.totalDecayRate]
  refine ⟨hsv, ?_⟩
  rw [observedRatio_pow, hsv, one_mul]
  have hgt : (1 : ℝ) < (10 : ℝ) ^ A := Real.one_lt_rpow (by norm_num) hA
  exact ne_of_gt hgt

/-! ## Concrete witnesses / 具体见证 -/

/-- 【中文】具体见证（纯代数形式）：`k0 = 2`、`kq = 3`、`q = 1`、`A = 1` 时
表观比值为 `25`，即 `(1 + 3/2) · 10 = 25`。

[English] Concrete witness (algebraic form): for `k0 = 2`, `kq = 3`, `q = 1`
and `A = 1` the apparent ratio is `25`, i.e. `(1 + 3/2) · 10 = 25`. -/
theorem witness_value :
    observedRatio 2 3 1 ((10 : ℝ) ^ (-(1 : ℝ))) = 25 := by
  rw [observedRatio_pow, Real.rpow_one]
  norm_num [SternVolmer.sternVolmerRatio, SternVolmer.totalDecayRate]

/-- 【中文】具体见证（完整模型）：取指数参考光束
`P(x) = e^{-x ln 10}`（即 `α = ln 10`、`b = 1`、`q = 1`），入射功率为 1，则
`P(1)/P(0) = 10^{-1}`，内滤吸光度 `A = 1`，表观比值 `= 25`。这说明主定理的
假设非空、结论非平凡。

[English] Concrete witness (full model): take the exponential reference beam
`P(x) = e^{-x ln 10}` (so `α = ln 10`, `b = 1`, `q = 1`) with unit incident
power; then `P(1)/P(0) = 10^{-1}`, the inner-filter absorbance is `A = 1`, and
the apparent ratio is `25`. Hence the hypotheses of the main theorem are
satisfiable and its conclusion is non-vacuous. -/
theorem witness_beam :
    observedRatio 2 3 1
        (Beer.expBeam 1 (Real.log 10) 1 / Beer.expBeam 1 (Real.log 10) 0) = 25 := by
  have hα : (0 : ℝ) ≤ Real.log 10 := le_of_lt (Real.log_pos (by norm_num))
  have hb : (0 : ℝ) < 1 := by norm_num
  have hP0 : (0 : ℝ) < Beer.expBeam 1 (Real.log 10) 0 := by
    rw [Beer.expBeam_zero]
    norm_num
  have hlaw : Beer.attenuationLaw (Beer.expBeam 1 (Real.log 10)) (Real.log 10 * 1) 1 := by
    simpa using Beer.expBeam_satisfies_law 1 (Real.log 10) 1
  have hres := (Result (P := Beer.expBeam 1 (Real.log 10)) (k0 := 2) (kq := 3)
    (α := Real.log 10) (b := 1) (q := 1) hα hb hP0 (by norm_num) hlaw).1
  have hA : (Beer.interface (Real.log 10) 1 hα hb).absorbance 1 = 1 := by
    rw [Beer.interface_absorbance, mul_one, mul_one, div_self (Beer.log_ten_ne_zero)]
  rw [hres, hA, Real.rpow_one]
  norm_num [SternVolmer.sternVolmerRatio, SternVolmer.totalDecayRate]

/-- 【中文】见证的假设可满足性：`0 ≤ ln 10`、`0 < 1`、`0 < P(0)`、`2 ≠ 0`，
并且参考光束确实满足衰减定律。

[English] Satisfiability of the hypotheses in the witness: `0 ≤ ln 10`,
`0 < 1`, `0 < P(0)`, `2 ≠ 0`, and the reference beam does satisfy the
attenuation law. -/
theorem witness_hypotheses :
    (0 : ℝ) ≤ Real.log 10 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < Beer.expBeam 1 (Real.log 10) 0
      ∧ (2 : ℝ) ≠ 0
      ∧ Beer.attenuationLaw (Beer.expBeam 1 (Real.log 10)) (Real.log 10 * 1) 1 := by
  refine ⟨le_of_lt (Real.log_pos (by norm_num)), by norm_num, ?_, by norm_num, ?_⟩
  · rw [Beer.expBeam_zero]; norm_num
  · simpa using Beer.expBeam_satisfies_law 1 (Real.log 10) 1

/-! ## Linearity reading of both cards / 两卡的线性读法 -/

/-- 【中文】左卡的响应关于浓度是仿射的，截距为 1：
`sternVolmerRatio - 1 = K_SV * q`。

[English] The left card's response is affine in concentration with intercept 1:
`sternVolmerRatio - 1 = K_SV * q`. -/
theorem sv_excess_linear (k0 kq q : ℝ) (hk0 : k0 ≠ 0) :
    SternVolmer.sternVolmerRatio k0 kq q - 1
      = SternVolmer.sternVolmerConstant k0 kq * q := by
  rw [SternVolmer.sternVolmer_ratio_eq k0 kq q hk0]
  ring

/-- 【中文】右卡的响应关于浓度是仿射的，截距为 0：`absorbance = (ε b) * C`。

[English] The right card's response is affine in concentration with intercept 0:
`absorbance = (ε b) * C`. -/
theorem bl_absorbance_linear (B : BeerLambertInterface) (C : ℝ) :
    B.absorbance C = (B.molarAbsorptivity * B.pathLength) * C := by
  rw [BeerLambertInterface.absorbance]

end

end ChemRelation

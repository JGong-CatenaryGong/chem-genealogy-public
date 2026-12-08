/-
  Theory TH-000099 — KAPPA2 — Förster Orientation Factor and Isotropic Average
  （Förster取向因子及各向同性平均）
  Statements.lean — 公开定理接口 / public theorem interface for the card

  【中文】本模块是面向关系分析与人阅读的陈述层，逐句对应 Theory Card：
  1. 取向因子的定义：$\kappa=\hat\mu_D\cdot\hat\mu_A-3(\hat\mu_D\cdot\hat R)(\hat\mu_A\cdot\hat R)$
     （`kappa_def`，定义展开接口）；
  2. 精确界：对单位矢量 $0\le\kappa^2\le4$（`kappa_sq_bounds`、`kappa_sq_le_four`、
     `abs_kappa_le_two`）；
  3. 上界可达：两偶极均与 $\hat R$ 共线时 $\kappa^2=4$（`kappa_collinear_sq`、
     `upper_bound_attained`）；
  4. 零点：适当正交构型使 $\kappa=0$（`kappa_eq_zero_of_orthogonal`、`zero_attained_orthogonal`）；
  5. 主定理：两偶极取向独立且在球面上均匀分布时 $\langle\kappa^2\rangle=2/3$
     （`isotropicAverage_eq_two_thirds`，等价的显式积分形式 `isotropic_average`）；
  6. 适用范围：该平均不适用于定向、转动受限或取向相关的对
     （`orientationAverage_oriented`、`orientationAverage_pinned`、`orientationAverage_correlated`
     及汇总 `isotropic_value_not_universal`、`non_isotropic_averages`、`non_isotropic_averages_ne`）。

  [English] This module is the statement layer for relation analysis and human readers,
  mirroring the Theory Card sentence by sentence:
  1. definition of the orientation factor,
     $\kappa=\hat\mu_D\cdot\hat\mu_A-3(\hat\mu_D\cdot\hat R)(\hat\mu_A\cdot\hat R)$
     (`kappa_def`, a definitional-unfolding interface);
  2. exact bounds: $0\le\kappa^2\le4$ for unit vectors (`kappa_sq_bounds`, `kappa_sq_le_four`,
     `abs_kappa_le_two`);
  3. the upper bound is attained: $\kappa^2=4$ when both dipoles are collinear with $\hat R$
     (`kappa_collinear_sq`, `upper_bound_attained`);
  4. zero: appropriate orthogonal configurations give $\kappa=0$
     (`kappa_eq_zero_of_orthogonal`, `zero_attained_orthogonal`);
  5. main theorem: with independent uniform dipole orientations $\langle\kappa^2\rangle=2/3$
     (`isotropicAverage_eq_two_thirds`, with the explicit-integral form `isotropic_average`);
  6. range of validity: the average does not apply to oriented, rotationally restricted, or
     orientation-correlated pairs (`orientationAverage_oriented`, `orientationAverage_pinned`,
     `orientationAverage_correlated`, summarized in `isotropic_value_not_universal`,
     `non_isotropic_averages`, `non_isotropic_averages_ne`).
-/
import Proofs

open MeasureTheory Set Metric
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Kappa2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Definition

/-- 【中文】取向因子的定义展开：
$\kappa=\hat\mu_D\cdot\hat\mu_A-3(\hat\mu_D\cdot\hat R)(\hat\mu_A\cdot\hat R)$。这只是定义接口，
不是实质定理。

[English] Definitional unfolding of the orientation factor:
$\kappa=\hat\mu_D\cdot\hat\mu_A-3(\hat\mu_D\cdot\hat R)(\hat\mu_A\cdot\hat R)$. This is only a
definitional interface, not a substantive theorem. -/
theorem kappa_def (μD μA R : E) :
    kappa μD μA R = ⟪μD, μA⟫ - 3 * ⟪μD, R⟫ * ⟪μA, R⟫ := rfl

end Definition

section Bounds

/-- 【中文】取向因子的精确界（卡片第二句）：对单位矢量 $\hat\mu_D$、$\hat\mu_A$、$\hat R$，
$0\le\kappa^2\le4$。

[English] Exact bounds of the orientation factor (second sentence of the card): for unit
vectors $\hat\mu_D$, $\hat\mu_A$, $\hat R$, $0\le\kappa^2\le4$. -/
theorem kappa_sq_bounds {μD μA R : E} (hμD : ‖μD‖ = 1) (hμA : ‖μA‖ = 1) (hR : ‖R‖ = 1) :
    0 ≤ kappa μD μA R ^ 2 ∧ kappa μD μA R ^ 2 ≤ 4 :=
  ⟨kappa_sq_nonneg μD μA R, kappa_sq_le_four μD μA R hμD hμA hR⟩

/-- 【中文】上界的等价形式：$|\kappa|\le2$。

[English] Equivalent form of the upper bound: $|\kappa|\le2$. -/
theorem abs_kappa_le_two {μD μA R : E} (hμD : ‖μD‖ = 1) (hμA : ‖μA‖ = 1) (hR : ‖R‖ = 1) :
    |kappa μD μA R| ≤ 2 := by
  have h : kappa μD μA R ^ 2 ≤ (2 : ℝ) ^ 2 := by
    norm_num
    exact kappa_sq_le_four μD μA R hμD hμA hR
  simpa using sq_le_sq.mp h

end Bounds

section Attainment

/-- 【中文】上界可达（卡片第三句）：两偶极均与 $\hat R$ 共线，即 $\hat\mu_D=a\hat R$、
$\hat\mu_A=b\hat R$（$a,b\in\{\pm1\}$）时，$\kappa^2=4$。此时 $\kappa=-2ab$。

[English] The upper bound is attained (third sentence of the card): when both dipoles are
collinear with $\hat R$, i.e. $\hat\mu_D=a\hat R$ and $\hat\mu_A=b\hat R$ with
$a,b\in\{\pm1\}$, $\kappa^2=4$. In this case $\kappa=-2ab$. -/
theorem upper_bound_attained_collinear (R : E) (hR : ‖R‖ = 1) (a b : ℝ)
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    ‖a • R‖ = 1 ∧ ‖b • R‖ = 1 ∧ kappa (a • R) (b • R) R ^ 2 = 4 := by
  have h1 : |a| = 1 := by nlinarith [sq_abs a, abs_nonneg a]
  have h2 : |b| = 1 := by nlinarith [sq_abs b, abs_nonneg b]
  refine ⟨?_, ?_, kappa_collinear_sq R hR a b ha hb⟩ <;>
  · simp only [norm_smul, Real.norm_eq_abs, h1, h2, hR, mul_one]

/-- 【中文】上界可达的存在形式：对任意单位矢量 $\hat R$，存在单位偶极方向使 $\kappa^2=4$
（例如都取 $\hat R$）。

[English] Existential form of attainment of the upper bound: for any unit vector $\hat R$
there are unit dipole directions with $\kappa^2=4$ (for instance both equal to $\hat R$). -/
theorem upper_bound_attained (R : E) (hR : ‖R‖ = 1) :
    ∃ μD μA : E, ‖μD‖ = 1 ∧ ‖μA‖ = 1 ∧ kappa μD μA R ^ 2 = 4 :=
  ⟨R, R, hR, hR, kappa_self_sq R hR⟩

/-- 【中文】零点的具体见证：存在单位方向 $\hat\mu_D=e_0$、$\hat\mu_A=e_1$、$\hat R=e_2$，
两两正交，使 $\kappa=0$。

[English] A concrete witness of the zero: the unit directions $\hat\mu_D=e_0$, $\hat\mu_A=e_1$,
$\hat R=e_2$ are mutually orthogonal and give $\kappa=0$. -/
theorem zero_attained_orthogonal :
    ∃ μD μA R : Dir, ‖μD‖ = 1 ∧ ‖μA‖ = 1 ∧ ‖R‖ = 1 ∧ ⟪μD, μA⟫ = 0 ∧ ⟪μA, R⟫ = 0 ∧
      kappa μD μA R = 0 :=
  ⟨axis 0, axis 1, axis 2, axis_norm 0, axis_norm 1, axis_norm 2,
    axis_inner_of_ne (by decide), axis_inner_of_ne (by decide), kappa_axis_zero⟩

end Attainment

section IsotropicAverage

/-- 【中文】主定理的显式积分形式：
$\int_{S^2}\int_{S^2}\kappa(u,v,\hat R)^2\,d\sigma(v)\,d\sigma(u)=2/3$，其中 $\sigma$ 为
`uniformSphere`。

[English] Explicit integral form of the main theorem:
$\int_{S^2}\int_{S^2}\kappa(u,v,\hat R)^2\,d\sigma(v)\,d\sigma(u)=2/3$, where $\sigma$ is
`uniformSphere`. -/
theorem isotropic_average (R : Dir) (hR : ‖R‖ = 1) :
    (∫ p : Sphere × Sphere, (kappa (p.1 : Dir) (p.2 : Dir) R) ^ 2
      ∂(uniformSphere.prod uniformSphere)) = 2 / 3 :=
  isotropicAverage_eq_two_thirds R hR

/-- 【中文】主定理对具体轴 $e_2$ 的取值。

[English] The main theorem evaluated on the concrete axis $e_2$. -/
theorem isotropicAverage_axis_two_thirds : isotropicAverage (axis 2) = 2 / 3 :=
  isotropicAverage_eq_two_thirds _ (axis_norm 2)

/-- 【中文】固定受体取向后对给体取向的平均：$\int\kappa(u,v,\hat R)^2\,d\sigma(u)
=\bigl(1+3(v\cdot\hat R)^2\bigr)/3$。这是主定理证明的核心一步，也可单独用于关系分析。

[English] The average over the donor orientation with the acceptor orientation fixed:
$\int\kappa(u,v,\hat R)^2\,d\sigma(u)=\bigl(1+3(v\cdot\hat R)^2\bigr)/3$. This is the key step of
the proof of the main theorem and can also be used on its own in relation analysis. -/
theorem conditional_average (v : Sphere) (R : Dir) (hR : ‖R‖ = 1) :
    (∫ u : Sphere, (kappa (u : Dir) (v : Dir) R) ^ 2 ∂uniformSphere)
      = (1 + 3 * ⟪(v : Dir), R⟫ ^ 2) / 3 := by
  have hk : ∀ u : Sphere, (kappa (u : Dir) (v : Dir) R) ^ 2
      = ⟪(u : Dir), (v : Dir) - (3 * ⟪(v : Dir), R⟫) • R⟫ ^ 2 := fun u => by
    rw [kappa_eq_inner]
  rw [integral_congr_ae (Filter.Eventually.of_forall hk), second_moment,
    norm_axial_sq _ _ (norm_coe_sphere v) hR]

end IsotropicAverage

section RangeOfValidity

/-- 【中文】各向同性值并非普适（卡片最后一句）：存在概率测度 `ρ`（例如定向对），使
`orientationAverage ρ (axis 2) ≠ 2/3`。因此对非各向同性分布必须保留实际角分布。

[English] The isotropic value is not universal (last sentence of the card): there is a
probability measure `ρ` (for instance an oriented pair) with
`orientationAverage ρ (axis 2) ≠ 2/3`. Hence for non-isotropic distributions the actual angular
distribution must be retained. -/
theorem isotropic_value_not_universal :
    ∃ ρ : Measure (Sphere × Sphere), IsProbabilityMeasure ρ ∧
      orientationAverage ρ (axis 2) ≠ 2 / 3 := by
  refine ⟨Measure.dirac (mkSphere (axis 2) (axis_norm 2), mkSphere (axis 2) (axis_norm 2)),
    Measure.dirac.isProbabilityMeasure, ?_⟩
  exact orientationAverage_oriented_ne _ (axis_norm 2)

/-- 【中文】三类非各向同性的分布都不给出 $2/3$：定向对给出 $4$，转动受限的受体给出
$4/3$，取向相关对给出 $4/3$。

[English] None of the three non-isotropic laws gives $2/3$: the oriented pair gives $4$, the
rotationally restricted acceptor gives $4/3$, and the orientation-correlated pair gives
$4/3$. -/
theorem non_isotropic_averages (R : Dir) (hR : ‖R‖ = 1) :
    orientationAverage (Measure.dirac (mkSphere R hR, mkSphere R hR)) R = 4 ∧
      orientationAverage (uniformSphere.prod (Measure.dirac (mkSphere R hR))) R = 4 / 3 ∧
      orientationAverage (correlatedLaw R hR) R = 4 / 3 :=
  ⟨orientationAverage_oriented R hR, orientationAverage_pinned R hR,
    orientationAverage_correlated R hR⟩

/-- 【中文】卡片最后一句的直接形式：对任意单位矢量 $\hat R$，定向对、转动受限的受体、
取向相关对三类的平均都不等于 $2/3$。

[English] Direct form of the last sentence of the card: for every unit vector $\hat R$, the
averages of all three classes — oriented pair, rotationally restricted acceptor, and
orientation-correlated pair — differ from $2/3$. -/
theorem non_isotropic_averages_ne (R : Dir) (hR : ‖R‖ = 1) :
    orientationAverage (Measure.dirac (mkSphere R hR, mkSphere R hR)) R ≠ 2 / 3 ∧
      orientationAverage (uniformSphere.prod (Measure.dirac (mkSphere R hR))) R ≠ 2 / 3 ∧
      orientationAverage (correlatedLaw R hR) R ≠ 2 / 3 :=
  ⟨orientationAverage_oriented_ne R hR, orientationAverage_pinned_ne R hR,
    orientationAverage_correlated_ne R hR⟩

end RangeOfValidity

end Kappa2

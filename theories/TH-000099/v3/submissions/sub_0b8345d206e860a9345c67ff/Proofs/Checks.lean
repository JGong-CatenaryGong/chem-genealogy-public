/-
  Theory TH-000099 — KAPPA2 — Förster Orientation Factor and Isotropic Average
  （Förster取向因子及各向同性平均）
  Proofs/Checks.lean — 非空性与非平凡性检查 / non-emptiness and non-triviality checks

  【中文】本模块用具体计算说明各主定理不是定义展开，且假设不是空洞的：
  * `exists_unit_dir`、`uniformSphere_ne_zero`：模型非空，均匀测度非退化；
  * `first_moment_zero`：均匀测度的一阶矩为零（对径对称），点质量不满足这一点；
  * `check_collinear_attains`、`check_orthogonal_zero`、`check_parallel_perpendicular_sq`：
    $\kappa^2$ 在具体构型上取值 $4$、$0$、$1$，说明界 $0\le\kappa^2\le4$ 的两端与内部都可取；
  * `check_bound_needs_unit`：去掉单位矢量假设后 $\kappa^2$ 可以超过 $4$；
  * `check_isotropicAverage_axis`、`check_isotropicAverage_not_extremal`：主定理在具体轴上的
    取值 $2/3$，且不等于极值 $0$ 或 $4$；
  * `check_oriented_not_isotropic`、`check_pinned_not_isotropic`、`check_correlated_not_isotropic`：
    三类非各向同性分布的平均都不等于 $2/3$。

  [English] This module gives concrete computations showing that the main theorems are not
  definitional unfoldings and that their hypotheses are not vacuous:
  * `exists_unit_dir`, `uniformSphere_ne_zero`: the model is nonempty and the uniform measure is
    nondegenerate;
  * `first_moment_zero`: the first moment of the uniform measure vanishes (antipodal symmetry),
    which no Dirac mass satisfies;
  * `check_collinear_attains`, `check_orthogonal_zero`, `check_parallel_perpendicular_sq`:
    $\kappa^2$ takes the values $4$, $0$ and $1$ on concrete configurations, so both ends and the
    interior of the range $0\le\kappa^2\le4$ are attained;
  * `check_bound_needs_unit`: without the unit-vector hypotheses $\kappa^2$ can exceed $4$;
  * `check_isotropicAverage_axis`, `check_isotropicAverage_not_extremal`: the main theorem
    evaluated on a concrete axis gives $2/3$, which differs from the extreme values $0$ and $4$;
  * `check_oriented_not_isotropic`, `check_pinned_not_isotropic`,
    `check_correlated_not_isotropic`: the averages of all three non-isotropic laws differ from
    $2/3$.
-/
import Proofs.Average

open MeasureTheory Set Metric
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Kappa2

section Nonempty

/-- 【中文】存在单位方向（模型非空）。

[English] A unit direction exists (the model is nonempty). -/
theorem exists_unit_dir : ∃ u : Dir, ‖u‖ = 1 :=
  ⟨axis 0, axis_norm 0⟩

/-- 【中文】均匀球面测度不是零测度。

[English] The uniform sphere measure is not the zero measure. -/
theorem uniformSphere_ne_zero : uniformSphere ≠ 0 := by
  intro h
  have h1 := uniformSphere_univ
  rw [h] at h1
  simp at h1

/-- 【中文】均匀球面测度的一阶矩为零：$\int u_i\,d\sigma=0$。证明：对径映射 $u\mapsto-u$
是线性等距，保持测度并把 $u_i$ 变为 $-u_i$。

[English] The first moment of the uniform sphere measure vanishes: $\int u_i\,d\sigma=0$.
Proof: the antipodal map $u\mapsto-u$ is a linear isometry; it preserves the measure and sends
$u_i$ to $-u_i$. -/
theorem first_moment_zero (i : Fin 3) :
    (∫ u : Sphere, ((u : Dir) i) ∂uniformSphere) = 0 := by
  have h := integral_uniformSphere_comp (LinearIsometryEquiv.neg ℝ : Dir ≃ₗᵢ[ℝ] Dir)
    (continuous_integrable (continuous_coord i))
  have hcomp : ∀ u : Sphere,
      ((restrictIso (LinearIsometryEquiv.neg ℝ : Dir ≃ₗᵢ[ℝ] Dir) u : Dir) i)
        = -((u : Dir) i) := by
    intro u
    rw [coe_restrictIso, LinearIsometryEquiv.coe_neg]
    rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall hcomp)] at h
  rw [integral_neg] at h
  linarith

end Nonempty

section GeometryChecks

/-- 【中文】上界可达的具体计算：$\hat\mu_D=\hat\mu_A=\hat R=e_2$ 时 $\kappa^2=4$。

[English] Concrete evaluation attaining the upper bound: for
$\hat\mu_D=\hat\mu_A=\hat R=e_2$, $\kappa^2=4$. -/
theorem check_collinear_attains : kappa (axis 2) (axis 2) (axis 2) ^ 2 = 4 :=
  kappa_axis_collinear_sq

/-- 【中文】此时 $\kappa=-2<0$：取向因子可以取负值。

[English] In this configuration $\kappa=-2<0$: the orientation factor can be negative. -/
theorem check_kappa_negative : kappa (axis 2) (axis 2) (axis 2) = -2 :=
  kappa_self _ (axis_norm 2)

/-- 【中文】下界可达的具体计算：$\hat\mu_D=e_0$、$\hat\mu_A=e_1$、$\hat R=e_2$ 时
$\kappa=0$。

[English] Concrete evaluation attaining the lower bound: for $\hat\mu_D=e_0$,
$\hat\mu_A=e_1$, $\hat R=e_2$, $\kappa=0$. -/
theorem check_orthogonal_zero : kappa (axis 0) (axis 1) (axis 2) = 0 :=
  kappa_axis_zero

/-- 【中文】内部值的具体计算：两偶极平行（$e_0$）且都垂直于连线轴（$e_1$）时
$\kappa=1$，故 $\kappa^2=1$ 严格位于 $0$ 与 $4$ 之间。

[English] Concrete evaluation of an interior value: with both dipoles parallel ($e_0$) and
perpendicular to the separation axis ($e_1$), $\kappa=1$, so $\kappa^2=1$ lies strictly between
$0$ and $4$. -/
theorem check_parallel_perpendicular_sq : kappa (axis 0) (axis 0) (axis 1) ^ 2 = 1 := by
  rw [kappa, axis_inner_self, axis_inner_of_ne (by decide)]
  norm_num

/-- 【中文】单位矢量假设不可去掉：非单位矢量 $(2e_2,2e_2,e_2)$ 给出 $\kappa^2=16>4$。

[English] The unit-vector hypotheses cannot be dropped: the non-unit vectors $(2e_2,2e_2,e_2)$
give $\kappa^2=16>4$. -/
theorem check_bound_needs_unit :
    ¬ ((kappa ((2 : ℝ) • axis 2) ((2 : ℝ) • axis 2) (axis 2)) ^ 2 ≤ 4) := by
  rw [kappa_collinear (axis 2) (axis_norm 2) (2 : ℝ) (2 : ℝ)]
  norm_num

end GeometryChecks

section AverageChecks

/-- 【中文】主定理在具体轴 $e_2$ 上的取值：$\langle\kappa^2\rangle=2/3$。

[English] The main theorem evaluated on the concrete axis $e_2$:
$\langle\kappa^2\rangle=2/3$. -/
theorem check_isotropicAverage_axis : isotropicAverage (axis 2) = 2 / 3 :=
  isotropicAverage_eq_two_thirds _ (axis_norm 2)

/-- 【中文】各向同性平均不是极值：$2/3$ 严格位于 $0$ 与 $4$ 之间，与定向对的 $4$、
正交构型的 $0$ 都不同。

[English] The isotropic average is not an extreme value: $2/3$ lies strictly between $0$ and
$4$, differing both from the value $4$ of an oriented pair and from the value $0$ of an
orthogonal configuration. -/
theorem check_isotropicAverage_not_extremal :
    0 < isotropicAverage (axis 2) ∧ isotropicAverage (axis 2) < 4 := by
  rw [check_isotropicAverage_axis]
  norm_num

/-- 【中文】定向对（两偶极沿 $e_2$）的平均为 $4$，不等于 $2/3$。

[English] The average of the oriented pair (both dipoles along $e_2$) is $4$, not $2/3$. -/
theorem check_oriented_not_isotropic :
    orientationAverage (Measure.dirac (mkSphere (axis 2) (axis_norm 2),
      mkSphere (axis 2) (axis_norm 2))) (axis 2) = 4 ∧
      orientationAverage (Measure.dirac (mkSphere (axis 2) (axis_norm 2),
        mkSphere (axis 2) (axis_norm 2))) (axis 2) ≠ 2 / 3 :=
  ⟨orientationAverage_oriented _ (axis_norm 2), orientationAverage_oriented_ne _ (axis_norm 2)⟩

/-- 【中文】转动受限的受体（固定沿 $e_2$、给体均匀）的平均为 $4/3$，不等于 $2/3$。

[English] The average for a rotationally restricted acceptor (pinned along $e_2$, uniform donor)
is $4/3$, not $2/3$. -/
theorem check_pinned_not_isotropic :
    orientationAverage (uniformSphere.prod (Measure.dirac (mkSphere (axis 2) (axis_norm 2))))
      (axis 2) = 4 / 3 ∧
      orientationAverage (uniformSphere.prod (Measure.dirac (mkSphere (axis 2) (axis_norm 2))))
        (axis 2) ≠ 2 / 3 :=
  ⟨orientationAverage_pinned _ (axis_norm 2), orientationAverage_pinned_ne _ (axis_norm 2)⟩

/-- 【中文】取向相关对的平均为 $4/3$，不等于 $2/3$。

[English] The average of the orientation-correlated pair is $4/3$, not $2/3$. -/
theorem check_correlated_not_isotropic :
    orientationAverage (correlatedLaw (axis 2) (axis_norm 2)) (axis 2) = 4 / 3 ∧
      orientationAverage (correlatedLaw (axis 2) (axis_norm 2)) (axis 2) ≠ 2 / 3 :=
  ⟨orientationAverage_correlated _ (axis_norm 2), orientationAverage_correlated_ne _ (axis_norm 2)⟩

end AverageChecks

end Kappa2

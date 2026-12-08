/-
  Theory TH-000099 — KAPPA2 — Förster Orientation Factor and Isotropic Average
  （Förster取向因子及各向同性平均）
  Proofs/Average.lean — 各向同性平均与适用范围 / the isotropic average and its range of validity

  【中文】本模块证明卡片的最后两句：
  * `isotropicAverage_eq_two_thirds`（主定理）：两偶极取向独立且均匀分布时
    $\langle\kappa^2\rangle=2/3$。证明用 Fubini 定理先对受体取向积分：
    对固定的给体取向 $u$，由 $\kappa$ 的对称性（`kappa_symm`）有
    $\kappa(u,v,\hat R)=\langle v, a(u)\rangle$，其中
    $a(u)=u-3(u\cdot\hat R)\hat R$，故 $\int\kappa^2\,d\sigma(v)=\Vert a(u)\Vert^2/3$（`second_moment`），
    再对 $u$ 积分：$\int(1+3(u\cdot\hat R)^2)/3\,d\sigma(u)=(1+3\cdot\tfrac13)/3=2/3$；
  * `orientationAverage_dirac`、`orientationAverage_oriented`：定向对（两偶极沿轴固定）的平均为
    $4\ne2/3$；
  * `orientationAverage_pinned`：受体固定、给体均匀（独立但转动受限）时平均为 $4/3\ne2/3$；
  * `orientationAverage_correlated`：受体取向取 $s(u)\hat R$、符号 $s(u)$ 由给体取向决定的
    取向相关对（不独立），平均为 $4/3\ne2/3$。
  后三者为卡片“该平均不适用于定向、转动受限或取向相关的给受体对”提供了严格反例；
  各自的 `_ne` 定理给出“不等于 $2/3$”的显式陈述。

  [English] This module proves the last two sentences of the card:
  * `isotropicAverage_eq_two_thirds` (the main theorem): when the two dipole orientations are
    independent and uniform, $\langle\kappa^2\rangle=2/3$. The proof integrates over the acceptor
    orientation first by Fubini's theorem: for fixed donor orientation $u$, the symmetry of
    $\kappa$ (`kappa_symm`) gives $\kappa(u,v,\hat R)=\langle v, a(u)\rangle$ with
    $a(u)=u-3(u\cdot\hat R)\hat R$, so
    $\int\kappa^2\,d\sigma(v)=\Vert a(u)\Vert^2/3$ (`second_moment`); integrating over $u$ gives
    $\int(1+3(u\cdot\hat R)^2)/3\,d\sigma(u)=(1+3\cdot\tfrac13)/3=2/3$;
  * `orientationAverage_dirac`, `orientationAverage_oriented`: an oriented pair (both dipoles
    fixed along the axis) has average $4\ne2/3$;
  * `orientationAverage_pinned`: a uniform donor with a pinned acceptor (independent but
    rotationally restricted) has average $4/3\ne2/3$;
  * `orientationAverage_correlated`: an orientation-correlated pair whose acceptor is
    $\pm\hat R$ with the sign determined by the donor orientation has average $4/3\ne2/3$.
  The last three items are rigorous counterexamples backing the card's statement that "this
  average does not apply to oriented, rotationally restricted, or orientation-correlated pairs";
  the corresponding `_ne` theorems state "differs from $2/3$" explicitly.
-/
import Proofs.Geometry
import Proofs.SphereMeasure

open MeasureTheory Set Metric
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Kappa2

section Integrability

/-- 【中文】被积函数 $(p_1,p_2)\mapsto\kappa(p_1,p_2,R)^2$ 在 `Sphere × Sphere` 上连续。

[English] The integrand $(p_1,p_2)\mapsto\kappa(p_1,p_2,R)^2$ is continuous on
`Sphere × Sphere`. -/
theorem continuous_kappa_sq (R : Dir) :
    Continuous (fun p : Sphere × Sphere => (kappa (p.1 : Dir) (p.2 : Dir) R) ^ 2) := by
  fun_prop

/-- 【中文】`isotropicLaw` 是概率测度。

[English] `isotropicLaw` is a probability measure. -/
instance : IsProbabilityMeasure isotropicLaw :=
  inferInstanceAs (IsProbabilityMeasure (uniformSphere.prod uniformSphere))

/-- 【中文】上述被积函数关于任意有限测度可积（紧空间上的连续函数）。

[English] The integrand is integrable with respect to any finite measure (a continuous function
on a compact space). -/
theorem integrable_kappa_sq {ρ : Measure (Sphere × Sphere)} [IsFiniteMeasure ρ] (R : Dir) :
    Integrable (fun p : Sphere × Sphere => (kappa (p.1 : Dir) (p.2 : Dir) R) ^ 2) ρ :=
  continuous_integrable_compact (continuous_kappa_sq R)

/-- 【中文】固定一个取向后，被积函数关于 `uniformSphere` 可积。

[English] With one orientation fixed, the integrand is integrable with respect to
`uniformSphere`. -/
theorem integrable_kappa_sq_left (v : Sphere) (R : Dir) :
    Integrable (fun u : Sphere => (kappa (u : Dir) (v : Dir) R) ^ 2) uniformSphere := by
  refine continuous_integrable ?_
  fun_prop

end Integrability

section Isotropic

set_option maxHeartbeats 2000000 in
/-- 【中文】**主定理（各向同性平均）**：若给体、受体偶极取向彼此独立且在球面上均匀分布，
则对单位矢量 $\hat R$ 有 $\langle\kappa^2\rangle=2/3$。

[English] **Main theorem (isotropic average)**: if the donor and acceptor dipole orientations
are independent and uniform on the sphere, then $\langle\kappa^2\rangle=2/3$ for a unit vector
$\hat R$. -/
theorem isotropicAverage_eq_two_thirds (R : Dir) (hR : ‖R‖ = 1) :
    isotropicAverage R = 2 / 3 := by
  have hint : Integrable (fun p : Sphere × Sphere => (kappa (p.1 : Dir) (p.2 : Dir) R) ^ 2)
      isotropicLaw := integrable_kappa_sq R
  rw [isotropicAverage, orientationAverage, isotropicLaw, integral_prod _ hint]
  have inner : ∀ u : Sphere,
      (∫ v : Sphere, (kappa (u : Dir) (v : Dir) R) ^ 2 ∂uniformSphere)
        = (1 + 3 * ⟪(u : Dir), R⟫ ^ 2) / 3 := by
    intro u
    have hk : ∀ v : Sphere, (kappa (u : Dir) (v : Dir) R) ^ 2
        = ⟪(v : Dir), (u : Dir) - (3 * ⟪(u : Dir), R⟫) • R⟫ ^ 2 := fun v => by
      rw [kappa_symm, kappa_eq_inner]
    rw [integral_congr_ae (Filter.Eventually.of_forall hk), second_moment,
      norm_axial_sq _ _ (norm_coe_sphere u) hR]
  dsimp only
  rw [integral_congr_ae (Filter.Eventually.of_forall inner)]
  have hc : Continuous (fun v : Sphere => ⟪(v : Dir), R⟫) :=
    continuous_subtype_val.inner continuous_const
  have hi1 : Integrable (fun _ : Sphere => (1 : ℝ)) uniformSphere := integrable_const _
  have hi2 : Integrable (fun v : Sphere => 3 * ⟪(v : Dir), R⟫ ^ 2) uniformSphere :=
    continuous_integrable (by fun_prop)
  have h1 : (∫ (v : Sphere), (1 : ℝ) ∂uniformSphere) = 1 := by simp
  rw [integral_div, integral_add hi1 hi2, integral_const_mul, second_moment R, h1, hR]
  ring

/-- 【中文】主定理的一般测度表述：对各向同性联合律 `isotropicLaw`，`orientationAverage`
等于 $2/3$。

[English] The main theorem in terms of the general law: for the isotropic joint law
`isotropicLaw`, `orientationAverage` equals $2/3$. -/
theorem orientationAverage_isotropicLaw (R : Dir) (hR : ‖R‖ = 1) :
    orientationAverage isotropicLaw R = 2 / 3 :=
  isotropicAverage_eq_two_thirds R hR

end Isotropic

section NonIsotropic

/-- 【中文】确定性取向对的平均就是该构型的 $\kappa^2$。

[English] The average for a deterministic orientation pair is just $\kappa^2$ of that
configuration. -/
theorem orientationAverage_dirac (u v : Sphere) (R : Dir) :
    orientationAverage (Measure.dirac (u, v)) R = (kappa (u : Dir) (v : Dir) R) ^ 2 :=
  integral_dirac _ _

/-- 【中文】定向对：两偶极都沿 $\hat R$（单位矢量）时平均为 $4$，不等于 $2/3$。

[English] Oriented pair: with both dipoles along the unit vector $\hat R$, the average is $4$,
not $2/3$. -/
theorem orientationAverage_oriented (R : Dir) (hR : ‖R‖ = 1) :
    orientationAverage (Measure.dirac (mkSphere R hR, mkSphere R hR)) R = 4 := by
  rw [orientationAverage_dirac]
  simp only [coe_mkSphere]
  exact kappa_self_sq R hR

/-- 【中文】定向对的平均不等于各向同性值：卡片“该平均不适用于定向对”的反例。

[English] The average of an oriented pair differs from the isotropic value: a counterexample for
the card's statement that "this average does not apply to oriented pairs". -/
theorem orientationAverage_oriented_ne (R : Dir) (hR : ‖R‖ = 1) :
    orientationAverage (Measure.dirac (mkSphere R hR, mkSphere R hR)) R ≠ 2 / 3 := by
  rw [orientationAverage_oriented R hR]
  norm_num

/-- 【中文】转动受限的受体：给体取向均匀、受体偶极固定沿 $\hat R$（二者独立）时平均为
$4/3$，不等于 $2/3$。证明：$\kappa(u,\hat R,\hat R)=-2\langle u,\hat R\rangle$，
平均为 $4\cdot\tfrac13$。

[English] Rotationally restricted acceptor: with a uniform donor orientation and the acceptor
dipole pinned along $\hat R$ (the two independent), the average is $4/3$, not $2/3$. Proof:
$\kappa(u,\hat R,\hat R)=-2\langle u,\hat R\rangle$, whose mean square is $4\cdot\tfrac13$. -/
theorem orientationAverage_pinned (R : Dir) (hR : ‖R‖ = 1) :
    orientationAverage (uniformSphere.prod (Measure.dirac (mkSphere R hR))) R = 4 / 3 := by
  have hint : Integrable (fun p : Sphere × Sphere => (kappa (p.1 : Dir) (p.2 : Dir) R) ^ 2)
      (uniformSphere.prod (Measure.dirac (mkSphere R hR))) := integrable_kappa_sq R
  rw [orientationAverage, integral_prod _ hint]
  simp only [integral_dirac]
  have hk : ∀ u : Sphere, (kappa (u : Dir) ((mkSphere R hR : Sphere) : Dir) R) ^ 2
      = ⟪(u : Dir), R - (3 * ⟪R, R⟫) • R⟫ ^ 2 := fun u => by
    rw [coe_mkSphere, kappa_eq_inner]
  rw [integral_congr_ae (Filter.Eventually.of_forall hk), second_moment]
  have h1 : R - (3 * ⟪R, R⟫) • R = -(2 : ℝ) • R := by
    rw [inner_self_eq_one hR]
    module
  rw [h1]
  simp [norm_smul, hR]
  ring

/-- 【中文】转动受限的受体给出的平均不等于各向同性值：卡片“该平均不适用于转动受限的给受体对”
的反例。

[English] The average for a rotationally restricted acceptor differs from the isotropic value: a
counterexample for the card's statement that "this average does not apply to rotationally
restricted pairs". -/
theorem orientationAverage_pinned_ne (R : Dir) (hR : ‖R‖ = 1) :
    orientationAverage (uniformSphere.prod (Measure.dirac (mkSphere R hR))) R ≠ 2 / 3 := by
  rw [orientationAverage_pinned R hR]
  norm_num

/-- 【中文】符号函数：受体相对连线轴的取向由给体偶极在轴上的投影符号决定
（$s(u)=+1$ 当 $\langle u,\hat R\rangle\ge0$，否则 $-1$）。

[English] Sign function: the orientation of the acceptor relative to the separation axis is
determined by the sign of the donor projection on the axis ($s(u)=+1$ if
$\langle u,\hat R\rangle\ge0$, and $-1$ otherwise). -/
noncomputable def sgn (R : Dir) (u : Sphere) : ℝ := if 0 ≤ ⟪(u : Dir), R⟫ then 1 else -1

theorem sgn_sq (R : Dir) (u : Sphere) : (sgn R u) ^ 2 = 1 := by
  unfold sgn
  split <;> norm_num

theorem abs_sgn (R : Dir) (u : Sphere) : |sgn R u| = 1 := by
  nlinarith [sgn_sq R u, sq_abs (sgn R u), abs_nonneg (sgn R u)]

theorem norm_sgn_smul {R : Dir} (hR : ‖R‖ = 1) (u : Sphere) : ‖(sgn R u) • R‖ = 1 := by
  simp only [norm_smul, Real.norm_eq_abs, hR, abs_sgn, mul_one]

theorem measurable_sgn (R : Dir) : Measurable (sgn R) := by
  unfold sgn
  have hf : Continuous (fun u : Sphere => ⟪(u : Dir), R⟫) :=
    continuous_subtype_val.inner continuous_const
  have hset := hf.measurable (measurableSet_Ici (a := (0 : ℝ)))
  exact Measurable.ite hset measurable_const measurable_const

/-- 【中文】取向相关对的取样映射：给体取向 `u` 均匀取样，受体取向取
$s(u)\hat R$，即沿轴 `R` 的正向或反向，符号由给体取向决定。

[English] The sampling map of an orientation-correlated pair: the donor orientation `u` is
sampled uniformly and the acceptor orientation is $s(u)\hat R$, i.e. along `R` or against it,
with the sign determined by the donor orientation. -/
noncomputable def correlatedMap (R : Dir) (hR : ‖R‖ = 1) : Sphere → Sphere × Sphere :=
  fun u => (u, mkSphere ((sgn R u) • R) (norm_sgn_smul hR u))

theorem measurable_correlatedMap (R : Dir) (hR : ‖R‖ = 1) :
    Measurable (correlatedMap R hR) := by
  refine Measurable.prod measurable_id ?_
  refine Measurable.subtype_mk ?_
  exact (measurable_sgn R).smul measurable_const

/-- 【中文】取向相关对的联合律：`correlatedMap` 下 `uniformSphere` 的前推。

[English] The joint law of the orientation-correlated pair: the pushforward of `uniformSphere`
under `correlatedMap`. -/
noncomputable def correlatedLaw (R : Dir) (hR : ‖R‖ = 1) : Measure (Sphere × Sphere) :=
  Measure.map (correlatedMap R hR) uniformSphere

instance (R : Dir) (hR : ‖R‖ = 1) : IsProbabilityMeasure (correlatedLaw R hR) where
  measure_univ := by simp [correlatedLaw]

theorem kappa_sgn_smul {R : Dir} (hR : ‖R‖ = 1) (u : Sphere) :
    kappa (u : Dir) ((sgn R u) • R) R = -2 * sgn R u * ⟪(u : Dir), R⟫ := by
  simp only [kappa, real_inner_smul_right, real_inner_smul_left, inner_self_eq_one hR]
  ring

/-- 【中文】取向相关对：受体取向取 $s(u)\hat R$、给体取向均匀时平均为 $4/3$，不等于 $2/3$。
此时两个取向并不独立。

[English] Orientation-correlated pair: with the acceptor orientation $s(u)\hat R$ and a uniform
donor orientation, the average is $4/3$, not $2/3$. The two orientations are not independent
in this case. -/
theorem orientationAverage_correlated (R : Dir) (hR : ‖R‖ = 1) :
    orientationAverage (correlatedLaw R hR) R = 4 / 3 := by
  rw [orientationAverage, correlatedLaw]
  rw [integral_map (measurable_correlatedMap R hR).aemeasurable
    (continuous_kappa_sq R).aestronglyMeasurable]
  have hk : ∀ u : Sphere,
      (kappa ((correlatedMap R hR u).1 : Dir) ((correlatedMap R hR u).2 : Dir) R) ^ 2
        = 4 * ⟪(u : Dir), R⟫ ^ 2 := by
    intro u
    simp only [correlatedMap, coe_mkSphere]
    rw [kappa_sgn_smul hR]
    have := sgn_sq R u
    nlinarith [sq_nonneg ⟪(u : Dir), R⟫]
  rw [integral_congr_ae (Filter.Eventually.of_forall hk), integral_const_mul, second_moment R, hR]
  ring

/-- 【中文】取向相关对的平均不等于各向同性值：卡片“该平均不适用于取向相关的对”的反例。

[English] The average of an orientation-correlated pair differs from the isotropic value: a
counterexample for the card's statement that "this average does not apply to
orientation-correlated pairs". -/
theorem orientationAverage_correlated_ne (R : Dir) (hR : ‖R‖ = 1) :
    orientationAverage (correlatedLaw R hR) R ≠ 2 / 3 := by
  rw [orientationAverage_correlated R hR]
  norm_num

end NonIsotropic

end Kappa2

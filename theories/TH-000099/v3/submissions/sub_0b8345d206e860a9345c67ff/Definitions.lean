/-
  Theory TH-000099 — KAPPA2 — Förster Orientation Factor and Isotropic Average
  （Förster取向因子及各向同性平均）
  Definitions.lean — 定义层 / definitions

  【中文】本模块只放定义，不含定理：
  * `kappa`：偶极取向因子 $\kappa=\hat\mu_D\cdot\hat\mu_A-3(\hat\mu_D\cdot\hat R)(\hat\mu_A\cdot\hat R)$，
    定义在任意实内积空间上（点的乘积用 `inner`，实内积记为 `⟪x, y⟫`）；
  * `Dir`：方向空间 $\mathbb{R}^3$（`EuclideanSpace ℝ (Fin 3)`）；`Sphere`：其中的单位球面；
  * `surfaceMeasure`：单位球面上由 Lebesgue 测度经锥构造给出的（未归一化）球面测度
    `volume.toSphere`；
  * `uniformSphere`：归一化后的均匀（各向同性）概率测度；
  * `isotropicLaw`：两个偶极取向独立且均匀分布时的联合律（乘积测度）；
  * `orientationAverage`：在任意取向分布 $\rho$ 下 $\kappa^2$ 的平均；`isotropicAverage` 是
    $\rho=$ `isotropicLaw` 的特例。

  [English] This module contains definitions only, no theorems:
  * `kappa`: the dipole orientation factor
    $\kappa=\hat\mu_D\cdot\hat\mu_A-3(\hat\mu_D\cdot\hat R)(\hat\mu_A\cdot\hat R)$, defined on any
    real inner product space (the dot product is `inner`; the real inner product is written
    `⟪x, y⟫`);
  * `Dir`: the direction space $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`); `Sphere`: its unit
    sphere;
  * `surfaceMeasure`: the (unnormalized) measure on the unit sphere obtained from Lebesgue
    measure by the cone construction, `volume.toSphere`;
  * `uniformSphere`: the normalized uniform (isotropic) probability measure;
  * `isotropicLaw`: the joint law of two independent uniformly distributed dipole
    orientations (the product measure);
  * `orientationAverage`: the average of $\kappa^2$ under an arbitrary orientation law $\rho$;
    `isotropicAverage` is the special case $\rho=$ `isotropicLaw`.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

open MeasureTheory Set Metric
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Kappa2

/-- 【中文】偶极取向因子 $\kappa$：给体偶极方向 `μD`、受体偶极方向 `μA` 与给体指向受体的
单位矢量 `R` 之间的几何耦合因子，
$\kappa=\hat\mu_D\cdot\hat\mu_A-3(\hat\mu_D\cdot\hat R)(\hat\mu_A\cdot\hat R)$。
定义对任意实内积空间成立，不预设三个矢量为单位矢量。

[English] The dipole orientation factor $\kappa$: the geometric coupling between the donor
dipole direction `μD`, the acceptor dipole direction `μA` and the donor-to-acceptor unit
vector `R`,
$\kappa=\hat\mu_D\cdot\hat\mu_A-3(\hat\mu_D\cdot\hat R)(\hat\mu_A\cdot\hat R)$.
The definition is made over any real inner product space and does not presume that the three
vectors are unit vectors. -/
def kappa {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μD μA R : E) : ℝ :=
  ⟪μD, μA⟫ - 3 * ⟪μD, R⟫ * ⟪μA, R⟫

/-- 【中文】方向空间：三维 Euclidean 空间 $\mathbb{R}^3$。

[English] The direction space: three-dimensional Euclidean space $\mathbb{R}^3$. -/
noncomputable abbrev Dir : Type := EuclideanSpace ℝ (Fin 3)

/-- 【中文】`Dir` 中的单位球面 $\{u : \Vert u\Vert = 1\}$，即所有单位方向的类型。

[English] The unit sphere $\{u : \Vert u\Vert = 1\}$ of `Dir`, the type of all unit
directions. -/
noncomputable abbrev Sphere : Type := sphere (0 : Dir) 1

/-- 【中文】单位球面上的（未归一化）球面测度：由 `Dir` 上的 Lebesgue 测度经
`Measure.toSphere`（锥构造）给出。它是球面上在旋转下不变的测度。

[English] The (unnormalized) measure on the unit sphere: obtained from Lebesgue measure on
`Dir` through `Measure.toSphere` (the cone construction). It is the rotation-invariant
measure on the sphere. -/
noncomputable def surfaceMeasure : Measure Sphere := (volume : Measure Dir).toSphere

/-- 【中文】均匀（各向同性）球面概率测度：`surfaceMeasure` 的归一化。

[English] The uniform (isotropic) probability measure on the sphere: the normalization of
`surfaceMeasure`. -/
noncomputable def uniformSphere : Measure Sphere :=
  (surfaceMeasure univ)⁻¹ • surfaceMeasure

/-- 【中文】各向同性取向对的联合律：两个偶极取向彼此独立且在球面上均匀分布，
即 `uniformSphere` 与自身的乘积测度。

[English] The joint law of an isotropic orientation pair: the two dipole orientations are
independent and uniform on the sphere, i.e. the product of `uniformSphere` with itself. -/
noncomputable def isotropicLaw : Measure (Sphere × Sphere) :=
  uniformSphere.prod uniformSphere

/-- 【中文】在任意取向分布 `ρ`（`Sphere × Sphere` 上的测度）下 $\kappa^2$ 的平均：
$\int\kappa(p_1,p_2,R)^2\,d\rho(p)$。“必须保留实际角分布”即指此量随 `ρ` 而变。

[English] The average of $\kappa^2$ under an arbitrary orientation law `ρ` (a measure on
`Sphere × Sphere`): $\int\kappa(p_1,p_2,R)^2\,d\rho(p)$. That "the actual angular distribution
must be retained" means precisely that this quantity depends on `ρ`. -/
noncomputable def orientationAverage (ρ : Measure (Sphere × Sphere)) (R : Dir) : ℝ :=
  ∫ p, (kappa (p.1 : Dir) (p.2 : Dir) R) ^ 2 ∂ρ

/-- 【中文】各向同性平均 $\langle\kappa^2\rangle$：在独立均匀取向下 $\kappa^2$ 的平均，
即 `orientationAverage isotropicLaw R`。

[English] The isotropic average $\langle\kappa^2\rangle$: the average of $\kappa^2$ under
independent uniform orientations, i.e. `orientationAverage isotropicLaw R`. -/
noncomputable def isotropicAverage (R : Dir) : ℝ :=
  orientationAverage isotropicLaw R

end Kappa2

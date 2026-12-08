/-
  Theory TH-000099 — KAPPA2 — Förster Orientation Factor and Isotropic Average
  （Förster取向因子及各向同性平均）
  Root module of the formalization artifact. / 形式化工件的根模块。

  【中文】卡片陈述：设 $\hat\mu_D$、$\hat\mu_A$ 为给体与受体的单位跃迁偶极方向，$\hat R$ 为
  给体指向受体的单位矢量。偶极取向因子为
  $\kappa=\hat\mu_D\cdot\hat\mu_A-3(\hat\mu_D\cdot\hat R)(\hat\mu_A\cdot\hat R)$，满足
  $0\le\kappa^2\le4$；两偶极均与 $\hat R$ 共线时达到上界，适当正交构型可使之为零。若两个
  偶极取向彼此独立且在球面上均匀分布，则 $\langle\kappa^2\rangle=2/3$。该平均不适用于
  定向、转动受限或取向相关的给受体对，此时必须保留实际角分布。

  [English] Card statement: let $\hat\mu_D$ and $\hat\mu_A$ be unit donor and acceptor
  transition-dipole directions and $\hat R$ the unit donor-to-acceptor vector. The dipole
  orientation factor is
  $\kappa=\hat\mu_D\cdot\hat\mu_A-3(\hat\mu_D\cdot\hat R)(\hat\mu_A\cdot\hat R)$; it satisfies
  $0\le\kappa^2\le4$, the upper bound is attained when both dipoles are collinear with
  $\hat R$, and zero occurs for appropriate orthogonal configurations. If both dipole
  orientations are independently uniform on the sphere, $\langle\kappa^2\rangle=2/3$. This
  average does not apply to oriented, rotationally restricted, or orientation-correlated pairs,
  for which the actual angular distribution must be retained.

  模块布局 / Module layout:
  * `Definitions` — `kappa`（取向因子）、`Dir`/`Sphere`（方向空间与单位球面）、
    `surfaceMeasure`/`uniformSphere`（球面测度与均匀概率测度）、`isotropicLaw`
    （独立均匀取向的联合律）、`orientationAverage`/`isotropicAverage`（$\kappa^2$ 的平均）；
  * `Proofs.Geometry` — 任意实内积空间中的内积代数：$\kappa=\hat\mu_D\cdot a$、
    $0\le\kappa^2\le4$、共线时 $\kappa^2=4$、正交时 $\kappa=0$、标准正交基见证；
  * `Proofs.SphereMeasure` — 均匀球面测度是概率测度、在线性等距下不变、连续函数可积，
    坐标二阶矩与一般二阶矩 $\Vert a\Vert^2/3$；
  * `Proofs.Average` — 主定理 $\langle\kappa^2\rangle=2/3$，以及定向、转动受限、取向相关
    三类分布的反例；
  * `Proofs.Checks` — 非空性与非平凡性检查；
  * `Statements` — 面向关系分析的公开定理接口，主定理 `isotropicAverage_eq_two_thirds`。

  [English] Module layout:
  * `Definitions` — `kappa` (the orientation factor), `Dir`/`Sphere` (the direction space and
    its unit sphere), `surfaceMeasure`/`uniformSphere` (the sphere measure and the uniform
    probability measure), `isotropicLaw` (the joint law of independent uniform orientations),
    and `orientationAverage`/`isotropicAverage` (averages of $\kappa^2$);
  * `Proofs.Geometry` — the inner-product algebra over any real inner product space:
    $\kappa=\hat\mu_D\cdot a$, $0\le\kappa^2\le4$, $\kappa^2=4$ in the collinear case,
    $\kappa=0$ in the orthogonal case, and witnesses on the standard orthonormal basis;
  * `Proofs.SphereMeasure` — the uniform sphere measure is a probability measure, invariant
    under linear isometries, continuous functions are integrable, and the second moment is
    $\Vert a\Vert^2/3$;
  * `Proofs.Average` — the main theorem $\langle\kappa^2\rangle=2/3$ together with
    counterexamples for oriented, rotationally restricted, and orientation-correlated laws;
  * `Proofs.Checks` — non-emptiness and non-triviality checks;
  * `Statements` — public theorem interface for relation analysis, with primary theorem
    `isotropicAverage_eq_two_thirds`.
-/
import Statements

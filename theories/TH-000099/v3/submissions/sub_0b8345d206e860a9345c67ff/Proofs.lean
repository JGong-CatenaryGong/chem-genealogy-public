/-
  Theory TH-000099 — KAPPA2 — Förster Orientation Factor and Isotropic Average
  （Förster取向因子及各向同性平均）
  Proofs.lean — 证明模块汇总 / aggregator of the proof modules

  【中文】本模块汇总各证明模块，供 `Statements.lean` 陈述层引用：
  * `Proofs.Geometry`：取向因子在任意实内积空间中的代数——$\kappa=\hat\mu_D\cdot a$、
    $0\le\kappa^2\le4$、共线时 $\kappa^2=4$、正交时 $\kappa=0$，以及标准正交基见证；
  * `Proofs.SphereMeasure`：均匀球面测度是概率测度、在线性等距下不变、连续函数可积，
    坐标二阶矩 $\delta_{ij}/3$ 与一般二阶矩 $\Vert a\Vert^2/3$；
  * `Proofs.Average`：主定理 $\langle\kappa^2\rangle=2/3$，以及定向、转动受限、取向相关
    三类分布的反例；
  * `Proofs.Checks`：非空性与非平凡性检查。

  [English] This module aggregates the proof modules for the statement layer `Statements.lean`:
  * `Proofs.Geometry`: the algebra of the orientation factor over any real inner product
    space — $\kappa=\hat\mu_D\cdot a$, $0\le\kappa^2\le4$, $\kappa^2=4$ in the collinear case,
    $\kappa=0$ in the orthogonal case, and witnesses on the standard orthonormal basis;
  * `Proofs.SphereMeasure`: the uniform sphere measure is a probability measure, invariant
    under linear isometries, continuous functions are integrable, coordinate second moments are
    $\delta_{ij}/3$ and the general second moment is $\Vert a\Vert^2/3$;
  * `Proofs.Average`: the main theorem $\langle\kappa^2\rangle=2/3$ together with
    counterexamples for oriented, rotationally restricted, and orientation-correlated laws;
  * `Proofs.Checks`: non-emptiness and non-triviality checks.
-/
import Proofs.Geometry
import Proofs.SphereMeasure
import Proofs.Average
import Proofs.Checks

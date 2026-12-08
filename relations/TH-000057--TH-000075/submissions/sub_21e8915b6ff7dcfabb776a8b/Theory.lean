/-
  ChemRelation — Theory.lean
  关系任务根模块 / root module of the relation task

  关系：TH-000057（Koopmans 定理 / KOOP）↔ TH-000075（势能面驻点分类 / PESSTAT）
  Relation: TH-000057 (Koopmans' theorem) ↔ TH-000075 (PES stationary-point classification)

  relation_kind = distinguishability（可区分性）

  【中文】结论：两侧**不**互相蕴含、**不**模型内等价、**不**结果等价。在「一维仿射–二次
  切片」这一候选空间内，可证明的事实是：
  * 两侧的能量律在单一指标坐标上由同一个仿射–二次切片精确表示（`leftSlice_valueAt`、
    `rightSlice_valueAt`）——共享的是数学骨架，不是化学内容；
  * 左侧切片的曲率恒为零（`OrbitalIntegrals.g_self`，$J_{kk}=K_{kk}$），右侧切片的斜率
    恒为零（驻点条件 $\nabla U(q_0)=0$）；两侧因此落在互不相交的子类里，左侧永不进入
    右侧分类机器的适用范围（`leftSlice_never_classifiable`）；
  * 任何把 Koopmans 电离方向认同为简正模的桥都会把零曲率搬到右侧，与正定 Hessian 或
    过渡态谱矛盾（`no_transport_of_positiveDefinite`、
    `no_transport_of_transitionState`）。
  Koopmans 的核心量 $\varepsilon_k$（进而电离能 $-\varepsilon_k$）是一阶量；驻点分类的
  全部判据（Hessian 本征值、虚频率、极小点/鞍点）是二阶量。两者是同一骨架下由各自公理
  强制的两个退化端，而不是同一件事的两种说法。

  【English】Conclusion: the two sides do **not** imply each other, are **not** equivalent
  in-model, and are **not** result-equivalent. Inside the candidate space of the
  one-dimensional affine–quadratic slice the provable facts are:
  * both energy laws are represented exactly on a single index coordinate by the same
    affine–quadratic slice (`leftSlice_valueAt`, `rightSlice_valueAt`) — what is shared is a
    mathematical skeleton, not chemical content;
  * the left slice has identically zero curvature (`OrbitalIntegrals.g_self`), the right
    slice identically zero slope (stationarity $\nabla U(q_0)=0$); the two therefore fall
    into disjoint sub-classes, and no left slice ever enters the applicability range of the
    right classification machinery (`leftSlice_never_classifiable`);
  * any bridge identifying a Koopmans ionization direction with a normal mode transports the
    zero curvature to the right side, contradicting a positive definite Hessian or a
    transition-state spectrum (`no_transport_of_positiveDefinite`,
    `no_transport_of_transitionState`).
  Koopmans' central quantity $\varepsilon_k$ (hence the ionization energy $-\varepsilon_k$)
  is first order; every criterion of the stationary-point classification (Hessian
  eigenvalues, imaginary frequencies, minimum/saddle) is second order. They are the two
  degenerate ends that their own axioms force inside one skeleton, not two descriptions of
  one thing.

  模块布局 / module layout:
  * `Definitions` — `SliceData`（仿射–二次切片）、`leftSlice`、`rightSlice`；
  * `Proofs/LeftInterface` … `Proofs/LeftChecks` — TH-000057 v3 接口与证明副本；
  * `Proofs/RightInterface` … `Proofs/RightStatements` — TH-000075 v3 接口与证明副本；
  * `Proofs` — 切片表示、阶数二分、搬运阻断与非空见证；
  * `Statements` — 主声明 `ChemRelation.Result`。

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions
import Proofs
import Statements

#print axioms ChemRelation.Result

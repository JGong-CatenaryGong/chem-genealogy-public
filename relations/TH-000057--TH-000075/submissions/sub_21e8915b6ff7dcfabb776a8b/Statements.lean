/-
  ChemRelation — Statements.lean
  关系任务主声明 / primary declaration of the relation task

  【中文】本模块给出主声明 `ChemRelation.Result`：在「一维仿射–二次切片」这一候选空间内，
  TH-000057（Koopmans 定理）与 TH-000075（势能面驻点分类）的关系是**可区分性**
  （distinguishability），而不是蕴含、模型内等价或结果等价。

  可区分性的内容分三层：
  1. **共同的坐标架是真实存在的**：两侧的能量律在单一指标坐标上都被同一个仿射–二次
     切片精确表示（`SliceRepresentation`）。这一层只是形式上的公共骨架，不搬运任何
     化学内容。
  2. **两侧落在互不相交的子类里**：左侧切片的曲率恒为零（自相互作用抵消
     $g_{kk}=0$），右侧切片的斜率恒为零（驻点条件）。于是「驻点且非平坦」这一右侧
     分类机器的适用条件对左侧**永不成立**，而右侧切片恰在曲率非零时成立
     （`OrderDichotomy`）。左侧卡片的核心量（$\varepsilon_k$、电离能）是一阶量，右侧
     卡片的全部判据（Hessian 本征值、虚频率、极小点/鞍点）是二阶量。
  3. **搬运被阻断**：任何把 Koopmans 电离方向认同为某个简正模的桥都会把零曲率搬到
     右侧，与正定 Hessian 或过渡态谱直接矛盾（`NoTransport`）。因此两侧既不能互相
     蕴含，也不能互相翻译；它们是同一数学骨架下由各自公理强制的两个退化端。

  【English】This module states the primary declaration `ChemRelation.Result`: inside the
  candidate space of the one-dimensional affine–quadratic slice, the relation between
  TH-000057 (Koopmans' theorem) and TH-000075 (PES stationary-point classification) is
  **distinguishability**, not implication, model equivalence or result equivalence.

  The content comes in three layers:
  1. **The common frame is genuine**: on a single index coordinate both energy laws are
     represented exactly by the same affine–quadratic slice (`SliceRepresentation`). This
     layer is a formal skeleton only and transports no chemical content.
  2. **The two sides fall into disjoint sub-classes**: the left slice has identically zero
     curvature (self-interaction cancellation $g_{kk}=0$) and the right slice has
     identically zero slope (stationarity). Hence the applicability condition of the right
     classification machinery — stationary *and* non-flat — never holds on the left, while
     it holds on the right exactly when the curvature is nonzero (`OrderDichotomy`). The
     left card's central quantity ($\varepsilon_k$, the ionization energy) is first order;
     every criterion of the right card (Hessian eigenvalues, imaginary frequencies,
     minimum/saddle) is second order.
  3. **Transport is blocked**: any bridge identifying a Koopmans ionization direction with a
     normal mode transports the zero curvature to the right side, contradicting a positive
     definite Hessian or a transition-state spectrum (`NoTransport`). The two sides
     therefore neither imply nor translate into each other: they are the two degenerate ends
     that their own axioms force inside one mathematical skeleton.
-/
import Proofs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace ChemRelation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 【中文】**第一层：切片表示**。两侧能量律在单一指标坐标上的精确切片表示，以及
Koopmans 电离能等于左侧切片斜率的负值。

[English] **Layer 1: slice representation.** The exact slice representation of both energy
laws on a single index coordinate, together with the fact that the Koopmans ionization
energy equals minus the left slice's slope. -/
def SliceRepresentation (W : Koopmans.OrbitalIntegrals ι) (n : ι → ℝ) (k : ι)
    {m : ℕ} (M : PESStat.StationaryModel m) (i : Fin m) : Prop :=
  (∀ c : ℝ,
      Koopmans.hfEnergy W (Koopmans.occupationChange n k c) = (leftSlice W n k).valueAt c) ∧
    (∀ t : ℝ,
      M.potential (M.geometry + PESStat.StationaryModel.modeDisplacement i t) =
        (rightSlice M i).valueAt t) ∧
    (Koopmans.ionizationEnergyFrozen W n k = - (leftSlice W n k).slope)

/-- 【中文】**第二层：阶数二分**。左侧切片曲率恒为零、右侧切片斜率恒为零；左侧永不落在
右侧分类机器的适用范围内，右侧恰在曲率非零时可分类。

[English] **Layer 2: order dichotomy.** The left slice has identically zero curvature and
the right slice identically zero slope; no left slice ever lies in the applicability range
of the right classification machinery, while a right slice is classifiable exactly when its
curvature is nonzero. -/
def OrderDichotomy (W : Koopmans.OrbitalIntegrals ι) (n : ι → ℝ) (k : ι)
    {m : ℕ} (M : PESStat.StationaryModel m) (i : Fin m) : Prop :=
  ((leftSlice W n k).curvature = 0) ∧
    ((rightSlice M i).slope = 0) ∧
    ((leftSlice W n k).slope = 0 ∨ (leftSlice W n k).curvature = 0) ∧
    (¬ (leftSlice W n k).IsClassifiable) ∧
    ((rightSlice M i).IsClassifiable ↔ M.curvature i ≠ 0) ∧
    (¬ (leftSlice W n k).IsMinimumLike ∧ ¬ (leftSlice W n k).IsSaddleLike) ∧
    (M.IsPositiveDefinite → (rightSlice M i).IsMinimumLike) ∧
    (M.HasTransitionStateSpectrum → ∃ i₀ : Fin m, (rightSlice M i₀).IsSaddleLike)

/-- 【中文】**第三层：搬运阻断**。在正定 Hessian 或过渡态谱之下，Koopmans 电离方向的切片
与任何简正模的切片都不相等。

[English] **Layer 3: transport blockage.** Under a positive definite Hessian or a
transition-state spectrum, the slice of a Koopmans ionization direction differs from the
slice of every normal mode. -/
def NoTransport (W : Koopmans.OrbitalIntegrals ι) (n : ι → ℝ) (k : ι)
    {m : ℕ} (M : PESStat.StationaryModel m) (i : Fin m) : Prop :=
  (M.IsPositiveDefinite → leftSlice W n k ≠ rightSlice M i) ∧
    (M.HasTransitionStateSpectrum → leftSlice W n k ≠ rightSlice M i) ∧
    (leftSlice W n k = rightSlice M i → M.curvature i = 0)

/-- 【中文】左侧具体见证：左侧工件的双轨道模型给出 $E_{HF}=6$、$\varepsilon_1=5$，
故左侧切片为 $f^{\mathrm{L}}(t)=6+5t$——斜率非零、曲率为零的纯一阶对象。

[English] Left concrete witness: the left artifact's two-orbital model gives $E_{HF}=6$ and
$\varepsilon_1=5$, so the left slice is $f^{\mathrm{L}}(t)=6+5t$ — a purely first-order
object with nonzero slope and zero curvature. -/
def leftWitnessStatement : Prop :=
    (leftSlice Koopmans.demoW Koopmans.demoN 1).level = 6 ∧
      (leftSlice Koopmans.demoW Koopmans.demoN 1).slope = 5 ∧
      (leftSlice Koopmans.demoW Koopmans.demoN 1).curvature = 0 ∧
      (leftSlice Koopmans.demoW Koopmans.demoN 1).valueAt 1 = 11 ∧
      ¬ (leftSlice Koopmans.demoW Koopmans.demoN 1).IsClassifiable

/-- 【中文】右侧具体见证：右侧工件的极小点模型（曲率 `(1,2)`）与鞍点模型（曲率
`(1,-1)`）分别给出「极小点状」与「鞍点状」切片——斜率恒为零、曲率非零的纯二阶对象。

[English] Right concrete witness: the right artifact's minimum model (curvatures `(1,2)`)
and saddle model (curvatures `(1,-1)`) give minimum-like and saddle-like slices — purely
second-order objects with zero slope and nonzero curvature. -/
def rightWitnessStatement : Prop :=
    (rightSlice PESStat.StationaryModel.minimumExample 0).IsMinimumLike ∧
      (rightSlice PESStat.StationaryModel.minimumExample 0).curvature = 1 ∧
      (rightSlice PESStat.StationaryModel.saddleExample 1).IsSaddleLike ∧
      (rightSlice PESStat.StationaryModel.saddleExample 1).curvature = -1

/-- 【中文】搬运阻断见证：左侧见证与两个右侧见证都不相等。

[English] Blockage witness: the left witness differs from both right witnesses. -/
def blockageWitnessStatement : Prop :=
    leftSlice Koopmans.demoW Koopmans.demoN 1 ≠
        rightSlice PESStat.StationaryModel.minimumExample 0 ∧
      leftSlice Koopmans.demoW Koopmans.demoN 1 ≠
        rightSlice PESStat.StationaryModel.saddleExample 1

/-- 【中文】非空具体见证（闭命题，与泛化参数无关）。

[English] Non-empty concrete witnesses (closed propositions, independent of the generic
parameters). -/
def Witnesses : Prop :=
  leftWitnessStatement ∧ rightWitnessStatement ∧ blockageWitnessStatement

/-- 【中文】**主声明 `ChemRelation.Result`**：在候选空间（一维仿射–二次切片骨架）内，
TH-000057 与 TH-000075 可区分——两者共享同一坐标架，但其切片落在互不相交的子类中，
且任何搬运桥都被证明不存在。该声明对所有左侧 HF 数据 `W`、占据向量 `n`、轨道 `k`
与所有右侧二次势能面 `M`、模 `i` 成立，并附非空具体见证。

[English] **Primary declaration `ChemRelation.Result`**: inside the candidate space (the
one-dimensional affine–quadratic slice skeleton) TH-000057 and TH-000075 are
distinguishable — they share one coordinate frame, but their slices fall into disjoint
sub-classes, and every transport bridge is proved not to exist. The declaration holds for
every left HF data `W`, occupation vector `n` and orbital `k`, and every right quadratic
surface `M` and mode `i`, and comes with non-empty concrete witnesses. -/
theorem Result (W : Koopmans.OrbitalIntegrals ι) (n : ι → ℝ) (k : ι)
    {m : ℕ} (M : PESStat.StationaryModel m) (i : Fin m) :
    SliceRepresentation W n k M i ∧ OrderDichotomy W n k M i ∧ NoTransport W n k M i ∧
      Witnesses := by
  refine ⟨⟨fun c => leftSlice_valueAt W n k c, fun t => rightSlice_valueAt M i t,
      ionizationFrozen_eq_neg_slope W n k⟩,
    ⟨leftSlice_curvature_eq_zero W n k, rightSlice_slope_eq_zero M i,
      Or.inr (leftSlice_curvature_eq_zero W n k),
      leftSlice_never_classifiable W n k, rightSlice_classifiable_iff M i,
      leftSlice_not_minimumLike_or_saddleLike W n k,
      fun hpd => rightSlice_minimumLike_of_positiveDefinite M hpd i,
      fun hts => rightSlice_saddleLike_of_transitionState M hts⟩,
    ⟨fun hpd => no_transport_of_positiveDefinite M hpd W n k i,
      fun hts => no_transport_of_transitionState M hts W n k i,
      fun h => curvature_eq_zero_of_slice_eq M i W n k h⟩,
    ⟨leftWitness, rightWitness, leftWitness_not_rightWitness⟩⟩

end ChemRelation

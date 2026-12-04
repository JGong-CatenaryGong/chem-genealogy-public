/-
  TH-000075 — Potential-energy-surface stationary-point classification (PESSTAT)
  Statements module: the results claimed by the Theory Card.
  陈述模块：理论卡所声明的结果。

  Theory Card (statement_en): At a stationary nuclear geometry `q₀`,
  `∇U(q₀) = 0`.  Let `H_ij = ∂²U/∂q_i∂q_j` be the Hessian in nonredundant
  internal coordinates with translational and rotational zero modes removed.  If
  `H` is positive definite, `q₀` is a local minimum.  If `H` is nonsingular and
  has exactly one negative eigenvalue with all remaining eigenvalues positive,
  `q₀` is a first-order saddle point and corresponds to a conventional
  transition-state geometry.  Negative eigenvalues produce imaginary harmonic
  frequencies; zero or additional negative modes require a different
  classification, so stationarity alone does not establish either a minimum or a
  transition state.

  Theory Card (statement_zh): 在驻点核几何 `q₀` 处, `∇U(q₀)=0`。设
  `H_ij = ∂²U/∂q_i∂q_j` 为非冗余内坐标中的 Hessian, 并已去除平动与转动零模。
  若 `H` 正定, 则 `q₀` 为局部极小点。若 `H` 非奇异且恰有一个负本征值、其余
  本征值均为正, 则 `q₀` 为一阶鞍点, 对应常规过渡态几何。负本征值产生虚谐振
  频率; 存在零模或更多负模时需另行分类, 因此仅有驻点条件不足以判定极小点或
  过渡态。

  Results / 结果:
  * `stationaryPointClassification` — the primary card statement: stationarity,
    the positive-definite ⇒ minimum and index-one ⇒ first-order saddle clauses,
    the exclusion of minima by negative modes, and disjointness of the classes;
  * `positiveDefinite_isLocalMinimum`, `transitionStateSpectrum_isFirstOrderSaddle`,
    `negativeMode_excludesLocalMinimum`, `positiveDefinite_not_transitionState` —
    the individual card clauses;
  * `negativeCurvature_imaginaryFrequency`, `transitionState_spectrum_frequencies`
    — the frequency-analysis clause (negative modes are imaginary frequencies);
  * `flatOrMulti_not_classified` — zero or additional negative modes fall outside
    the two card classes;
  * `stationarityAloneInsufficient` — stationarity alone decides nothing.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

set_option linter.unusedVariables false

namespace PESStat

variable {n : ℕ}

/-- **Card statement (primary).** At the stationary geometry `∇U(q₀) = 0`; a
positive definite Hessian (in nonredundant internal coordinates, rigid-body zero
modes removed) makes `q₀` a local minimum; a nonsingular Hessian with exactly
one negative eigenvalue and all remaining eigenvalues positive makes `q₀` a
first-order saddle point; a strictly negative eigenvalue count excludes a local
minimum; and the two classes are mutually exclusive.

**卡片主陈述。** 在驻点几何处 `∇U(q₀) = 0`；在去除刚体零模的非冗余内坐标中，
正定 Hessian 使 `q₀` 为局部极小点；非奇异且恰有一个负本征值、其余本征值均为正
的 Hessian 使 `q₀` 为一阶鞍点；负本征值个数为正排除局部极小点；两类互斥。 -/
theorem stationaryPointClassification (S : StationaryModel n) :
    S.IsStationaryAt S.geometry ∧
      (S.IsPositiveDefinite → S.IsLocalMinimum) ∧
      (S.HasTransitionStateSpectrum → S.IsFirstOrderSaddle) ∧
      (0 < S.negativeModeCount → ¬ S.IsLocalMinimum) ∧
      (S.IsPositiveDefinite → ¬ S.HasTransitionStateSpectrum) :=
  StationaryModel.stationaryPointClassification S

/-- A positive definite Hessian yields a local minimum of the potential-energy
surface (card clause 1).

正定 Hessian 使势能面出现局部极小点（卡片第 1 条）。 -/
theorem positiveDefinite_isLocalMinimum (S : StationaryModel n)
    (h : S.IsPositiveDefinite) : S.IsLocalMinimum :=
  StationaryModel.isLocalMinimum_of_positiveDefinite S h

/-- A nonsingular Hessian with exactly one negative eigenvalue and all remaining
eigenvalues positive yields a first-order saddle point, i.e. a conventional
transition-state geometry (card clause 2).

非奇异、恰有一个负本征值且其余本征值均为正的 Hessian 给出一阶鞍点，即常规过渡态
几何（卡片第 2 条）。 -/
theorem transitionStateSpectrum_isFirstOrderSaddle (S : StationaryModel n)
    (h : S.HasTransitionStateSpectrum) : S.IsFirstOrderSaddle :=
  StationaryModel.isFirstOrderSaddle_of_transitionStateSpectrum S h.1 h.2

/-- A first-order saddle point is not a local minimum: the unique unstable mode
provides descending directions arbitrarily close to `q₀`.

一阶鞍点不是局部极小点：唯一的不稳定模在 `q₀` 附近任意近处提供下降方向。 -/
theorem firstOrderSaddle_not_isLocalMinimum (S : StationaryModel n)
    (h : S.IsFirstOrderSaddle) : ¬ S.IsLocalMinimum :=
  StationaryModel.not_isLocalMinimum_of_firstOrderSaddle S h

/-- A nonzero number of negative Hessian eigenvalues excludes a local minimum
(card: negative eigenvalues cannot give an equilibrium minimum).

负 Hessian 本征值个数为正排除局部极小点（卡片：负本征值不能给出平衡极小点）。 -/
theorem negativeMode_excludesLocalMinimum (S : StationaryModel n)
    (h : 0 < S.negativeModeCount) : ¬ S.IsLocalMinimum :=
  StationaryModel.not_isLocalMinimum_of_negativeModeCount_pos S h

/-- A positive definite Hessian never has the transition-state spectrum: minima
and conventional transition states are disjoint classes of stationary points.

正定 Hessian 永不具有过渡态谱：极小点与常规过渡态是互斥的驻点类别。 -/
theorem positiveDefinite_not_transitionState (S : StationaryModel n)
    (h : S.IsPositiveDefinite) : ¬ S.HasTransitionStateSpectrum :=
  StationaryModel.not_hasTransitionStateSpectrum_of_positiveDefinite S h

/-- Negative eigenvalues produce imaginary harmonic frequencies: no real `ω`
solves `ω² = λ_i < 0` (card clause 3, first half).

负本征值产生虚谐振频率：没有实数 `ω` 满足 `ω² = λ_i < 0`（卡片第 3 条前半）。 -/
theorem negativeCurvature_imaginaryFrequency (S : StationaryModel n) (i : Fin n)
    (h : S.curvature i < 0) :
    IsImaginaryFrequency (S.curvature i) ∧
      ¬ HasRealHarmonicFrequency (S.curvature i) :=
  StationaryModel.negativeCurvature_imaginaryFrequency S i h

/-- A transition-state spectrum has exactly one imaginary frequency (the unique
negative mode) and real frequencies on every remaining mode.

过渡态谱恰有一个虚频率（唯一负模），其余模的频率均为实。 -/
theorem transitionState_spectrum_frequencies (S : StationaryModel n)
    (h : S.HasTransitionStateSpectrum) :
    ∃ i₀ : Fin n,
      IsImaginaryFrequency (S.curvature i₀) ∧
        ¬ HasRealHarmonicFrequency (S.curvature i₀) ∧
        ∀ j : Fin n, j ≠ i₀ →
          0 < S.curvature j ∧ HasRealHarmonicFrequency (S.curvature j) :=
  StationaryModel.transitionState_spectrum_frequencies S h

/-- Zero or two-or-more negative modes require a different classification: such
a spectrum is neither the minimum class nor the transition-state class (card
clause 3, second half).

零模或两个及以上负模需要另行分类：这样的谱既不属于极小点类，也不属于过渡态类
（卡片第 3 条后半）。 -/
theorem flatOrMulti_not_classified (S : StationaryModel n)
    (h : (S.negativeModeCount = 0 ∧ ¬ S.IsPositiveDefinite) ∨ 2 ≤ S.negativeModeCount) :
    ¬ (S.IsPositiveDefinite ∨ S.HasTransitionStateSpectrum) :=
  StationaryModel.not_classified_of_flatOrMulti S h

/-- **Stationarity alone is insufficient.**  Two quadratic surfaces with the
same stationary geometry and vanishing gradient — one with curvatures `(1, 2)`
and one with `(-1, -2)` — show that `∇U(q₀) = 0` alone establishes neither a
minimum nor a transition state (card's closing sentence).

**仅有驻点条件不足。** 两个具有相同驻点几何与零梯度的二次势能面——曲率 `(1, 2)`
与曲率 `(-1, -2)`——表明 `∇U(q₀) = 0` 本身既不能判定极小点，也不能判定过渡态
（卡片的结论句）。 -/
theorem stationarityAloneInsufficient :
    StationaryModel.minimumExample.IsStationaryAt StationaryModel.minimumExample.geometry ∧
      StationaryModel.maximumExample.IsStationaryAt StationaryModel.maximumExample.geometry ∧
      StationaryModel.minimumExample.IsLocalMinimum ∧
      ¬ StationaryModel.maximumExample.IsLocalMinimum ∧
      ¬ StationaryModel.maximumExample.IsFirstOrderSaddle :=
  StationaryModel.stationarity_alone_insufficient

/-- The Hessian eigenvalue of a normal mode is the second derivative of the
potential energy along that mode at the stationary geometry (frequency-analysis
link between geometry optimization and Hessian eigenvalues).

简正模的 Hessian 本征值等于驻点几何处沿该模的势能二阶导数（几何优化与 Hessian
本征值之间的频率分析联系）。 -/
theorem hessianEigenvalue_isSecondDerivative (S : StationaryModel n) (i : Fin n) :
    HasDerivAt (fun t : ℝ => t * S.directionalCurvature (StationaryModel.modeDisplacement i 1))
      (S.curvature i) 0 :=
  StationaryModel.secondDerivative_mode S i

end PESStat

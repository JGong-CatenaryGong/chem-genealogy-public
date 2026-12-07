/-
  ChemRelation — Statements
  关系任务的主声明 `ChemRelation.Result`、相容性边界/排除点引理与非空具体见证。

  【中文】**关系结论（`relation_kind = implication`，`status = proved`）。**
  在显式桥前提 `ChemRelation.OrbitalSurfaceBridge`（左侧行列式能量泛函与右侧二次势能面在驻点几何
  附近的认同）之下，左侧 HF 理论对单一 Slater 行列式的**变分最优性**
  `HFSCF.HFModel.IsHFOptimal` 蕴含右侧势能面驻点分类中的一条实质性约束：

  * 右侧 Hessian 二次型半正定、每个本征值非负、Morse 指数为零；
  * 右侧驻点**不是**一阶鞍点、**不具有**过渡态谱、**不是**局部极大点；
  * 若右侧 Hessian 非奇异，则它正定，从而驻点几何是**局部极小点**（右侧
    `PESStat.positiveDefinite_isLocalMinimum`）。

  反向不成立：`ChemRelation.fockStationarity_insufficient` 给出非空具体见证——一个满足 Fock 方程
  （$\varepsilon=3$）且自洽、但**不**变分最优的 HF 模型，其配对的右侧势能面既不是局部极小点也不是
  一阶鞍点。也就是说，左侧的 SCF 输出（自洽解）本身不能判定右侧的驻点分类；只有变分最优性这一更强
  前提才能。

  [English] **Relation conclusion (`relation_kind = implication`, `status = proved`).** Under the explicit
  bridge premise `ChemRelation.OrbitalSurfaceBridge` (the identification of the left determinant-energy
  functional with the right quadratic surface near the stationary geometry), the left HF theory's
  **variational optimality** `HFSCF.HFModel.IsHFOptimal` over single Slater determinants implies a
  substantive constraint in the right stationary-point classification:

  * the right Hessian quadratic form is positive semidefinite, every eigenvalue is nonnegative and the
    Morse index vanishes;
  * the right stationary point is **not** a first-order saddle point, has **no** transition-state spectrum
    and is **not** a local maximum;
  * if the right Hessian is nonsingular then it is positive definite, so the stationary geometry is a
    **local minimum** (right `PESStat.positiveDefinite_isLocalMinimum`).

  The converse fails: `ChemRelation.fockStationarity_insufficient` gives a non-empty concrete witness — an
  HF model satisfying the Fock equations ($\varepsilon=3$) and self-consistent, yet **not** variationally
  optimal, whose paired right surface is neither a local minimum nor a first-order saddle point. In other
  words, the left SCF output (a self-consistent solution) does not by itself decide the right
  classification; only the stronger premise of variational optimality does.

  Toolchain: leanprover/lean4:v4.36.0 (Mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

namespace ChemRelation

open HFSCF PESStat

noncomputable section

/-- 【中文】**主声明**：在桥前提与 HF 变分最优性之下，右侧势能面驻点的 Hessian 谱与分类受到的约束。

`i₀ : Fin n` 见证内坐标空间非空（排除 $n=0$ 时 `IsLocalMinimum` / `IsLocalMaximum` 的真空情形）。
结论中同时包含右侧 `PESStat.stationaryPointClassification` 给出的驻点条件 $\nabla U(q_0)=0$，以说明
左侧提供的是**分类**而不是驻点性本身。

[English] **Primary declaration**: the constraints on the Hessian spectrum and the classification of the
right stationary point under the bridge premise and HF variational optimality.

`i₀ : Fin n` witnesses that the internal coordinate space is nonempty (excluding the vacuous $n=0$ case of
`IsLocalMinimum` / `IsLocalMaximum`). The conclusion also contains the stationarity condition
$\nabla U(q_0)=0$ supplied by the right `PESStat.stationaryPointClassification`, to make explicit that
the left side supplies the **classification**, not the stationarity itself. -/
theorem Result.{u, v} {χ : Type u} [AddCommGroup χ] [Module ℝ χ] {ι : Type v} {n : ℕ}
    (M : HFModel χ ι) (S : StationaryModel n)
    (B : OrbitalSurfaceBridge M S) (hopt : M.IsHFOptimal) (i₀ : Fin n) :
    S.IsStationaryAt S.geometry ∧
      (∀ w : Fin n → ℝ, 0 ≤ S.directionalCurvature w) ∧
      (∀ i : Fin n, 0 ≤ S.curvature i) ∧
      S.negativeModeCount = 0 ∧
      ¬ S.IsFirstOrderSaddle ∧
      ¬ S.HasTransitionStateSpectrum ∧
      ¬ S.IsLocalMaximum ∧
      (S.IsNonsingular → S.IsPositiveDefinite ∧ S.IsLocalMinimum) :=
  ⟨(stationaryPointClassification S).1,
    directionalCurvature_nonneg_of_hfOptimal M S B hopt,
    curvature_nonneg_of_hfOptimal M S B hopt,
    negativeModeCount_eq_zero_of_hfOptimal M S B hopt,
    not_isFirstOrderSaddle_of_hfOptimal M S B hopt,
    not_hasTransitionStateSpectrum_of_hfOptimal M S B hopt,
    not_isLocalMaximum_of_hfOptimal M S B hopt i₀,
    fun hns => ⟨positiveDefinite_of_hfOptimal M S B hopt hns,
      isLocalMinimum_of_hfOptimal M S B hopt hns⟩⟩

/-- 【中文】**相容性边界**：在桥前提与变分最优性之下，右侧分类中只有「零模或更多负模」这一档还可能
出现——但由 `Result` 的 `negativeModeCount = 0` 与 `curvature ≥ 0` 可知，此时剩余的唯一可能是存在零模，
即右侧 `PESStat.flatOrMulti_not_classified` 所刻画的「需另行分类」情形。本引理说明：左侧变分最优性
**不能**把右侧驻点推进卡片的两类中的任何一类，除非额外给出非奇异性。

[English] **Compatibility boundary**: under the bridge premise and variational optimality, only the "zero or
additional negative modes" class of the right classification can still occur — but by `Result`'s
`negativeModeCount = 0` and `curvature ≥ 0` the only remaining possibility is the presence of a zero mode,
i.e. the "requires a different classification" case described by the right
`PESStat.flatOrMulti_not_classified`. This lemma shows that left variational optimality does **not** push
the right stationary point into either of the two card classes unless nonsingularity is supplied
additionally. -/
theorem flatMode_boundary_of_hfOptimal {χ : Type*} [AddCommGroup χ] [Module ℝ χ] {ι : Type*}
    {n : ℕ} (M : HFModel χ ι) (S : StationaryModel n)
    (B : OrbitalSurfaceBridge M S) (hopt : M.IsHFOptimal) (hnp : ¬ S.IsPositiveDefinite) :
    ¬ (S.IsPositiveDefinite ∨ S.HasTransitionStateSpectrum) :=
  flatOrMulti_not_classified S
    (Or.inl ⟨negativeModeCount_eq_zero_of_hfOptimal M S B hopt, hnp⟩)

/-! ### 非空具体见证 / Non-empty concrete witnesses -/

/-- 【中文】**反向不成立（非空具体见证）**：极大点型见证模型满足 Fock 方程（$\varepsilon=3$）且自洽，
桥前提对它成立，但它**不**变分最优；其配对的右侧 `PESStat.StationaryModel.maximumExample` 是驻点，
却既不是局部极小点也不是一阶鞍点、更不具有过渡态谱。因此左侧的「自洽解 / Fock 方程」这一输出
不足以判定右侧的驻点分类。

[English] **The converse fails (non-empty concrete witness)**: the maximum-type witness model satisfies the
Fock equations ($\varepsilon=3$) and is self-consistent, the bridge premise holds for it, yet it is **not**
variationally optimal; its paired right `PESStat.StationaryModel.maximumExample` is a stationary point
that is neither a local minimum nor a first-order saddle point and has no transition-state spectrum. Hence
the left output "self-consistent solution / Fock equations" does not suffice to decide the right
classification. -/
theorem fockStationarity_insufficient :
    maxWitnessModel.IsFockSolution ∧
      maxWitnessModel.IsSelfConsistent maxWitnessModel.orbital ∧
      ¬ maxWitnessModel.IsHFOptimal ∧
      Nonempty (OrbitalSurfaceBridge maxWitnessModel StationaryModel.maximumExample) ∧
      StationaryModel.maximumExample.IsStationaryAt StationaryModel.maximumExample.geometry ∧
      ¬ StationaryModel.maximumExample.IsLocalMinimum ∧
      ¬ StationaryModel.maximumExample.IsFirstOrderSaddle ∧
      ¬ StationaryModel.maximumExample.HasTransitionStateSpectrum :=
  ⟨maxWitnessModel_isFockSolution,
    maxWitnessModel_selfConsistent,
    maxWitnessModel_not_isHFOptimal,
    ⟨maxBridge⟩,
    (stationaryPointClassification StationaryModel.maximumExample).1,
    StationaryModel.maximumExample_not_isLocalMinimum,
    StationaryModel.maximumExample_not_firstOrderSaddle,
    fun hts => StationaryModel.maximumExample_not_firstOrderSaddle
      (transitionStateSpectrum_isFirstOrderSaddle StationaryModel.maximumExample hts)⟩

/-- 【中文】**正向非空见证**：左侧 `HFSCF.exampleModel` 是变分最优的，其 Fock 方程以 $\varepsilon=3$
非平凡成立；桥前提把它的行列式能量泛函认同为右侧单模势能面 `minWitnessSurface`。由 `Result` 得该
势能面正定、是局部极小点、且不具有过渡态谱。

[English] **Positive non-empty witness**: the left `HFSCF.exampleModel` is variationally optimal and its
Fock equations hold nontrivially with $\varepsilon=3$; the bridge premise identifies its determinant-energy
functional with the right one-mode surface `minWitnessSurface`. By `Result` that surface is positive
definite, is a local minimum and has no transition-state spectrum. -/
theorem exampleModel_pairedSurface_isLocalMinimum :
    exampleModel.IsFockSolution ∧
      exampleModel.IsHFOptimal ∧
      Nonempty (OrbitalSurfaceBridge exampleModel minWitnessSurface) ∧
      minWitnessSurface.IsPositiveDefinite ∧
      minWitnessSurface.IsLocalMinimum ∧
      ¬ minWitnessSurface.HasTransitionStateSpectrum ∧
      ¬ minWitnessSurface.IsFirstOrderSaddle := by
  have hres := Result exampleModel minWitnessSurface minBridge exampleModel_isHFOptimal 0
  refine ⟨exampleModel_isFockSolution, exampleModel_isHFOptimal, ⟨minBridge⟩,
    positiveDefinite_of_hfOptimal exampleModel minWitnessSurface minBridge
      exampleModel_isHFOptimal minWitnessSurface_isNonsingular,
    isLocalMinimum_of_hfOptimal exampleModel minWitnessSurface minBridge
      exampleModel_isHFOptimal minWitnessSurface_isNonsingular,
    hres.2.2.2.2.2.1, hres.2.2.2.2.1⟩

end

end ChemRelation

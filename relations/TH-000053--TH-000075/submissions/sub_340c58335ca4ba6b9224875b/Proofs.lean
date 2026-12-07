/-
  ChemRelation — Proofs
  关系任务的辅助引理：由桥前提与左侧变分最优性推出右侧 Hessian 谱与驻点分类的约束。

  【中文】本模块在**桥前提 `ChemRelation.OrbitalSurfaceBridge`** 与左侧 `HFSCF.HFModel.IsHFOptimal`
  （HF 对单一 Slater 行列式作变分优化）之下，证明：
  * `level_le_potential_of_hfOptimal`：任意位移都不降低能量（右侧 `StationaryModel.potential` 层面）；
  * `directionalCurvature_nonneg_of_hfOptimal` / `curvature_nonneg_of_hfOptimal`：右侧 Hessian 二次型非负、
    每个本征值非负，即 Morse 指数为零；
  * `negativeModeCount_eq_zero_of_hfOptimal`：右侧 `negativeModeCount = 0`；
  * `not_isFirstOrderSaddle_of_hfOptimal` / `not_hasTransitionStateSpectrum_of_hfOptimal`：排除一阶鞍点与
    过渡态谱（后者由右侧 `PESStat.transitionStateSpectrum_isFirstOrderSaddle` 给出）；
  * `not_isLocalMaximum_of_hfOptimal`：排除局部极大点；
  * `positiveDefinite_of_hfOptimal` / `isLocalMinimum_of_hfOptimal`：若右侧 Hessian 非奇异，则正定，
    再由右侧 `PESStat.positiveDefinite_isLocalMinimum` 得局部极小点；
  * `scf_solution_isLocalMinimum`：把左侧桥前提 `HFSCF.VariationalFockBridge` 一并用上，得到
    「自洽解 + 势能面局部极小点」。
  本模块还给出两个具体见证模型的非平凡性引理。

  [English] Under the **bridge premise `ChemRelation.OrbitalSurfaceBridge`** and the left
  `HFSCF.HFModel.IsHFOptimal` (HF variationally optimizes a single Slater determinant), this module proves:
  * `level_le_potential_of_hfOptimal`: no displacement lowers the energy (at the level of the right
    `StationaryModel.potential`);
  * `directionalCurvature_nonneg_of_hfOptimal` / `curvature_nonneg_of_hfOptimal`: the right Hessian
    quadratic form is nonnegative and every eigenvalue is nonnegative, i.e. the Morse index vanishes;
  * `negativeModeCount_eq_zero_of_hfOptimal`: the right `negativeModeCount = 0`;
  * `not_isFirstOrderSaddle_of_hfOptimal` / `not_hasTransitionStateSpectrum_of_hfOptimal`: a first-order
    saddle point and the transition-state spectrum are excluded (the latter via the right
    `PESStat.transitionStateSpectrum_isFirstOrderSaddle`);
  * `not_isLocalMaximum_of_hfOptimal`: a local maximum is excluded;
  * `positiveDefinite_of_hfOptimal` / `isLocalMinimum_of_hfOptimal`: if the right Hessian is nonsingular
    then it is positive definite, and the right `PESStat.positiveDefinite_isLocalMinimum` gives a local
    minimum;
  * `scf_solution_isLocalMinimum`: combining the left bridge premise `HFSCF.VariationalFockBridge` gives
    "self-consistent solution + local minimum of the surface".
  It also provides the nontriviality lemmas for the two concrete witness models.

  Toolchain: leanprover/lean4:v4.36.0 (Mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions

namespace ChemRelation

open HFSCF PESStat

noncomputable section

section Bridge

variable {χ : Type*} [AddCommGroup χ] [Module ℝ χ] {ι : Type*} {n : ℕ}

/-- 【中文】桥前提的一致性：右侧势能面在驻点几何处的取值就是左侧 HF 行列式的能量。这一条可由
`potential_eq` 与 `displace_zero` 推出，说明 `level_eq` 字段没有引入额外约束。

[English] Consistency of the bridge premise: the value of the right surface at the stationary geometry is
the energy of the left HF determinant. This follows from `potential_eq` and `displace_zero`, showing that
the `level_eq` field introduces no extra constraint. -/
theorem potential_geometry_of_bridge (M : HFModel χ ι) (S : StationaryModel n)
    (B : OrbitalSurfaceBridge M S) :
    S.potential S.geometry = M.detEnergy M.orbital := by
  have h := B.potential_eq 0
  rw [add_zero, B.displace_zero] at h
  exact h

/-- 【中文】桥前提下「能级等于行列式能量」的重新表述。

[English] A restatement of "the level equals the determinant energy" under the bridge premise. -/
theorem level_eq_of_bridge (M : HFModel χ ι) (S : StationaryModel n)
    (B : OrbitalSurfaceBridge M S) :
    S.level = M.detEnergy M.orbital :=
  B.level_eq

/-- 【中文】**关键传递引理**：HF 行列式的变分最优性（左侧）经桥前提推出「任意位移都不降低势能面能量」
（右侧）。

[English] **Key transfer lemma**: variational optimality of the HF determinant (left) yields, through the
bridge premise, "no displacement lowers the energy of the surface" (right). -/
theorem level_le_potential_of_hfOptimal (M : HFModel χ ι) (S : StationaryModel n)
    (B : OrbitalSurfaceBridge M S) (hopt : M.IsHFOptimal) (v : Fin n → ℝ) :
    S.level ≤ S.potential (S.geometry + v) := by
  rw [B.level_eq, B.potential_eq]
  exact hopt (B.displace v)

/-- 【中文】HF 变分最优性推出右侧 Hessian 二次型在每个位移上非负（半正定）。

[English] HF variational optimality implies that the right Hessian quadratic form is nonnegative on every
displacement (positive semidefinite). -/
theorem directionalCurvature_nonneg_of_hfOptimal (M : HFModel χ ι) (S : StationaryModel n)
    (B : OrbitalSurfaceBridge M S) (hopt : M.IsHFOptimal) (v : Fin n → ℝ) :
    0 ≤ S.directionalCurvature v := by
  have h := level_le_potential_of_hfOptimal M S B hopt v
  rw [StationaryModel.potential_add] at h
  linarith

/-- 【中文】HF 变分最优性推出右侧每个 Hessian 本征值非负。

[English] HF variational optimality implies that every right Hessian eigenvalue is nonnegative. -/
theorem curvature_nonneg_of_hfOptimal (M : HFModel χ ι) (S : StationaryModel n)
    (B : OrbitalSurfaceBridge M S) (hopt : M.IsHFOptimal) (i : Fin n) :
    0 ≤ S.curvature i := by
  have h := directionalCurvature_nonneg_of_hfOptimal M S B hopt
    (StationaryModel.modeDisplacement i 1)
  rw [StationaryModel.directionalCurvature_modeDisplacement] at h
  have h1 : S.curvature i * 1 ^ 2 = S.curvature i := by ring
  linarith

/-- 【中文】HF 变分最优性推出右侧 Morse 指数（负模个数）为零。

[English] HF variational optimality implies that the right Morse index (number of negative modes) is
zero. -/
theorem negativeModeCount_eq_zero_of_hfOptimal (M : HFModel χ ι) (S : StationaryModel n)
    (B : OrbitalSurfaceBridge M S) (hopt : M.IsHFOptimal) :
    S.negativeModeCount = 0 := by
  have hempty : (Finset.univ.filter (fun i => S.curvature i < 0)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _
    have h := curvature_nonneg_of_hfOptimal M S B hopt i
    linarith
  simp [StationaryModel.negativeModeCount, hempty]

/-- 【中文】**排除点**：HF 变分最优性排除右侧的一阶鞍点。右侧 `IsFirstOrderSaddle` 要求存在唯一不稳定
模，沿它能量下降；而变分最优性经桥前提给出「任意位移都不降低能量」，两者矛盾。

[English] **Exclusion point**: HF variational optimality excludes a right first-order saddle point. The
right `IsFirstOrderSaddle` requires a unique unstable mode along which the energy decreases, while
variational optimality through the bridge premise gives "no displacement lowers the energy". -/
theorem not_isFirstOrderSaddle_of_hfOptimal (M : HFModel χ ι) (S : StationaryModel n)
    (B : OrbitalSurfaceBridge M S) (hopt : M.IsHFOptimal) :
    ¬ S.IsFirstOrderSaddle := by
  rintro ⟨i, hdesc, -⟩
  have hle := level_le_potential_of_hfOptimal M S B hopt (StationaryModel.modeDisplacement i 1)
  have hlt := hdesc 1 one_ne_zero
  linarith

/-- 【中文】HF 变分最优性排除右侧的过渡态谱（由右侧 `transitionStateSpectrum_isFirstOrderSaddle`
把过渡态谱转为一阶鞍点后应用上一条）。

[English] HF variational optimality excludes the right transition-state spectrum (apply the previous lemma
after the right `transitionStateSpectrum_isFirstOrderSaddle` turns the transition-state spectrum into a
first-order saddle point). -/
theorem not_hasTransitionStateSpectrum_of_hfOptimal (M : HFModel χ ι) (S : StationaryModel n)
    (B : OrbitalSurfaceBridge M S) (hopt : M.IsHFOptimal) :
    ¬ S.HasTransitionStateSpectrum :=
  fun hts => not_isFirstOrderSaddle_of_hfOptimal M S B hopt
    (transitionStateSpectrum_isFirstOrderSaddle S hts)

/-- 【中文】**排除点**：HF 变分最优性排除右侧的局部极大点（要求内坐标空间非空，由 `i₀ : Fin n` 见证）。

[English] **Exclusion point**: HF variational optimality excludes a right local maximum (the internal
coordinate space must be nonempty, witnessed by `i₀ : Fin n`). -/
theorem not_isLocalMaximum_of_hfOptimal (M : HFModel χ ι) (S : StationaryModel n)
    (B : OrbitalSurfaceBridge M S) (hopt : M.IsHFOptimal) (i₀ : Fin n) :
    ¬ S.IsLocalMaximum := by
  rintro ⟨ε, hε, hmax⟩
  have hhalf : 0 < ε / 2 := by linarith
  have habs : |ε / 2| < ε := by
    rw [abs_of_pos hhalf]
    linarith
  have hbox : StationaryModel.InBox ε (StationaryModel.modeDisplacement i₀ (ε / 2)) := by
    intro j
    by_cases hj : j = i₀
    · subst hj
      simpa [StationaryModel.modeDisplacement] using habs
    · simpa [StationaryModel.modeDisplacement, hj] using hε
  have hvne : StationaryModel.modeDisplacement i₀ (ε / 2) ≠ 0 := by
    intro hzero
    have hcoord := congrFun hzero i₀
    simp [StationaryModel.modeDisplacement] at hcoord
    linarith
  have hlt := hmax _ hvne hbox
  have hle := level_le_potential_of_hfOptimal M S B hopt
    (StationaryModel.modeDisplacement i₀ (ε / 2))
  linarith

/-- 【中文】若右侧 Hessian 非奇异，则 HF 变分最优性推出右侧 Hessian 正定（本征值非负且非零）。

[English] If the right Hessian is nonsingular, HF variational optimality implies that it is positive
definite (eigenvalues are nonnegative and nonzero). -/
theorem positiveDefinite_of_hfOptimal (M : HFModel χ ι) (S : StationaryModel n)
    (B : OrbitalSurfaceBridge M S) (hopt : M.IsHFOptimal) (hns : S.IsNonsingular) :
    S.IsPositiveDefinite := by
  intro i
  have h := curvature_nonneg_of_hfOptimal M S B hopt i
  exact lt_of_le_of_ne h (Ne.symm (hns i))

/-- 【中文】**条件组合**：HF 变分最优性 + 桥前提 + 右侧 Hessian 非奇异 ⟹ 右侧驻点几何是局部极小点。
最后一步使用右侧 `PESStat.positiveDefinite_isLocalMinimum`。

[English] **Conditional composition**: HF variational optimality + the bridge premise + nonsingularity of
the right Hessian ⟹ the right stationary geometry is a local minimum. The last step uses the right
`PESStat.positiveDefinite_isLocalMinimum`. -/
theorem isLocalMinimum_of_hfOptimal (M : HFModel χ ι) (S : StationaryModel n)
    (B : OrbitalSurfaceBridge M S) (hopt : M.IsHFOptimal) (hns : S.IsNonsingular) :
    S.IsLocalMinimum :=
  positiveDefinite_isLocalMinimum S (positiveDefinite_of_hfOptimal M S B hopt hns)

/-- 【中文】把左侧桥前提 `HFSCF.VariationalFockBridge` 一并用上：变分最优的 HF 行列式满足 Fock 方程且
自洽，同时其配对的右侧势能面驻点是局部极小点。

[English] Combining the left bridge premise `HFSCF.VariationalFockBridge`: the variationally optimal HF
determinant satisfies the Fock equations and is self-consistent, while the stationary point of the paired
right surface is a local minimum. -/
theorem scf_solution_isLocalMinimum (M : HFModel χ ι) (S : StationaryModel n)
    (B : OrbitalSurfaceBridge M S) (V : VariationalFockBridge M)
    (hopt : M.IsHFOptimal) (hns : S.IsNonsingular) :
    M.IsFockSolution ∧ M.IsSelfConsistent M.orbital ∧ S.IsLocalMinimum := by
  have hsol : M.IsFockSolution := V.optimal_implies_fock hopt
  exact ⟨hsol, M.isFockSolution_iff_selfConsistent.mp hsol,
    isLocalMinimum_of_hfOptimal M S B hopt hns⟩

end Bridge

/-! ### 见证模型的非平凡性 / Nontriviality of the witness models -/

/-- 【中文】极大点型见证模型的 Fock 算符作用公式（与左侧 `HFSCF.exampleModel` 相同，因为单电子部分、
库仑算符、交换算符与占据集都相同）。

[English] The action formula of the Fock operator of the maximum-type witness model (identical to the left
`HFSCF.exampleModel`, since the one-electron part, the Coulomb operator, the exchange operator and the
occupied set are the same). -/
theorem maxWitnessModel_fock_apply (orb : Unit → ℝ × ℝ) (x : ℝ × ℝ) :
    maxWitnessModel.fock orb x = (x.1 + x.2, x.1 + x.2) + (orb ()).1 • x := by
  rw [HFModel.fock_apply]
  simp [maxWitnessModel, exampleH, exampleJ]

/-- 【中文】极大点型见证模型的占据自旋轨道满足 Fock 方程，本征值 $\varepsilon=3$——与左侧见证模型
完全相同。

[English] The occupied spin-orbital of the maximum-type witness model satisfies the Fock equations with
eigenvalue $\varepsilon=3$ — exactly as for the left witness model. -/
theorem maxWitnessModel_isFockSolution : maxWitnessModel.IsFockSolution := by
  intro i hi
  have hi' : i = () := Finset.mem_singleton.mp hi
  subst hi'
  refine ⟨by simp [maxWitnessModel], (3 : ℝ), ?_⟩
  rw [maxWitnessModel_fock_apply]
  ext <;> simp [maxWitnessModel] <;> norm_num

/-- 【中文】极大点型见证模型在自身占据轨道上自洽（SCF 不动点）。

[English] The maximum-type witness model is self-consistent on its own occupied orbitals (an SCF fixed
point). -/
theorem maxWitnessModel_selfConsistent :
    maxWitnessModel.IsSelfConsistent maxWitnessModel.orbital :=
  maxWitnessModel.isFockSolution_iff_selfConsistent.mp maxWitnessModel_isFockSolution

/-- 【中文】极大点型见证模型**不**变分最优：取轨道 $(2,1)$ 得能量 $-1/2 < 0$。

[English] The maximum-type witness model is **not** variationally optimal: the orbitals $(2,1)$ give the
energy $-1/2 < 0$. -/
theorem maxWitnessModel_not_isHFOptimal : ¬ maxWitnessModel.IsHFOptimal := by
  intro hopt
  have hle := hopt (fun _ : Unit => ((2 : ℝ), (1 : ℝ)))
  simp [maxWitnessModel] at hle
  linarith

/-- 【中文】极小点型见证势能面的 Hessian 非奇异（唯一模的曲率为 $2$）。

[English] The Hessian of the minimum-type witness surface is nonsingular (the curvature of the unique mode
is $2$). -/
theorem minWitnessSurface_isNonsingular : minWitnessSurface.IsNonsingular := by
  intro i
  simp [minWitnessSurface]

/-- 【中文】极小点型见证势能面正定。

[English] The minimum-type witness surface is positive definite. -/
theorem minWitnessSurface_isPositiveDefinite : minWitnessSurface.IsPositiveDefinite := by
  intro i
  simp [minWitnessSurface]

end

end ChemRelation

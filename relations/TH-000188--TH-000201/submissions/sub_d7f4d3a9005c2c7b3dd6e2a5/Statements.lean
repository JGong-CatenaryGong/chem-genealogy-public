/-
  Main declarations for the relation between TH-000188 (Cottrell potential-step
  diffusion current) and TH-000201 (Nernst–Planck electrodiffusion and current
  conservation).

  [English] The relation is a conditional composition, not a model equivalence
  and not a result equivalence.  The Cottrell model is embedded as the
  single-species, monovalent, zero-field, source-free Nernst–Planck system
  `ChemRelation.cottrellSystem M τ₀ hτ₀`.  Because the right structure requires
  first time differentiability and second space differentiability at *all* real
  times, while the Cottrell similarity profile is singular at the physical
  time `t = 0` (its `t → 0⁺` limit is the sign function, and the left artifact
  sets `profile 0 0 = 0`), the embedding is realized through the positive smooth
  time reparametrization `ChemRelation.cottrellTime τ₀`, which is the identity
  for `t ≥ τ₀`.  On that positive window the Nernst–Planck species balance, the
  purely diffusive flux, the current density dictionary
  `i(τ) = n A · |i_NP(0,τ)|`, the local charge balance, and the nonzero
  (strictly negative) electrode surface flux all hold
  (`ChemRelation.Result`, `ChemRelation.RelationStatement`).  The naive global
  identification `c(x,t) = profile(x₀,t)` is formally refuted
  (`ChemRelation.no_global_identification`), and the Cottrell field is not a
  zero-flux Boltzmann state (`ChemRelation.not_zero_flux_state`), so the
  right theory's zero-flux branch does not apply to it.

  [中文] 本关系是条件组合，不是模型等价，也不是结果等价。Cottrell 模型被嵌入为
  单物种、单价、零电场、无生成的 Nernst–Planck 系统
  `ChemRelation.cottrellSystem M τ₀ hτ₀`。由于右工件结构要求浓度场在**所有**实数
  时刻一阶时间可微、二阶空间可微，而 Cottrell 相似解在物理时刻 `t = 0` 处奇异
  （其 `t → 0⁺` 极限是符号函数，且左工件取 `profile 0 0 = 0`），嵌入通过正的
  光滑时间重参数化 `ChemRelation.cottrellTime τ₀` 实现：它在 `t ≥ τ₀` 上为恒等
  映射。在这个正时间窗口上，Nernst–Planck 物种平衡、纯扩散通量、电流密度字典
  `i(τ) = n A · |i_NP(0,τ)|`、局部电荷平衡以及严格为负的电极表面通量都成立
  （`ChemRelation.Result`、`ChemRelation.RelationStatement`）。朴素的全局认同
  `c(x,t) = profile(x₀,t)` 被形式化反驳（`ChemRelation.no_global_identification`），
  并且 Cottrell 场不是零通量 Boltzmann 态（`ChemRelation.not_zero_flux_state`），
  因此右工件的零通量分支不适用于它。
-/
import Proofs

namespace ChemRelation

open COTTRELL NPFLUX

noncomputable section

/-- **Main declaration.**  For every Cottrell model `M` and every positive
physical Cottrell time `τ`, with bridge threshold `τ₀ = τ/2`, the bridged
Nernst–Planck system realizes the Cottrell profile at time `τ` and satisfies at
time `τ`:

* the bridge package (one monovalent species with the Cottrell diffusivity, zero
  potential, zero production, and the profile on the physical window);
* the source-free Nernst–Planck species balance at the Cottrell field;
* the purely diffusive Nernst–Planck flux (vanishing migration);
* the current dictionary `i(τ) = n A · (-i_NP(0,τ)_0)`;
* the local charge balance of the right theory;
* a strictly negative electrode surface flux.

  **主声明。** 对任意 Cottrell 模型 `M` 与任意正的物理 Cottrell 时间 `τ`，取桥阈值
  `τ₀ = τ/2`，桥接的 Nernst–Planck 系统在时刻 `τ` 实现 Cottrell 浓度剖面，并在
  时刻 `τ` 满足：桥包（单一单价物种、Cottrell 扩散率、零电势、无生成、物理窗口上
  的剖面一致）；Cottrell 场上的无生成 Nernst–Planck 物种平衡；纯扩散的
  Nernst–Planck 通量（迁移为零）；电流字典 `i(τ) = n A · (-i_NP(0,τ)_0)`；右工件
  的局部电荷平衡；严格为负的电极表面通量。 -/
theorem Result (M : COTTRELL.CottrellModel) (τ : ℝ) (hτ : 0 < τ) :
    RelationStatement M τ hτ := by
  have hτ0 : 0 < τ / 2 := by positivity
  have hlt : τ / 2 < τ := by linarith
  refine ⟨bridgePackage M (τ / 2) τ hτ0 hlt, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact cottrell_balance M (τ / 2) hτ0 x hlt
  · intro x k
    rw [speciesFlux_cottrellSystem M (τ / 2) hτ0 x τ k, cottrellTime_of_ge hτ0 (le_of_lt hlt)]
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk]
  · exact current_eq_currentDensity M (τ / 2) hτ0 hlt
  · intro x
    exact charge_balance M (τ / 2) hτ0 x hlt
  · exact surface_flux_neg M (τ / 2) hτ0 hlt

/-- **Boundary/exclusion lemma 1.**  No Nernst–Planck system of the right theory
can carry the Cottrell profile at all real times: the left profile is
discontinuous in space at the corner `(x,t) = (0,0)`, whereas the right structure
requires spatial differentiability at every time.  This is the formal obstruction
that forces the positive-time window bridge and rules out a literal model
equivalence with `τ = t`.

  **边界/排除引理 1。** 右工件的任何 Nernst–Planck 系统都不能在所有实数时刻承载
  Cottrell 剖面：左工件剖面在角点 `(x,t) = (0,0)` 处空间上不连续，而右工件结构
  要求每个时刻空间可微。这正是迫使桥接限制在正时间窗口、并排除 `τ = t` 的字面
  模型等价的形式化障碍。 -/
theorem no_global_identification (M : COTTRELL.CottrellModel)
    (S : NPFLUX.NernstPlanckSystem Unit) :
    ¬ (∀ (x : NPFLUX.Point) (t : ℝ), S.concentration () x t = M.profile (x 0) t) := by
  intro h
  exact naive_identification_refuted M S h

/-- **Boundary/exclusion lemma 2.**  The Cottrell field is not a zero-flux
Boltzmann state of the right theory on the physical window: its electrode
surface flux is strictly negative.  Hence the right theory's zero-flux branch
(`NPFLUX.zero_flux_log_potential_gradient`,
`NPFLUX.boltzmann_profile_of_zero_flux`) does not apply to the Cottrell regime.

  **边界/排除引理 2。** Cottrell 场在物理窗口上不是右工件的零通量 Boltzmann 态：
  其电极表面通量严格为负。因此右工件的零通量分支
  （`NPFLUX.zero_flux_log_potential_gradient`、
  `NPFLUX.boltzmann_profile_of_zero_flux`）不适用于 Cottrell 区域。 -/
theorem not_zero_flux_state (M : COTTRELL.CottrellModel) (τ0 : ℝ) (hτ0 : 0 < τ0)
    {τ : ℝ} (hτ : τ0 < τ) :
    ¬ (∀ x : NPFLUX.Point,
      NPFLUX.speciesFlux (cottrellSystem M τ0 hτ0) () x τ = 0) := by
  intro hzero
  have hneg := surface_flux_neg M τ0 hτ0 hτ
  have h0 := hzero (0 : NPFLUX.Point)
  rw [h0] at hneg
  simp at hneg


/-- **Charge-law consistency.**  On the physical window `(τ₀, τ]` the increment
of the left accumulated faradaic charge equals `n A` times the time integral of
the negative Nernst–Planck surface current density
(`ChemRelation.charge_window`).  This is the integral form of the pointwise
current dictionary of `ChemRelation.Result`; together with the left charge law it
shows that the Cottrell charge is exactly the integrated surface current of the
Nernst–Planck model on the window.

  **电荷律相容性。** 在物理窗口 `(τ₀, τ]` 上，左工件累积 Faraday 电荷的增量等于
  `n A` 乘以负的 Nernst–Planck 表面电流密度的时间积分
  （`ChemRelation.charge_window`）。这是 `ChemRelation.Result` 逐点电流字典的积分
  形式；结合左工件的电荷公式，它表明 Cottrell 电荷正是该窗口上 Nernst–Planck
  模型表面电流的积分。 -/
theorem charge_increment (M : COTTRELL.CottrellModel) (τ0 : ℝ) (hτ0 : 0 < τ0) {τ : ℝ}
    (hτ : τ0 < τ) :
    M.charge τ - M.charge τ0 =
      M.n * M.A * ∫ s in τ0..τ,
        (-(NPFLUX.currentDensity (cottrellSystem M τ0 hτ0) (0 : NPFLUX.Point) s 0)) :=
  charge_window M τ0 hτ0 hτ

namespace Witness

/-- **Concrete non-empty witness.**  The unit Cottrell model
`n = A = c_b = D = F = 1` at the physical Cottrell time `τ = 1/π`, with bridge
threshold `τ₀ = 1/(2π)`, instantiates the full relation statement, so the result
is not vacuous.  At this time the Cottrell current equals `1`, the
Nernst–Planck surface current density equals `-1`, and the surface flux is
`-1`.

  **非空具体见证。** 单位 Cottrell 模型 `n = A = c_b = D = F = 1` 在物理 Cottrell
  时间 `τ = 1/π`、桥阈值 `τ₀ = 1/(2π)` 处实例化完整关系陈述，因此该结果非空。
  此时 Cottrell 电流等于 `1`，Nernst–Planck 表面电流密度等于 `-1`，表面通量为
  `-1`。 -/
theorem witness_Result :
    RelationStatement COTTRELL.witnessModel (1 / Real.pi) (by positivity) :=
  Result COTTRELL.witnessModel (1 / Real.pi) (by positivity)

theorem witness_current :
    COTTRELL.witnessModel.current (1 / Real.pi) = 1 := by
  rw [COTTRELL.current_formula COTTRELL.witnessModel (by positivity : (0 : ℝ) < 1 / Real.pi)]
  unfold COTTRELL.witnessModel COTTRELL.witnessConstants
  norm_num

theorem witness_currentDensity :
    NPFLUX.currentDensity
        (cottrellSystem COTTRELL.witnessModel (1 / (2 * Real.pi)) (by positivity))
        (0 : NPFLUX.Point) (1 / Real.pi) 0 = -1 := by
  have hτ0 : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
  have hτ : (0 : ℝ) < 1 / Real.pi := by positivity
  rw [currentDensity_cottrellSystem COTTRELL.witnessModel (1 / (2 * Real.pi)) hτ0
      (0 : NPFLUX.Point) (1 / Real.pi) 0,
    speciesFlux_cottrellSystem COTTRELL.witnessModel (1 / (2 * Real.pi)) hτ0
      (0 : NPFLUX.Point) (1 / Real.pi) 0]
  have hge : (1 : ℝ) / (2 * Real.pi) ≤ 1 / Real.pi := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  rw [cottrellTime_of_ge hτ0 hge]
  simp only [ite_true]
  have hsg : deriv (fun ξ : ℝ => COTTRELL.witnessModel.profile ξ (1 / Real.pi))
      ((0 : NPFLUX.Point) 0) = COTTRELL.witnessModel.surfaceGradient (1 / Real.pi) := rfl
  rw [hsg, COTTRELL.surface_gradient_formula COTTRELL.witnessModel hτ]
  unfold COTTRELL.witnessModel COTTRELL.witnessConstants
  norm_num

theorem witness_speciesFlux :
    NPFLUX.speciesFlux
        (cottrellSystem COTTRELL.witnessModel (1 / (2 * Real.pi)) (by positivity))
        () (0 : NPFLUX.Point) (1 / Real.pi) 0 = -1 := by
  have hτ0 : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
  rw [speciesFlux_cottrellSystem COTTRELL.witnessModel (1 / (2 * Real.pi)) hτ0
      (0 : NPFLUX.Point) (1 / Real.pi) 0]
  have hge : (1 : ℝ) / (2 * Real.pi) ≤ 1 / Real.pi := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  rw [cottrellTime_of_ge hτ0 hge]
  simp only [ite_true]
  have hsg : deriv (fun ξ : ℝ => COTTRELL.witnessModel.profile ξ (1 / Real.pi))
      ((0 : NPFLUX.Point) 0) = COTTRELL.witnessModel.surfaceGradient (1 / Real.pi) := rfl
  rw [hsg, COTTRELL.surface_gradient_formula COTTRELL.witnessModel (by positivity : (0 : ℝ) < 1 / Real.pi)]
  unfold COTTRELL.witnessModel COTTRELL.witnessConstants
  norm_num

/-- The concrete witness satisfies the current dictionary
`i(τ) = n A · (-i_NP(0,τ)_0)` with the values `i(1/π) = 1` and
`i_NP(0,1/π)_0 = -1`. -/
theorem witness_current_dictionary :
    COTTRELL.witnessModel.current (1 / Real.pi) =
      COTTRELL.witnessModel.n * COTTRELL.witnessModel.A *
        (-(NPFLUX.currentDensity
          (cottrellSystem COTTRELL.witnessModel (1 / (2 * Real.pi)) (by positivity))
          (0 : NPFLUX.Point) (1 / Real.pi) 0)) := by
  rw [witness_current, witness_currentDensity]
  unfold COTTRELL.witnessModel
  norm_num

/-- The concrete witness respects the absorbing electrode boundary condition:
the bridged Nernst–Planck concentration at the electrode surface vanishes at
`τ = 1/π`. -/
theorem witness_boundary :
    (cottrellSystem COTTRELL.witnessModel (1 / (2 * Real.pi)) (by positivity)).concentration ()
      (0 : NPFLUX.Point) (1 / Real.pi) = 0 := by
  change COTTRELL.witnessModel.profile ((0 : NPFLUX.Point) 0)
    (cottrellTime (1 / (2 * Real.pi)) (1 / Real.pi)) = 0
  have hge : (1 : ℝ) / (2 * Real.pi) ≤ 1 / Real.pi := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  rw [cottrellTime_of_ge (by positivity) hge]
  exact COTTRELL.profile_surface_zero COTTRELL.witnessModel (by positivity)

/-- The concrete witness satisfies the Nernst–Planck species balance at the
electrode surface at time `1/π`. -/
theorem witness_balance :
    deriv (fun s : ℝ =>
        (cottrellSystem COTTRELL.witnessModel (1 / (2 * Real.pi)) (by positivity)).concentration ()
          (0 : NPFLUX.Point) s) (1 / Real.pi) +
      NPFLUX.divergence (fun y : NPFLUX.Point =>
        NPFLUX.speciesFlux
          (cottrellSystem COTTRELL.witnessModel (1 / (2 * Real.pi)) (by positivity))
          () y (1 / Real.pi)) (0 : NPFLUX.Point) = 0 := by
  have hτ0 : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
  have hlt : (1 : ℝ) / (2 * Real.pi) < 1 / Real.pi := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  exact cottrell_balance COTTRELL.witnessModel (1 / (2 * Real.pi)) hτ0 (0 : NPFLUX.Point) hlt

end Witness

end

end ChemRelation

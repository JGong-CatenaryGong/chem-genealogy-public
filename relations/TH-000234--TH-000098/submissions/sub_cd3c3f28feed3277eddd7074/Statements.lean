/-
  Main declarations for the relation between TH-000234 (Restriction of
  Intramolecular Motion by Accessible-Configuration Confinement) and TH-000098
  (Fluorescence Anisotropy and Perrin Rotational-Diffusion Relation).

  [English] `ChemRelation.Result` composes the left hard-confinement rate
  inequality with the right Perrin relation through the explicit lifetime
  bridge `τ(D) = (kr + k(D))⁻¹`.  It proves the left barrier/rate ordering, the
  lifetime ordering `τsol ≤ τagg`, the Perrin evaluations at both lifetimes,
  the sign-dependent anisotropy ordering, the `r0 = 0` collapse, and the exact
  difference formula.  Boundary lemmas record the zero-radiative-rate failure
  and the left-only path obstruction; the concrete witnesses instantiate the
  relation at the empty-funnel left model for positive, zero and negative
  `r0`.

  [中文] `ChemRelation.Result` 通过显式寿命桥 `τ(D) = (kr + k(D))⁻¹` 把左工件
  硬约束速率不等式与右工件 Perrin 关系复合起来。它证明左工件势垒/速率次序、
  寿命次序 `τsol ≤ τagg`、两个寿命处的 Perrin 求值、符号依赖的各向异性次序、
  `r0 = 0` 的坍缩，以及精确差值公式。边界引理记录零辐射速率失效与仅属于左工件
  的路径阻断；具体见证在空漏斗左模型上实例化正、零、负 `r0`。
-/
import Proofs

namespace ChemRelation

noncomputable section

variable {Q : Type*}

/-- **Primary result (conditional composition).**  Let `M` be a left
    hard-confinement model, let `A, kB, T > 0`, let `kr > 0` be the added
    homogeneous radiative rate, let `θ > 0` be the right-hand rotational
    correlation time, let `r0` be the fundamental anisotropy and `I0 ≠ 0` the
    initial fluorescence intensity.  Assume the explicit lifetime bridge
    `τsol = (kr + k(Dsol))⁻¹` and `τagg = (kr + k(Dagg))⁻¹`, with the right-hand
    parameters shared across the two domains.  Then:

    1. the left barrier is monotone under a nonempty funnel intersection;
    2. the left nonradiative rate obeys `k(Dagg) ≤ k(Dsol)`;
    3. the lifetimes obey `τsol ≤ τagg`;
    4. the right Perrin relation evaluates at both lifetimes;
    5. if `r0 > 0`, then `r̄(Dagg) ≤ r̄(Dsol)`; if `r0 < 0`, the inequality is
       reversed; if `r0 = 0`, both anisotropies vanish;
    6. the exact difference is
       `r̄(Dagg) - r̄(Dsol) = r0 θ (τsol - τagg)/((τagg + θ)(τsol + θ))`.

    The bridge and shared-parameter assumptions are explicit; the result is a
    conditional composition, not an equivalence of the two theories.

    **主结果（条件组合）。** 设 `M` 为左工件硬约束模型，`A, kB, T > 0`，
    `kr > 0` 为新增均质辐射速率，`θ > 0` 为右工件转动相关时间，`r0` 为基本各向
    异性，`I0 ≠ 0` 为初始荧光强度。假设显式寿命桥
    `τsol = (kr + k(Dsol))⁻¹`、`τagg = (kr + k(Dagg))⁻¹`，且右工件参数在两个
    域间共享。则：

    1. 漏斗交集非空时左工件势垒单调；
    2. 左工件非辐射速率满足 `k(Dagg) ≤ k(Dsol)`；
    3. 寿命满足 `τsol ≤ τagg`；
    4. 右工件 Perrin 关系在两个寿命处成立；
    5. 若 `r0 > 0`，则 `r̄(Dagg) ≤ r̄(Dsol)`；若 `r0 < 0`，不等号反向；若
       `r0 = 0`，两者均为零；
    6. 精确差值为
       `r̄(Dagg) - r̄(Dsol) = r0 θ (τsol - τagg)/((τagg + θ)(τsol + θ))`。

    桥与共享参数假设均为显式；本结果是条件组合，不是两条理论的等价。 -/
theorem Result (M : RIMCONF.ConfinementModel Q)
    {A kB T kr θ r0 I0 τsol τagg : ℝ}
    (hA : 0 < A) (hkB : 0 < kB) (hT : 0 < T)
    (hkr : 0 < kr) (hθ : 0 < θ) (hI0 : I0 ≠ 0)
    (hτsol : LifetimeBridge M A kB T kr M.Dsol τsol)
    (hτagg : LifetimeBridge M A kB T kr M.Dagg τagg) :
    ((M.Dagg ∩ M.C).Nonempty →
        RIMCONF.domainBarrier M M.Dsol ≤ RIMCONF.domainBarrier M M.Dagg) ∧
    RIMCONF.domainRate M A kB T M.Dagg ≤ RIMCONF.domainRate M A kB T M.Dsol ∧
    τsol ≤ τagg ∧
    0 < τsol ∧ 0 < τagg ∧
    ANISO.steadyAnisotropy I0 τsol r0 θ = r0 * θ / (τsol + θ) ∧
    ANISO.steadyAnisotropy I0 τagg r0 θ = r0 * θ / (τagg + θ) ∧
    (0 < r0 → ANISO.steadyAnisotropy I0 τagg r0 θ ≤
        ANISO.steadyAnisotropy I0 τsol r0 θ) ∧
    (r0 < 0 → ANISO.steadyAnisotropy I0 τsol r0 θ ≤
        ANISO.steadyAnisotropy I0 τagg r0 θ) ∧
    (r0 = 0 → ANISO.steadyAnisotropy I0 τagg r0 θ = 0 ∧
        ANISO.steadyAnisotropy I0 τsol r0 θ = 0) ∧
    ANISO.steadyAnisotropy I0 τagg r0 θ - ANISO.steadyAnisotropy I0 τsol r0 θ =
      r0 * θ * (τsol - τagg) / ((τagg + θ) * (τsol + θ)) :=
  resultCore M hA hkB hT hkr hθ hI0 hτsol hτagg

/-- **Reciprocal (Perrin-plot) form at the composite lifetimes.**  When
    `r0 ≠ 0`, the composed observable obeys the right-hand reciprocal Perrin
    relation at each domain.

    **复合寿命处的倒数（Perrin 图）形式。** 当 `r0 ≠ 0` 时，复合可观测量在每个
    域上满足右工件倒数 Perrin 关系。 -/
theorem reciprocal_form (M : RIMCONF.ConfinementModel Q)
    {A kB T kr θ r0 I0 : ℝ} (hA : 0 < A) (hkr : 0 < kr) (hθ : 0 < θ)
    (hI0 : I0 ≠ 0) (hr0 : r0 ≠ 0) (D : Set Q) :
    1 / anisotropyOf M A kB T kr θ r0 I0 D =
      (1 / r0) * (1 + lifetimeOf M A kB T kr D / θ) :=
  anisotropyOf_reciprocal M hA hkr hθ hI0 hr0 D

/-- **Strict observational distinguishability.**  If the left-hand rates are
    strictly ordered (`k(Dagg) < k(Dsol)`) and `r0 ≠ 0`, then the steady-state
    anisotropies are strictly ordered: decreasing for `r0 > 0`, increasing for
    `r0 < 0`.  Thus the confinement difference is observable in `r̄` whenever
    the dipole angle is not at the magic angle `r0 = 0`.

    **严格观测可区分性。** 若左工件速率严格有序（`k(Dagg) < k(Dsol)`）且
    `r0 ≠ 0`，则稳态各向异性严格有序：`r0 > 0` 时递减，`r0 < 0` 时递增。因此
    只要偶极角不在魔角 `r0 = 0`，约束差异就可在 `r̄` 中观测。 -/
theorem strict_anisotropy_distinguishability (M : RIMCONF.ConfinementModel Q)
    {A kB T kr θ r0 I0 : ℝ} (hA : 0 < A) (hkr : 0 < kr) (hθ : 0 < θ)
    (hI0 : I0 ≠ 0) (hr0 : r0 ≠ 0)
    (hstrict : RIMCONF.domainRate M A kB T M.Dagg <
      RIMCONF.domainRate M A kB T M.Dsol) :
    (0 < r0 ∧ anisotropyOf M A kB T kr θ r0 I0 M.Dagg <
        anisotropyOf M A kB T kr θ r0 I0 M.Dsol) ∨
    (r0 < 0 ∧ anisotropyOf M A kB T kr θ r0 I0 M.Dsol <
        anisotropyOf M A kB T kr θ r0 I0 M.Dagg) := by
  rcases lt_or_gt_of_ne hr0 with hneg | hpos
  · exact Or.inr ⟨hneg,
      anisotropyOf_sol_lt_agg_of_neg_of_rate_lt M hA hkr hθ hI0 hneg hstrict⟩
  · exact Or.inl ⟨hpos,
      anisotropyOf_agg_lt_sol_of_pos_of_rate_lt M hA hkr hθ hI0 hpos hstrict⟩

/-- **Zero-radiative-rate boundary.**  The main theorem assumes `kr > 0`.
    If `kr = 0` and the aggregate funnel is empty, then the left rate is
    `k(Dagg) = 0`, so the composite total rate is `0`, the inverse total rate
    is `0`, and no positive lifetime can satisfy the lifetime bridge.  The
    right-hand model's requirement `τ > 0` therefore fails at this boundary.

    **零辐射速率边界。** 主定理假设 `kr > 0`。若 `kr = 0` 且聚集体漏斗为空，
    则左工件速率 `k(Dagg) = 0`，复合总速率为 `0`，总速率倒数为 `0`，不存在正
    寿命满足寿命桥。因此右工件模型要求 `τ > 0` 在此边界失效。 -/
theorem zero_radiative_boundary (M : RIMCONF.ConfinementModel Q)
    {A kB T τ : ℝ} (hempty : M.Dagg ∩ M.C = ∅) (hτ : 0 < τ) :
    ¬ LifetimeBridge M A kB T 0 M.Dagg τ := by
  intro h
  have hbar : RIMCONF.domainBarrier M M.Dagg = ⊤ := by
    unfold RIMCONF.domainBarrier
    exact RIMCONF.barrier_eq_top_of_empty M.F M.FR hempty
  have hrate0 : RIMCONF.domainRate M A kB T M.Dagg = 0 := by
    unfold RIMCONF.domainRate
    rw [hbar]
    exact RIMCONF.rateConstant_top A kB T
  unfold LifetimeBridge lifetimeOf totalRate at h
  rw [hrate0, add_zero, inv_zero] at h
  linarith

/-- **Left-only path obstruction.**  When `Dagg ∩ C = ∅`, no continuous path
    lying entirely in `Dagg` reaches the nonradiative funnel `C`.  This is the
    left artifact's result `RIMCONF.no_path_from_agg_reaches_C`; it has no
    right-hand counterpart in this relation.

    **仅属于左工件的路径阻断。** 当 `Dagg ∩ C = ∅` 时，完全位于 `Dagg` 内的
    连续路径不能到达非辐射漏斗 `C`。这是左工件结果
    `RIMCONF.no_path_from_agg_reaches_C`；本关系中没有右工件对应物。 -/
theorem path_obstruction [TopologicalSpace Q] (M : RIMCONF.ConfinementModel Q)
    (hempty : M.Dagg ∩ M.C = ∅) :
    ¬ ∃ γ : ℝ → Q, Continuous γ ∧ (∀ t, γ t ∈ M.Dagg) ∧ ∃ t, γ t ∈ M.C :=
  RIMCONF.no_path_from_agg_reaches_C M hempty

namespace Witness

/-- The left witness model has zero aggregate rate and unit solution rate for
    `A = kB = T = 1` in the empty-funnel case.

    **见证模型速率。** 在空漏斗情形下，取 `A = kB = T = 1`，左工件见证模型的
    聚集体速率为零、溶液速率为一。 -/
lemma witness_rates :
    RIMCONF.domainRate RIMCONF.witnessEmptyModel 1 1 1
        RIMCONF.witnessEmptyModel.Dagg = 0 ∧
    RIMCONF.domainRate RIMCONF.witnessEmptyModel 1 1 1
        RIMCONF.witnessEmptyModel.Dsol = 1 :=
  ⟨RIMCONF.witness_empty_agg_rate, RIMCONF.witness_empty_sol_rate⟩

/-- The lifetime bridge holds at `τsol = 1/2` and `τagg = 1` for the
    empty-funnel witness model with `kr = 1`.

    **见证寿命桥。** 对空漏斗见证模型与 `kr = 1`，寿命桥在
    `τsol = 1/2`、`τagg = 1` 处成立。 -/
lemma witness_bridges :
    LifetimeBridge RIMCONF.witnessEmptyModel 1 1 1 1
        RIMCONF.witnessEmptyModel.Dsol (1 / 2) ∧
    LifetimeBridge RIMCONF.witnessEmptyModel 1 1 1 1
        RIMCONF.witnessEmptyModel.Dagg 1 := by
  constructor
  · unfold LifetimeBridge lifetimeOf totalRate
    rw [RIMCONF.witness_empty_sol_rate]
    norm_num
  · unfold LifetimeBridge lifetimeOf totalRate
    rw [RIMCONF.witness_empty_agg_rate]
    norm_num

/-- **Non-empty concrete witness.**  Take the left empty-funnel witness model
    `RIMCONF.witnessEmptyModel` (Q = Bool, `Dsol = univ`, `Dagg = {true}`,
    `C = {false}`, `F` with values 0 and 2), `A = kB = T = 1`, the added
    radiative rate `kr = 1`, the right-hand `θ = 1`, `I0 = 1`, and the maximal
    positive dipole case `r0 = 2/5`.  Then `k(Dagg) = 0`, `k(Dsol) = 1`,
    `τsol = 1/2`, `τagg = 1`, the steady anisotropies are `1/5` and `4/15`, and
    the aggregate anisotropy is strictly smaller.  This instantiates the
    positive-`r0` branch of `ChemRelation.Result` with all bridge hypotheses.

    **非空具体见证。** 取左工件空漏斗见证模型 `RIMCONF.witnessEmptyModel`
    （Q = Bool、`Dsol = univ`、`Dagg = {true}`、`C = {false}`、`F` 取值 0 与 2）、
    `A = kB = T = 1`、新增辐射速率 `kr = 1`、右工件 `θ = 1`、`I0 = 1`，以及最大
    正偶极情形 `r0 = 2/5`。则 `k(Dagg) = 0`、`k(Dsol) = 1`、`τsol = 1/2`、
    `τagg = 1`，稳态各向异性分别为 `1/5` 与 `4/15`，且聚集体各向异性严格更小。
    这在全部桥假设下实例化 `ChemRelation.Result` 的正 `r0` 分支。 -/
theorem witness_Result :
    LifetimeBridge RIMCONF.witnessEmptyModel 1 1 1 1
        RIMCONF.witnessEmptyModel.Dsol (1 / 2) ∧
    LifetimeBridge RIMCONF.witnessEmptyModel 1 1 1 1
        RIMCONF.witnessEmptyModel.Dagg 1 ∧
    RIMCONF.domainRate RIMCONF.witnessEmptyModel 1 1 1
        RIMCONF.witnessEmptyModel.Dagg = 0 ∧
    RIMCONF.domainRate RIMCONF.witnessEmptyModel 1 1 1
        RIMCONF.witnessEmptyModel.Dsol = 1 ∧
    ANISO.steadyAnisotropy 1 (1 / 2) (2 / 5) 1 = 4 / 15 ∧
    ANISO.steadyAnisotropy 1 1 (2 / 5) 1 = 1 / 5 ∧
    ANISO.steadyAnisotropy 1 1 (2 / 5) 1 <
      ANISO.steadyAnisotropy 1 (1 / 2) (2 / 5) 1 := by
  obtain ⟨hτsol, hτagg⟩ := witness_bridges
  have hrate := witness_rates
  have hsol_val : ANISO.steadyAnisotropy 1 (1 / 2) (2 / 5) 1 = 4 / 15 := by
    rw [ANISO.steady_perrin 1 (1 / 2) (2 / 5) 1
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hagg_val : ANISO.steadyAnisotropy 1 1 (2 / 5) 1 = 1 / 5 := by
    rw [ANISO.steady_perrin 1 1 (2 / 5) 1
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hτsol, hτagg, hrate.1, hrate.2, hsol_val, hagg_val, ?_⟩
  rw [hsol_val, hagg_val]
  norm_num

/-- **Direct instance of the main theorem.**  Calling `ChemRelation.Result` at
    the witness data (empty-funnel left model, `A = kB = T = kr = θ = I0 = 1`,
    `r0 = 2/5`, `τsol = 1/2`, `τagg = 1`) yields the positive-`r0` anisotropy
    inequality.  This shows the main theorem is non-vacuous at a concrete
    instance.

    **主定理的直接实例。** 在见证数据（空漏斗左模型、
    `A = kB = T = kr = θ = I0 = 1`、`r0 = 2/5`、`τsol = 1/2`、`τagg = 1`）上调用
    `ChemRelation.Result`，得到正 `r0` 的各向异性不等式。这说明主定理在具体
    实例上非空。 -/
theorem witness_main_instance :
    ANISO.steadyAnisotropy 1 1 (2 / 5) 1 ≤
      ANISO.steadyAnisotropy 1 (1 / 2) (2 / 5) 1 := by
  have h := Result (M := RIMCONF.witnessEmptyModel)
    (A := 1) (kB := 1) (T := 1) (kr := 1) (θ := 1) (r0 := 2 / 5) (I0 := 1)
    (τsol := 1 / 2) (τagg := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) witness_bridges.1 witness_bridges.2
  exact h.2.2.2.2.2.2.2.1 (by norm_num)

/-- **Zero-`r0` witness (observational collapse).**  On the same witness data
    with `r0 = 0`, both steady anisotropies vanish; the lifetime ordering
    `τsol < τagg` is not observable in the steady-state anisotropy.

    **零 `r0` 见证（观测坍缩）。** 同一见证数据取 `r0 = 0`，两个稳态各向异性均为
    零；寿命次序 `τsol < τagg` 在稳态各向异性中不可观测。 -/
theorem witness_zero_r0 :
    ANISO.steadyAnisotropy 1 (1 / 2) 0 1 = 0 ∧
    ANISO.steadyAnisotropy 1 1 0 1 = 0 := by
  constructor
  · rw [ANISO.steady_perrin 1 (1 / 2) 0 1
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [ANISO.steady_perrin 1 1 0 1
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num

/-- **Negative-`r0` witness (sign reversal).**  On the same witness data with
    the minimal allowed fundamental anisotropy `r0 = -1/5`, the aggregate
    steady anisotropy `-1/10` is larger than the solution value `-2/15`: the
    ordering is reversed relative to the positive-`r0` branch.

    **负 `r0` 见证（符号反转）。** 同一见证数据取最小允许基本各向异性
    `r0 = -1/5`，聚集体稳态各向异性 `-1/10` 大于溶液值 `-2/15`：次序相对于正
    `r0` 分支反转。 -/
theorem witness_negative_r0 :
    ANISO.steadyAnisotropy 1 (1 / 2) (-1 / 5) 1 = -2 / 15 ∧
    ANISO.steadyAnisotropy 1 1 (-1 / 5) 1 = -1 / 10 ∧
    ANISO.steadyAnisotropy 1 (1 / 2) (-1 / 5) 1 <
      ANISO.steadyAnisotropy 1 1 (-1 / 5) 1 := by
  constructor
  · rw [ANISO.steady_perrin 1 (1 / 2) (-1 / 5) 1
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  constructor
  · rw [ANISO.steady_perrin 1 1 (-1 / 5) 1
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [ANISO.steady_perrin 1 (1 / 2) (-1 / 5) 1
      (by norm_num) (by norm_num) (by norm_num)]
    rw [ANISO.steady_perrin 1 1 (-1 / 5) 1
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num

end Witness

end

end ChemRelation

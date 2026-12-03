/-
  ChemRelation — proofs for the formal relation between
  TH-000019 Noncompetitive Inhibition and
  TH-000020 Quasi-Steady-State Approximation.

  Contents / 内容:
  * the apparent-parameter bridge `ApparentParameterBridge` and the
    pointwise rate correspondence `rate_correspondence`: under
    `M.Vmax = V/α` and `M.Km = K`, the QSSA rate equals the pure
    noncompetitive rate at every substrate concentration;
  * `bridge_satisfiable`: every positive `(V,K,α)` admits a realizing
    mechanism, so the bridge is an identification, not an extra
    restriction;
  * the canonical realization `realizedMechanism` and its parameter
    identities `realizedMechanism_Km`, `realizedMechanism_Vmax`;
  * the observable semantics shared by both sides: half-saturation at
    `K = K_m` (`qssaRate_half`, `half_saturation_correspondence`) and the
    substrate asymptote `V/α = V_max` (`asymptote_correspondence`);
  * the gauge redundancy of the left parametrization
    (`ncomp_gauge`) and the fact that the QSSA rate depends only on
    `(V_max, K_m)` (`qssa_rate_determined_by_parameters`), which are the
    two structural reasons for the observational equivalence;
  * the kernel `RateLaw` interface correspondence
    `rateLaw_correspondence`;
  * boundary witnesses: the diagonal restriction `α = β` is substantive
    (`diagonal_premise_substantive`) and the exact QSSA condition is not
    automatic (`qssa_condition_substantive`,
    `qssa_has_internal_complex`).

  All statements use only the accepted declarations of the two interface
  copies. The bridge is an explicit hypothesis of every theorem that
  needs it; no physical bridge is postulated and no axiom is introduced.
-/
import Definitions

namespace ChemRelation

open QSSA

/-! ## The canonical realizing mechanism -/

/-- 标准实现机制的 `K_m`（中文）：`realizedMechanism Vm Km` 的 Michaelis
常数恰为 `Km`。

The `K_m` of the canonical realizing mechanism: `realizedMechanism Vm Km`
has Michaelis constant exactly `Km`. -/
theorem realizedMechanism_Km (Vm Km : ℝ) (hVm : 0 < Vm) (hKm : 0 < Km) :
    (realizedMechanism Vm Km hVm hKm).Km = Km := by
  unfold realizedMechanism QSSA.Mechanism.Km
  ring

/-- 标准实现机制的 `V_max`（中文）：`realizedMechanism Vm Km` 的最大速率
恰为 `Vm`。

The `V_max` of the canonical realizing mechanism: `realizedMechanism Vm
Km` has maximal rate exactly `Vm`. -/
theorem realizedMechanism_Vmax (Vm Km : ℝ) (hVm : 0 < Vm) (hKm : 0 < Km) :
    (realizedMechanism Vm Km hVm hKm).Vmax = Vm := by
  unfold realizedMechanism QSSA.Mechanism.Vmax
  have hET : 1 + Vm / Km ≠ 0 := by positivity
  field_simp [hET]

/-- 表观参数桥的可满足性（中文）：对任意正的 `V, K, α`，存在
QSSA 机制 `M` 使 `M.Vmax = V/α` 且 `M.Km = K`。由
`realizedMechanism (V/α) K` 构造。因此桥前提不是额外物理限制，
而是「任意正表观参数对都可被某个机制实现」这一可表示性事实。

Satisfiability of the apparent-parameter bridge: for every positive
`V, K, α` there exists a QSSA mechanism `M` with `M.Vmax = V/α` and
`M.Km = K`, namely `realizedMechanism (V/α) K`. Hence the bridge is not
an extra physical restriction but the representability fact that every
positive apparent-parameter pair is realized by some mechanism. -/
theorem bridge_satisfiable {V K α : ℝ} (hV : 0 < V) (hK : 0 < K) (hα : 0 < α) :
    ∃ M : QSSA.Mechanism, ApparentParameterBridge M V K α := by
  refine ⟨realizedMechanism (V / α) K (div_pos hV hα) hK, ?_⟩
  exact ⟨realizedMechanism_Vmax (V / α) K (div_pos hV hα) hK,
    realizedMechanism_Km (V / α) K (div_pos hV hα) hK⟩

/-! ## The pointwise rate correspondence -/

/-- 速率对应（中文）：在表观参数桥下，QSSA 速率与纯非竞争速率在**每个**
底物浓度处恒等：`qssaRate S = (V/α)·S/(K+S)`。这是观察等价的核心
逐点恒等式；它不依赖任何分母非零假设（Lean 的除法是全定义的，两侧
分母的结构完全相同）。

Pointwise rate correspondence: under the apparent-parameter bridge the
QSSA rate equals the pure noncompetitive rate at **every** substrate
concentration, `qssaRate S = (V/α)·S/(K+S)`. This is the pointwise
identity behind the observational equivalence; it needs no
nonzero-denominator hypothesis (Lean division is total and the
denominators have identical structure on both sides). -/
theorem rate_correspondence (M : QSSA.Mechanism) {V K α : ℝ}
    (h : ApparentParameterBridge M V K α) :
    ∀ S : ℝ, M.qssaRate S = NCOMP.noncompetitiveRate V K S α := by
  intro S
  rw [M.qssaRate_eq_mmRate]
  unfold QSSA.Mechanism.mmRate NCOMP.noncompetitiveRate
  rw [h.1, h.2]

/-- 共享 `RateLaw` 接口对应（中文）：在表观参数桥下，右侧
`QSSA.Mechanism.qssaRateLaw` 的 `rate` 函数与左侧
`NCOMP.noncompetitiveRateLaw` 的 `rate` 函数逐点相等。

Shared `RateLaw` interface correspondence: under the apparent-parameter
bridge the `rate` function of the right `qssaRateLaw` equals the `rate`
function of the left `noncompetitiveRateLaw` pointwise. -/
theorem rateLaw_correspondence (M : QSSA.Mechanism) {V K α : ℝ}
    (h : ApparentParameterBridge M V K α) :
    ∀ S : ℝ, M.qssaRateLaw.rate S = (NCOMP.noncompetitiveRateLaw V K α).rate S := by
  intro S
  rw [M.qssaRateLaw_rate, NCOMP.noncompetitiveRateLaw_rate]
  exact rate_correspondence M h S

/-! ## Shared observable semantics -/

/-- QSSA 速率的半饱和点（中文）：`S = K_m` 处 QSSA 速率恰为
`V_max/2`。

Half-saturation of the QSSA rate: at `S = K_m` the QSSA rate is exactly
`V_max/2`. -/
theorem qssaRate_half (M : QSSA.Mechanism) : M.qssaRate M.Km = M.Vmax / 2 := by
  rw [M.qssaRate_eq_mmRate]
  unfold QSSA.Mechanism.mmRate
  have hKm : M.Km ≠ 0 := ne_of_gt M.Km_pos
  have hden : M.Km + M.Km ≠ 0 :=
    ne_of_gt (M.Km_denom_pos (S := M.Km) (le_of_lt M.Km_pos))
  field_simp [hden]
  ring

/-- 表观参数桥的必要性（中文）：若 QSSA 机制 `M` 的速率函数在
`S ≥ 0` 上与纯非竞争速率 `(V/α)·S/(K+S)` 恒等（`V,K,α` 均正），则
表观参数桥必然成立：`M.Vmax = V/α` 且 `M.Km = K`。证明用两侧共同的
底物渐近值（`V/α = V_max`）与半饱和点（`S = K_m = K`）。因此表观参数
识别不是充分性的附加条件，而是速率观察等价的精确条件。

Necessity of the apparent-parameter bridge: if the rate function of a QSSA
mechanism `M` equals the pure noncompetitive rate `(V/α)·S/(K+S)` on
`S ≥ 0` (with positive `V,K,α`), then the bridge necessarily holds,
`M.Vmax = V/α` and `M.Km = K`. The proof uses the substrate asymptote
(`V/α = V_max`) and the half-saturation point (`S = K_m = K`) shared by
the two sides. Hence the apparent-parameter identification is not a
sufficient-only extra condition but the exact condition for observational
agreement. -/
theorem observable_parameters_unique (M : QSSA.Mechanism) {V K α : ℝ}
    (_hV : 0 < V) (hK : 0 < K) (hα : 0 < α)
    (h : ∀ S : ℝ, 0 ≤ S → M.qssaRate S = NCOMP.noncompetitiveRate V K S α) :
    ApparentParameterBridge M V K α := by
  have hev : (fun S : ℝ => M.qssaRate S) =ᶠ[Filter.atTop]
      (fun S => NCOMP.noncompetitiveRate V K S α) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with S hS
    exact h S hS
  have hlimN : Filter.Tendsto (fun S => NCOMP.noncompetitiveRate V K S α)
      Filter.atTop (nhds (NCOMP.apparentVmax V α)) :=
    NCOMP.noncompetitive_asymptote hK hα
  have hVmax : M.Vmax = V / α :=
    tendsto_nhds_unique M.qssaRate_tendsto_atTop
      (Filter.Tendsto.congr' hev.symm hlimN)
  have hhalf : M.Vmax / 2 = NCOMP.noncompetitiveRate V K M.Km α := by
    have hk := h M.Km (le_of_lt M.Km_pos)
    rwa [qssaRate_half] at hk
  have hden : K + M.Km ≠ 0 := ne_of_gt (add_pos hK M.Km_pos)
  have hcross : M.Vmax * (K + M.Km) = (M.Vmax * M.Km) * 2 := by
    have h' : M.Vmax / 2 = M.Vmax * M.Km / (K + M.Km) := by
      unfold NCOMP.noncompetitiveRate at hhalf
      rwa [← hVmax] at hhalf
    exact (div_eq_div_iff (by norm_num : (2 : ℝ) ≠ 0) hden).mp h'
  have hfac : M.Vmax * (K - M.Km) = 0 := by nlinarith [hcross]
  have hsub : K - M.Km = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (ne_of_gt M.Vmax_pos)
  exact ⟨hVmax, by linarith⟩

/-- 半饱和语义对应（中文）：对正的 `V, K, α`，标准实现机制在
`S = K`（即 `S = K_m`）处的 QSSA 速率等于左端纯非竞争速率的半饱和值
`(V/α)/2`。这里同时使用了左端的 `NCOMP.noncompetitive_half_saturation`
与右端的 `qssaRate_half`。

Half-saturation correspondence: for positive `V, K, α`, the canonical
realizing mechanism's QSSA rate at `S = K` (i.e. `S = K_m`) equals the
left pure noncompetitive half-saturation value `(V/α)/2`. The proof uses
both the left `NCOMP.noncompetitive_half_saturation` and the right
`qssaRate_half`. -/
theorem half_saturation_correspondence {V K α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hα : 0 < α) :
    (realizedMechanism (V / α) K (div_pos hV hα) hK).qssaRate
        (realizedMechanism (V / α) K (div_pos hV hα) hK).Km
      = NCOMP.noncompetitiveRate V K K α := by
  rw [qssaRate_half]
  rw [NCOMP.noncompetitive_half_saturation hV hK hα]
  unfold NCOMP.apparentVmax
  rw [realizedMechanism_Vmax]

/-- 渐近语义对应（中文）：左端纯非竞争速率与标准实现机制的 QSSA 速率
具有同一个底物渐近值 `V/α`，即两侧的表观最大速率一致。这里实例化了
左端 `NCOMP.noncompetitive_asymptote` 与右端
`QSSA.Mechanism.qssaRate_tendsto_atTop`。

Asymptote correspondence: the left pure noncompetitive rate and the
canonical realizing mechanism's QSSA rate have the same substrate
asymptote `V/α`, i.e. the apparent maximum velocities of the two sides
coincide. This instantiates the left `NCOMP.noncompetitive_asymptote`
and the right `QSSA.Mechanism.qssaRate_tendsto_atTop`. -/
theorem asymptote_correspondence {V K α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hα : 0 < α) :
    Filter.Tendsto (fun S => NCOMP.noncompetitiveRate V K S α) Filter.atTop
        (nhds (NCOMP.apparentVmax V α)) ∧
      Filter.Tendsto
        (fun S => (realizedMechanism (V / α) K (div_pos hV hα) hK).qssaRate S)
        Filter.atTop (nhds (NCOMP.apparentVmax V α)) := by
  constructor
  · exact NCOMP.noncompetitive_asymptote hK hα
  · have h := (realizedMechanism (V / α) K (div_pos hV hα) hK).qssaRate_tendsto_atTop
    rw [realizedMechanism_Vmax] at h
    unfold NCOMP.apparentVmax
    exact h

/-- `α = 1` 的退化（中文）：无抑制极限下，纯非竞争速率律恰为普通的
Michaelis–Menten 饱和律 `V·S/(K+S)`。这是左右两侧共享的未抑制基准点。

Degeneration at `α = 1`: in the uninhibited limit the pure noncompetitive
rate law is exactly the ordinary Michaelis–Menten saturation law
`V·S/(K+S)`, the uninhibited reference shared by both sides. -/
theorem alpha_one_eq_mmRate (V K S : ℝ) :
    NCOMP.noncompetitiveRate V K S 1 = NCOMP.mmRate V K S := by
  unfold NCOMP.noncompetitiveRate NCOMP.mmRate
  norm_num

/-! ## Structural reasons for the observational equivalence -/

/-- 左侧参数化的规范冗余（中文）：`(V, α)` 只通过比值 `V/α` 进入速率律。
对任意 `c ≠ 0`，`noncompetitiveRate (c·V) K S (c·α) =
noncompetitiveRate V K S α`。因此在固定的 `(K,S)` 下，速率观测无法
分辨 `(V,α)` 与 `(cV,cα)`；这一冗余正是表观参数 `V/α` 不可约的原因。

Gauge redundancy of the left parametrization: `(V, α)` enters the rate
law only through the ratio `V/α`. For every `c ≠ 0`,
`noncompetitiveRate (c·V) K S (c·α) = noncompetitiveRate V K S α`. Hence
at fixed `(K,S)` the rate observation cannot distinguish `(V,α)` from
`(cV,cα)`; this redundancy is exactly why only the apparent parameter
`V/α` is identifiable. -/
theorem ncomp_gauge (c V K S α : ℝ) (hc : c ≠ 0) :
    NCOMP.noncompetitiveRate (c * V) K S (c * α)
      = NCOMP.noncompetitiveRate V K S α := by
  unfold NCOMP.noncompetitiveRate
  rw [mul_div_mul_left V α hc]

/-- 右侧机制参数与速率律的分离（中文）：QSSA 速率只依赖于
`(V_max, K_m)`。若两个机制的 `V_max` 与 `K_m` 相同，则它们的 QSSA
速率函数恒等，即使微观参数 `(k₁, k₋₁, k₂, E_T)` 不同。

Separation of mechanism parameters from the rate law on the right: the
QSSA rate depends only on `(V_max, K_m)`. If two mechanisms have the
same `V_max` and `K_m`, their QSSA rate functions coincide even when
their microscopic parameters `(k₁, k₋₁, k₂, E_T)` differ. -/
theorem qssa_rate_determined_by_parameters (M₁ M₂ : QSSA.Mechanism)
    (hV : M₁.Vmax = M₂.Vmax) (hK : M₁.Km = M₂.Km) :
    ∀ S : ℝ, M₁.qssaRate S = M₂.qssaRate S := by
  intro S
  rw [M₁.qssaRate_eq_mmRate, M₂.qssaRate_eq_mmRate]
  unfold QSSA.Mechanism.mmRate
  rw [hV, hK]

/-! ## Boundary and distinguishability witnesses -/

/-- 对角限制的实质性（中文）：左端卡片要求理想非竞争行为 `α = β`；
离开对角线后，同一组参数下的混合抑制速率与纯非竞争速率不相等
（左端已接受见证 `NCOMP.Examples.offDiagonal_ne`）。因此本关系针对的
是卡片的对角分支，而不是任意的混合抑制律。

Substantiveness of the diagonal restriction: the left card requires
ideal noncompetitive behaviour `α = β`; off the diagonal the mixed
inhibition rate differs from the pure noncompetitive rate at the same
parameters (accepted left witness `NCOMP.Examples.offDiagonal_ne`). The
relation therefore concerns the card's diagonal branch, not an arbitrary
mixed-inhibition law. -/
theorem diagonal_premise_substantive :
    NCOMP.mixedRate 1 1 1 1 2 ≠ NCOMP.noncompetitiveRate 1 1 1 1 :=
  NCOMP.Examples.offDiagonal_ne

/-- QSSA 条件的非自动性（中文）：在初始态 `[ES] = 0`、`S = 3` 处，示例
机制的 ES 平衡非零（右端已接受结果 `not_steady_at_initialState`）。
所以速率对应是「精确 QSSA 代数条件下的稳态速率律」层面的对应，而不是
对任意初始轨迹的逐时刻恒等。

Non-automaticity of the QSSA condition: at the initial state `[ES] = 0`
with `S = 3`, the example mechanism's ES balance is nonzero (accepted
right result `not_steady_at_initialState`). The rate correspondence is
therefore a correspondence at the level of the steady-state rate law
under the exact QSSA algebraic condition, not a pointwise identity along
arbitrary initial trajectories. -/
theorem qssa_condition_substantive :
    QSSA.Examples.exampleMechanism.esSteadyStateResidual
      QSSA.Examples.exampleMechanism.ET 3 0 ≠ 0 :=
  QSSA.Mechanism.not_steady_at_initialState QSSA.Examples.exampleMechanism
    (S := 3) (by norm_num)

/-- 内部可观测量的区分点（中文）：右端 QSSA 模型在 `S = 3` 处有严格的
正复合物浓度 `[ES] > 0`；左端纯非竞争速率律的接口中没有 `[ES]` 这一
可观测量。因此两模型只在稳态速率接口上观察等价，超出该接口的内部/
瞬态观测可以区分它们。

Internal-observable distinction: the right QSSA model has strictly
positive complex concentration `[ES] > 0` at `S = 3`, while the left pure
noncompetitive rate-law interface has no `[ES]` observable at all. The
two models are therefore observationally equivalent only at the
steady-state rate interface; internal/transient observations beyond that
interface can distinguish them. -/
theorem qssa_has_internal_complex :
    0 < QSSA.Examples.exampleMechanism.qssaES 3 :=
  QSSA.Examples.exampleMechanism.qssaES_pos (by norm_num)

end ChemRelation

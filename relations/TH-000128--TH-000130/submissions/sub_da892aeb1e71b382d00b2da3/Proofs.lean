/-
  Relation artifact — TH-000128 (`WEG`) versus TH-000130 (`CBLYAP`).

  Proofs module: the proved bridge lemmas.

  【中文】证明模块：桥接引理。所有陈述都由两个已接受接口、显式桥前提
  `IsWegscheiderRealization` 与初等代数/对数恒等式推出，不含任何新公理。

  * `isWegscheiderRealization_toMassAction` —— 符号映射自带桥前提（按定义）。
  * `product_zpow_eq_exp_sum`、`log_reactantMonomial` —— 左理论的整数幂单体项与
    右理论的对数线性通量之间的指数/对数换算。
  * `forwardFlux_eq` / `reverseFlux_eq` —— 右理论的通量 `exp(log k + Σ a_i log c_i)`
    在桥下等于左理论的 `k⁺_r ∏_i c_i^{α_{ir}}`。这是本关系的关键桥引理：两侧的
    "通量"是同一个实数。
  * `pairBalanced_iff_detailedBalance` —— 右理论形式化的逐对平衡
    `PairBalanced` 与左理论的 `DetailedBalance` 在桥下**等价**（同一个谓词）。
  * `pairBalanced_implies_complexBalance` —— 逐对平衡蕴含右卡片文字的复平衡条件
    （右工件用更强的逐对平衡替换了卡片的复平衡，这一方向因此自动成立）。
  * `wegscheider_of_pairBalanced` —— 由右理论的逐对平衡出发，经左理论主定理
    `WEG.ReversibleNetwork.weg_main` 得到 Wegscheider 乘积与对数条件。
  * `lyapunov_certificate` —— 在同一桥与同一平衡前提下，右卡片的 Lyapunov
    非负性、刚性（`V = 0 ↔ c = c*`）与耗散非正同时可用。
  * `netDetailedBalance_iff_logRatio_eq_zero` —— 左理论的净形式 `∏ c_i^{ν} = K_r`
    等价于右理论的对数通量比为零。
  * `gradient_pairing_eq_zero` —— 当 `c` 与 `c*` 都平衡时，右理论的
    `stoich_dot_log` 恒等式给出左理论整数净化学计量与对数浓度比的正交性。

  [English] Proof module: the proved bridge lemmas.  Every statement is derived
  from the two accepted interfaces, the explicit bridge premise
  `IsWegscheiderRealization`, and elementary algebraic/logarithmic identities;
  nothing is axiomatic.  See the Chinese block above for the itemised list.
-/
import Definitions
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Finset
open scoped BigOperators

namespace ChemRelation

variable {n m : ℕ}

/-! ### The induced bridge premise / 由符号映射诱导的桥前提 -/

/-- 【中文】符号映射 `toMassAction` 自动满足桥前提 `IsWegscheiderRealization`：
这是定义层面的对齐，不是新假设。

[English] The symbol mapping `toMassAction` automatically satisfies the bridge
premise `IsWegscheiderRealization`: this is a definitional alignment, not a new
assumption. -/
theorem isWegscheiderRealization_toMassAction (W : WEG.ReversibleNetwork (Fin n) (Fin m)) :
    IsWegscheiderRealization (toMassAction W) W :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! ### Exponential/logarithmic bookkeeping between the two flux conventions -/

section FluxBridge

variable (W : WEG.ReversibleNetwork (Fin n) (Fin m))

/-- 【中文】左理论的整数幂单体项等于右理论对数形式的指数：
`∏_i c_i^{e_i} = exp (∑_i e_i log c_i)`（`c_i > 0`）。

[English] The left theory's integer-power monomial equals the exponential of the
right theory's log-linear form:
`∏_i c_i^{e_i} = exp (∑_i e_i log c_i)` for `c_i > 0`. -/
theorem product_zpow_eq_exp_sum (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (e : Fin n → ℕ) :
    (∏ i, c i ^ (e i : ℤ)) = Real.exp (∑ i, (e i : ℝ) * Real.log (c i)) := by
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.exp_nat_mul, Real.exp_log (hc i), zpow_natCast]

/-- 【中文】左理论反应物单体项的对数：
`log (∏_i c_i^{α_{ir}}) = ∑_i α_{ir} log c_i`（`c_i > 0`）。

[English] Logarithm of the left theory's reactant monomial:
`log (∏_i c_i^{α_{ir}}) = ∑_i α_{ir} log c_i` for `c_i > 0`. -/
theorem log_reactantMonomial (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (r : Fin m) :
    Real.log (W.reactantMonomial c r) = ∑ i, (W.alpha r i : ℝ) * Real.log (c i) := by
  unfold WEG.ReversibleNetwork.reactantMonomial WEG.ReversibleNetwork.monomial
  rw [Real.log_prod (fun i _ => zpow_ne_zero _ (ne_of_gt (hc i)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.log_zpow]
  push_cast
  ring

/-- 【中文】**关键桥引理（正向通量）。** 在桥前提
`IsWegscheiderRealization N W` 与正浓度下，右理论的对数线性通量
`F_r = exp(log k⁺_r + ∑_i expForward r i · log c_i)` 等于左理论的
`k⁺_r ∏_i c_i^{α_{ir}}`。两侧的"反应速率"是同一个实数，因此两侧的
平衡谓词可以逐字比较。

[English] **Key bridge lemma (forward flux).** Under the bridge premise
`IsWegscheiderRealization N W` and positive concentrations, the right theory's
log-linear flux `F_r = exp(log k⁺_r + ∑_i expForward r i · log c_i)` equals the
left theory's `k⁺_r ∏_i c_i^{α_{ir}}`. The two "reaction rates" are the same
real number, so the two balance predicates can be compared verbatim. -/
theorem forwardFlux_eq (N : CBLYAP.MassActionNetwork n m)
    (h : IsWegscheiderRealization N W) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (r : Fin m) :
    N.forwardFlux c r = W.kForward r * W.reactantMonomial c r := by
  have hF : 0 < N.forwardFlux c r := CBLYAP.flux_pos hc
  have hM : 0 < W.reactantMonomial c r := W.reactantMonomial_pos c hc r
  have hKM : 0 < W.kForward r * W.reactantMonomial c r := mul_pos (W.kForward_pos r) hM
  have hlog1 : Real.log (N.forwardFlux c r) =
      Real.log (W.kForward r) + ∑ i, (W.alpha r i : ℝ) * Real.log (c i) := by
    show Real.log (CBLYAP.flux (N.kForward r) (N.expForward r) c) = _
    rw [CBLYAP.log_flux hc, h.kForward_eq r]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [h.expForward_eq r i]
  have hlog2 : Real.log (W.kForward r * W.reactantMonomial c r) =
      Real.log (W.kForward r) + ∑ i, (W.alpha r i : ℝ) * Real.log (c i) := by
    rw [Real.log_mul (ne_of_gt (W.kForward_pos r)) (ne_of_gt hM),
      log_reactantMonomial W c hc r]
  calc N.forwardFlux c r = Real.exp (Real.log (N.forwardFlux c r)) := (Real.exp_log hF).symm
    _ = Real.exp (Real.log (W.kForward r * W.reactantMonomial c r)) := by rw [hlog1, ← hlog2]
    _ = W.kForward r * W.reactantMonomial c r := Real.exp_log hKM

/-- 【中文】**关键桥引理（反向通量）。** 与 `forwardFlux_eq` 对偶：
右理论的反向通量等于左理论的 `k⁻_r ∏_i c_i^{β_{ir}}`。

[English] **Key bridge lemma (reverse flux).** Dual to `forwardFlux_eq`: the
right theory's reverse flux equals the left theory's
`k⁻_r ∏_i c_i^{β_{ir}}`. -/
theorem reverseFlux_eq (N : CBLYAP.MassActionNetwork n m)
    (h : IsWegscheiderRealization N W) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (r : Fin m) :
    N.reverseFlux c r = W.kReverse r * W.productMonomial c r := by
  have hF : 0 < N.reverseFlux c r := CBLYAP.flux_pos hc
  have hM : 0 < W.productMonomial c r := by
    unfold WEG.ReversibleNetwork.productMonomial WEG.ReversibleNetwork.monomial
    exact Finset.prod_pos fun i _ => zpow_pos (hc i) _
  have hKM : 0 < W.kReverse r * W.productMonomial c r := mul_pos (W.kReverse_pos r) hM
  have hlog1 : Real.log (N.reverseFlux c r) =
      Real.log (W.kReverse r) + ∑ i, (W.beta r i : ℝ) * Real.log (c i) := by
    show Real.log (CBLYAP.flux (N.kReverse r) (N.expReverse r) c) = _
    rw [CBLYAP.log_flux hc, h.kReverse_eq r]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [h.expReverse_eq r i]
  have hlog2 : Real.log (W.kReverse r * W.productMonomial c r) =
      Real.log (W.kReverse r) + ∑ i, (W.beta r i : ℝ) * Real.log (c i) := by
    rw [Real.log_mul (ne_of_gt (W.kReverse_pos r)) (ne_of_gt hM)]
    congr 1
    unfold WEG.ReversibleNetwork.productMonomial WEG.ReversibleNetwork.monomial
    rw [Real.log_prod (fun i _ => zpow_ne_zero _ (ne_of_gt (hc i)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.log_zpow]
    push_cast
    ring
  calc N.reverseFlux c r = Real.exp (Real.log (N.reverseFlux c r)) := (Real.exp_log hF).symm
    _ = Real.exp (Real.log (W.kReverse r * W.productMonomial c r)) := by rw [hlog1, ← hlog2]
    _ = W.kReverse r * W.productMonomial c r := Real.exp_log hKM

/-! ### The balance predicates coincide / 平衡谓词在桥下重合 -/

/-- 【中文】**桥的谓词等价。** 在桥前提与正浓度下，右理论形式化的逐对平衡
`CBLYAP.MassActionNetwork.PairBalanced c`（每个反应对 `F_r = R_r`）与左理论的
`WEG.ReversibleNetwork.DetailedBalance c`（每个反应
`k⁺_r ∏ c_i^{α} = k⁻_r ∏ c_i^{β}`）是同一个条件。

[English] **Predicate equivalence under the bridge.** Under the bridge premise and
positive concentrations, the right formalization's pair-by-pair balance
`CBLYAP.MassActionNetwork.PairBalanced c` (each reaction pair has `F_r = R_r`) and
the left theory's `WEG.ReversibleNetwork.DetailedBalance c` (each reaction has
`k⁺_r ∏ c_i^{α} = k⁻_r ∏ c_i^{β}`) are the same condition. -/
theorem pairBalanced_iff_detailedBalance (N : CBLYAP.MassActionNetwork n m)
    (h : IsWegscheiderRealization N W) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) :
    N.PairBalanced c ↔ W.DetailedBalance c := by
  constructor
  · intro hbal r
    show W.kForward r * W.reactantMonomial c r =
      W.kReverse r * W.productMonomial c r
    rw [← forwardFlux_eq W N h c hc r, ← reverseFlux_eq W N h c hc r]
    exact hbal r
  · intro hdb r
    rw [forwardFlux_eq W N h c hc r, reverseFlux_eq W N h c hc r]
    exact hdb r

/-- 【中文】右理论形式化的逐对平衡蕴含右卡片文字所述的复平衡条件：
每个反应对的对数比为 0，故按物种加权求和也为 0。这记录了右工的
premise gap（用更强的逐对平衡替换复平衡）的一个方向。

[English] The right formalization's pair-by-pair balance implies the complex-balance
condition stated by the right card's text: every reaction pair has zero log-ratio,
so the species-weighted sum vanishes as well. This records one direction of the
right artefact's premise gap (pair balance replacing complex balance). -/
theorem pairBalanced_implies_complexBalance (N : CBLYAP.MassActionNetwork n m)
    (cs : Fin n → ℝ) (hbal : N.PairBalanced cs) :
    ComplexBalance N cs := by
  intro i
  apply Finset.sum_eq_zero
  intro r _
  rw [hbal r]
  ring

/-- 【中文】在桥下，左理论的细致平衡蕴含右卡片文字的复平衡前提。

[English] Under the bridge, the left theory's detailed balance implies the right
card's complex-balance premise. -/
theorem detailedBalance_implies_complexBalance (N : CBLYAP.MassActionNetwork n m)
    (h : IsWegscheiderRealization N W) (cs : Fin n → ℝ) (hc : ∀ i, 0 < cs i)
    (hdb : W.DetailedBalance cs) :
    ComplexBalance N cs :=
  pairBalanced_implies_complexBalance N cs ((pairBalanced_iff_detailedBalance W N h cs hc).mpr hdb)

/-! ### Wegscheider conditions from the right theory's balance / 由右理论平衡得到 Wegscheider 条件 -/

/-- 【中文】**条件组合。** 在桥前提、正浓度与右理论的逐对平衡下，对任意整数循环
关系 `λ`，左理论主定理 `WEG.ReversibleNetwork.weg_main` 给出 Wegscheider 乘积
`∏_r K_r^{λ_r} = 1` 与对数条件 `∑_r λ_r log K_r = 0`。

[English] **Conditional composition.** Under the bridge premise, positive
concentrations and the right theory's pair balance, for every integer cycle
relation `λ` the left theory's main theorem `WEG.ReversibleNetwork.weg_main` gives
the Wegscheider product `∏_r K_r^{λ_r} = 1` and the logarithmic condition
`∑_r λ_r log K_r = 0`. -/
theorem wegscheider_of_pairBalanced (N : CBLYAP.MassActionNetwork n m)
    (h : IsWegscheiderRealization N W) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (hbal : N.PairBalanced c) (lam : Fin m → ℤ) (hcycle : W.CycleRelation lam) :
    W.wegscheiderProduct lam = 1 ∧ W.wegscheiderLog lam = 0 := by
  have hdb : W.DetailedBalance c := (pairBalanced_iff_detailedBalance W N h c hc).mp hbal
  exact W.weg_main c hc hdb lam hcycle

/-! ### The right theory's Lyapunov certificate under the same premise -/

/-- 【中文】**Lyapunov 证书。** 在桥前提与同一平衡前提 `PairBalanced cs` 下，右卡片
的三条结论同时可用：`V(c) ≥ 0`、`V(c) = 0 ↔ c = cs`、以及沿 mass-action 速度场
的耗散非正 `∑_i (N.velocity c)_i log(c_i/cs_i) ≤ 0`。这里 `c` 是任意正状态，
`cs` 是平衡参考态。

[English] **Lyapunov certificate.** Under the bridge premise and the same balance
premise `PairBalanced cs`, the right card's three conclusions are simultaneously
available: `V(c) ≥ 0`, `V(c) = 0 ↔ c = cs`, and nonpositive dissipation
`∑_i (N.velocity c)_i log(c_i/cs_i) ≤ 0` along the mass-action velocity field.
Here `c` is any positive state and `cs` the balanced reference state. -/
theorem lyapunov_certificate (N : CBLYAP.MassActionNetwork n m)
    (cs c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (hs : ∀ i, 0 < cs i)
    (hbal : N.PairBalanced cs) :
    0 ≤ CBLYAP.lyapunov cs c ∧
      (CBLYAP.lyapunov cs c = 0 ↔ c = cs) ∧
      (∑ i, N.velocity c i * Real.log (c i / cs i) ≤ 0) := by
  have hcard := CBLYAP.Card.card_lyapunov cs c hc hs
  exact ⟨hcard.1, hcard.2,
    CBLYAP.Card.dissipation_nonpos_statement N cs c hc hs hbal⟩

/-! ### Net stoichiometry and the log-ratio form / 净化学计量与对数比形式 -/

/-- 【中文】桥下右理论的净化学计量系数等于左理论整数净系数的实数像。

[English] Under the bridge, the right theory's net stoichiometric coefficient is
the real image of the left theory's integer net coefficient. -/
theorem netStoich_coeff_eq (N : CBLYAP.MassActionNetwork n m)
    (h : IsWegscheiderRealization N W) (r : Fin m) (i : Fin n) :
    (N.netStoichiometry r).coeff i = (W.netCoeff r i : ℝ) := by
  show N.expReverse r i - N.expForward r i = _
  rw [h.expReverse_eq r i, h.expForward_eq r i]
  unfold WEG.ReversibleNetwork.netCoeff
  push_cast
  ring

/-- 【中文】正通量下"对数比为零"等价于"通量相等"（质量作用通量严格为正，
`exp` 单射）。

[English] For positive fluxes, "the log ratio vanishes" is equivalent to "the
fluxes are equal" (mass-action fluxes are strictly positive and `exp` is
injective). -/
theorem logRatio_eq_zero_iff (N : CBLYAP.MassActionNetwork n m) (c : Fin n → ℝ)
    (hc : ∀ i, 0 < c i) (r : Fin m) :
    Real.log (N.forwardFlux c r) - Real.log (N.reverseFlux c r) = 0 ↔
      N.forwardFlux c r = N.reverseFlux c r := by
  constructor
  · intro hlog
    have h1 : Real.log (N.forwardFlux c r) = Real.log (N.reverseFlux c r) := by linarith
    calc N.forwardFlux c r = Real.exp (Real.log (N.forwardFlux c r)) :=
          (Real.exp_log (CBLYAP.flux_pos hc)).symm
      _ = Real.exp (Real.log (N.reverseFlux c r)) := by rw [h1]
      _ = N.reverseFlux c r := Real.exp_log (CBLYAP.flux_pos hc)
  · intro hflux
    rw [hflux]
    ring

/-- 【中文】**左理论净形式 = 右理论对数通量比为零。** 在桥前提与正浓度下，
左理论的 `NetDetailedBalance`（`∏_i c_i^{ν_{ir}} = K_r`）等价于右理论每个反应对
的对数通量比为零。这把左理论"净化学计量形式"的细致平衡翻译成右理论通量的
语言。

[English] **Left net form = right log flux ratio zero.** Under the bridge premise
and positive concentrations, the left theory's `NetDetailedBalance`
(`∏_i c_i^{ν_{ir}} = K_r`) is equivalent to the vanishing of the right theory's
log flux ratio for every reaction pair. This translates the left theory's net
stoichiometric form of detailed balance into the right theory's flux language. -/
theorem netDetailedBalance_iff_logRatio_eq_zero (N : CBLYAP.MassActionNetwork n m)
    (h : IsWegscheiderRealization N W) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) :
    W.NetDetailedBalance c ↔
      ∀ r, Real.log (N.forwardFlux c r) - Real.log (N.reverseFlux c r) = 0 := by
  rw [← W.detailedBalance_iff_net c hc, ← pairBalanced_iff_detailedBalance W N h c hc]
  constructor
  · intro hbal r
    exact (logRatio_eq_zero_iff N c hc r).mpr (hbal r)
  · intro hlog r
    exact (logRatio_eq_zero_iff N c hc r).mp (hlog r)

/-- 【中文】**梯度正交性。** 当 `c` 与参考态 `cs` 都在右理论意义下逐对平衡时，
右理论的恒等式 `CBLYAP.Card.stoich_dot_log_statement` 给出：左理论整数净化学
计量向量与对数浓度比向量的内积为零，
`∑_i ν_{ir} log(c_i/cs_i) = 0`（对每个反应 `r`）。这是两侧形式化在"平衡 ⇒ 对数
比落在净化学计量向量的正交补"这一点上的严格连接。

[English] **Gradient orthogonality.** When both `c` and the reference state `cs`
are pair-balanced in the right theory's sense, the right theory's identity
`CBLYAP.Card.stoich_dot_log_statement` yields: the inner product of the left
theory's integer net stoichiometry vector with the log concentration ratio vector
vanishes, `∑_i ν_{ir} log(c_i/cs_i) = 0` for every reaction `r`. This is the exact
point where the two formalizations meet: balance forces the log ratio into the
orthogonal complement of every net stoichiometry vector. -/
theorem gradient_pairing_eq_zero (N : CBLYAP.MassActionNetwork n m)
    (h : IsWegscheiderRealization N W) (cs c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (hs : ∀ i, 0 < cs i) (hsbal : N.PairBalanced cs) (hcbal : N.PairBalanced c)
    (r : Fin m) :
    ∑ i, (W.netCoeff r i : ℝ) * Real.log (c i / cs i) = 0 := by
  have hstmt := CBLYAP.Card.stoich_dot_log_statement N r cs c hc hs
  have h1 : Real.log (N.forwardFlux c r) - Real.log (N.reverseFlux c r) = 0 := by
    rw [hcbal r]
    ring
  have h2 : Real.log (N.forwardFlux cs r) - Real.log (N.reverseFlux cs r) = 0 := by
    rw [hsbal r]
    ring
  rw [h1, h2] at hstmt
  have hzero : ∑ i, (N.netStoichiometry r).coeff i * Real.log (c i / cs i) = 0 := by
    simpa using hstmt
  calc ∑ i, (W.netCoeff r i : ℝ) * Real.log (c i / cs i)
      = ∑ i, (N.netStoichiometry r).coeff i * Real.log (c i / cs i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← netStoich_coeff_eq W N h r i]
    _ = 0 := hzero

end FluxBridge

end ChemRelation

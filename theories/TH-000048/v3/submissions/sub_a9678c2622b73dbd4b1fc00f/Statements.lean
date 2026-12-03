/-
  Theory TH-000048 — Hill Equation (Hill 配体结合方程)
  Statements module / 定理陈述模块.

  Theory Card (statement_zh): 对表观协同配体结合模型，设配体浓度 [L] ≥ 0、
  半饱和常数 K_d > 0、Hill 系数 n > 0，则结合分数
  θ([L]) = [L]^n/(K_d^n + [L]^n) 满足 0 ≤ θ < 1、半饱和点 θ(K_d) = 1/2、
  关于 [L] ≥ 0 严格递增且 lim_{[L]→∞} θ([L]) = 1。当 n = 1 时退化为双曲线
  Langmuir/Michaelis 形式，且 [L] > 0 时满足 Hill 图线性化关系
  ln(θ/(1−θ)) = n ln[L] − n ln K_d。

  Theory Card (statement_en): For phenomenological cooperative ligand binding
  with ligand concentration [L] ≥ 0, half-saturation constant K_d > 0, and
  Hill coefficient n > 0, the bound fraction
  θ([L]) = [L]^n/(K_d^n + [L]^n) satisfies 0 ≤ θ < 1, θ(K_d) = 1/2, strict
  monotonicity in [L] ≥ 0, and lim_{[L]→∞} θ([L]) = 1.  For n = 1 it reduces
  to the hyperbolic Langmuir/Michaelis form, and for [L] > 0 the Hill-plot
  linearization ln(θ/(1−θ)) = n ln[L] − n ln K_d holds.

  The card-level theorems below split that sentence into its six claims:

  * `boundFraction_bounds` — `0 ≤ θ([L]) < 1` for `[L] ≥ 0`;
  * `boundFraction_half` — `θ(K_d) = 1/2` (half-saturation point);
  * `boundFraction_strictMonoOn` — strict monotonicity on `[0, ∞)`;
  * `boundFraction_tendsto_one` — `θ([L]) → 1` as `[L] → +∞`;
  * `hillPlot_linearization` — the Hill-plot identity for `[L] > 0`;
  * `boundFraction_one` — reduction to the hyperbolic
    Langmuir/Michaelis form `[L]/(K_d + [L])` at `n = 1`.

  `Theory.lean` bundles all six into the single primary declaration
  `Hill.hill_equation`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.Tendsto
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- The card's domain hypotheses (`0 < K_d`, `0 < n`, `0 ≤ [L]`, `[L] > 0`)
-- are kept explicit on every theorem for fidelity, even where a particular
-- identity happens to hold on a larger domain; their unused-variable
-- warnings are therefore silenced rather than dropping the hypotheses.
set_option linter.unusedVariables false

namespace Hill

/-- Bound-fraction range: for `0 < K_d`, `0 < n` and `[L] ≥ 0`, the Hill
    fraction lies in `[0, 1)`.

    结合分数取值范围：当 `0 < K_d`、`0 < n` 且 `[L] ≥ 0` 时，Hill 分数
    位于 `[0, 1)`。 -/
theorem boundFraction_bounds {K n : ℝ} (hK : 0 < K) (hn : 0 < n) {L : ℝ}
    (hL : 0 ≤ L) :
    0 ≤ boundFraction K n L ∧ boundFraction K n L < 1 :=
  ⟨boundFraction_nonneg hK hL, boundFraction_lt_one hK hL⟩

/-- Half-saturation: for `0 < K_d` and `0 < n`, the Hill fraction at
    `[L] = K_d` is exactly `1/2`.

    半饱和点：当 `0 < K_d`、`0 < n` 时，在 `[L] = K_d` 处 Hill 分数恰为
    `1/2`。 -/
theorem boundFraction_half {K n : ℝ} (hK : 0 < K) (hn : 0 < n) :
    boundFraction K n K = 1 / 2 := by
  have hKn : K ^ n ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hK n)
  unfold boundFraction
  rw [← two_mul]
  field_simp [hKn]

/-- Strict monotonicity: for `0 < K_d` and `0 < n`, the Hill fraction is
    strictly increasing on the physical ligand domain `[0, ∞)`.

    严格单调性：当 `0 < K_d`、`0 < n` 时，Hill 分数在物理配体域
    `[0, ∞)` 上严格递增。 -/
theorem boundFraction_strictMonoOn {K n : ℝ} (hK : 0 < K) (hn : 0 < n) :
    StrictMonoOn (fun L : ℝ => boundFraction K n L) (Set.Ici 0) := by
  intro a ha b _ hab
  exact boundFraction_lt_of_lt hK hn ha hab

/-- Saturation limit: for `0 < K_d` and `0 < n`, the Hill fraction tends to
    `1` as the ligand concentration tends to `+∞`.

    The proof rewrites, for `[L] > 0`,
    `θ([L]) = 1/(1 + K_d^n/[L]^n)`; then `[L]^n → +∞`
    (`tendsto_rpow_atTop`), so `K_d^n/[L]^n → 0`
    (`Filter.Tendsto.const_div_atTop`), hence `θ([L]) → 1/(1+0) = 1`.

    饱和极限：当 `0 < K_d`、`0 < n` 时，配体浓度趋于 `+∞` 时 Hill 分数
    趋于 `1`。 -/
theorem boundFraction_tendsto_one {K n : ℝ} (hK : 0 < K) (hn : 0 < n) :
    Filter.Tendsto (fun L : ℝ => boundFraction K n L) Filter.atTop (nhds 1) := by
  have hpow : Filter.Tendsto (fun L : ℝ => L ^ n) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hn
  have hKdiv : Filter.Tendsto (fun L : ℝ => K ^ n / L ^ n) Filter.atTop (nhds 0) :=
    hpow.const_div_atTop (K ^ n)
  have hone : Filter.Tendsto (fun L : ℝ => 1 + K ^ n / L ^ n) Filter.atTop
      (nhds (1 + 0)) :=
    tendsto_const_nhds.add hKdiv
  have hinv : Filter.Tendsto (fun L : ℝ => 1 / (1 + K ^ n / L ^ n)) Filter.atTop
      (nhds (1 / (1 + 0))) :=
    tendsto_const_nhds.div hone (by norm_num)
  have hcongr : (fun L : ℝ => boundFraction K n L) =ᶠ[Filter.atTop]
      (fun L : ℝ => 1 / (1 + K ^ n / L ^ n)) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L hL
    have hLr : L ^ n ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hL n)
    unfold boundFraction
    field_simp [hLr]
    ring
  have hinv' : Filter.Tendsto (fun L : ℝ => 1 / (1 + K ^ n / L ^ n)) Filter.atTop
      (nhds 1) := by
    simpa using hinv
  exact Filter.Tendsto.congr' hcongr.symm hinv'

/-- Hill-plot linearization: for `0 < K_d`, `0 < n` and `[L] > 0`,
    `ln(θ/(1−θ)) = n ln[L] − n ln K_d`.

    The proof uses the odds identity `θ/(1−θ) = [L]^n/K_d^n`
    (`hillRatio_eq`) and the logarithm laws `Real.log_div` and
    `Real.log_rpow`.

    Hill 图线性化：当 `0 < K_d`、`0 < n`、`[L] > 0` 时，
    `ln(θ/(1−θ)) = n ln[L] − n ln K_d`。 -/
theorem hillPlot_linearization {K n L : ℝ} (hK : 0 < K) (hn : 0 < n) (hL : 0 < L) :
    Real.log (boundFraction K n L / (1 - boundFraction K n L))
      = n * Real.log L - n * Real.log K := by
  have hKn : 0 < K ^ n := Real.rpow_pos_of_pos hK n
  have hLn : 0 < L ^ n := Real.rpow_pos_of_pos hL n
  change Real.log (hillRatio K n L) = n * Real.log L - n * Real.log K
  rw [hillRatio_eq hK hL.le, Real.log_div hLn.ne' hKn.ne', Real.log_rpow hL n,
    Real.log_rpow hK n]

/-- Reduction at `n = 1`: for `0 < K_d` and `[L] ≥ 0`, the Hill fraction
    with Hill coefficient `1` is the hyperbolic Langmuir/Michaelis form
    `[L]/(K_d + [L])`.

    当 `n = 1` 时的退化：当 `0 < K_d`、`[L] ≥ 0` 时，Hill 系数为 `1` 的
    Hill 分数即双曲线 Langmuir/Michaelis 形式 `[L]/(K_d + [L])`。 -/
theorem boundFraction_one {K : ℝ} (hK : 0 < K) {L : ℝ} (hL : 0 ≤ L) :
    boundFraction K 1 L = L / (K + L) := by
  unfold boundFraction
  rw [Real.rpow_one, Real.rpow_one]

end Hill

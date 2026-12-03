/-
  Theory TH-000048 — Hill Equation (Hill 配体结合方程)
  Root module of the formalization artifact / 形式化工件的根模块.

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

  Module layout / 模块结构:
  * `Definitions` — `boundFraction` (θ), `freeFraction` (1−θ) and
    `hillRatio` (θ/(1−θ));
  * `Proofs.Algebra` — positivity, range, complement and odds identities;
  * `Proofs.Monotonicity` — strict monotonicity of θ on `[0, ∞)`;
  * `Proofs` — aggregates the proof modules;
  * `Statements` — the six card-level theorems (bounds, half-saturation,
    strict monotonicity, saturation limit, Hill-plot linearization,
    and the `n = 1` Langmuir/Michaelis reduction);
  * `Theory` (this file) — the single bundled primary declaration
    `hill_equation` holding all six claims under the card's hypotheses
    `0 < K_d`, `0 < n`, plus concrete non-triviality witnesses in
    `Hill.Examples`.

  Relation-relevant content: the `n = 1` reduction `[L]/(K_d + [L])`
  is exactly the one-site Langmuir occupancy form (compare the Binding
  Equilibrium theory TH-000014), and the odds identity is the Hill-plot
  linearization.  No kernel module is imported: kernel-1.0.0 has no
  ligand-binding interface, so the three definitions are local
  (`provisional_definitions` in `manifest.json`, `kernel_gaps: []`).

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Statements
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Hill

/-- The card's sentence as one bundled theorem: for `0 < K_d` and `0 < n`,
    the Hill bound fraction `θ([L]) = [L]^n/(K_d^n + [L]^n)` satisfies

    (i) `0 ≤ θ([L]) < 1` for every `[L] ≥ 0`;
    (ii) `θ(K_d) = 1/2`;
    (iii) strict monotonicity on `[0, ∞)`;
    (iv) `θ([L]) → 1` as `[L] → +∞`;
    (v) `ln(θ/(1−θ)) = n ln[L] − n ln K_d` for `[L] > 0`;
    (vi) at `n = 1`, `θ([L]) = [L]/(K_d + [L])`, the hyperbolic
         Langmuir/Michaelis form.

    卡片陈述的捆绑主定理：当 `0 < K_d`、`0 < n` 时，Hill 结合分数
    `θ([L]) = [L]^n/(K_d^n + [L]^n)` 满足 (i) 对每个 `[L] ≥ 0` 有
    `0 ≤ θ([L]) < 1`；(ii) `θ(K_d) = 1/2`；(iii) 在 `[0, ∞)` 上严格递增；
    (iv) `[L] → +∞` 时 `θ([L]) → 1`；(v) `[L] > 0` 时
    `ln(θ/(1−θ)) = n ln[L] − n ln K_d`；(vi) `n = 1` 时
    `θ([L]) = [L]/(K_d + [L])`，即双曲线 Langmuir/Michaelis 形式。 -/
theorem hill_equation {K n : ℝ} (hK : 0 < K) (hn : 0 < n) :
    (∀ L : ℝ, 0 ≤ L → 0 ≤ boundFraction K n L ∧ boundFraction K n L < 1) ∧
    boundFraction K n K = 1 / 2 ∧
    StrictMonoOn (fun L : ℝ => boundFraction K n L) (Set.Ici 0) ∧
    Filter.Tendsto (fun L : ℝ => boundFraction K n L) Filter.atTop (nhds 1) ∧
    (∀ L : ℝ, 0 < L →
      Real.log (boundFraction K n L / (1 - boundFraction K n L))
        = n * Real.log L - n * Real.log K) ∧
    (∀ L : ℝ, 0 ≤ L → boundFraction K 1 L = L / (K + L)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L hL
    exact boundFraction_bounds hK hn hL
  · exact boundFraction_half hK hn
  · exact boundFraction_strictMonoOn hK hn
  · exact boundFraction_tendsto_one hK hn
  · intro L hL
    exact hillPlot_linearization hK hn hL
  · intro L hL
    exact boundFraction_one hK hL

namespace Examples

/-- Witness for the range claim: at `K_d = 1`, `n = 2`, `[L] = 3` the
    bound fraction `9/10` lies in `[0, 1)`.

    取值范围见证：`K_d = 1`、`n = 2`、`[L] = 3` 时结合分数 `9/10`
    位于 `[0, 1)`。 -/
theorem example_bounds :
    (0 : ℝ) ≤ boundFraction 1 2 3 ∧ boundFraction 1 2 3 < 1 := by
  norm_num [boundFraction, Real.rpow_natCast]

/-- Exact evaluation: `θ_{K_d=1,n=2}(3) = 9/10`.

    精确取值：`θ_{K_d=1,n=2}(3) = 9/10`。 -/
theorem example_three : boundFraction 1 2 3 = 9 / 10 := by
  norm_num [boundFraction, Real.rpow_natCast]

/-- Boundary evaluation: `θ_{K_d=1,n=2}(0) = 0` (the card's lower bound is
    attained at zero ligand concentration).

    边界取值：`θ_{K_d=1,n=2}(0) = 0`（卡片下界在零配体浓度处取到）。 -/
theorem example_zero : boundFraction 1 2 0 = 0 := by
  norm_num [boundFraction, Real.rpow_natCast]

/-- Half-saturation witness: at `K_d = 2`, `n = 3`, `[L] = K_d = 2` the
    bound fraction is exactly `1/2`.

    半饱和见证：`K_d = 2`、`n = 3`、`[L] = K_d = 2` 时结合分数恰为
    `1/2`。 -/
theorem example_half : boundFraction 2 3 2 = 1 / 2 := by
  norm_num [boundFraction, Real.rpow_natCast]

/-- Strict-monotonicity witness: `θ_{K_d=1,n=2}(1) = 1/2 < 4/5 =
    θ_{K_d=1,n=2}(2)`.

    严格单调性见证：`θ_{K_d=1,n=2}(1) = 1/2 < 4/5 = θ_{K_d=1,n=2}(2)`。 -/
theorem example_strict : boundFraction 1 2 1 < boundFraction 1 2 2 := by
  norm_num [boundFraction, Real.rpow_natCast]

/-- Approach-to-saturation witness: `θ_{K_d=1,n=2}(100) = 10000/10001 >
    99/100`, so the saturation limit is non-vacuous.

    饱和极限逼近见证：`θ_{K_d=1,n=2}(100) = 10000/10001 > 99/100`，
    说明饱和极限结论非空。 -/
theorem example_limit_approach :
    (99 / 100 : ℝ) < boundFraction 1 2 100 := by
  norm_num [boundFraction, Real.rpow_natCast]

/-- `n = 1` Langmuir/Michaelis witness: `θ_{K_d=2,n=1}(3) = 3/5`, the
    one-site hyperbolic occupancy value `[L]/(K_d+[L])`.

    `n = 1` 的 Langmuir/Michaelis 见证：`θ_{K_d=2,n=1}(3) = 3/5`，
    即单位点双曲线占位值 `[L]/(K_d+[L])`。 -/
theorem example_langmuir : boundFraction 2 1 3 = 3 / 5 := by
  norm_num [boundFraction, Real.rpow_natCast]

/-- The Hill coefficient genuinely changes the curve: at `K_d = 1`,
    `[L] = 2`, the cooperative value `4/5` (n = 2) differs from the
    Langmuir value `2/3` (n = 1).

    Hill 系数确实改变曲线：`K_d = 1`、`[L] = 2` 时，协同值 `4/5`（n = 2）
    不同于 Langmuir 值 `2/3`（n = 1）。 -/
theorem example_hill_vs_langmuir :
    boundFraction 1 2 2 ≠ boundFraction 1 1 2 := by
  norm_num [boundFraction, Real.rpow_natCast]

/-- Odds-identity witness: at `K_d = 2`, `n = 2`, `[L] = 4`, the Hill
    ratio `θ/(1−θ)` is exactly `4`.

    Hill 比恒等式见证：`K_d = 2`、`n = 2`、`[L] = 4` 时，Hill 比
    `θ/(1−θ)` 恰为 `4`。 -/
theorem example_hill_ratio : Hill.hillRatio 2 2 4 = 4 := by
  norm_num [hillRatio, boundFraction, Real.rpow_natCast]

/-- Hill-plot witness: the linearization specialized to `K_d = 2`, `n = 2`,
    `[L] = 4`.

    Hill 图见证：线性化关系在 `K_d = 2`、`n = 2`、`[L] = 4` 处的特例。 -/
theorem example_hill_plot :
    Real.log (boundFraction 2 2 4 / (1 - boundFraction 2 2 4))
      = 2 * Real.log 4 - 2 * Real.log 2 :=
  hillPlot_linearization (by norm_num) (by norm_num) (by norm_num)

/-- Hill-plot witness in terms of the defined odds `hillRatio`.

    以已定义的优势 `hillRatio` 表述的 Hill 图见证。 -/
theorem example_hill_plot_via_hillRatio :
    Real.log (hillRatio 2 2 4) = 2 * Real.log 4 - 2 * Real.log 2 := by
  have h := hillPlot_linearization (K := 2) (n := 2) (L := 4)
    (by norm_num) (by norm_num) (by norm_num)
  simpa [hillRatio] using h

/-- The hypothesis `0 < n` is substantive: at `n = 0` the bound fraction is
    constant `1/2` for positive ligand concentrations, so strict
    monotonicity fails.

    假设 `0 < n` 是实质的：`n = 0` 时，对正配体浓度结合分数恒为 `1/2`，
    严格单调性不成立。 -/
theorem example_n_zero_not_strict :
    ¬ (boundFraction 1 0 2 < boundFraction 1 0 3) := by
  norm_num [boundFraction, Real.rpow_natCast]

/-- Instance of the bundled primary theorem at `K_d = 1`, `n = 2`:
    the hypotheses are satisfiable and yield `0 ≤ θ(3) < 1` and
    `θ(K_d) = θ(1) = 1/2`.

    捆绑主定理在 `K_d = 1`、`n = 2` 处的实例：前提可满足，并给出
    `0 ≤ θ(3) < 1` 与 `θ(K_d) = θ(1) = 1/2`。 -/
theorem example_primary_instance :
    (0 : ℝ) ≤ boundFraction 1 2 3 ∧ boundFraction 1 2 3 < 1 ∧
      boundFraction 1 2 1 = 1 / 2 := by
  have h := hill_equation (K := 1) (n := 2) (by norm_num) (by norm_num)
  exact ⟨(h.1 3 (by norm_num)).1, (h.1 3 (by norm_num)).2, h.2.1⟩

end Examples

end Hill

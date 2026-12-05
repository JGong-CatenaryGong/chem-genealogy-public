/-
  ChemRelation — right endpoint interface copy.

  Source: TH-000019 v3, submission sub_9c6b0f99802e378381b1fff7,
  repo commit 505e1d21c488bad35d42e4efea3fe863fdec70c2.
  Contents: the accepted Definitions / Proofs / Statements / Theory declarations,
  copied verbatim (only the `import` lines removed and merged at the top of this
  file).  Declaration names and signatures are unchanged; nothing is renamed,
  weakened or restated.  This is the endpoint interface the relation analysis
  imports.
-/

import ChemLean.Kernel.Kinetics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Noncompetitive inhibition (NCOMP, TH-000019, v3): definitions

This file carries the local definitions of the noncompetitive-inhibition artifact:
the Michaelis-Menten saturation form, the mixed-inhibition rate law, its pure
noncompetitive (diagonal `α = β`) specialization, and the apparent kinetic
parameters of the mixed law. All quantities are bare reals in a coherent molar
unit system (see `manifest.json` for the unit conventions); positivity
hypotheses are carried explicitly by the theorems, never hidden inside the
definitions.

中文提要：本文件给出非竞争性抑制工件的本地定义——Michaelis-Menten 饱和形式、
混合抑制速率律、其对角线特化（α = β，即纯非竞争速率）以及混合律的表观动力学参数。
所有量取为一致摩尔单位制下的裸实数；正性假设由各定理显式携带，不藏入定义。
-/

namespace NCOMP

/-- Michaelis-Menten saturation rate `v = V · S / (K + S)` with maximum-velocity
parameter `V` and Michaelis-constant parameter `K`. -/
noncomputable def mmRate (V K S : ℝ) : ℝ := V * S / (K + S)

/-- Mixed-inhibition rate law `v = V · S / (α K + β S)`: the factor `α` weights the
free-enzyme substrate affinity and `β` weights the ES-complex pathway. The pure
noncompetitive case is the diagonal `α = β`. -/
noncomputable def mixedRate (V K S α β : ℝ) : ℝ := V * S / (α * K + β * S)

/-- Pure noncompetitive rate law `v = (V / α) · S / (K + S)`: catalytic capacity is
scaled by `1 / α` while the substrate-saturation factor `K + S` is unchanged. -/
noncomputable def noncompetitiveRate (V K S α : ℝ) : ℝ := (V / α) * S / (K + S)

/-- Apparent maximum velocity of the mixed-inhibition law: its substrate
asymptote `V / β`. -/
noncomputable def apparentVmax (V β : ℝ) : ℝ := V / β

/-- Apparent Michaelis constant of the mixed-inhibition law: its half-saturation
substrate concentration `α K / β`. -/
noncomputable def apparentKm (K α β : ℝ) : ℝ := α * K / β

/-- The pure noncompetitive rate packed into the shared kernel `RateLaw`
interface, as a scalar rate law in the substrate concentration `S`. -/
noncomputable def noncompetitiveRateLaw (V K α : ℝ) : ChemLean.Kernel.RateLaw where
  rate S := noncompetitiveRate V K S α
  convention := {
    symbol := "v(S)"
    unit := "mol/(L·s)"
    reference := "pure noncompetitive inhibition; rapid-equilibrium single-site model"
  }

/-- The mixed-inhibition rate packed into the shared kernel `RateLaw`
interface, as a scalar rate law in the substrate concentration `S`. -/
noncomputable def mixedRateLaw (V K α β : ℝ) : ChemLean.Kernel.RateLaw where
  rate S := mixedRate V K S α β
  convention := {
    symbol := "v(S)"
    unit := "mol/(L·s)"
    reference := "mixed inhibition; rapid-equilibrium single-site model"
  }

end NCOMP

/-!
# Noncompetitive inhibition (NCOMP, TH-000019, v3): proofs

Algebraic core of the artifact. The hypotheses here are the weakest algebraic
ones (nonzero denominators); the card-facing statements in `Statements.lean`
instantiate them under the card's positivity regime `0 < V, K, S, α`.

中文提要：本文件承载工件的代数核心引理。这里的假设取最弱代数条件（分母非零）；
`Statements.lean` 中的卡片陈述在卡片声明的正性区域 `0 < V, K, S, α` 下实例化。
-/

namespace NCOMP

/-! ## Kernel-interface projections -/

theorem noncompetitiveRateLaw_rate (V K α : ℝ) (S : ℝ) :
    (noncompetitiveRateLaw V K α).rate S = noncompetitiveRate V K S α := rfl

theorem mixedRateLaw_rate (V K α β : ℝ) (S : ℝ) :
    (mixedRateLaw V K α β).rate S = mixedRate V K S α β := rfl

/-! ## The apparent-parameter reparametrization of the mixed law -/

/-- The general mixed-inhibition law is the Michaelis-Menten law with apparent
maximum velocity `V / β` and apparent Michaelis constant `α K / β`. -/
theorem mixedRate_eq_mmRate (V K S α β : ℝ) (hβ : β ≠ 0) :
    mixedRate V K S α β = mmRate (apparentVmax V β) (apparentKm K α β) S := by
  have hsub : α * K / β + S = (α * K + β * S) / β := by
    field_simp
  by_cases hd : α * K + β * S = 0
  · unfold mixedRate mmRate apparentVmax apparentKm
    rw [hsub, hd, zero_div, div_zero, div_zero]
  · have hden' : α * K / β + S ≠ 0 := by
      rw [hsub]
      exact div_ne_zero hd hβ
    unfold mixedRate mmRate apparentVmax apparentKm
    field_simp

/-- On the diagonal `α = β` the apparent Michaelis constant of the mixed law is
the original `K`. -/
theorem apparentKm_diag (K α : ℝ) (hα : α ≠ 0) : apparentKm K α α = K := by
  unfold apparentKm
  field_simp

/-- On the diagonal `α = β` the apparent maximum velocity of the mixed law is
`V / α` (definitional). -/
theorem apparentVmax_diag (V α : ℝ) : apparentVmax V α = V / α := rfl

/-! ## The diagonal specialization -/

/-- The mixed-inhibition law at `α = β` is exactly the pure noncompetitive rate
`v = (V / α) · S / (K + S)`. -/
theorem mixedRate_diag_eq_noncompetitiveRate (V K S α : ℝ)
    (hα : α ≠ 0) (hKS : K + S ≠ 0) :
    mixedRate V K S α α = noncompetitiveRate V K S α := by
  have hd : α * K + α * S ≠ 0 := by
    rw [← mul_add]
    exact mul_ne_zero hα hKS
  unfold mixedRate noncompetitiveRate
  rw [← mul_add, div_eq_inv_mul, mul_inv, div_eq_inv_mul, div_eq_inv_mul]
  ring

/-- The pure noncompetitive rate is the Michaelis-Menten law with apparent
maximum velocity `V / α` and apparent Michaelis constant `K`. -/
theorem noncompetitiveRate_eq_mmRate (V K S α : ℝ) (hα : α ≠ 0) :
    noncompetitiveRate V K S α = mmRate (apparentVmax V α) (apparentKm K α α) S := by
  rw [apparentKm_diag K α hα]
  rfl

/-- The mixed law at `α = β` is the Michaelis-Menten law with apparent maximum
velocity `V / α` and apparent Michaelis constant `K`. -/
theorem mixedRate_diag_eq_mmRate (V K S α : ℝ) (hα : α ≠ 0) (hKS : K + S ≠ 0) :
    mixedRate V K S α α = mmRate (apparentVmax V α) (apparentKm K α α) S :=
  (mixedRate_diag_eq_noncompetitiveRate V K S α hα hKS).trans
    (noncompetitiveRate_eq_mmRate V K S α hα)

/-! ## Michaelis-Menten semantics of the apparent parameters -/

/-- At a substrate concentration equal to the Michaelis-constant parameter, the
Michaelis-Menten rate is exactly half the maximum-velocity parameter. -/
theorem mmRate_half {V K : ℝ} (hK : K ≠ 0) : mmRate V K K = V / 2 := by
  have hKK : K + K ≠ 0 := by
    have h2 : K + K = 2 * K := by ring
    rw [h2]
    exact mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hK
  unfold mmRate
  field_simp
  ring

/-- The maximum-velocity parameter of the Michaelis-Menten law is its substrate
asymptote: `mmRate V K S → V` as `S → ∞`, for any `K`. -/
theorem mmRate_tendsto (V K : ℝ) :
    Filter.Tendsto (fun S => mmRate V K S) Filter.atTop (nhds V) := by
  have hkey : ∀ S : ℝ, S ≠ 0 → K + S ≠ 0 → mmRate V K S = V / (1 + K * S⁻¹) := by
    intro S hS hKS
    have hEq : (1 : ℝ) + K * S⁻¹ = (K + S) * S⁻¹ := by
      rw [add_mul, mul_inv_cancel₀ hS]
      ring
    unfold mmRate
    rw [hEq, div_eq_inv_mul, div_eq_inv_mul, mul_inv, inv_inv]
    ring
  have hinv : Filter.Tendsto (fun S : ℝ => S⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have h1 : Filter.Tendsto (fun S : ℝ => K * S⁻¹) Filter.atTop (nhds (K * 0)) :=
    Filter.Tendsto.const_mul K hinv
  have h2 : Filter.Tendsto (fun S : ℝ => 1 + K * S⁻¹) Filter.atTop (nhds (1 : ℝ)) := by
    simpa using (Filter.Tendsto.add (tendsto_const_nhds (x := (1 : ℝ))) h1)
  have h3 : Filter.Tendsto (fun S : ℝ => V / (1 + K * S⁻¹)) Filter.atTop (nhds (V / 1)) :=
    Filter.Tendsto.div (tendsto_const_nhds (x := V)) h2 one_ne_zero
  rw [show (V / 1 : ℝ) = V from div_one V] at h3
  have hev : (fun S : ℝ => V / (1 + K * S⁻¹)) =ᶠ[Filter.atTop]
      (fun S => mmRate V K S) := by
    filter_upwards [Filter.eventually_ne_atTop (0 : ℝ), Filter.eventually_gt_atTop (-K)] with S hSne hSgt
    have hKSpos : 0 < K + S := by linarith
    exact (hkey S hSne (ne_of_gt hKSpos)).symm
  exact Filter.Tendsto.congr' hev h3

/-- The apparent maximum velocity of the mixed law is its substrate asymptote:
`mixedRate V K S α β → V / β` as `S → ∞` (for `β ≠ 0`). -/
theorem mixedRate_tendsto (V K α β : ℝ) (hβ : β ≠ 0) :
    Filter.Tendsto (fun S => mixedRate V K S α β) Filter.atTop
      (nhds (apparentVmax V β)) := by
  have hfun : (fun S => mixedRate V K S α β) =
      (fun S => mmRate (apparentVmax V β) (apparentKm K α β) S) :=
    funext fun S => mixedRate_eq_mmRate V K S α β hβ
  rw [hfun]
  exact mmRate_tendsto _ _

/-- The apparent maximum velocity of the pure noncompetitive rate is its
substrate asymptote: `noncompetitiveRate V K S α → V / α` as `S → ∞`. -/
theorem noncompetitiveRate_tendsto (V K α : ℝ) :
    Filter.Tendsto (fun S => noncompetitiveRate V K S α) Filter.atTop
      (nhds (apparentVmax V α)) := by
  have hfun : (fun S => noncompetitiveRate V K S α) =
      (fun S => mmRate (apparentVmax V α) K S) := rfl
  rw [hfun]
  exact mmRate_tendsto _ _

/-- Half-saturation: at substrate concentration `K` the pure noncompetitive rate
is exactly half its apparent maximum velocity `V / α`. -/
theorem noncompetitiveRate_half (V K α : ℝ) (hK : K ≠ 0) :
    noncompetitiveRate V K K α = apparentVmax V α / 2 := by
  have hf : noncompetitiveRate V K K α = mmRate (apparentVmax V α) K K := rfl
  rw [hf, mmRate_half hK]

/-- Half-saturation for the general mixed law: at substrate concentration
`α K / β` the mixed rate is exactly half its apparent maximum velocity `V / β`. -/
theorem mixedRate_half (V K α β : ℝ) (hK : K ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) :
    mixedRate V K (apparentKm K α β) α β = apparentVmax V β / 2 := by
  have hAK : apparentKm K α β ≠ 0 := by
    unfold apparentKm
    exact div_ne_zero (mul_ne_zero hα hK) hβ
  rw [mixedRate_eq_mmRate V K (apparentKm K α β) α β hβ, mmRate_half hAK]

/-! ## Inhibition reduces the catalytic capacity -/

/-- An inhibitor with factor `α > 1` strictly lowers the rate compared with the
uninhibited Michaelis-Menten law with the same `V, K, S`. -/
theorem noncompetitiveRate_lt_mmRate (V K S α : ℝ)
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 1 < α) :
    noncompetitiveRate V K S α < mmRate V K S := by
  have hαpos : 0 < α := lt_trans zero_lt_one hα
  have hαne : α ≠ 0 := ne_of_gt hαpos
  have hdenne : K + S ≠ 0 := ne_of_gt (add_pos hK hS)
  have hden2 : α * (K + S) ≠ 0 := mul_ne_zero hαne hdenne
  have hdiff : mmRate V K S - noncompetitiveRate V K S α
      = V * S * (α - 1) / (α * (K + S)) := by
    unfold mmRate noncompetitiveRate
    field_simp
  have hpos : 0 < V * S * (α - 1) / (α * (K + S)) :=
    div_pos (mul_pos (mul_pos hV hS) (by linarith)) (mul_pos hαpos (add_pos hK hS))
  have hlt : 0 < mmRate V K S - noncompetitiveRate V K S α := by
    rw [hdiff]
    exact hpos
  exact sub_pos.mp hlt

/-! ## Concrete witnesses -/

namespace Examples

/-- A concrete numeric witness of the main identity (`V = 2, K = 3, S = 6,
α = β = 4`). -/
theorem diag_concrete : mixedRate 2 3 6 4 4 = noncompetitiveRate 2 3 6 4 := by
  norm_num [mixedRate, noncompetitiveRate]

/-- The main identity genuinely needs `α = β`: an off-diagonal mixed rate
(`V = K = S = α = 1, β = 2`) differs from the pure noncompetitive rate. -/
theorem offDiagonal_ne : mixedRate 1 1 1 1 2 ≠ noncompetitiveRate 1 1 1 1 := by
  intro h
  norm_num [mixedRate, noncompetitiveRate] at h

/-- The apparent Michaelis constant on the diagonal is the original `K`
(`K = 3, α = β = 4`). -/
theorem apparentKm_diag_concrete : apparentKm 3 4 4 = 3 := by
  norm_num [apparentKm]

/-- Inhibition lowers the rate on a concrete instance: with `α = 4` the
noncompetitive rate is strictly below the uninhibited Michaelis-Menten rate. -/
theorem inhibited_lt_concrete : noncompetitiveRate 2 3 6 4 < mmRate 2 3 6 := by
  norm_num [noncompetitiveRate, mmRate]

end Examples

end NCOMP

/-!
# Noncompetitive inhibition (NCOMP, TH-000019, v3): card statements

The theorems in this file are the Theory-Card statements, instantiated under the
card's positivity regime `0 < V, K, S, α`:

1. `noncompetitive_rate_of_mixed_diagonal` — the pure noncompetitive rate
   `v = (V/α) · S / (K + S)` is obtained from the mixed-inhibition law by
   taking `α = β` (the card's primary claim).
2. `mixed_diagonal_apparent_mm` / `noncompetitive_apparent_parameters` — on
   this diagonal the apparent maximum velocity becomes `V / α` and the
   apparent Michaelis constant remains `K`: the rate law is the
   Michaelis-Menten law with `V' = V/α`, `K' = K`.
3. `noncompetitive_half_saturation` / `noncompetitive_asymptote` — the
   operational content of the apparent parameters: half-saturation at `S = K`
   and the substrate asymptote `V / α`.
4. `inhibited_rate_lt_uninhibited` — an inhibitor with `α > 1` strictly
   lowers the rate (the description's "lowers catalytic capacity").

The card-facing theorems deliberately carry the full positivity bundle
`0 < V, K, S, α` even when a proof only needs part of it: the hypotheses
document the card's declared regime and keep the theorem signatures uniform.
The unused-variable linter is therefore disabled for this file.

中文提要：本文件陈述理论卡的命题，均在卡片正性区域 `0 < V, K, S, α` 下实例化：
主定理——混合抑制律取 `α = β` 得纯非竞争速率 `v = (V/α)S/(K+S)`；
表观参数——表观最大速率变为 `V/α`、表观 Michaelis 常数仍为 `K`；
语义锚定——`S = K` 处半饱和、`S → ∞` 渐近 `V/α`；
抑制比较——`α > 1` 时速率严格降低。
卡片对应定理刻意保留完整的正性假设组，即使个别证明只用其中一部分；
这些假设记录卡片声明的正性区域并保持定理签名统一，故本文件关闭未使用变量检查。
-/

set_option linter.unusedVariables false

namespace NCOMP

/-- **Card statement (primary).** For positive `V, K, S, α`, the pure
noncompetitive rate `v = (V/α) · S / (K + S)` is obtained from the
mixed-inhibition law by taking `α = β`. -/
theorem noncompetitive_rate_of_mixed_diagonal {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 0 < α) :
    mixedRate V K S α α = noncompetitiveRate V K S α :=
  mixedRate_diag_eq_noncompetitiveRate V K S α (ne_of_gt hα)
    (ne_of_gt (add_pos hK hS))

/-- **Card statement.** On the diagonal `α = β` the apparent maximum velocity
becomes `V / α` and the apparent Michaelis constant remains `K`: the mixed law
is the Michaelis-Menten law with `V' = V/α` and `K' = K`. -/
theorem mixed_diagonal_apparent_mm {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 0 < α) :
    mixedRate V K S α α = mmRate (V / α) K S :=
  (mixedRate_eq_mmRate V K S α α (ne_of_gt hα)).trans
    (congrArg (fun t => mmRate (apparentVmax V α) t S) (apparentKm_diag K α (ne_of_gt hα)))

/-- **Card statement.** Apparent parameters of the pure noncompetitive rate:
the apparent Michaelis constant `apparentKm K α α` is exactly the original `K`,
and the noncompetitive rate is the Michaelis-Menten law with apparent maximum
velocity `apparentVmax V α = V / α`. -/
theorem noncompetitive_apparent_parameters {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 0 < α) :
    apparentKm K α α = K ∧
      noncompetitiveRate V K S α = mmRate (apparentVmax V α) (apparentKm K α α) S :=
  ⟨apparentKm_diag K α (ne_of_gt hα),
    noncompetitiveRate_eq_mmRate V K S α (ne_of_gt hα)⟩

/-- **Operational anchor.** Half-saturation: at substrate concentration `S = K`
the pure noncompetitive rate is exactly half of its apparent maximum velocity
`V / α`. -/
theorem noncompetitive_half_saturation {V K α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hα : 0 < α) :
    noncompetitiveRate V K K α = apparentVmax V α / 2 :=
  noncompetitiveRate_half V K α (ne_of_gt hK)

/-- **Operational anchor.** The apparent maximum velocity `V / α` is the
substrate asymptote of the pure noncompetitive rate. -/
theorem noncompetitive_asymptote {V K α : ℝ}
    (hK : 0 < K) (hα : 0 < α) :
    Filter.Tendsto (fun S => noncompetitiveRate V K S α) Filter.atTop
      (nhds (apparentVmax V α)) :=
  noncompetitiveRate_tendsto V K α

/-- **Inhibition comparison.** An inhibitor with factor `α > 1` strictly
lowers the rate relative to the uninhibited Michaelis-Menten law with the same
`V, K, S` (the description's "lowers catalytic capacity"). -/
theorem inhibited_rate_lt_uninhibited {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 1 < α) :
    noncompetitiveRate V K S α < mmRate V K S :=
  noncompetitiveRate_lt_mmRate V K S α hV hK hS hα

end NCOMP

/-!
# Noncompetitive Inhibition (NCOMP, TH-000019, v3)

Entry module of the artifact. Reexports the definitions (`NCOMP.mmRate`,
`NCOMP.mixedRate`, `NCOMP.noncompetitiveRate`, `NCOMP.apparentVmax`,
`NCOMP.apparentKm`, kernel `RateLaw` adapters) and the card statements
(`NCOMP.noncompetitive_rate_of_mixed_diagonal` as the primary declaration).

Theory card (statement): for positive `V, K, S, α`, the pure noncompetitive
rate is `v = (V/α) · S/(K+S)`, obtained from the mixed-inhibition law
`v = V · S/(αK + βS)` by taking `α = β`; the apparent Michaelis constant
remains `K` and the apparent maximum velocity becomes `V/α`. The statement
assumes the rapid-equilibrium single-site model and ideal noncompetitive
behavior; partial or mixed mechanisms are out of scope
(see `NCOMP.Examples.offDiagonal_ne` for the boundary witness).

Scope notes:
* `0 < V, K, S, α` is the card's declared regime and is carried as explicit
  hypotheses of every card statement.
* The rapid-equilibrium single-site model enters only through the card-given
  parametrized mixed-inhibition law; no microscopic derivation is claimed.
* No unit conversion is performed: `V` is in mol/(L·s), `K, S` in mol/L,
  `α, β` dimensionless, in one coherent unit system.
* Every proof is complete: the artifact contains no incomplete-proof
  placeholders, no locally postulated principles, and no evaluation-shortcut
  constructs; the audit below confirms it rests only on the three standard
  Lean logical foundations `propext`, `Classical.choice`, `Quot.sound`.

中文提要：本工件的入口模块。非竞争性抑制（TH-000019, v3）：对正的
`V, K, S, α`，纯非竞争速率为 `v = (V/α)S/(K+S)`，由混合抑制速率律
`v = V·S/(αK+βS)` 取 `α = β` 得到；表观 Michaelis 常数仍为 `K`，表观最大
速率变为 `V/α`。陈述假设快速平衡单位点模型与理想非竞争行为，不覆盖部分
抑制或混合机制（边界见证见 `NCOMP.Examples.offDiagonal_ne`）。所有证明
完整闭合：工件不含未完成证明占位符、不局部公设任何原理、不使用非安全
求值构造；下方审计确认其仅依赖三个标准逻辑基础
`propext`、`Classical.choice`、`Quot.sound`。
-/

namespace NCOMP

end NCOMP

/-! Axiom audit: the artifact must rest only on the three standard Lean axioms
`propext`, `Classical.choice`, `Quot.sound`. -/
#print axioms NCOMP.noncompetitive_rate_of_mixed_diagonal
#print axioms NCOMP.mixed_diagonal_apparent_mm
#print axioms NCOMP.noncompetitive_apparent_parameters
#print axioms NCOMP.noncompetitive_half_saturation
#print axioms NCOMP.noncompetitive_asymptote
#print axioms NCOMP.inhibited_rate_lt_uninhibited
#print axioms NCOMP.mmRate_tendsto
#print axioms NCOMP.mixedRate_eq_mmRate

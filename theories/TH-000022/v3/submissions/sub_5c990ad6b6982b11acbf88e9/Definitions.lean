/-
  Theory TH-000022 — Uncompetitive Inhibition (反竞争性抑制)
  Definitions module / 定义模块.

  Theory Card (statement_zh / 中文卡片陈述):
  对正的 V、K、S、α，反竞争性抑制速率为 v=VS/(K+αS)，由混合抑制速率律
  取 α=1 得到。表观最大速率 V/α 与表观 Michaelis 常数 K/α 都按同一因子 α
  降低。该结论假设快速平衡单位点模型和理想反竞争行为，不覆盖部分抑制机制。

  Theory Card (statement_en):
  For positive V, K, S, and α, the uncompetitive rate is v=V S/(K+α S),
  obtained from the mixed-inhibition law with α=1. Both the apparent maximum
  velocity V/α and the apparent Michaelis constant K/α are reduced by the same
  factor α. The statement assumes the rapid-equilibrium single-site model and
  ideal uncompetitive behavior; it does not cover partial mechanisms.

  What this module fixes / 本模块固定的对象:
  * `mmRate` — the Michaelis–Menten saturation form `V S/(K + S)`.
  * `mixedRate` — the mixed-inhibition rate law `V S/(α K + β S)`, where the
    first factor `α` weights the free-enzyme pathway and the second factor `β`
    weights the ES-complex pathway.
  * `uncompetitiveRate` — the card's uncompetitive rate `V S/(K + α S)`, i.e.
    the mixed-inhibition law at free-enzyme factor `1` and ES factor `α`.
  * `apparentVmax` — the apparent maximum velocity `V/β` of the mixed law.
  * `apparentKm` — the apparent Michaelis constant `α K/β` of the mixed law.
    For the uncompetitive specialization this becomes `K/α`.
  * `uncompetitiveRateLaw` and `mixedRateLaw` — the same rate laws packed into
    the shared kernel `ChemLean.Kernel.RateLaw` interface.
  * `RapidEquilibrium` — a rapid-equilibrium single-site uncompetitive
    mechanism: substrate binds free enzyme (`E + S ⇌ ES`), the inhibitor
    binds only the enzyme–substrate complex (`ES + I ⇌ ESI`), the enzyme is
    conserved, and the product-formation rate is the catalytic capacity times
    the ES fraction.  Its binding equilibria are carried by the shared kernel
    `ChemLean.Kernel.PreEquilibriumApprox`.
  * `RapidEquilibrium.Ks`, `.Ki`, `.alpha`, `.D`, `.freeFraction`,
    `.esFraction`, `.esiFraction`, `.rate`, `.rateLaw` — the derived binding
    constants, uncompetitive factor, equilibrium denominator, enzyme fractions
    and product-formation rate.

  Units / 单位: `V`, `Vmax` in mol/(L·s); `K`, `K_s`, `K_i`, `S`, `I` in
  mol/L; `α`, `β` dimensionless.  All quantities are bare reals in one coherent
  molar unit system; Lean performs no unit conversion.  The rate is the
  extent-based product-formation rate of the shared kernel convention.

  Scope / 范围: the algebraic definitions introduce no physical premise beyond
  the card's declared parameters.  The mechanism structure carries every
  modelling assumption as an explicit field or hypothesis.  Partial
  mechanisms, cooperative kinetics and allosteric kinetics are not
  represented.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  Kernel module imported: `ChemLean.Kernel.Kinetics`.
-/
import ChemLean.Kernel.Kinetics

namespace UNCOMP

open ChemLean.Kernel

/-! ## Michaelis–Menten and inhibition rate forms -/

/-- Michaelis–Menten saturation rate `v = V · S / (K + S)` with maximum-velocity
parameter `V` and Michaelis-constant parameter `K`. -/
noncomputable def mmRate (V K S : ℝ) : ℝ := V * S / (K + S)

/-- Mixed-inhibition rate law `v = V · S / (α K + β S)`: the factor `α` weights
the free-enzyme substrate-affinity pathway and `β` the ES-complex pathway.
The uncompetitive case has free-enzyme factor `1` and ES factor `α`. -/
noncomputable def mixedRate (V K S α β : ℝ) : ℝ := V * S / (α * K + β * S)

/-- Uncompetitive-inhibition rate law `v = V · S / (K + α S)`: the
mixed-inhibition law at free-enzyme factor `1` and ES factor `α`. -/
noncomputable def uncompetitiveRate (V K S α : ℝ) : ℝ :=
  V * S / (K + α * S)

/-- Apparent maximum velocity of the mixed-inhibition law: its substrate
asymptote `V / β`. -/
noncomputable def apparentVmax (V β : ℝ) : ℝ := V / β

/-- Apparent Michaelis constant of the mixed-inhibition law: its half-saturation
substrate concentration `α K / β`.  For the uncompetitive specialization
(`α = 1`, `β = α`) this is `K / α`. -/
noncomputable def apparentKm (K α β : ℝ) : ℝ := α * K / β

/-- The uncompetitive rate packed into the shared kernel `RateLaw` interface,
as a scalar rate law in the substrate concentration `S`. -/
noncomputable def uncompetitiveRateLaw (V K α : ℝ) : RateLaw where
  rate S := uncompetitiveRate V K S α
  convention := {
    symbol := "v(S)"
    unit := "mol/(L·s)"
    reference := "uncompetitive inhibition; rapid-equilibrium single-site model"
  }

/-- The mixed-inhibition rate packed into the shared kernel `RateLaw`
interface, as a scalar rate law in the substrate concentration `S`. -/
noncomputable def mixedRateLaw (V K α β : ℝ) : RateLaw where
  rate S := mixedRate V K S α β
  convention := {
    symbol := "v(S)"
    unit := "mol/(L·s)"
    reference := "mixed inhibition; rapid-equilibrium single-site model"
  }

/-! ## Rapid-equilibrium single-site uncompetitive mechanism -/

/-- A rapid-equilibrium single-site uncompetitive-inhibition mechanism.

Enzyme states are free enzyme `E`, enzyme–substrate complex `ES` and the
ternary enzyme–substrate–inhibitor complex `ESI`.  The inhibitor binds only
the ES complex, so `substrateBinding` carries `E + S ⇌ ES` with
`K_s = K_eq`, while `inhibitorBinding` carries `ES + I ⇌ ESI` with
`K_i = K_eq`; both use the shared kernel
`ChemLean.Kernel.PreEquilibriumApprox` marker.  `Vmax` is the catalytic
capacity `k_cat E_T` and `I` is the inhibitor concentration.  All sign
conditions are explicit fields. -/
structure RapidEquilibrium where
  /-- Binding equilibrium `E + S ⇌ ES`; its `K_eq` is `K_s`. -/
  substrateBinding : PreEquilibriumApprox
  /-- Binding equilibrium `ES + I ⇌ ESI`; its `K_eq` is `K_i`. -/
  inhibitorBinding : PreEquilibriumApprox
  /-- Catalytic capacity `V_max = k_cat E_T` (mol·L⁻¹·s⁻¹). -/
  Vmax : ℝ
  /-- Explicit sign condition `0 < Vmax`. -/
  Vmax_pos : 0 < Vmax
  /-- Inhibitor concentration `I` (mol·L⁻¹). -/
  I : ℝ
  /-- Explicit sign condition `0 ≤ I`. -/
  I_nonneg : 0 ≤ I

namespace RapidEquilibrium

variable (M : RapidEquilibrium)

/-- Substrate dissociation constant `K_s` (mol·L⁻¹). -/
noncomputable def Ks : ℝ := M.substrateBinding.K_eq

/-- Inhibitor dissociation constant `K_i` (mol·L⁻¹), for binding to `ES`. -/
noncomputable def Ki : ℝ := M.inhibitorBinding.K_eq

/-- The rapid-equilibrium uncompetitive factor `α = 1 + I/K_i`. -/
noncomputable def alpha : ℝ := 1 + M.I / M.Ki

/-- The equilibrium denominator `D(S) = K_s + S + S·(I/K_i)`, proportional to
the total-enzyme normalization at substrate concentration `S`. -/
noncomputable def D (S : ℝ) : ℝ := M.Ks + S + S * (M.I / M.Ki)

/-- Free-enzyme fraction `[E]/E_T = K_s / D(S)`. -/
noncomputable def freeFraction (S : ℝ) : ℝ := M.Ks / M.D S

/-- Enzyme–substrate fraction `[ES]/E_T = S / D(S)`. -/
noncomputable def esFraction (S : ℝ) : ℝ := S / M.D S

/-- Enzyme–substrate–inhibitor fraction
`[ESI]/E_T = S·(I/K_i) / D(S)`. -/
noncomputable def esiFraction (S : ℝ) : ℝ :=
  (S * (M.I / M.Ki)) / M.D S

/-- Product-formation rate `v = V_max · [ES]/E_T`. -/
noncomputable def rate (S : ℝ) : ℝ := M.Vmax * M.esFraction S

/-- The mechanism rate packed into the shared kernel `RateLaw` interface. -/
noncomputable def rateLaw : RateLaw where
  rate S := M.rate S
  convention := {
    symbol := "v(S)"
    unit := "mol/(L·s)"
    reference := "uncompetitive inhibition; rapid-equilibrium single-site model"
  }

end RapidEquilibrium

end UNCOMP

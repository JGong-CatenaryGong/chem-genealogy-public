/-
  Theory TH-000015 — Competitive Inhibition (竞争性抑制)
  Definitions module / 定义模块.

  Theory Card (statement_zh / 中文卡片陈述):
  对正的 V、K、S、α，竞争性抑制速率为 v=VS/(αK+S)。这是混合抑制速率律
  v=VS/(αK+βS) 在 β=1 时的特例，因此表观 Michaelis 常数为 αK，最大速率仍为 V。
  该结论以单底物、快速平衡 Michaelis–Menten 机制和竞争性抑制剂为前提，
  不覆盖协同或别构动力学。

  Theory Card (statement_en):
  For positive V, K, S, and α, the competitive-inhibition rate is
  v = V S/(α K + S). This is the mixed-inhibition law v = V S/(α K + β S)
  with β=1. Consequently the apparent Michaelis constant is αK and the
  maximum velocity remains V. The statement is conditional on the
  rapid-equilibrium Michaelis-Menten mechanism with a single substrate and a
  competitive inhibitor; it does not cover cooperative or allosteric kinetics.

  What this module fixes / 本模块固定的对象:
  * `mmRate` — the Michaelis–Menten saturation form `V S/(K + S)`.
  * `mixedRate` — the mixed-inhibition rate law `V S/(α K + β S)`; the factor
    `α` weights the free-enzyme substrate-affinity pathway and `β` the
    ES-complex pathway.
  * `competitiveRate` — the competitive-inhibition rate `V S/(α K + S)`, i.e.
    the mixed-inhibition law at `β = 1`.
  * `apparentVmax` — the apparent maximum velocity `V/β` of the mixed law.
  * `apparentKm` — the apparent Michaelis constant `α K/β` of the mixed law.
  * `alphaOfInhibitor` — the rapid-equilibrium apparent factor
    `α = 1 + I/K_i` of a competitive inhibitor with concentration `I` and
    dissociation constant `K_i`.
  * `competitiveRateLaw` and `mixedRateLaw` — the same rate laws packed into
    the shared kernel `ChemLean.Kernel.RateLaw` interface.
  * `RapidEquilibrium` — a rapid-equilibrium single-site competitive
    mechanism: substrate binding `E + S ⇌ ES` and inhibitor binding
    `E + I ⇌ EI` compete for the same free enzyme, the enzyme is conserved,
    and the rate is the catalytic capacity times the ES fraction.  Its kernel
    binding equilibria are carried by `ChemLean.Kernel.PreEquilibriumApprox`.
  * `RapidEquilibrium.Ks`, `.Ki`, `.alpha`, `.D`, `.freeFraction`,
    `.esFraction`, `.eiFraction`, `.rate`, `.rateLaw` — the derived binding
    constants, apparent factor, equilibrium denominator, enzyme fractions and
    the product-formation rate.

  Units / 单位: `V` and `Vmax` in mol/(L·s); `K`, `K_m`, `K_s`, `K_i`, `S`,
  `I` in mol/L; `α`, `β` dimensionless.  All quantities are bare reals in one
  coherent molar unit system; Lean performs no unit conversion.  The rate is
  the extent-based product-formation rate of the shared kernel convention.

  Scope / 范围: the algebraic rate-law definitions below introduce no
  physical premise beyond the card's declared parameters.  The mechanism
  structure carries every modelling assumption as an explicit field or
  hypothesis.  No cooperativity, allostery or multi-substrate kinetics is
  represented.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  Kernel module imported: `ChemLean.Kernel.Kinetics`.
-/
import ChemLean.Kernel.Kinetics

namespace COMP

open ChemLean.Kernel

/-! ## Michaelis–Menten and inhibition rate forms -/

/-- Michaelis–Menten saturation rate `v = V · S / (K + S)` with maximum-velocity
parameter `V` and Michaelis-constant parameter `K`. -/
noncomputable def mmRate (V K S : ℝ) : ℝ := V * S / (K + S)

/-- Mixed-inhibition rate law `v = V · S / (α K + β S)`: the factor `α` weights
the free-enzyme substrate-affinity pathway and `β` the ES-complex pathway.
The competitive-inhibition case is `β = 1`. -/
noncomputable def mixedRate (V K S α β : ℝ) : ℝ := V * S / (α * K + β * S)

/-- Competitive-inhibition rate law `v = V · S / (α K + S)`: the
mixed-inhibition law at `β = 1`. -/
noncomputable def competitiveRate (V K S α : ℝ) : ℝ := V * S / (α * K + S)

/-- Apparent maximum velocity of the mixed-inhibition law: its substrate
asymptote `V / β`. -/
noncomputable def apparentVmax (V β : ℝ) : ℝ := V / β

/-- Apparent Michaelis constant of the mixed-inhibition law: its half-saturation
substrate concentration `α K / β`. -/
noncomputable def apparentKm (K α β : ℝ) : ℝ := α * K / β

/-- The apparent factor of a competitive inhibitor with concentration `I` and
dissociation constant `K_i`, `α = 1 + I/K_i`, obtained from the
rapid-equilibrium single-site binding model. -/
noncomputable def alphaOfInhibitor (I Ki : ℝ) : ℝ := 1 + I / Ki

/-- The competitive-inhibition rate packed into the shared kernel `RateLaw`
interface, as a scalar rate law in the substrate concentration `S`. -/
noncomputable def competitiveRateLaw (V K α : ℝ) : RateLaw where
  rate S := competitiveRate V K S α
  convention := {
    symbol := "v(S)"
    unit := "mol/(L·s)"
    reference := "competitive inhibition; rapid-equilibrium single-site model"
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

/-! ## Rapid-equilibrium single-site competitive mechanism -/

/-- A rapid-equilibrium single-site competitive-inhibition mechanism.

Enzyme states are free enzyme `E`, enzyme–substrate complex `ES` and
enzyme–inhibitor complex `EI`; substrate and inhibitor compete for the same
binding site, so no ternary `ESI` complex is present.  `substrateBinding`
carries the binding equilibrium `E + S ⇌ ES` with `K_s = K_eq`, and
`inhibitorBinding` carries `E + I ⇌ EI` with `K_i = K_eq`; both use the
shared kernel `ChemLean.Kernel.PreEquilibriumApprox` marker.  `Vmax` is the
catalytic capacity `k_cat E_T` and `I` is the inhibitor concentration.
All sign conditions are explicit fields. -/
structure RapidEquilibrium where
  /-- Binding equilibrium `E + S ⇌ ES`; its `K_eq` is `K_s`. -/
  substrateBinding : PreEquilibriumApprox
  /-- Binding equilibrium `E + I ⇌ EI`; its `K_eq` is `K_i`. -/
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

/-- Inhibitor dissociation constant `K_i` (mol·L⁻¹). -/
noncomputable def Ki : ℝ := M.inhibitorBinding.K_eq

/-- The rapid-equilibrium apparent factor `α = 1 + I/K_i`. -/
noncomputable def alpha : ℝ := alphaOfInhibitor M.I M.Ki

/-- The equilibrium denominator `D(S) = 1 + S/K_s + I/K_i`; the free-enzyme
fraction is `1/D`. -/
noncomputable def D (S : ℝ) : ℝ := 1 + S / M.Ks + M.I / M.Ki

/-- Free-enzyme fraction `[E]/E_T = 1/D`. -/
noncomputable def freeFraction (S : ℝ) : ℝ := 1 / M.D S

/-- Enzyme–substrate fraction `[ES]/E_T = (S/K_s)/D`. -/
noncomputable def esFraction (S : ℝ) : ℝ := (S / M.Ks) / M.D S

/-- Enzyme–inhibitor fraction `[EI]/E_T = (I/K_i)/D`. -/
noncomputable def eiFraction (S : ℝ) : ℝ := (M.I / M.Ki) / M.D S

/-- Product-formation rate `v = V_max · [ES]/E_T`. -/
noncomputable def rate (S : ℝ) : ℝ := M.Vmax * M.esFraction S

/-- The mechanism rate packed into the shared kernel `RateLaw` interface. -/
noncomputable def rateLaw : RateLaw where
  rate S := M.rate S
  convention := {
    symbol := "v(S)"
    unit := "mol/(L·s)"
    reference := "competitive inhibition; rapid-equilibrium single-site model"
  }

end RapidEquilibrium

end COMP
